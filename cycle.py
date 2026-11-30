# modules/cycle/cycle.py
"""
Cycle - a period tracker that starts with one tap and predicts better as it learns.
What is kept, per login (data/cycle/people/<login>.json): periods (start, end), day marks (flow, LH test, temperature, cervical fluid, symptoms, intercourse, a note - which marks are offered is a setting), settings, and who may see it.
What is worked out from it (nothing of it stored): cycle lengths, the next period with a range, the period length, the fertile window and ovulation. Ovulation in the current cycle comes from a positive LH test or a temperature rise when one is logged, else from the next period less the luteal phase (learned from past cycles that have such a mark, else the setting).
Predictions are estimates from your own history, shown with how sure they are; they are not a contraceptive method and not medical advice.
Kept only on this portal; the portal's owner can read its files (as with every file on a portal), so true privacy from the owner needs a portal of one's own.
Other modules: services["cycle"]["command"] (@period started / ended / today ... in Muninn captures) and ["status"](login) for summary views.
"""
import csv, io, json, re, math, time, asyncio
from pathlib import Path
from contextlib import contextmanager
from datetime import date, datetime, timedelta
from sqlalchemy import text as sql_text
from fastapi import APIRouter, Request
from fastapi.responses import HTMLResponse, Response

MODULE_META = {"label": "Cycle", "icon": "&#x1F319;", "description": "Period tracker: one tap to log, predictions that learn from your history (fertile window included)"}
router = APIRouter(redirect_slashes=False)
_P = "/module/cycle"
ENV, PEOPLE = {}, None
UI = BI = IM = TM = None
TASKS = set()

def _esc(s) -> str: return str("" if s is None else s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")
def _user(request) -> str: return request.state.user.username
def _d(s: str) -> date: return date.fromisoformat(s)
def _fmt(d: date) -> str: return d.strftime("%a %b %d")

# --- Marks (what can be noted on a day) ---
# Each mark: id -> {"label", "kind": "choice" | "check" | "many" | "number" | "text", "options": [...] (choice / many), "icon"}. The ids flow, lh, temp and mucus are read by the predictions; any other mark is only kept and shown.

MARKS = {"flow": {"label": "Flow", "kind": "choice", "options": ["spotting", "light", "medium", "heavy"], "icon": "&#x1FA78;"},
         "lh": {"label": "LH (ovulation) test", "kind": "choice", "options": ["negative", "positive", "peak"], "icon": "&#x1F9EA;"},
         "temp": {"label": "Waking temperature", "kind": "number", "icon": "&#x1F321;"},
         "mucus": {"label": "Cervical fluid", "kind": "choice", "options": ["dry", "sticky", "creamy", "watery", "egg white"], "icon": "&#x1F4A7;"},
         "symptoms": {"label": "Symptoms", "kind": "many", "options": ["cramps", "headache", "bloating", "tender breasts", "acne", "back pain", "nausea", "tired", "low mood", "anxious", "irritable", "cravings", "insomnia"], "icon": "&#x1F915;"},
         "sex": {"label": "Intercourse", "kind": "choice", "options": ["protected", "unprotected"], "icon": "&#x2764;"},
         "note": {"label": "Note", "kind": "text", "icon": "&#x1F4DD;"}}

# --- Settings ---

def _fields() -> list:
    F = BI.SettingField
    return [F("cycle_len", "Usual cycle length (days)", "number", 28, hint="Used until two periods are logged, and blended in while there are few."),
            F("period_len", "Usual period length (days)", "number", 5, hint="Used until a period with an end is logged."),
            F("luteal", "Luteal phase (days from ovulation to the next period)", "number", 14, hint="Learned from cycles with a positive LH test or a temperature rise; this is used until then."),
            F("fertile", "Show the fertile window", "checkbox", True),
            F("marks", "Marks offered on a day", "checklist", list(MARKS), options=[(k, v["label"], "") for k, v in MARKS.items()], hint="Untick what you do not want to see; what was logged stays kept."),
            F("remind", "Remind me this many days before a period (0 = no)", "number", 0, hint="A push notification to your devices, once."),
            F("remind_fertile", "Remind me when the fertile window starts", "checkbox", False),
            F("temp_unit", "Temperature in", "select", "C", options=[("C", "Celsius"), ("F", "Fahrenheit")]),
            F("use", "Cycles used for predictions", "number", 12, advanced=True, hint="The most recent ones; older history is kept and shown, only not counted."),
            F("half_life", "Weight halves every this many cycles back", "number", 6, advanced=True, hint="Recent cycles count more. A large number counts all of them alike."),
            F("max_cycle", "Longest cycle counted (days)", "number", 60, advanced=True, hint="A longer gap (a missed log, a pregnancy) is shown but left out of the averages."),
            F("min_cycle", "Shortest cycle counted (days)", "number", 15, advanced=True, hint="A shorter one is most likely two logs of the same period, and is left out."),
            F("temp_rise", "Temperature rise that marks ovulation", "number", 0.2, advanced=True, hint="In the unit above: three days in a row at least this much above the highest of the six days before. 0.2 for Celsius, 0.4 for Fahrenheit.")]

def _group(login: str): return BI.SettingsGroup("cycle", "Cycle", _fields(), PEOPLE / f"{login}.settings.json")

# --- Store (one file per login) ---

def _file(login: str) -> Path: return PEOPLE / f"{login}.json"
def _load(login: str) -> dict: return {"periods": [], "days": {}, "shared_with": [], **(json.loads(_file(login).read_text()) if _file(login).exists() else {})}
def _save(login: str, d: dict): BI.write_json_atomic(_file(login), {**d, "periods": sorted(d["periods"], key=lambda p: p["start"]), "saved": time.time()})

def _real_users() -> list:
    with contextmanager(ENV["db"])() as db: return sorted(r[0] for r in db.execute(sql_text("SELECT username FROM users")))

def _open_period(d: dict, on: date) -> dict:
    """The period under way on a day: started on or before it with no end, within a fortnight."""
    return next((p for p in reversed(d["periods"]) if not p.get("end") and _d(p["start"]) <= on and (on - _d(p["start"])).days <= 14), None)

def _last_day(p: dict, plen: int, today: date = None) -> date:
    """A period's last day: its logged end; one under way without an end runs to today, at most its usual length; an older one without an end, its usual length."""
    if p.get("end"): return _d(p["end"])
    full = _d(p["start"]) + timedelta(days=max(plen, 1) - 1)
    return max(_d(p["start"]), min(full, today or date.today()))

def _period_on(d: dict, on: date, plen: int = 1) -> dict: return next((p for p in d["periods"] if _d(p["start"]) <= on <= _last_day(p, plen)), None)

def _apply_mark(d: dict, key: str, k: str, v):
    """One mark of a day (an empty value removes it); a day with no marks left is not kept. Flow (more than spotting) on a day outside any period starts one there."""
    day = {a: b for a, b in {**d["days"].get(key, {}), k: v}.items() if b not in ("", None, [], False)}
    if day: d["days"][key] = day
    else: d["days"].pop(key, None)
    if k == "flow" and v and v != "spotting" and not _period_on(d, _d(key)) and not _open_period(d, _d(key)): start_period(d, _d(key))

def start_period(d: dict, on: date) -> str:
    """A period started on this day. Within three days of a logged start, that start moves here instead (the same period logged twice)."""
    near = next((p for p in d["periods"] if abs((_d(p["start"]) - on).days) <= 3), None)
    if near:
        old = near["start"]
        near["start"] = on.isoformat()
        if near.get("end") and _d(near["end"]) < on: near["end"] = ""
        return f"""moved the start of the period logged on {_fmt(_d(old))} to {_fmt(on)}"""
    d["periods"].append({"start": on.isoformat(), "end": ""})
    return f"period started {_fmt(on)}"

def end_period(d: dict, on: date) -> str:
    """The period under way (or the latest one started before this day) ended on it."""
    p = _open_period(d, on) or next((p for p in reversed(d["periods"]) if _d(p["start"]) <= on), None)
    if not p: raise ValueError("no period started before that day - log its start first")
    p["end"] = on.isoformat()
    return f"""period ended {_fmt(on)} ({(on - _d(p["start"])).days + 1} days)"""

# --- Predictions ---

def _wmean(vals: list, half: float) -> tuple:
    """(weighted mean, weighted standard deviation) with the last value weighted 1, each one before it by half-life."""
    w = [0.5 ** ((len(vals) - 1 - i) / max(half, 0.1)) for i in range(len(vals))]
    m = sum(a * b for a, b in zip(w, vals)) / sum(w)
    return m, math.sqrt(sum(a * (v - m) ** 2 for a, v in zip(w, vals)) / sum(w))

def _ovulation_marks(d: dict, s: dict, lo: date, hi: date) -> date:
    """Ovulation within [lo, hi) from what was logged: the day after the first positive or peak LH test, else the day before a temperature rise (three days in a row above the highest of the six before by the set amount); None when neither."""
    days = {k: v for k, v in d["days"].items() if lo.isoformat() <= k < hi.isoformat()}
    lh = sorted(k for k, v in days.items() if v.get("lh") in ("positive", "peak"))
    if lh: return _d(lh[0]) + timedelta(days=1)
    temps = sorted((k, float(v["temp"])) for k, v in days.items() if v.get("temp") not in (None, ""))
    rise = float(s["temp_rise"] or 0.2)
    for i in range(6, len(temps) - 2):
        top = max(t for _, t in temps[i - 6:i])
        if all(t >= top + rise for _, t in temps[i:i + 3]): return _d(temps[i][0]) - timedelta(days=1)
    return None

def predict(d: dict, s: dict, today: date = None) -> dict:
    """Everything worked out from the log: {"cycles": [{"start", "len", "counted", "ovulation", "luteal"}], "cycle": (mean, sd, n), "period": mean length, "luteal": (days, learned from n), "next": date, "range": (earliest, latest), "ovulation": date, "ovulation_from": "test"|"temperature"|"estimate", "fertile": (first, last), "day": day of the current cycle, "late": days past the latest expected start, "basis": words}."""
    today = today or date.today()
    starts = [_d(p["start"]) for p in d["periods"]]
    cycles = []
    for a, b in zip(starts, starts[1:]):
        n = (b - a).days
        ov = _ovulation_marks(d, s, a, b)
        cycles.append({"start": a, "len": n, "counted": int(s["min_cycle"]) <= n <= int(s["max_cycle"]), "ovulation": ov, "luteal": (b - ov).days if ov else None})
    used = [c["len"] for c in cycles if c["counted"]][-int(s["use"] or 12):]
    prior, k = float(s["cycle_len"] or 28), max(0, 3 - len(used))   # with fewer than three cycles the usual length counts as k more of them, so one odd cycle does not swing everything
    m, sd = _wmean(used, float(s["half_life"] or 6)) if used else (prior, 0.0)
    if k and used: m = (m * len(used) + prior * k) / (len(used) + k)
    sd = max(sd if len(used) >= 3 else 3.0, 1.0)   # until three cycles exist the spread is taken as three days
    lens = [(_d(p["end"]) - _d(p["start"])).days + 1 for p in d["periods"] if p.get("end")]
    lut_seen = [c["luteal"] for c in cycles if c["luteal"] and 7 <= c["luteal"] <= 20]
    luteal = round(sum(lut_seen) / len(lut_seen)) if lut_seen else int(s["luteal"] or 14)
    out = {"cycles": cycles, "cycle": (m, sd, len(used)), "period": round(sum(lens[-6:]) / len(lens[-6:])) if lens else int(s["period_len"] or 5), "luteal": (luteal, len(lut_seen)), "today": today}
    if not starts: return {**out, "basis": "Nothing logged yet: tap Period started on its first day."}
    last = starts[-1]
    out["day"] = (today - last).days + 1
    ov_now = _ovulation_marks(d, s, last, today + timedelta(days=1))
    if ov_now:
        nxt, out["ovulation_from"] = ov_now + timedelta(days=luteal), "test" if any(v.get("lh") in ("positive", "peak") for k_, v in d["days"].items() if last.isoformat() <= k_) else "temperature"
        spread = 2
    else: nxt, spread, out["ovulation_from"] = last + timedelta(days=round(m)), round(sd), "estimate"
    out["next"], out["range"] = nxt, (nxt - timedelta(days=spread), nxt + timedelta(days=spread))
    if today > out["range"][1]:   # late: the expected day moves on with today, and says by how much
        out["late"] = (today - nxt).days
        out["next"], out["range"] = today + timedelta(days=1), (today + timedelta(days=1), today + timedelta(days=max(spread, 3)))
    ov = ov_now or out["next"] - timedelta(days=luteal)
    out["ovulation"], out["fertile"] = ov, (ov - timedelta(days=5), ov + timedelta(days=1))
    out["basis"] = (f"""From {len(used)} cycle{"s" if len(used) != 1 else ""} of yours""" + (f" and your usual length ({int(prior)} days)" if k else "") if used else f"From your usual cycle length ({int(prior)} days) - two logged periods start the learning") + f""", luteal phase {luteal} days ({f"learned from {len(lut_seen)} cycle" + ("s" if len(lut_seen) != 1 else "") if lut_seen else "the setting"})."""
    return out

def _kind(day: date, pr: dict, d: dict, s: dict) -> list:
    """What a calendar day is: period (logged), predicted period, fertile, ovulation, today."""
    out = ["period"] if _period_on(d, day, pr["period"]) or d["days"].get(day.isoformat(), {}).get("flow") in ("light", "medium", "heavy") else []
    if pr.get("next") and not out:
        first, n = pr["next"], pr["period"]
        for k in range(4):   # this cycle's predicted period and the three after it
            f = first + timedelta(days=round(pr["cycle"][0] * k))
            if f <= day < f + timedelta(days=n): out.append("predicted"); break
    if s["fertile"] and pr.get("fertile"):
        for k in range(4):
            sh = timedelta(days=round(pr["cycle"][0] * k))
            if pr["fertile"][0] + sh <= day <= pr["fertile"][1] + sh: out.append("fertile")
            if day == pr["ovulation"] + sh: out.append("ovulation")
    if day == pr["today"]: out.append("today")
    return out

# --- Views ---

def _vals(verb: str, **kw) -> str: return f"""hx-post="/im/in" hx-swap="none" hx-vals='{_esc(json.dumps({"type": f"cycle_{verb}", "lvl": 1, **kw}))}'"""
def _btn(label: str, verb: str, cls: str = "ui-btn", confirm: str = "", **kw) -> str: return f"""<button type="button" class="{cls}" {_vals(verb, **kw)}{f' hx-confirm="{_esc(confirm)}"' if confirm else ""}>{label}</button>"""

def _status_html(login: str, viewer: str) -> str:
    """The card at the top: where the cycle stands now, and the one-tap actions."""
    d, s = _load(login), _group(login).load()
    pr, today, mine = predict(d, s), date.today(), login == viewer
    open_ = _open_period(d, today)
    if open_: big = f"""Period day {(today - _d(open_["start"])).days + 1}"""
    elif pr.get("late"): big = f"""Period {pr["late"]} day{"s" if pr["late"] != 1 else ""} later than expected"""
    elif pr.get("next"):
        n = (pr["next"] - today).days
        big = f"""Next period {"today" if n == 0 else "tomorrow" if n == 1 else f"in about {n} days"}"""
    else: big = "Nothing logged yet"
    lines = []
    if pr.get("next"): lines.append(f"""Expected {_fmt(pr["next"])} (between {_fmt(pr["range"][0])} and {_fmt(pr["range"][1])}) &#xB7; cycle day {pr["day"]}""")
    if pr.get("fertile") and s["fertile"]:
        f0, f1, ov = pr["fertile"][0], pr["fertile"][1], pr["ovulation"]
        when = "now" if f0 <= today <= f1 else "passed" if today > f1 else f"from {_fmt(f0)}"
        lines.append(f"""Fertile window {_fmt(f0)} - {_fmt(f1)} ({when}) &#xB7; ovulation {"logged" if pr["ovulation_from"] != "estimate" else "about"} {_fmt(ov)}{f" (from your {pr['ovulation_from']})" if pr["ovulation_from"] != "estimate" else ""}""")
    acts = ""
    if mine:
        acts = (_btn("&#x2714; Period ended today", "end", "ui-btn cy-big", on=today.isoformat()) + _btn("Ended another day&#x2026;", "pick", "chip")) if open_ else (_btn("&#x1FA78; Period started today", "start", "ui-btn cy-big", on=today.isoformat()) + _btn("Started another day&#x2026;", "pick", "chip"))
        acts += _btn("&#x1F4DD; Log today", "day_open", "ui-btn", day=today.isoformat())
    m, sd, n = pr["cycle"]
    return f"""<div id="cy-status" class="glass cy-status"><div class="cy-head">{big}</div>{"".join(f'<div class="tiny">{l}</div>' for l in lines)}
                   <div class="row cy-acts">{acts}</div><div id="cy-said" class="tiny"></div>
                   <div class="dim tiny">{_esc(pr["basis"])} Average cycle {m:.1f} &#xB1; {sd:.1f} days, period {pr["period"]} days. An estimate, not a contraceptive method.</div></div>"""

def _month_html(login: str, viewer: str, y: int, m: int) -> str:
    """One month, Monday first: each day coloured by what it is, with a dot per logged mark; a day opens its log (for its owner)."""
    d, s = _load(login), _group(login).load()
    pr, first = predict(d, s), date(y, m, 1)
    start = first - timedelta(days=first.weekday())
    prev, nxt = (date(y, m, 1) - timedelta(days=1)), (date(y, m, 28) + timedelta(days=7)).replace(day=1)
    head = "".join(f"<div class='cy-dow'>{x}</div>" for x in ("Mo", "Tu", "We", "Th", "Fr", "Sa", "Su"))
    cells = []
    for i in range(42):
        day = start + timedelta(days=i)
        if i >= 35 and day.month != m: break
        marks = d["days"].get(day.isoformat(), {})
        dots = "".join(MARKS[k]["icon"] for k in MARKS if k in marks and k not in ("flow", "note") and marks[k] not in ("", None, [])) + ("&#x1F4DD;" if marks.get("note") else "")
        cls = " ".join(f"cy-{k}" for k in _kind(day, pr, d, s)) + (" cy-out" if day.month != m else "")
        tap = _vals("day_open", day=day.isoformat(), who=login) if login == viewer else ""
        cells.append(f"""<div class="cy-day {cls}" {tap} title="{_esc(_fmt(day))}"><span>{day.day}</span><span class="cy-dots">{dots}</span></div>""")
    nav = lambda dd, label: f"""<button type="button" class="chip" {_vals("month", y=dd.year, m=dd.month, who=login)}>{label}</button>"""
    key = "".join(f"""<span class="cy-key cy-{k}">{l}</span>""" for k, l in (("period", "period"), ("predicted", "expected"), ("fertile", "fertile"), ("ovulation", "ovulation")) if k not in ("fertile", "ovulation") or s["fertile"])
    return f"""<div id="cy-month"><div class="row">{nav(prev, "&#x25C0;")}<b class="grow" style="text-align:center">{first.strftime("%B %Y")}</b>{nav(date.today(), "Today")}{nav(nxt, "&#x25B6;")}</div>
                   <div class="cy-grid">{head}{"".join(cells)}</div><div class="row tiny">{key}</div></div>"""

def _day_html(login: str, day: date) -> str:
    """One day's log: start or end a period on it, and every mark offered, each kept as it is changed."""
    d, s = _load(login), _group(login).load()
    v, key = d["days"].get(day.isoformat(), {}), day.isoformat()
    on = _period_on(d, day, predict(d, s)["period"])
    def field(k: str) -> str:
        mk, cur, hx = MARKS[k], v.get(k), ""
        form = f"""hx-post="/im/in" hx-trigger="change" hx-swap="none" hx-vals='{_esc(json.dumps({"type": "cycle_mark", "lvl": 1, "day": key, "mark": k}))}'"""   # each mark is its own small form, so a group of ticks is sent whole
        if mk["kind"] == "choice": ctl = f"""<select name="value" class="module-select" {hx}><option value="">-</option>{"".join(f'<option{" selected" if cur == o else ""}>{_esc(o)}</option>' for o in mk["options"])}</select>"""
        elif mk["kind"] == "many": ctl = f"""<span class="cy-many">{"".join(f'<label class="chip"><input type="checkbox" name="value" value="{_esc(o)}"{" checked" if o in (cur or []) else ""}> {_esc(o)}</label>' for o in mk["options"])}</span>"""
        elif mk["kind"] == "number": ctl = f"""<input type="number" step="0.01" inputmode="decimal" name="value" class="module-select" value="{_esc(cur)}" placeholder="{"36.50" if s["temp_unit"] == "C" else "97.70"}" {hx}> <span class="tiny">&#xB0;{s["temp_unit"]}</span>"""
        elif mk["kind"] == "check": ctl = f"""<input type="checkbox" name="value" value="1"{" checked" if cur else ""} {hx}>"""
        else: ctl = f"""<textarea name="value" class="module-select" rows="2" {hx}>{_esc(cur)}</textarea>"""
        return f"""<form class="cy-field" {form}><span class="cy-lbl">{mk["icon"]} {_esc(mk["label"])}</span>{ctl}</form>"""
    period = (f"""In the period of {_fmt(_d(on["start"]))}{(" - " + _fmt(_d(on["end"]))) if on.get("end") else " (no end logged)"}. """ + _btn("It ended this day", "end", "chip", on=key, in_day=1) + _btn("Remove this period", "unlog", "chip", confirm=f"""Remove the period that started {_fmt(_d(on["start"]))}? Its day marks stay.""", start=on["start"])) if on else _btn("&#x1FA78; Period started this day", "start", "ui-btn", on=key, in_day=1) + (_btn("Period ended this day", "end", "chip", on=key, in_day=1) if _open_period(d, day) else "")
    return UI.modal("cy-day", _fmt(day), f"""<div class="row">{period}</div><div id="cy-day-said" class="tiny"></div><div class="cy-fields">{"".join(field(k) for k in MARKS if k in s["marks"])}</div><div class="dim tiny">Kept as you change each one.</div>""", max_width="34rem", width="96%")

def _history_html(login: str) -> str:
    d, s = _load(login), _group(login).load()
    pr = predict(d, s)
    by_start = {c["start"].isoformat(): c for c in pr["cycles"]}
    rows = "".join(f"""<tr><td>{_fmt(_d(p["start"]))}</td><td>{_fmt(_d(p["end"])) if p.get("end") else "-"}</td><td>{(_d(p["end"]) - _d(p["start"])).days + 1 if p.get("end") else ""}</td><td>{c["len"] if (c := by_start.get(p["start"])) else "(now)"}{"" if not c or c["counted"] else " (not counted)"}</td><td>{_fmt(c["ovulation"]) if c and c["ovulation"] else ""}</td><td>{_btn("&#x2715;", "unlog", "chip", confirm=f"Remove the period that started {_fmt(_d(p['start']))}? Its day marks stay.", start=p["start"])}</td></tr>""" for p in reversed(d["periods"]))
    lens = [c["len"] for c in pr["cycles"] if c["counted"]]
    spark = f"""<div class="dim tiny">Cycle lengths, oldest first: {", ".join(str(x) for x in lens)}{f" &#xB7; shortest {min(lens)}, longest {max(lens)}" if lens else ""}</div>""" if lens else ""
    return f"""<div class="scroll-pane"><div class="sec"><b>Periods</b> <span class="dim tiny">(newest first)</span>{spark}
                   <table class="data-table tiny"><tr><th>Started</th><th>Ended</th><th>Days</th><th>Cycle</th><th>Ovulation (logged)</th><th></th></tr>{rows or '<tr><td colspan="6" class="dim">None logged yet.</td></tr>'}</table></div>
                   <div class="sec"><b>Add past periods</b> <span class="dim tiny">- one per line: a start date, and optionally an end date (2026-03-14 2026-03-18, or 3/14/2026). Older history helps the predictions at once.</span>
                   <form hx-post="/im/in" hx-swap="none"><input type="hidden" name="type" value="cycle_past"><input type="hidden" name="lvl" value="1"><textarea name="lines" class="module-select" rows="4" style="width:100%"></textarea><button class="ui-btn">Add them</button></form><div id="cy-past-said"></div></div></div>"""

async def _settings_html(request) -> str:
    login, users = _user(request), _real_users()
    d, g = _load(login), _group(login)
    share = "".join(f"""<label><input type="checkbox" name="shared_with" value="{_esc(u)}"{" checked" if u in d["shared_with"] else ""}> {_esc(u)}</label>""" for u in users if u != login)
    return f"""<div class="scroll-pane"><form class="settings-compact sec" hx-post="/im/in" hx-trigger="change" hx-swap="none"><input type="hidden" name="type" value="cycle_settings"><input type="hidden" name="lvl" value="1"><b>Predictions and reminders</b> <span class="dim tiny">(kept as you change them)</span>{g.render(g.load())}</form><div id="cy-set-said"></div>
                   <form class="sec" hx-post="/im/in" hx-trigger="change" hx-swap="none"><input type="hidden" name="type" value="cycle_share"><input type="hidden" name="lvl" value="1"><input type="hidden" name="shared_with" value=""><b>Who may see it</b> <span class="dim tiny">(to look at, never to change; they choose you under Showing)</span><div class="cy-share">{share or '<span class="dim">No other logins on this portal.</span>'}</div></form>
                   <div class="sec"><b>Your data</b><div class="row"><a class="ui-btn" href="{_P}/export.json" download>&#x2B07; Everything (JSON)</a><a class="ui-btn" href="{_P}/export.csv" download>&#x2B07; Days (CSV)</a>{_btn("Delete everything", "wipe", "ui-btn", confirm="Delete every period, mark and setting you logged here, for good? Download it first if you may want it again. This cannot be undone.")}</div>
                   <div class="dim tiny">Kept only on this portal, in its data folder (data/cycle/people). The portal's owner can read files there, as with every file on a portal; for privacy from the owner too, keep this on a portal of your own. Nothing is sent anywhere else.</div></div></div>"""

async def _who(request) -> str:
    """Whose log is shown: this login's, or one shared with it."""
    w = await ENV["get_state"](request, scope="user", namespace="cycle", key="who") or _user(request)
    return w if w == _user(request) or _user(request) in _load(w)["shared_with"] else _user(request)

def _picker(viewer: str, who: str) -> str:
    others = [p.stem for p in PEOPLE.glob("*.json") if not p.stem.endswith(".settings") and p.stem != viewer and viewer in _load(p.stem)["shared_with"]]
    if not others: return ""
    opts = "".join(f"""<option value="{_esc(u)}"{" selected" if u == who else ""}>{"mine" if u == viewer else _esc(u) + "&#39;s"}</option>""" for u in [viewer, *others])
    return f"""<label class="row tiny">Showing <select name="who" class="module-select" hx-post="/im/in" hx-trigger="change" hx-swap="none" hx-vals='{{"type": "cycle_who", "lvl": 1}}'>{opts}</select></label>"""

async def _render_panel(request, state):
    active, viewer, who = state.get("active", "now"), _user(request), await _who(request)
    if active == "history": return state, _history_html(viewer)
    if active == "settings": return state, await _settings_html(request)
    ym = await ENV["get_state"](request, scope="user", namespace="cycle", key="ym") or {"y": date.today().year, "m": date.today().month}
    return state, f"""<div class="scroll-pane cy-now">{_picker(viewer, who)}{_status_html(who, viewer)}{_month_html(who, viewer, ym["y"], ym["m"])}</div>"""

async def _redraw(request, imr):
    """The Now tab's card and month, as they stand."""
    viewer, who = _user(request), await _who(request)
    ym = await ENV["get_state"](request, scope="user", namespace="cycle", key="ym") or {"y": date.today().year, "m": date.today().month}
    return imr.oob(_status_html(who, viewer), "cy-status", swap="outerHTML").oob(_month_html(who, viewer, ym["y"], ym["m"]), "cy-month", swap="outerHTML")

# --- Intent handlers ---

def _day(payload) -> date: return _d(str(payload.get("on") or payload.get("day") or date.today().isoformat())[:10])

async def _said(request, payload, imr, said: str, bad: bool = False):
    """After a start or end: the card and month redrawn with what was done said on the card; from a day's log, that log drawn again too."""
    if not bad: await _redraw(request, imr)
    if payload.get("in_day"): imr.oob(_day_html(_user(request), _day(payload)), "cy-day-slot").oob(f"""<span class="{"err-box" if bad else "dim"}">{_esc(said)}</span>""", "cy-day-said")
    return imr.oob(f"""<span class="{"err-box" if bad else "dim"}">{_esc(said)}</span>""", "cy-said")

async def _h_start(request, payload, imr):
    d = _load(_user(request))
    said = start_period(d, _day(payload))
    _save(_user(request), d)
    return await _said(request, payload, imr, said)

async def _h_end(request, payload, imr):
    d = _load(_user(request))
    try: said = end_period(d, _day(payload))
    except ValueError as e: return await _said(request, payload, imr, str(e), bad=True)
    _save(_user(request), d)
    return await _said(request, payload, imr, said)

async def _h_unlog(request, payload, imr):
    d = _load(_user(request))
    d["periods"] = [p for p in d["periods"] if p["start"] != payload["start"]]
    _save(_user(request), d)
    return (await TM._push(request, None, imr)).oob("", "cy-day-slot")

async def _h_day_open(request, payload, imr): return imr.oob(_day_html(_user(request), _day(payload)), "cy-day-slot")

async def _h_pick(request, payload, imr):
    """A day to open, picked from a date field (or tap it in the month)."""
    pick = f"""<form hx-post="/im/in" hx-trigger="change" hx-swap="none"><input type="hidden" name="type" value="cycle_day_open"><input type="hidden" name="lvl" value="1"><input type="date" name="day" class="module-select" max="{date.today().isoformat()}" value="{date.today().isoformat()}"></form><div class="dim tiny">Pick the day; its log opens, with Period started (or ended) this day.</div>"""
    return imr.oob(UI.modal("cy-day", "Which day?", pick, max_width="22rem"), "cy-day-slot")

async def _h_mark(request, payload, imr):
    """One mark of a day as chosen (an empty choice removes it); a day with no marks left is not kept."""
    login, k = _user(request), payload["mark"]
    if k not in MARKS: raise ValueError(f"no mark {k}")
    d, key, v = _load(login), str(payload["day"])[:10], payload.get("value", "")
    try: v = BI.as_name_list(v) if MARKS[k]["kind"] == "many" else (float(v) if str(v).strip() else "") if MARKS[k]["kind"] == "number" else bool(v) if MARKS[k]["kind"] == "check" else str(v).strip()
    except ValueError: return imr.oob(f"""<div class="err-box">{_esc(v)} is not a number</div>""", "cy-day-said")
    _apply_mark(d, key, k, v)
    _save(login, d)
    return await _redraw(request, imr)

async def _h_month(request, payload, imr):
    await ENV["set_state"](request, {"y": int(payload["y"]), "m": int(payload["m"])}, scope="user", namespace="cycle", key="ym")
    return await _redraw(request, imr)

async def _h_who(request, payload, imr):
    await ENV["set_state"](request, payload.get("who") or _user(request), scope="user", namespace="cycle", key="who")
    return await TM._push(request, None, imr)

async def _h_past(request, payload, imr):
    """Past periods from lines of one or two dates each; a line that does not read is named, the rest are added."""
    d, bad, n = _load(_user(request)), [], 0
    for line in str(payload.get("lines") or "").splitlines():
        ds = [x for x in (_any_date(w) for w in re.split(r"[\s,;]+(?:-+\s*|to\s+)?", line.strip())) if x]
        if not line.strip(): continue
        if not ds: bad.append(line.strip()); continue
        start_period(d, ds[0])
        if len(ds) > 1 and ds[1] >= ds[0]: next(p for p in d["periods"] if p["start"] == ds[0].isoformat())["end"] = ds[1].isoformat()
        n += 1
    _save(_user(request), d)
    await TM._push(request, None, imr)
    return imr.oob(f"""<div class="info-bar">Added {n}.{f" Not read: {_esc('; '.join(bad))}" if bad else ""}</div>""", "cy-past-said")

def _any_date(w: str):
    for f in ("%Y-%m-%d", "%m/%d/%Y", "%m/%d/%y", "%d.%m.%Y", "%b %d %Y", "%Y/%m/%d"):
        try: return datetime.strptime(w.strip(), f).date()
        except ValueError: pass
    return None

async def _h_settings(request, payload, imr):
    try: _group(_user(request)).save(payload)
    except BI.SettingsError as e: return imr.oob(f"""<div class="err-box">{_esc(e)}</div>""", "cy-set-said")
    return imr.oob(f"""<div class="dim tiny">Kept {datetime.now().strftime("%H:%M:%S")}.</div>""", "cy-set-said")

async def _h_share(request, payload, imr):
    d, real = _load(_user(request)), set(_real_users())
    d["shared_with"] = sorted(u for u in BI.as_name_list(payload.get("shared_with")) if u in real and u != _user(request))
    _save(_user(request), d)
    return imr.oob(f"""<div class="dim tiny">Shared with: {_esc(", ".join(d["shared_with"]) or "nobody")}.</div>""", "cy-set-said")

async def _h_wipe(request, payload, imr):
    for f in (_file(_user(request)), PEOPLE / f"{_user(request)}.settings.json"): f.unlink(missing_ok=True)
    return await TM._push(request, None, imr)

# --- Command and status (other modules) ---

_CMD_HELP = "@period started (today) | @period started yesterday | @period ended 3/14 | @period lh positive | @period temp 36.6 | @period cramps headache | @period status"

async def _cmd_parse(request, text: str, ctx: dict) -> dict:
    """One line: started / ended [a day], a mark and its value ([a day]), symptoms by name, or status. Changes nothing."""
    words, today = text.lower().split(), date.today()
    days = [(i, x) for i, w in enumerate(words) if (x := {"today": today, "yesterday": today - timedelta(days=1)}.get(w) or _any_date(w) or (_any_date(f"{w}/{today.year}") if re.fullmatch(r"\d{1,2}/\d{1,2}", w) else None))]
    on, words = (days[0][1] if days else today), [w for i, w in enumerate(words) if i not in {j for j, _ in days}]
    if not words or words[0] == "status": return {"summary": "the cycle status", "args": {"do": "status"}}
    if words[0] in ("started", "start", "began", "begun"): return {"summary": f"period started {_fmt(on)}", "args": {"do": "start", "on": on.isoformat()}}
    if words[0] in ("ended", "end", "stopped", "over"): return {"summary": f"period ended {_fmt(on)}", "args": {"do": "end", "on": on.isoformat()}}
    if words[0] in MARKS and len(words) > 1:
        v = " ".join(words[1:])
        if MARKS[words[0]]["kind"] == "choice" and v not in MARKS[words[0]]["options"]: return {"error": f"""{words[0]} is one of: {", ".join(MARKS[words[0]]["options"])}"""}
        return {"summary": f"""{MARKS[words[0]]["label"]} {v} on {_fmt(on)}""", "args": {"do": "mark", "on": on.isoformat(), "mark": words[0], "value": v}}
    if (sy := [o for o in MARKS["symptoms"]["options"] if o in " ".join(words)]): return {"summary": f"""symptoms on {_fmt(on)}: {", ".join(sy)}""", "args": {"do": "mark", "on": on.isoformat(), "mark": "symptoms", "value": sy, "add": True}}
    return {"error": f"not understood - {_CMD_HELP}"}

async def _cmd_run(request, args: dict) -> str:
    login, d = _user(request), _load(_user(request))
    if args["do"] == "status": return status(login)
    on = _d(args["on"])
    if args["do"] == "start": said = start_period(d, on)
    elif args["do"] == "end": said = end_period(d, on)
    else:
        v = args["value"]
        if MARKS[args["mark"]]["kind"] == "number": v = float(v)
        if args.get("add"): v = sorted({*d["days"].get(args["on"], {}).get(args["mark"], []), *v})
        _apply_mark(d, args["on"], args["mark"], v)
        said = f"""{MARKS[args["mark"]]["label"]} kept for {_fmt(on)}"""
    _save(login, d)
    return said

def status(login: str) -> str:
    """One line on where the cycle stands, for summary views."""
    d, s = _load(login), _group(login).load()
    pr, today = predict(d, s), date.today()
    if not pr.get("next"): return "Cycle: nothing logged yet"
    if (p := _open_period(d, today)): return f"""Cycle: period day {(today - _d(p["start"])).days + 1}"""
    return f"""Cycle: day {pr["day"]}, next period about {_fmt(pr["next"])}{f" ({pr['late']} days late)" if pr.get("late") else ""}"""

# --- Reminders ---

async def _remind_loop():
    """Hourly: a push to whoever asked for one, once per expected period (and fertile window) - the day noted in their file so it is not sent twice."""
    while True:
        for f in [f for f in PEOPLE.glob("*.json") if not f.stem.endswith(".settings")]:
            login = f.stem
            d, s = _load(login), _group(login).load()
            pr, today, sent = predict(d, s), date.today(), d.get("reminded", {})
            if not pr.get("next"): continue
            due = []
            if int(s["remind"] or 0) and 0 <= (pr["next"] - today).days <= int(s["remind"]) and sent.get("period") != pr["next"].isoformat() and not _open_period(d, today): due.append(("period", pr["next"].isoformat(), f"""Period expected {_fmt(pr["next"])}"""))
            if s["remind_fertile"] and s["fertile"] and pr["fertile"][0] <= today <= pr["fertile"][1] and sent.get("fertile") != pr["fertile"][0].isoformat(): due.append(("fertile", pr["fertile"][0].isoformat(), f"""Fertile window {_fmt(pr["fertile"][0])} - {_fmt(pr["fertile"][1])}"""))
            for what, key, body in due:
                await ENV["send_push"](login, "Cycle", body, url=_P)
                d.setdefault("reminded", {})[what] = key
            if due: _save(login, d)
        await asyncio.sleep(3600)

# --- Routes ---

@router.get("/", response_class=HTMLResponse)
async def index(request: Request):
    state = await TM._load(request)
    state["tabs"] = {**{k: dict(v) for k, v in TM.empty["tabs"].items()}, **state["tabs"]}   # tabs added since this person's tab state was saved
    await TM._save(request, state)
    state, panel = await _render_panel(request, TM.next_active(state))
    bar = await TM.tab_bar_fn(state, "cy-tab-bar", "cycle", 1, allow_new=False, closable=False)
    return ENV["templates"].TemplateResponse(name="base.html", request=request, context={"request": request, "user": request.state.user, "nesting_level": 1, "shell_id": IM.branch_id,
        "toolbars": {"top": UI.toolbar(side="top", content=bar, size="2.5rem", id="cy-top", nesting_level=1, start_open=True, locked=True)},
        "content": f"""<div id="cy-panel" style="height:100%;overflow:hidden">{panel}</div><div id="cy-day-slot"></div>""", "extra_css": CSS})   # cy-day-slot: a day's log opens here

@router.get("/export.json")
async def export_json(request: Request): return Response(json.dumps({**_load(_user(request)), "settings": _group(_user(request)).load()}, indent=1), media_type="application/json", headers={"Content-Disposition": f"""attachment; filename="cycle-{date.today()}.json\""""})

@router.get("/export.csv")
async def export_csv(request: Request):
    d, out = _load(_user(request)), io.StringIO()
    w = csv.writer(out)
    w.writerow(["date", "in period", *MARKS])
    for k in sorted({*d["days"], *(p["start"] for p in d["periods"])}): w.writerow([k, "yes" if _period_on(d, _d(k)) else "", *("; ".join(x) if isinstance(x := d["days"].get(k, {}).get(m, ""), list) else x for m in MARKS)])
    return Response(out.getvalue(), media_type="text/csv", headers={"Content-Disposition": f"""attachment; filename="cycle-days-{date.today()}.csv\""""})

# --- Init ---

def init_module(env: dict):
    global UI, BI, IM, TM, PEOPLE
    ENV.update(env)
    UI, BI = env["templates"].env.globals["UI"], env["tools"]["built_ins"]
    PEOPLE = Path(env["data_dir"]) / "people"
    PEOPLE.mkdir(parents=True, exist_ok=True)
    IM = env["InterfaceManager"](nesting_level=1, db_path=f"""{env["data_dir"]}/im_registry.db""")
    TM = BI.TabManager(namespace="cycle", tab_bar_id="cy-tab-bar", content_id="cy-panel", render_content_fn=_render_panel, intent_prefix="cycle", IM=IM, scope="user", nesting_level=1, allow_new=False, closable=False,
                       empty={"tabs": {"now": {"id": "now", "order": 0, "label": "Now", "icon": "&#x1F319;"}, "history": {"id": "history", "order": 1, "label": "History", "icon": "&#x1F4C5;"}, "settings": {"id": "settings", "order": 2, "label": "Settings", "icon": "&#x2699;"}}, "active": "now"})
    IM.scripts.update({f"cycle_{k}": [fn] for k, fn in {"pick": _h_pick, "start": _h_start, "end": _h_end, "unlog": _h_unlog, "day_open": _h_day_open, "mark": _h_mark, "month": _h_month, "who": _h_who, "past": _h_past, "settings": _h_settings, "share": _h_share, "wipe": _h_wipe}.items()})
    async def start():
        t = asyncio.create_task(_remind_loop())
        TASKS.add(t)
        t.add_done_callback(TASKS.discard)
    env["register_startup"](start)
    env["register_service"]("cycle", {"status": status, "command": {"help": _CMD_HELP, "parse": _cmd_parse, "run": _cmd_run, "aliases": ["period", "cycle"]}})   # @period lines in Muninn captures log a start, an end or a mark
    print("[cycle] ready")

CSS = """
.cy-now { max-width:44rem; margin:0 auto; display:flex; flex-direction:column; gap:.5rem; }
.cy-status { padding:.6rem .8rem; display:flex; flex-direction:column; gap:.25rem; }
.cy-head { font-size:1.2rem; font-weight:600; }
.cy-acts { gap:.4rem; margin:.3rem 0; }
.cy-big { font-size:1rem; padding:.6rem .9rem; }
.cy-grid { display:grid; grid-template-columns:repeat(7, 1fr); gap:.15rem; margin:.3rem 0; }
.cy-dow { text-align:center; font-size:.65rem; color:var(--text_muted); }
.cy-day { min-height:2.6rem; border-radius:var(--radius); border:var(--border-thick) solid var(--border); padding:.1rem .2rem; font-size:.75rem; cursor:pointer; display:flex; flex-direction:column; justify-content:space-between; overflow:hidden; }
.cy-dots { font-size:.6rem; line-height:1; overflow-wrap:anywhere; }
.cy-out { opacity:.4; }
.cy-period { background:rgba(220, 60, 90, .55); }
.cy-predicted { border:var(--border-thick) dashed rgba(220, 60, 90, .9); background:rgba(220, 60, 90, .12); }
.cy-fertile { background:rgba(60, 170, 220, .22); }
.cy-ovulation { box-shadow:inset 0 0 0 .15rem rgba(60, 170, 220, .95); }
.cy-today { outline:.2rem solid var(--text); font-weight:700; }
.cy-key { padding:0 .4rem; border-radius:var(--radius); }
.cy-fields { display:flex; flex-direction:column; gap:.35rem; margin-top:.4rem; }
.cy-field { display:flex; flex-wrap:wrap; align-items:center; gap:.2rem .5rem; }
.cy-lbl { flex:0 0 9rem; font-size:.8rem; }
.cy-many { display:flex; flex-wrap:wrap; gap:.2rem; }
.cy-share { display:flex; flex-wrap:wrap; gap:.2rem .8rem; font-size:.8rem; }
"""
