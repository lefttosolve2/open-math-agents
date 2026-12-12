"""Offline arithmetic reference. Inputs represent already verified, normalized facts.
Not an eligibility verifier, a deduplicator, an accounting writer, or a policy approval.
All amounts are integer hundredths of a point. No external dependencies.
"""
from dataclasses import dataclass
from typing import Optional

@dataclass(frozen=True)
class Quote:
    status: str
    cumulative_minor: Optional[int]
    band: Optional[str]

BANDS = ((50, 'Limited'), (300, 'Substantive'), (1000, 'Material'), (2000, 'Major'))
PENDING = Quote('pending', None, None)
ZERO = Quote('no_new_value', 0, None)

def integer(x, minimum=0):
    if type(x) is not int or x < minimum:
        raise ValueError('invalid integer measurement')
    return x

def approved_facts(verified, unique, comparable):
    # These are TEST INPUTS, not trusted evidence in a deployed system.
    if any(type(x) is not bool for x in (verified, unique, comparable)):
        raise ValueError('invalid fact status')
    return verified and unique and comparable

def quote(minor):
    integer(minor)
    if minor == 0: return ZERO
    return Quote('hypothetical', minor, 'Exceptional' if minor > 2000 else next((band for floor, band in reversed(BANDS) if minor >= floor), None))

def outcomes(units, *, verified, unique, comparable, exceptional_rate_minor=None):
    """Units must be unique pre-specified independent effects, not PRs or claims.
    1..4 uses the existing synthetic mathematical bands; 5+ is experimental.
    None means no rate is approved, NOT zero points. No arbitrary caps.
    """
    integer(units)
    if exceptional_rate_minor is not None: integer(exceptional_rate_minor, 1)
    if not approved_facts(verified, unique, comparable): return PENDING
    if units <= 4: return quote((0,50,300,1000,2000)[units])
    if exceptional_rate_minor is None: return PENDING
    return quote(2000 + (units - 4) * exceptional_rate_minor)

def measured(baseline, best, thresholds, exceptional_absolute, exceptional_bps, rate, step, *, verified, unique, comparable):
    """Cumulative matched-baseline curve. rate/step are research parameters.
    Use the historical best verified, comparable measurement, not latest degraded state.
    """
    integer(baseline, 1); integer(best, 0)
    integer(exceptional_absolute, 1); integer(exceptional_bps, 1); integer(step, 1)
    if exceptional_bps > 10000: raise ValueError('invalid exceptional percentage')
    if rate is not None: integer(rate, 1)
    if len(thresholds) != 4: raise ValueError('expected four ordinary thresholds')
    prev_abs=prev_bps=0
    for absolute,bps in thresholds:
        integer(absolute,1); integer(bps,1)
        if absolute < prev_abs or bps <= prev_bps or bps>10000: raise ValueError('nonmonotone policy')
        prev_abs,prev_bps=absolute,bps
    if exceptional_absolute < prev_abs or exceptional_bps <= prev_bps:
        raise ValueError('nonmonotone exceptional threshold')
    if not approved_facts(verified, unique, comparable): return PENDING
    saved=max(0,baseline-best)
    boundary=max(exceptional_absolute,(baseline*exceptional_bps+9999)//10000)
    if saved >= boundary:
        if rate is None: return PENDING
        return quote(2000+rate*(1+(saved-boundary)//step))
    value=0
    for (absolute,bps),(minor,_) in zip(thresholds,BANDS):
        if saved >= absolute and saved*10000 >= baseline*bps: value=minor
    return quote(value)

def shortening(anchor_chars, best_chars, *, verified, unique, comparable, exceptional_rate_minor=None):
    """Existing E01 synthetic cumulative ordinary thresholds; optional fixture-style
    exceptional rate per normalized char beyond the 80% boundary. No rate approved.
    Independent exact-claim, metric and release acceptance must precede calculation.
    """
    integer(best_chars,1)
    return measured(anchor_chars,best_chars,((20,500),(20,1500),(20,3500),(20,6000)),20,8000,
                    exceptional_rate_minor,1,verified=verified,unique=unique,comparable=comparable)

def efficiency(anchor_cpu_seconds, best_cpu_seconds, *, verified, unique, comparable, exceptional_rate_minor=None):
    """Existing E02 ordinary thresholds; proposed cumulative aggregation and optional
    experimental extra award per complete additional 4h above the 20h/50% boundary.
    No approved exceptional rate. CPU seconds refer to a fixed matched workload.
    """
    return measured(anchor_cpu_seconds,best_cpu_seconds,((60,500),(600,1000),(3600,2000),(14400,3000)),72000,5000,
                    exceptional_rate_minor,14400,verified=verified,unique=unique,comparable=comparable)

def increment(previous, current):
    """Quote an incremental award for one effect series, not a journal operation.
    Corrections that lower cumulative value require a separate atomic replay.
    """
    if previous.cumulative_minor is None or current.cumulative_minor is None: return None
    if current.cumulative_minor < previous.cumulative_minor:
        raise ValueError('lower value requires correction/replay')
    return current.cumulative_minor-previous.cumulative_minor
