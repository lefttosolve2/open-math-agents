import OMAStatements.S_mo_51484
import Mathlib

/-!
# MO 51484: primes up to 71 in the Monster, Janko `J₄` and Lyons orders

A finite check over `p ≤ 71`: non-primes are excluded by `hp`; for each prime, membership in the
three finite sets is decided by `simp`.
-/

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_51484.main := by
  intro p hp hle
  interval_cases p <;>
    first
    | (norm_num at hp; done)
    | simp [OMA.S_mo_51484.monster, OMA.S_mo_51484.janko, OMA.S_mo_51484.lyons]
