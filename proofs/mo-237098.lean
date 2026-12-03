import OMAStatements.S_mo_237098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hsm : StrictMono OMA.S_mo_237098.ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold OMA.S_mo_237098.ratio
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨fun t => by ring, fun n => ?_, hsm, Set.infinite_range_of_injective hsm.injective⟩
  unfold OMA.S_mo_237098.ratio
  have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  rw [lt_div_iff₀ (by positivity)]
  nlinarith
