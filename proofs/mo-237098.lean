import OMAStatements.S_mo_237098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hmono : StrictMono OMA.S_mo_237098.ratio := by
    apply strictMono_nat_of_lt_succ
    intro n
    unfold OMA.S_mo_237098.ratio
    have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hn, mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
  refine ⟨fun t => by ring, ?_, hmono, Set.infinite_range_of_injective hmono.injective⟩
  intro n
  unfold OMA.S_mo_237098.ratio
  have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [hn, mul_nonneg hn hn]
