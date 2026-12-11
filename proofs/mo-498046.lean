import OMAStatements.S_mo_498046
import Mathlib

/-!
Given a root `r` of `p(x) = x^3 - t x^2 - (t + 3) x - 1`, the other roots are `-1 / (1 + r)` and
`-(1 + r) / r`: indeed `(s - r) (s (1 + r) + 1) (s r + (1 + r))` is a combination of `p(s)` and
`p(r)`. Since `r ≠ 0` and `1 + r ≠ 0`, every root `s` is a rational expression in `r`, hence lies
in `ℚ(r)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_498046.main := by
  intro t r s hr hs
  have hrK : r ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ) := IntermediateField.mem_adjoin_simple_self ℚ r
  have hr0 : r ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = 0 := by
      linear_combination -hr + (r ^ 2 - (t : ℂ) * r - (t : ℂ) - 3) * h
    exact one_ne_zero h1
  have hr1 : 1 + r ≠ 0 := by
    intro h
    have h1 : (1 : ℂ) = 0 := by
      linear_combination hr - (r ^ 2 - r - (t : ℂ) * r - 2) * h
    exact one_ne_zero h1
  have key : (s - r) * (s * (1 + r) + 1) * (s * r + (1 + r)) = 0 := by
    linear_combination (r * (1 + r)) * hs - (r * (1 + r) + (s - r) * (s + 1 + r)) * hr
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · have : s = r := by linear_combination h
      rw [this]
      exact hrK
    · have : s = -1 / (1 + r) := by
        rw [eq_div_iff hr1]
        linear_combination h
      rw [this]
      exact div_mem (neg_mem (one_mem _)) (add_mem (one_mem _) hrK)
  · have : s = -(1 + r) / r := by
      rw [eq_div_iff hr0]
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (add_mem (one_mem _) hrK)) hrK
