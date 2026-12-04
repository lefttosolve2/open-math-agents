import OMAStatements.S_mo_451503
import Mathlib

-- With a = c / sqrt n >= 0 we have n * a^2 = c^2; each x i >= a gives x i ^ 2 >= a^2.

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ c / Real.sqrt n := div_nonneg hc (Real.sqrt_nonneg _)
  have hsum : ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hn'.le, mul_div_cancel₀ _ hn'.ne']
  constructor
  · intro x hx
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ ha (hx i) 2
  · exact ⟨fun _ => c / Real.sqrt n, fun _ => rfl, hsum⟩
