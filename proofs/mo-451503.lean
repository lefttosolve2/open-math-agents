import OMAStatements.S_mo_451503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (∑ _i : Fin n, (c / Real.sqrt n)^2) = c^2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hn'.le]
    field_simp
  constructor
  · intro x hx
    rw [← hs]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hx i) 2
  · exact ⟨fun _ => c / Real.sqrt n, fun _ => rfl, hs⟩