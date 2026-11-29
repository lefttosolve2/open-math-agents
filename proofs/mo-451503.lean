import OMAStatements.S_mo_451503
import Mathlib

/-!
# The corner `(c/√n, ..., c/√n)` of the cube has norm `c` and is its closest point to the origin

If every coordinate is at least `c/√n ≥ 0`, each square is at least `c²/n`, so the sum of the
`n` squares is at least `c²`; equality holds at the corner.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnr
  have hsq : (c / Real.sqrt n) ^ 2 = c ^ 2 / n := by
    rw [div_pow, Real.sq_sqrt hnr.le]
  have hsum : ∑ _i : Fin n, c ^ 2 / (n : ℝ) = c ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  constructor
  · intro x hx
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    rw [← hsq]
    have h0 : 0 ≤ c / Real.sqrt n := div_nonneg hc hs.le
    exact pow_le_pow_left₀ h0 (hx i) 2
  · refine ⟨fun _ => c / Real.sqrt n, fun _ => rfl, ?_⟩
    simp only [hsq]
    exact hsum
