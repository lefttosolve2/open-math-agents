import OMAStatements.S_mo_445912
import Mathlib

/-!
Pairing the two equations with `y` and `x` and using the symmetry of `T` gives
`a ⟪x, y⟫ - b ⟪y, y⟫ = a ⟪x, y⟫ + b ⟪x, x⟫`, that is `b (⟪x, x⟫ + ⟪y, y⟫) = 0`. If `(x, y)` is
not zero the second factor is positive, so `b = 0`. Then both `x` and `y` satisfy `T v = a v` and
one of them is nonzero; conversely an eigenvector `v` gives the solution `(v, 0)` with `b = 0`.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have key : ∀ (a b : ℝ) (x y : V), T x = a • x - b • y → T y = a • y + b • x →
      (x, y) ≠ (0, 0) → b = 0 := by
    intro a b x y hx hy hne
    have h := hT x y
    rw [hx, hy, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right] at h
    have hxx : 0 ≤ ⟪x, x⟫_ℝ := real_inner_self_nonneg
    have hyy : 0 ≤ ⟪y, y⟫_ℝ := real_inner_self_nonneg
    have h2 : b * (⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exfalso
      have hx0 : x = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) hxx)
      have hy0 : y = 0 := inner_self_eq_zero.mp (le_antisymm (by linarith) hyy)
      exact hne (by rw [hx0, hy0])
  refine ⟨key, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hne, hx, hy⟩
    have hb := key a b x y hx hy hne
    subst hb
    refine ⟨rfl, ?_⟩
    rw [zero_smul, sub_zero] at hx
    rw [zero_smul, add_zero] at hy
    by_cases hx0 : x = 0
    · refine ⟨y, ?_, hy⟩
      intro hy0
      exact hne (by rw [hx0, hy0])
    · exact ⟨x, hx0, hx⟩
  · rintro ⟨rfl, v, hv, hTv⟩
    refine ⟨v, 0, ?_, ?_, ?_⟩
    · intro h
      exact hv (congrArg Prod.fst h)
    · rw [smul_zero, sub_zero]
      exact hTv
    · rw [map_zero, smul_zero, zero_smul, add_zero]
