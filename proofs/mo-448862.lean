import OMAStatements.S_mo_448862
import Mathlib

/-!
Every germ `m` is `(e.symm m) • e 1`, so `N m = ‖ev (e.symm m)‖ * N (e 1)`. Hence the function
`F z = ‖z‖ * N (e 1)` is a fiber norm with the required values, and any other function with these
values agrees with it, since every complex number `z` is the value of `ev` at the constant `z`. The
vanishing statement follows from the same formula because `N (e 1)` is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ ev _ e N hN hpos
  have key : ∀ m : M, N m = ‖ev (e.symm m)‖ * N (e 1) := by
    intro m
    have h : (e.symm m) • e 1 = m := by
      rw [← map_smul e (e.symm m) (1 : A), smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    have h2 := hN (e.symm m) (e 1)
    rw [h] at h2
    exact h2
  have hzero : ∀ z : ℂ, ‖z‖ * N (e 1) = 0 ↔ z = 0 := by
    intro z
    rw [mul_eq_zero, norm_eq_zero]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h hpos.ne'
    · intro h
      exact Or.inl h
  refine ⟨⟨fun z => ‖z‖ * N (e 1), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact continuous_norm.mul continuous_const
  · intro z
    exact mul_nonneg (norm_nonneg z) hpos.le
  · intro z
    exact hzero z
  · intro c z
    show ‖c * z‖ * N (e 1) = ‖c‖ * (‖z‖ * N (e 1))
    rw [norm_mul, mul_assoc]
  · intro z w
    show ‖z + w‖ * N (e 1) ≤ ‖z‖ * N (e 1) + ‖w‖ * N (e 1)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le z w) hpos.le
  · intro m
    exact (key m).symm
  · rintro F' ⟨-, hF'⟩
    funext z
    have hz : ev (z • (1 : A)) = z := by
      rw [map_smul, map_one, smul_eq_mul, mul_one]
    have h := hF' (e (z • (1 : A)))
    rw [key (e (z • (1 : A))), LinearEquiv.symm_apply_apply, hz] at h
    exact h
  · intro m
    rw [key m]
    exact hzero _
