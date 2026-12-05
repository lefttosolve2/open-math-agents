import OMAStatements.S_mo_129351
import Mathlib

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  have hw : Orthonormal ℂ (fun i : Fin (n + 1) => v i) := hv.comp _ Fin.val_injective
  refine ⟨fun i => rankOne ℂ (v i) (v 0), fun i => rankOne ℂ (v 0) (v i), ?_, ?_⟩
  · intro X Y hX hY
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
    rw [one_mul]
    have e : (∑ i : Fin (n + 1), rankOne ℂ (v i) (v 0) * X * rankOne ℂ (v 0) (v i) * Y) z
        = ∑ i : Fin (n + 1), (inner ℂ (v i) (Y z) * inner ℂ (v 0) (X (v 0))) • v i := by
      simp [smul_smul]
    rw [e]
    have hsq : ‖∑ i : Fin (n + 1), (inner ℂ (v i) (Y z) * inner ℂ (v 0) (X (v 0))) • v i‖ ^ 2
        = ∑ i : Fin (n + 1), ‖inner ℂ (v i) (Y z) * inner ℂ (v 0) (X (v 0))‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hw.inner_sum]
      simp only [RCLike.conj_mul, map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hq : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      have h1 := norm_inner_le_norm (𝕜 := ℂ) (v 0) (X (v 0))
      have h2 := X.le_opNorm (v 0)
      rw [hv.norm_eq_one 0] at h1 h2
      linarith
    have hYz : ‖Y z‖ ≤ ‖z‖ := by
      have h2 := Y.le_opNorm z
      nlinarith [norm_nonneg z]
    have hB := hw.sum_inner_products_le (Y z) (s := Finset.univ)
    have hle : ‖∑ i : Fin (n + 1), (inner ℂ (v i) (Y z) * inner ℂ (v 0) (X (v 0))) • v i‖ ^ 2
        ≤ ‖z‖ ^ 2 := by
      rw [hsq]
      calc ∑ i : Fin (n + 1), ‖inner ℂ (v i) (Y z) * inner ℂ (v 0) (X (v 0))‖ ^ 2
          ≤ ∑ i : Fin (n + 1), ‖inner ℂ (v i) (Y z)‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, mul_pow]
            have h3 : ‖inner ℂ (v 0) (X (v 0))‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
            nlinarith [sq_nonneg ‖inner ℂ (v i) (Y z)‖]
        _ ≤ ‖Y z‖ ^ 2 := hB
        _ ≤ ‖z‖ ^ 2 := by gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle
  · have key : (∑ i : Fin (n + 1), rankOne ℂ (v 0) (v i) * rankOne ℂ (v i) (v 0)) (v 0)
        = ((n + 1 : ℕ) : ℂ) • v 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      simp [hv.norm_eq_one]
    have h1 := (∑ i : Fin (n + 1), rankOne ℂ (v 0) (v i) * rankOne ℂ (v i) (v 0)).le_opNorm (v 0)
    rw [key, norm_smul, hv.norm_eq_one 0, mul_one, mul_one, Complex.norm_natCast] at h1
    push_cast at h1
    exact h1
