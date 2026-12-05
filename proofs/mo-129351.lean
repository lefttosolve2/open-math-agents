import OMAStatements.S_mo_129351

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let w : Fin (n + 1) → H := fun i => v i.val
  have hw : Orthonormal ℂ w := hv.comp Fin.val Fin.val_injective
  let u := v 0
  have hu : ‖u‖ = 1 := hv.norm_eq_one 0
  let a i := rankOne ℂ (w i) u
  let b i := rankOne ℂ u (w i)
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    refine opNorm_le_bound _ zero_le_one fun z => ?_
    have hsum : (∑ i, a i * X * b i * Y) z =
        inner ℂ u (X u) • ∑ i, inner ℂ (w i) (Y z) • w i := by
      rw [Finset.smul_sum, _root_.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp [a, b, smul_smul, mul_comm]
    have hproj : ‖∑ i, inner ℂ (w i) (Y z) • w i‖ ≤ ‖Y z‖ := by
      have he : ‖∑ i, inner ℂ (w i) (Y z) • w i‖ ^ 2 =
          ∑ i, ‖inner ℂ (w i) (Y z)‖ ^ 2 := by
        rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, hw.inner_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm, Complex.mul_conj]
        change (↑(Complex.normSq (inner ℂ (w i) (Y z))) : ℂ).re = _
        rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hb := hw.sum_inner_products_le (s := Finset.univ) (Y z)
      rw [← he] at hb
      nlinarith [norm_nonneg (∑ i, inner ℂ (w i) (Y z) • w i), norm_nonneg (Y z)]
    have hinner : ‖inner ℂ u (X u)‖ ≤ 1 := calc
      _ ≤ ‖u‖ * ‖X u‖ := norm_inner_le_norm _ _
      _ ≤ 1 := by
        rw [hu, one_mul]
        simpa [hu] using (X.le_opNorm u).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg u))
    rw [hsum, norm_smul, one_mul]
    have hYz : ‖Y z‖ ≤ ‖z‖ := (Y.le_opNorm z).trans (by
      simpa using mul_le_mul_of_nonneg_right hY (norm_nonneg z))
    exact (mul_le_of_le_one_left (norm_nonneg _) hinner).trans (hproj.trans hYz)
  ·
    have he : (∑ i, b i * a i) u = (n + 1 : ℂ) • u := by
      rw [_root_.sum_apply]
      simp [a, b, hu, inner_self_eq_norm_sq_to_K, hw.norm_eq_one,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have h := (∑ i, b i * a i).le_opNorm u
    rw [he, norm_smul, hu, mul_one, mul_one] at h
    have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      calc
        _ = ‖((n + 1 : ℕ) : ℂ)‖ := by push_cast; rfl
        _ = _ := (Complex.norm_natCast (n + 1)).trans (Nat.cast_succ n)
    rwa [hn] at h
