import OMAStatements.S_mo_129351

namespace OMA.X_mo_129351

open scoped InnerProductSpace

private theorem projection_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k : ℕ} (w : Fin k → H) (hw : Orthonormal ℂ w) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (w i) (w i)‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have he : (∑ i, InnerProductSpace.rankOne ℂ (w i) (w i)) x =
      ∑ i, ⟪w i, x⟫_ℂ • w i := by
    simp
  rw [he]
  have hsq : ‖∑ i, ⟪w i, x⟫_ℂ • w i‖ ^ 2 = ∑ i, ‖⟪w i, x⟫_ℂ‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hw.inner_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq]
    norm_cast
  have hb := hw.sum_inner_products_le x (s := Finset.univ)
  nlinarith [norm_nonneg (∑ i, ⟪w i, x⟫_ℂ • w i), norm_nonneg x]

private theorem result {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w₀ : H) (hw₀ : ‖w₀‖ = 1) {k : ℕ} (w : Fin k → H) (hw : Orthonormal ℂ w) :
    ∃ a b : Fin k → H →L[ℂ] H,
      (∀ X Y : H →L[ℂ] H, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖∑ i, a i * X * b i * Y‖ ≤ 1) ∧
      (k : ℝ) ≤ ‖∑ i, b i * a i‖ := by
  classical
  open InnerProductSpace in
  let a (i : Fin k) := rankOne ℂ (w i) w₀
  open InnerProductSpace in
  let b (i : Fin k) := rankOne ℂ w₀ (w i)
  let P := ∑ i, InnerProductSpace.rankOne ℂ (w i) (w i)
  refine ⟨a, b, ?_, ?_⟩
  · intro X Y hX hY
    let c := ⟪w₀, X w₀⟫_ℂ
    have key (i : Fin k) : a i * X * b i = c • InnerProductSpace.rankOne ℂ (w i) (w i) := by
      ext1 z
      simp [a, b, c, smul_smul, mul_comm]
    have hc : ‖c‖ ≤ 1 := calc
      ‖c‖ ≤ ‖w₀‖ * ‖X w₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖w₀‖ * (‖X‖ * ‖w₀‖) := mul_le_mul_of_nonneg_left (X.le_opNorm w₀) (norm_nonneg _)
      _ ≤ 1 := by simpa [hw₀] using hX
    simp_rw [key, ← Finset.sum_mul, ← Finset.smul_sum]
    change ‖(c • P) * Y‖ ≤ 1
    calc
      ‖(c • P) * Y‖ ≤ ‖c • P‖ * ‖Y‖ := norm_mul_le _ _
      _ = ‖c‖ * ‖P‖ * ‖Y‖ := by rw [norm_smul]
      _ ≤ 1 := by
        have hp : ‖P‖ ≤ 1 := projection_norm w hw
        simpa using mul_le_mul (show ‖c‖ * ‖P‖ ≤ 1 from by
          simpa using mul_le_mul hc hp (norm_nonneg _) zero_le_one) hY (norm_nonneg _) zero_le_one
  · have key (i : Fin k) : b i * a i = InnerProductSpace.rankOne ℂ w₀ w₀ := by
      rw [show b i * a i = b i ∘L a i from rfl]
      simp [a, b, InnerProductSpace.rankOne_comp_rankOne, hw.norm_eq_one]
    simp_rw [key]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      norm_smul, InnerProductSpace.norm_rankOne, hw₀]
    simp

end OMA.X_mo_129351

theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  let w : Fin (n+1) → H := v ∘ Fin.val
  simpa using OMA.X_mo_129351.result (v 0) (hv.norm_eq_one 0) w (hv.comp Fin.val Fin.val_injective)
