import OMAStatements.S_mo_73019

open scoped InnerProductSpace ENNReal
open MeasureTheory

namespace OMA_Helpers

open OMA.S_mo_73019

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem observe_inner (u v : State μ) :
    observe u v = ⟪u, v⟫_ℝ := by
  rw [observe, MeasureTheory.L2.inner_def]
  congr 1
  funext y
  simp [mul_comm]

private theorem norm_bound [IsProbabilityMeasure μ] {u : State μ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ y ∂μ, |u y| ≤ C) : ‖u‖ ≤ C := by
  simpa [measureUnivNNReal, Real.norm_eq_abs] using
    (Lp.norm_le_of_ae_bound (f := u) hC (by simpa [Real.norm_eq_abs] using h))

private theorem norm_sub_bound [IsProbabilityMeasure μ] {u v : State μ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ y ∂μ, |u y - v y| ≤ C) : ‖u - v‖ ≤ C := by
  apply norm_bound hC
  filter_upwards [Lp.coeFn_sub u v, h] with y hy hb
  simpa only [hy, Pi.sub_apply] using hb

end OMA_Helpers

open OMA.S_mo_73019 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_73019.main := by
  intro X _ μ _ A B k kh rows approx q f theta lam eta sep M e nonneg bound hA hB
    unitq unitf sign mode truth sa hs gap evalErr ht hM he size modulus
  have residual : ‖A q - theta • q‖ ≤ eta := by
    rw [← mode]
    apply norm_bound nonneg
    filter_upwards [Lp.coeFn_sub (A q) (B q), hA q, hB q] with x hx ha hb
    rw [hx, Pi.sub_apply, ha, hb, observe_inner, observe_inner, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (by simpa [unitq] using norm_sub_bound nonneg (bound x))
  let c : ℝ := ⟪q, f⟫_ℝ
  let w := q - c • f
  have hw : ⟪w, f⟫_ℝ = 0 := by
    simp [w, c, inner_sub_left, real_inner_smul_left, unitf]
  have hwres : ⟪A w - theta • w, f⟫_ℝ = 0 := by
    rw [inner_sub_left, sa, truth, real_inner_smul_right, real_inner_smul_left, hw]
    simp
  have hsplit : A q - theta • q =
      (A w - theta • w) + (c * (lam - theta)) • f := by
    simp only [w, map_sub, ContinuousLinearMap.map_smul, truth, smul_sub,
      smul_smul, mul_sub]
    module
  have hwres_le : ‖A w - theta • w‖ ≤ ‖A q - theta • q‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsplit, norm_add_sq_real, real_inner_smul_right, hwres]
    nlinarith [sq_nonneg ‖(c * (lam - theta)) • f‖]
  have hw_le : ‖w‖ ≤ eta / sep := by
    apply (le_div_iff₀ hs).2
    simpa [mul_comm] using (gap w hw).trans (hwres_le.trans residual)
  have hc : |1 - c| ≤ ‖w‖ := by
    have hc0 : 0 ≤ c := sign
    simpa [w, unitq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, unitf] using
      (abs_norm_sub_norm_le q (c • f))
  have dist : ‖q - f‖ ≤ 2 * eta / sep := by
    have hsplit' : q - f = w + (c - 1) • f := by
      dsimp only [w]
      rw [sub_smul, one_smul]
      abel
    calc
      ‖q - f‖ ≤ ‖w‖ + |1 - c| := by
        rw [hsplit']
        simpa [norm_smul, Real.norm_eq_abs, unitf, abs_sub_comm c 1] using
          (norm_add_le w ((c - 1) • f))
      _ ≤ 2 * (eta / sep) := by linarith
      _ = 2 * eta / sep := by ring
  refine ⟨dist, ?_⟩
  intro a x
  have htheta : 0 < theta := nonneg.trans_lt ht
  have hbase : 0 < theta - eta := sub_pos.mpr ht
  have hlam_le : theta - eta ≤ lam := by
    linarith [(abs_le.mp evalErr).1]
  have hlam : 0 < lam := hbase.trans_le hlam_le
  have hrow : ‖rows a x‖ ≤ M a := norm_bound (hM a) (size a x)
  let U := observe (approx a x) q
  let V := observe (rows a x) f
  have hV : |V| ≤ M a := by
    dsimp only [V]
    rw [observe_inner]
    exact (abs_real_inner_le_norm _ _).trans (by simpa [unitf] using hrow)
  have huv : |U - V| ≤ e a + M a * (2 * eta / sep) := by
    have h₁ : |U - observe (rows a x) q| ≤ e a := by
      dsimp only [U]
      rw [observe_inner, observe_inner, ← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (by simpa [unitq] using norm_sub_bound (he a) (modulus a x))
    have h₂ : |observe (rows a x) q - V| ≤ M a * (2 * eta / sep) := by
      dsimp only [V]
      rw [observe_inner, observe_inner, ← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hrow dist (norm_nonneg _) (hM a))
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  change |U / theta - V / lam| ≤ _
  calc
    |U / theta - V / lam| ≤ |U / theta - V / theta| + |V / theta - V / lam| :=
      abs_sub_le _ _ _
    _ ≤ (e a + M a * (2 * eta / sep)) / theta + M a * eta / (theta * (theta - eta)) := by
      apply add_le_add
      · rw [div_sub_div_same, abs_div, abs_of_pos htheta]
        exact div_le_div_of_nonneg_right huv htheta.le
      · have heq : V / theta - V / lam = V * (lam - theta) / (theta * lam) := by
          field_simp [htheta.ne', hlam.ne']
        rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos htheta hlam)]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul hV evalErr (abs_nonneg _) (hM a)) (mul_pos htheta hlam).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg (hM a) nonneg) (mul_pos htheta hbase)
            (mul_le_mul_of_nonneg_left hlam_le htheta.le))
