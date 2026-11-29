import OMAStatements.S_mo_415349

namespace OMA.S_mo_415349_proof

open scoped ComplexInnerProductSpace

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

private def w (n : ℤ) : ℝ := if 0 ≤ n then 1 else 2

private lemma w_pos (n : ℤ) : 0 < w n := by unfold w; split_ifs <;> norm_num

private lemma w_le_two (n : ℤ) : w n ≤ 2 := by unfold w; split_ifs <;> norm_num

private lemma w_inv_le_one (n : ℤ) : (w n)⁻¹ ≤ 1 := by unfold w; split_ifs <;> norm_num

private lemma memℓp_shift (x : H) (k : ℤ) :
    Memℓp (fun n : ℤ => x (n + k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  exact (Equiv.addRight k).summable_iff.mpr hx

private lemma memℓp_scale (c : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ n, |c n| ≤ C) (x : H) :
    Memℓp (fun n : ℤ => (c n : ℂ) * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hx.mul_left (C ^ (2 : ENNReal).toReal))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |c n| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (c n), hc n]
  nlinarith [sq_nonneg ‖x n‖]

private noncomputable def shiftMap (k : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + k), memℓp_shift x k⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1 (fun x => by
      rw [one_mul]
      have hnorm : ‖(⟨fun n => x (n + k), memℓp_shift x k⟩ : H)‖ = ‖x‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
            lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
        congr 1
        exact Equiv.tsum_eq (Equiv.addRight k) (fun n => ‖x n‖ ^ (2 : ENNReal).toReal)
      exact hnorm.le)

private noncomputable def diagMap (c : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ n, |c n| ≤ C) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (c n : ℂ) * x n, memℓp_scale c C hC hc x⟩
      map_add' := fun _ _ => by ext n; simp [mul_add]; rfl
      map_smul' := fun _ _ => by ext n; simp; ring }
    C (fun x => by
      set y : H := ⟨fun n => (c n : ℂ) * x n, memℓp_scale c C hC hc x⟩
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
            lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
        have hsum1 : 0 ≤ ∑' n : ℤ, ‖y n‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
        have hsum2 : 0 ≤ ∑' n : ℤ, ‖x n‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
        have hsq1 : ((∑' n : ℤ, ‖y n‖ ^ 2) ^ (2 : ℝ)⁻¹) ^ 2 = ∑' n : ℤ, ‖y n‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsum1]; norm_num
        have hsq2 : ((∑' n : ℤ, ‖x n‖ ^ 2) ^ (2 : ℝ)⁻¹) ^ 2 = ∑' n : ℤ, ‖x n‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hsum2]; norm_num
        rw [mul_pow, hsq1, hsq2]
        rw [← tsum_mul_left]
        have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
        have hcx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp y.2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hcx
        refine Summable.tsum_le_tsum (fun n => ?_) hcx (hx.mul_left (C ^ 2))
        change ‖(c n : ℂ) * x n‖ ^ 2 ≤ C ^ 2 * ‖x n‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have h1 : |c n| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (c n), hc n]
        nlinarith [sq_nonneg ‖x n‖]
      change ‖y‖ ≤ C * ‖x‖
      nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)])

end OMA.S_mo_415349_proof

open OMA.S_mo_415349_proof in
open scoped ComplexInnerProductSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415349.main) := by
  intro hmain
  let U : H →L[ℂ] H := shiftMap (-1)
  let Uinv : H →L[ℂ] H := shiftMap 1
  have hUU' : U * Uinv = 1 := by
    ext x n; simp [U, Uinv, shiftMap]
  have hU'U : Uinv * U = 1 := by
    ext x n; simp [U, Uinv, shiftMap]
  have hUadj : ContinuousLinearMap.adjoint U = Uinv := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff Uinv U).mpr
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine (Equiv.tsum_eq (Equiv.addRight (-1 : ℤ)) _).symm.trans ?_
    congr 1; ext n; simp [U, Uinv, shiftMap]
  have hU_unitary : U ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff]
    change ContinuousLinearMap.adjoint U * U = 1 ∧ U * ContinuousLinearMap.adjoint U = 1
    rw [hUadj]
    exact ⟨hU'U, hUU'⟩
  let Qop : H →L[ℂ] H := diagMap w 2 (by norm_num) (fun n => by
    rw [abs_of_pos (w_pos n)]; exact w_le_two n)
  let Qinv : H →L[ℂ] H := diagMap (fun n => (w n)⁻¹) 1 (by norm_num) (fun n => by
    rw [abs_of_pos (inv_pos.mpr (w_pos n))]; exact w_inv_le_one n)
  let Q : (H →L[ℂ] H)ˣ :=
    { val := Qop
      inv := Qinv
      val_inv := by
        ext x n
        change (w n : ℂ) * ((((w n)⁻¹ : ℝ) : ℂ) * x n) = x n
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (w_pos n).ne', Complex.ofReal_one, one_mul]
      inv_val := by
        ext x n
        change (((w n)⁻¹ : ℝ) : ℂ) * ((w n : ℂ) * x n) = x n
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (w_pos n).ne', Complex.ofReal_one, one_mul] }
  have hQpos : (Q : H →L[ℂ] H).IsPositive := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      congr 1; ext n
      change inner ℂ ((w n : ℂ) * x n) (y n) = inner ℂ (x n) ((w n : ℂ) * y n)
      simp [RCLike.inner_apply]; ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change 0 ≤ Complex.re (inner ℂ (Qop x) x)
      rw [lp.inner_eq_tsum]
      have hterm : ∀ n : ℤ, Complex.re (inner ℂ ((Qop x) n) (x n)) = w n * ‖x n‖ ^ 2 := by
        intro n
        change Complex.re (inner ℂ ((w n : ℂ) * x n) (x n)) = w n * ‖x n‖ ^ 2
        rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hsumm : Summable (fun n : ℤ => inner ℂ ((Qop x) n) (x n)) :=
        (lp.hasSum_inner (𝕜 := ℂ) (Qop x) x).summable
      rw [Complex.re_tsum hsumm]
      exact tsum_nonneg fun n => by rw [hterm n]; exact mul_nonneg (w_pos n).le (sq_nonneg _)
  let T : H →L[ℂ] H := (Q : H →L[ℂ] H) * U * ((Q⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
  have hT_le : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x => ?_
    rw [one_mul]
    have hwb : ∀ n : ℤ, |w n * (w (n - 1))⁻¹| ≤ 1 := fun n => by
      have hpos : 0 < w n * (w (n - 1))⁻¹ := mul_pos (w_pos n) (inv_pos.mpr (w_pos (n - 1)))
      rw [abs_of_pos hpos]
      unfold w; split_ifs <;> first | omega | norm_num
    let D : H →L[ℂ] H := diagMap (fun n => w n * (w (n - 1))⁻¹) 1 (by norm_num) hwb
    have hT_eq : T x = D (U x) := by
      ext n
      change (w n : ℂ) * ((((w (n + -1))⁻¹ : ℝ) : ℂ) * x (n + -1)) =
        (((w n * (w (n - 1))⁻¹ : ℝ) : ℂ) * x (n + -1))
      rw [show n + -1 = n - 1 by ring, Complex.ofReal_mul, mul_assoc]
    rw [hT_eq]
    have h1 := ContinuousLinearMap.le_opNorm D (U x)
    have h2 : ‖D‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    have hU_le : ‖U x‖ ≤ ‖x‖ := by
      have := ContinuousLinearMap.le_opNorm U x
      have hUn : ‖U‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
      nlinarith [norm_nonneg x]
    nlinarith [norm_nonneg (U x)]
  have hT_ge : 1 ≤ ‖T‖ := by
    let e0 : H := lp.single 2 (0 : ℤ) (1 : ℂ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hTe0 : T e0 = (lp.single 2 (1 : ℤ) (1 : ℂ) : H) := by
      ext n
      change (w n : ℂ) * ((((w (n + -1))⁻¹ : ℝ) : ℂ) * e0 (n + -1)) = (lp.single 2 (1 : ℤ) (1 : ℂ) : H) n
      simp only [e0, lp.single_apply]
      by_cases hn : n = 1
      · subst hn; simp [w]
      · have hn' : n + -1 ≠ 0 := by omega
        simp [hn, hn']
    have hle := ContinuousLinearMap.le_opNorm T e0
    simp [hTe0, he0_norm] at hle
    exact hle
  have hT_norm : ‖T‖ = 1 := le_antisymm hT_le hT_ge
  have hcomm := hmain H U Q hU_unitary hQpos hT_norm
  let em1 : H := lp.single 2 (-1 : ℤ) (1 : ℂ)
  have h0 := congrArg (fun f : H →L[ℂ] H => (f em1) (0 : ℤ)) hcomm
  change (w 0 : ℂ) * em1 (0 + -1) = ((w (0 + -1) : ℂ) * em1 (0 + -1)) at h0
  simp [em1] at h0
  have hne : w 0 ≠ w (-1) := by simp [w]
  exact hne h0
