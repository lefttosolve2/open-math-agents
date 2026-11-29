import OMAStatements.S_mo_415349

noncomputable section

namespace OMA.Mo415349

abbrev H := lp (fun _ : ℤ => ℂ) 2

private lemma two_toReal : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num

private lemma memℓp_iff_summable_sq (f : ℤ → ℂ) :
    Memℓp f 2 ↔ Summable fun n : ℤ => ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), two_toReal]
  simp only [Real.rpow_two]

private lemma norm_sq_eq_tsum (x : H) : ‖x‖ ^ 2 = ∑' n : ℤ, ‖x n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  rw [two_toReal] at h
  simpa only [Real.rpow_two] using h

private lemma summable_sq (x : H) : Summable fun n : ℤ => ‖x n‖ ^ 2 :=
  (memℓp_iff_summable_sq x).mp x.2

private def qVal (n : ℤ) : ℝ :=
  if n < 0 then 2 else 1

private def qInvVal (n : ℤ) : ℝ :=
  if n < 0 then (1 / 2 : ℝ) else 1

private lemma qVal_pos (n : ℤ) : 0 < qVal n := by
  unfold qVal; split_ifs <;> norm_num

private lemma qVal_le_two (n : ℤ) : qVal n ≤ 2 := by
  unfold qVal; split_ifs <;> norm_num

private lemma qInvVal_pos (n : ℤ) : 0 < qInvVal n := by
  unfold qInvVal; split_ifs <;> norm_num

private lemma qInvVal_le_one (n : ℤ) : qInvVal n ≤ 1 := by
  unfold qInvVal; split_ifs <;> norm_num

private lemma qVal_mul_qInvVal (n : ℤ) : qVal n * qInvVal n = 1 := by
  unfold qVal qInvVal; split_ifs <;> norm_num

private lemma qVal_mul_qInvVal_pred_le_one (n : ℤ) : qVal n * qInvVal (n - 1) ≤ 1 := by
  unfold qVal qInvVal
  split_ifs with h1 h2
  · norm_num
  · omega
  · norm_num
  · norm_num

private def diagOp (d : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C) : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x =>
        ⟨fun n => (d n : ℂ) * x n, by
          change Memℓp (fun n => (d n : ℂ) * x n) 2
          rw [memℓp_iff_summable_sq]
          refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
            ((summable_sq x).mul_left (C ^ 2))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (d n), hd n]) (hd n)) (sq_nonneg _)⟩
      map_add' := fun x y => by
        ext n
        change (d n : ℂ) * (x n + y n) = (d n : ℂ) * x n + (d n : ℂ) * y n
        rw [mul_add]
      map_smul' := fun c x => by
        ext n
        change (d n : ℂ) * (c * x n) = c * ((d n : ℂ) * x n)
        ring }
  LinearMap.mkContinuous L C fun x => by
    have hsq : ‖L x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
      refine (summable_sq (L x)).tsum_le_tsum (fun n => ?_) ((summable_sq x).mul_left (C ^ 2))
      change ‖(d n : ℂ) * x n‖ ^ 2 ≤ C ^ 2 * ‖x n‖ ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (d n), hd n]) (hd n)) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x))

private lemma diagOp_apply (d : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, |d n| ≤ C) (x : H) (n : ℤ) :
    (diagOp d C hC hd x) n = (d n : ℂ) * x n := rfl

private def shiftOp (k : ℤ) : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x =>
        ⟨fun n => x (n - k), by
          change Memℓp (fun n => x (n - k)) 2
          rw [memℓp_iff_summable_sq]
          exact (Equiv.subRight k).summable_iff.mpr (summable_sq x)⟩
      map_add' := fun x y => by
        ext n; rfl
      map_smul' := fun c x => by
        ext n; rfl }
  LinearMap.mkContinuous L 1 fun x => by
    rw [one_mul]
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      exact (Equiv.subRight k).tsum_eq (fun n => ‖x n‖ ^ 2)
    exact le_of_sq_le_sq hsq.le (norm_nonneg x)

private lemma shiftOp_apply (k : ℤ) (x : H) (n : ℤ) : (shiftOp k x) n = x (n - k) := rfl

private def U : H →L[ℂ] H := shiftOp 1
private def Uinv : H →L[ℂ] H := shiftOp (-1)

private def Qop : H →L[ℂ] H :=
  diagOp qVal 2 (by norm_num) (fun n => by rw [abs_of_pos (qVal_pos n)]; exact qVal_le_two n)

private def QinvOp : H →L[ℂ] H :=
  diagOp qInvVal 1 (by norm_num) (fun n => by rw [abs_of_pos (qInvVal_pos n)]; exact qInvVal_le_one n)

private lemma Qop_mul_QinvOp : Qop * QinvOp = 1 := by
  ext x n
  change (Qop (QinvOp x)) n = x n
  rw [Qop, QinvOp, diagOp_apply, diagOp_apply, ← mul_assoc, ← Complex.ofReal_mul,
    qVal_mul_qInvVal, Complex.ofReal_one, one_mul]

private lemma QinvOp_mul_Qop : QinvOp * Qop = 1 := by
  ext x n
  change (QinvOp (Qop x)) n = x n
  rw [Qop, QinvOp, diagOp_apply, diagOp_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (qInvVal n) (qVal n), qVal_mul_qInvVal, Complex.ofReal_one, one_mul]

private def Qunit : (H →L[ℂ] H)ˣ :=
  ⟨Qop, QinvOp, Qop_mul_QinvOp, QinvOp_mul_Qop⟩

private lemma U_unitary : U ∈ unitary (H →L[ℂ] H) := by
  have hadj : Uinv = ContinuousLinearMap.adjoint U := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have h1 : (∑' n : ℤ, inner ℂ (Uinv x n) (y n)) =
        ∑' n : ℤ, inner ℂ (x (n + 1)) (y n) := by
      refine tsum_congr fun n => ?_
      simp [Uinv, shiftOp_apply]
    have h2 : (∑' n : ℤ, inner ℂ (x n) (U y n)) =
        ∑' n : ℤ, inner ℂ (x n) (y (n - 1)) := by
      refine tsum_congr fun n => ?_
      simp [U, shiftOp_apply]
    rw [h1, h2]
    have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ => inner ℂ (x m) (y (m - 1)))
    simpa [add_sub_cancel_right] using h
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ← hadj]
  constructor
  · ext x n
    change (Uinv (U x)) n = x n
    simp [U, Uinv, shiftOp_apply]
  · ext x n
    change (U (Uinv x)) n = x n
    simp [U, Uinv, shiftOp_apply]

private lemma Qop_isPositive : (Qunit : H →L[ℂ] H).IsPositive := by
  change Qop.IsPositive
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    change inner ℂ (Qop x) y = inner ℂ x (Qop y)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    simp only [Qop, diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · intro x
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℤ, inner ℂ (Qop x n) (x n) = ((qVal n * ‖x n‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      simp only [Qop, diagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hsq : x n * starRingEnd ℂ (x n) = ((‖x n‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hsq ⊢
      linear_combination (qVal n : ℂ) * hsq
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact tsum_nonneg fun n => mul_nonneg (qVal_pos n).le (sq_nonneg _)

private lemma conj_norm_eq_one :
    ‖(Qunit : H →L[ℂ] H) * U * ((Qunit⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ = 1 := by
  change ‖Qop * U * QinvOp‖ = 1
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖(Qop * U * QinvOp) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← (Equiv.subRight (1 : ℤ)).tsum_eq (fun n => ‖x n‖ ^ 2)]
      refine (summable_sq _).tsum_le_tsum (fun n => ?_)
        ((Equiv.subRight (1 : ℤ)).summable_iff.mpr (summable_sq x))
      have happ : ((Qop * U * QinvOp) x) n =
          ((qVal n * qInvVal (n - 1) : ℝ) : ℂ) * x (n - 1) := by
        change (Qop (U (QinvOp x))) n = _
        rw [Qop, U, QinvOp, diagOp_apply, shiftOp_apply, diagOp_apply, ← mul_assoc,
          Complex.ofReal_mul]
      rw [happ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (qVal_pos n) (qInvVal_pos (n - 1))), mul_pow]
      have hle : (qVal n * qInvVal (n - 1)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ qVal n * qInvVal (n - 1) :=
          mul_nonneg (qVal_pos n).le (qInvVal_pos (n - 1)).le
        have h1 := qVal_mul_qInvVal_pred_le_one n
        nlinarith
      calc (qVal n * qInvVal (n - 1)) ^ 2 * ‖x (n - 1)‖ ^ 2
          ≤ 1 * ‖x (n - 1)‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = ‖x (n - 1)‖ ^ 2 := one_mul _
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  · let e₁ : H := lp.single 2 (1 : ℤ) (1 : ℂ)
    let e₂ : H := lp.single 2 (2 : ℤ) (1 : ℂ)
    have he1 : ‖e₁‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    have he2 : ‖e₂‖ = 1 := by
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    have hmap : (Qop * U * QinvOp) e₁ = e₂ := by
      ext n
      change (Qop (U (QinvOp e₁))) n = e₂ n
      rw [Qop, U, QinvOp, diagOp_apply, shiftOp_apply, diagOp_apply]
      simp only [e₁, e₂, lp.single_apply]
      by_cases hn : n = 2
      · subst hn
        have hsub : (2 : ℤ) - 1 = 1 := by norm_num
        rw [hsub, Pi.single_eq_same, Pi.single_eq_same]
        simp [qVal, qInvVal]
      · have hne : n - 1 ≠ 1 := by omega
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hn, mul_zero, mul_zero]
    have hle := (Qop * U * QinvOp).le_opNorm e₁
    rw [hmap, he1, he2, mul_one] at hle
    exact hle

private lemma not_commute_Q_U : ¬ Commute (Qunit : H →L[ℂ] H) U := by
  intro hcomm
  have heq : (Qop * U) (lp.single 2 (-1 : ℤ) (1 : ℂ)) =
      (U * Qop) (lp.single 2 (-1 : ℤ) (1 : ℂ)) :=
    congrArg (fun T : H →L[ℂ] H => T (lp.single 2 (-1 : ℤ) (1 : ℂ))) hcomm
  have h0 := congrArg (fun x : H => x 0) heq
  change (Qop (U (lp.single 2 (-1 : ℤ) (1 : ℂ)))) 0 =
    (U (Qop (lp.single 2 (-1 : ℤ) (1 : ℂ)))) 0 at h0
  rw [Qop, U, diagOp_apply, shiftOp_apply, shiftOp_apply, diagOp_apply] at h0
  simp only [lp.single_apply, zero_sub, Pi.single_eq_same, mul_one, qVal] at h0
  norm_num at h0

end OMA.Mo415349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415349.main) := fun h =>
  OMA.Mo415349.not_commute_Q_U
    (h OMA.Mo415349.H OMA.Mo415349.U OMA.Mo415349.Qunit
      OMA.Mo415349.U_unitary OMA.Mo415349.Qop_isPositive OMA.Mo415349.conj_norm_eq_one)
