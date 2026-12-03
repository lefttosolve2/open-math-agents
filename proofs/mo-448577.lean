import OMAStatements.S_mo_448577

open MeasureTheory Set Real
open scoped Interval Real

namespace D

open OMA.S_mo_448577

def pm (M : ℝ) : Fin 2 → ℝ × ℝ := ![(0,0),(M,0)]

noncomputable def dn (M θ : ℝ) : ℝ := exp (M*cos (2*θ))

lemma wPr (M θ : ℝ) : weight (pm M) θ=dn M θ := by
  norm_num [weight,pm,dn,Fin.sum_univ_two]

noncomputable def Z (M : ℝ) : ℝ := ∫ θ in 0..(2*π),dn M θ

noncomputable def avg (M : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ θ in 0..(2*π),dn M θ*g θ) / Z M

lemma mEa (M : ℝ) (g : ℝ → ℝ) : mean (pm M) g=avg M g := by
  simp only [mean,avg,Z,wPr]

lemma dCn (M : ℝ) : Continuous (dn M) := by
  unfold dn
  fun_prop

lemma zP (M : ℝ) : 0 < Z M :=
  intervalIntegral.integral_pos (by positivity) (dCn M).continuousOn
    (fun θ _ ↦ (exp_pos _).le) ⟨0,⟨le_rfl,by positivity⟩,exp_pos _⟩

lemma aMn (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ θ,f θ ≤ g θ) : avg M f ≤ avg M g := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (zP M).le
  apply intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2*π)
    (((dCn M).mul hf).intervalIntegrable _ _)
    (((dCn M).mul hg).intervalIntegrable _ _)
  exact fun θ _ ↦ mul_le_mul_of_nonneg_left (hfg θ) (exp_pos _).le

lemma aCn (M c : ℝ) : avg M (fun _ ↦ c)=c := by
  unfold avg
  simp_rw [mul_comm (dn M _) c,intervalIntegral.integral_const_mul]
  exact mul_div_cancel_right₀ _ (zP M).ne'

lemma aSc (M c : ℝ) (f : ℝ → ℝ) :
    avg M (fun θ ↦ c*f θ)=c*avg M f := by
  unfold avg
  simp_rw [mul_left_comm (dn M _) c,intervalIntegral.integral_const_mul,mul_div_assoc]

lemma aAd (M : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg M (fun θ ↦ f θ+g θ)=avg M f+avg M g := by
  unfold avg
  simp_rw [mul_add]
  have hadd := intervalIntegral.integral_add
    (((dCn M).mul hf).intervalIntegrable (μ := volume) 0 (2*π))
    (((dCn M).mul hg).intervalIntegrable (μ := volume) 0 (2*π))
  simp only [Pi.mul_apply] at hadd
  rw [hadd,add_div]

lemma aCz (M : ℝ) : avg M cos=0 := by
  let F := fun θ ↦ dn M θ*cos θ
  have hF : Continuous F := (dCn M).mul continuous_cos
  have hanti (θ : ℝ) : F (θ+π)=-F θ := by
    simp only [F,dn,cos_add_pi,mul_neg,show
      2*(θ+π)=2*θ+2*π by ring,cos_add_two_pi]
  have hshift : (∫ θ in π..(2*π),F θ) =
      -(∫ θ in 0..π,F θ) := by
    calc
      _=∫ θ in (0 : ℝ)..π,F (θ+π) := by
        simpa only [zero_add,two_mul] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := π) F π).symm
      _=_ := by simp only [hanti,intervalIntegral.integral_neg]
  change (∫ θ in 0..(2*π),F θ) / Z M=0
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 π) (hF.intervalIntegrable π (2*π)),
    hshift,add_neg_cancel,zero_div]

noncomputable def tt (θ : ℝ) : ℝ := (1+cos θ) / 2

lemma tNn (θ : ℝ) : 0 ≤ tt θ := by
  unfold tt
  linarith [neg_one_le_cos θ]

lemma tSm : ContDiff ℝ ⊤ tt := by unfold tt; fun_prop

lemma tDv (θ : ℝ) : deriv tt θ=-sin θ / 2 := by
  unfold tt
  simp [neg_div]

lemma tSq (θ : ℝ) :
    tt θ ^ 2=1 / 2+(1 / 2)*cos θ+(-1 / 4)*sin θ ^ 2 := by
  unfold tt
  nlinarith [sin_sq_add_cos_sq θ]

lemma tLl (θ : ℝ) :
    (-1 / 2)*sin θ ^ 2 ≤ tt θ ^ 2*log (tt θ ^ 2) := by
  rcases (tNn θ).lt_or_eq with h | h
  · have hb := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h)
      (show 0 ≤ 2*tt θ ^ 2 by positivity)
    have : 2*tt θ ^ 2*(1 - (tt θ)⁻¹)=-(sin θ ^ 2 / 2) := by
      field_simp
      unfold tt
      nlinarith [sin_sq_add_cos_sq θ]
    rw [log_pow]
    push_cast
    linarith
  · rw [← h,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_mul]
    nlinarith [sq_nonneg (sin θ)]

lemma aSs {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ M : ℝ,avg M (fun θ ↦ sin θ ^ 2) ≤ η := by
  let a := η / 4
  let M := 8*π / (a*η ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have ha2 : a ≤ 2*π := by dsimp [a]; linarith [pi_gt_three]
  have hi : a*exp (M*(1 - η / 2)) ≤ Z M := by
    calc
      _=∫ _ in (0 : ℝ)..a,exp (M*(1 - η / 2)) := by
        simp [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ ∫ θ in (0 : ℝ)..a,dn M θ := by
        apply intervalIntegral.integral_mono_on ha.le
          (continuous_const.intervalIntegrable _ _) ((dCn M).intervalIntegrable _ _)
        intro θ hθ
        refine exp_le_exp.2 ?_
        rw [cos_two_mul_eq_one_sub]
        have hθ1 : θ ≤ 1 := by dsimp [a] at hθ; linarith [hθ.2]
        have hθs : sin θ ^ 2 ≤ η / 4 := by
          calc
            sin θ ^ 2 ≤ θ ^ 2 := sin_sq_le_sq
            _ ≤ θ := by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ1)]
            _ ≤ η / 4 := hθ.2
        exact mul_le_mul_of_nonneg_left (by linarith) hM.le
      _ ≤ _ := intervalIntegral.integral_mono_interval (f := dn M) le_rfl ha.le ha2
        (Filter.Eventually.of_forall fun θ ↦ (exp_pos _).le)
        ((dCn M).intervalIntegrable _ _)
  have hpoint (θ : ℝ) : dn M θ*(sin θ ^ 2) ≤
      (η / 2)*dn M θ+exp (M*(1 - η)) := by
    by_cases hs : sin θ ^ 2 ≤ η / 2
    · have h := mul_le_mul_of_nonneg_left hs (exp_pos (M*cos (2*θ))).le
      dsimp [dn]
      linarith [exp_pos (M*(1 - η))]
    · have hw : dn M θ ≤ exp (M*(1 - η)) :=
        exp_le_exp.2 (by
          rw [cos_two_mul_eq_one_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) hM.le)
      exact (mul_le_of_le_one_right (exp_pos _).le
        (by nlinarith [sin_sq_add_cos_sq θ])).trans
        (hw.trans (le_add_of_nonneg_left (by unfold dn; positivity)))
  have hInt : (∫ θ in 0..(2*π),dn M θ*(sin θ ^ 2)) ≤
      (η / 2)*Z M+2*π*exp (M*(1 - η)) := by
    calc
      _ ≤ ∫ θ in 0..(2*π),(η / 2)*dn M θ+exp (M*(1 - η)) :=
        intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2*π)
          (((dCn M).mul (show Continuous (fun θ ↦ sin θ ^ 2) by
            fun_prop)).intervalIntegrable _ _)
          ((((dCn M).const_mul (η / 2)).add
            (continuous_const : Continuous (fun _ : ℝ ↦ exp (M*(1 - η))))).intervalIntegrable _ _)
          (fun θ _ ↦ hpoint θ)
      _=_ := by
        rw [intervalIntegral.integral_add (((dCn M).const_mul (η / 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp [Z,smul_eq_mul]
  have hpoly : 2*π=(η / 2)*a*(M*η / 2) := by
    dsimp only [M]
    field_simp
    ring
  have hTail : 2*π*exp (M*(1 - η)) ≤ (η / 2)*Z M := by
    calc
      _ ≤ ((η / 2)*a*exp (M*η / 2))*exp (M*(1 - η)) :=
        mul_le_mul_of_nonneg_right (hpoly ▸ mul_le_mul_of_nonneg_left
          (by linarith [add_one_le_exp (M*η / 2)]) (by positivity)) (exp_pos _).le
      _=(η / 2)*(a*exp (M*(1 - η / 2))) := by
        rw [mul_assoc ((η / 2)*a),← exp_add,
          show M*η / 2+M*(1 - η)=M*(1 - η / 2) by ring,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  refine ⟨M,(div_le_iff₀ (zP M)).mpr ?_⟩
  linarith

end D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448577.main) := by
  open D OMA.S_mo_448577 in
  intro h
  obtain ⟨C,hC,h⟩ := h 2 (by norm_num)
  let η := min 1 (log 2 / (2*(C+2)))
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨M,hM⟩ := aSs hη hη1
  let q := avg M (fun θ ↦ sin θ ^ 2)
  let m := avg M (fun θ ↦ tt θ ^ 2)
  have hq0 : 0 ≤ q := by
    rw [← aCn M 0]
    exact aMn M continuous_const (by fun_prop) (fun _ ↦ sq_nonneg _)
  have hq1 : q ≤ 1 := hM.trans hη1
  have hm_eq : m=1 / 2 - q / 4 := by
    unfold m
    simp_rw [tSq]
    rw [aAd M (by fun_prop) (by fun_prop),aAd M continuous_const (by fun_prop),
      aCn,aSc,aSc,aCz]
    change 1 / 2+1 / 2*0+(-1 / 4)*q=1 / 2 - q / 4
    ring
  have hm0 : 0 < m := by linarith
  have hml : 1 / 4 ≤ m := by linarith
  have hmh : m ≤ 1 / 2 := by linarith
  have hlog : log m ≤ -log 2 := by
    have hh := log_le_log hm0 hmh
    simpa only [one_div,log_inv] using hh
  have hmlog : (log 2) / 4 ≤ -(m*log m) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hm0.le,
      mul_le_mul_of_nonneg_right hml hl2.le]
  have hlow : (-1 / 2)*q ≤ avg M (fun θ ↦ tt θ ^ 2*log (tt θ ^ 2)) := by
    rw [← aSc]
    exact aMn M (by fun_prop) (continuous_mul_log.comp (by
      exact tSm.continuous.pow 2)) tLl
  have htest := h (pm M) tt tSm
  simp only [entropy,mEa,tDv] at htest
  have henergy : avg M (fun θ ↦ (-sin θ / 2) ^ 2)=q / 4 := by
    have heq (θ : ℝ) : (-sin θ / 2) ^ 2=(1 / 4)*sin θ ^ 2 := by ring
    simp_rw [heq,aSc]
    change 1 / 4*q=q / 4
    ring
  rw [henergy] at htest
  change _ - m*log m ≤ C*(q / 4) at htest
  have hqC : q*(C+2) ≤ log 2 / 2 := by
    have hb : q ≤ log 2 / (2*(C+2)) := hM.trans (min_le_right _ _)
    have hc := (le_div_iff₀ (show 0 < 2*(C+2) by positivity)).mp hb
    linarith
  nlinarith
