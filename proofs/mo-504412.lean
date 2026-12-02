import OMAStatements.S_mo_504412
import Mathlib

namespace W213

open MeasureTheory InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma lap_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (x : E) :
    Laplacian.laplacian u x = ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

lemma dir_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (x : E) :
    fderiv ℝ u x x = ∑ i, inner ℝ (b i) x * fderiv ℝ u x (b i) := by
  have : fderiv ℝ u x x = fderiv ℝ u x (∑ i, inner ℝ (b i) x • b i) := by rw [b.sum_repr']
  rw [this, map_sum]
  simp [map_smul, smul_eq_mul]

lemma w_deriv (β : ℝ) (x v : E) :
    fderiv ℝ (fun y : E => Real.exp (-(β / 2) * ‖y‖ ^ 2)) x v =
      -β * inner ℝ x v * Real.exp (-(β / 2) * ‖x‖ ^ 2) := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(β / 2))).exp
  rw [h.fderiv]
  simp
  ring

lemma w_hasFDerivAt (β : ℝ) (x : E) :
    HasFDerivAt (fun y : E => Real.exp (-(β / 2) * ‖y‖ ^ 2))
      (fderiv ℝ (fun y : E => Real.exp (-(β / 2) * ‖y‖ ^ 2)) x) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(β / 2))).exp
  exact h.differentiableAt.hasFDerivAt

lemma w_cont (β : ℝ) {F : Type*} [NormedAddCommGroup F] : Continuous (fun y : F => Real.exp (-(β / 2) * ‖y‖ ^ 2)) := by
  fun_prop


lemma integ_of [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {ψ F : E → ℝ}
    (hψs : HasCompactSupport ψ) (hF : Continuous F) (h0 : ∀ x, x ∉ tsupport ψ → F x = 0) :
    Integrable F μ := by
  refine hF.integrable_of_hasCompactSupport (hψs.mono' ?_)
  intro x hx
  by_contra h
  exact hx (h0 x h)

lemma key [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (α β : ℝ) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    α * ∫ x, ψ x ^ 2 * Real.exp (-(β / 2) * ‖x‖ ^ 2) * u x ^ 2 ∂μ ≤
      ∫ x, Real.exp (-(β / 2) * ‖x‖ ^ 2) * u x ^ 2 * ∑ i, (fderiv ℝ ψ x (b i)) ^ 2 ∂μ := by
  set w : E → ℝ := fun y => Real.exp (-(β / 2) * ‖y‖ ^ 2) with hw_def
  have hwc : Continuous w := w_cont β
  have hwd : ∀ x, HasFDerivAt w (fderiv ℝ w x) x := w_hasFDerivAt β
  have hwd' : ∀ x v, fderiv ℝ w x v = -β * inner ℝ x v * w x := w_deriv β
  have huc : Continuous u := hu.continuous
  have hud : ∀ x, HasFDerivAt u (fderiv ℝ u x) x :=
    fun x => (hu.differentiable (by norm_num) x).hasFDerivAt
  have hDc : ∀ v, Continuous fun x => fderiv ℝ u x v :=
    fun v => (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hD1 : ∀ v, ContDiff ℝ 1 fun x => fderiv ℝ u x v := fun v =>
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDDc : ∀ v, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ u y v) x v := fun v =>
    ((hD1 v).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hψc : Continuous ψ := hψ.continuous
  have hψd : ∀ x, HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    fun x => (hψ.differentiable (by norm_num) x).hasFDerivAt
  have hdψc : ∀ v, Continuous fun x => fderiv ℝ ψ x v := fun v =>
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the test function
  set f : E → ℝ := fun x => ψ x ^ 2 * u x * w x with hf_def
  have hfd : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x =>
    ((((hψd x).pow 2).mul (hud x)).mul (hwd x)).differentiableAt.hasFDerivAt
  have hfd' : ∀ x v, fderiv ℝ f x v = 2 * ψ x * fderiv ℝ ψ x v * u x * w x +
      ψ x ^ 2 * fderiv ℝ u x v * w x + ψ x ^ 2 * u x * (-β * inner ℝ x v * w x) := by
    intro x v
    have h : HasFDerivAt f _ x := (((hψd x).pow 2).mul (hud x)).mul (hwd x)
    rw [h.fderiv]
    simp [hwd']
    ring
  set D : ι → E → ℝ := fun i x => fderiv ℝ u x (b i) with hD_def
  have hfc : Continuous f := by
    simp only [hf_def]; fun_prop
  have hIBP : ∀ i, (∫ x, f x * fderiv ℝ (D i) x (b i) ∂μ =
      -∫ x, fderiv ℝ f x (b i) * D i x ∂μ) ∧
      Integrable (fun x => f x * fderiv ℝ (D i) x (b i)) μ ∧
      Integrable (fun x => fderiv ℝ f x (b i) * D i x) μ := by
    intro i
    have c1 := hdψc (b i)
    have c2 := hDc (b i)
    have c3 := hDDc (b i)
    have c4 : Continuous fun x : E => inner ℝ x (b i) := by fun_prop
    have hA : Integrable (fun x => fderiv ℝ f x (b i) * D i x) μ := by
      have : (fun x => fderiv ℝ f x (b i) * D i x) = fun x =>
          (2 * ψ x * fderiv ℝ ψ x (b i) * u x * w x +
          ψ x ^ 2 * fderiv ℝ u x (b i) * w x + ψ x ^ 2 * u x * (-β * inner ℝ x (b i) * w x)) *
            fderiv ℝ u x (b i) := by
        funext x; rw [hfd']
      rw [this]
      exact integ_of hψs (by fun_prop) (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    have hB : Integrable (fun x => f x * fderiv ℝ (D i) x (b i)) μ :=
      integ_of hψs (by simp only [hf_def, hD_def]; fun_prop)
        (fun x hx => by simp [hf_def, image_eq_zero_of_notMem_tsupport hx])
    refine ⟨?_, hB, hA⟩
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hA hB
    · exact integ_of hψs (by simp only [hf_def, hD_def]; fun_prop)
        (fun x hx => by simp [hf_def, image_eq_zero_of_notMem_tsupport hx])
    · exact fun x _ => (hfd x).differentiableAt
    · exact fun x _ => (hD1 (b i)).differentiable one_ne_zero x
  have hlap : ∀ x, f x * Laplacian.laplacian u x = ∑ i, f x * fderiv ℝ (D i) x (b i) := by
    intro x; rw [lap_eq b hu x, Finset.mul_sum]
  have hpde' : ∀ x, Laplacian.laplacian u x =
      α * u x + β * ∑ i, inner ℝ (b i) x * D i x := by
    intro x; have := hpde x; rw [dir_eq b u x] at this; simp only [hD_def]; linarith
  set G : E → ℝ := fun x => f x * (α * u x + β * ∑ i, inner ℝ (b i) x * D i x) +
    ∑ i, fderiv ℝ f x (b i) * D i x with hG_def
  have eG : ∀ x, G x = ∑ i, (f x * fderiv ℝ (D i) x (b i) + fderiv ℝ f x (b i) * D i x) := by
    intro x; simp only [hG_def]; rw [← hpde', hlap, Finset.sum_add_distrib]
  have hGi : Integrable G μ := by
    rw [show G = fun x => ∑ i, (f x * fderiv ℝ (D i) x (b i) + fderiv ℝ f x (b i) * D i x)
      from funext eG]
    exact integrable_finsetSum _ (fun i _ => (hIBP i).2.1.add (hIBP i).2.2)
  have hG0 : ∫ x, G x ∂μ = 0 := by
    rw [show G = fun x => ∑ i, (f x * fderiv ℝ (D i) x (b i) + fderiv ℝ f x (b i) * D i x)
      from funext eG]
    have hsum := integral_finsetSum (μ := μ) Finset.univ
      (f := fun i x => f x * fderiv ℝ (D i) x (b i) + fderiv ℝ f x (b i) * D i x)
      (fun i _ => (hIBP i).2.1.add (hIBP i).2.2)
    simp only at hsum ⊢
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_add (hIBP i).2.1 (hIBP i).2.2, (hIBP i).1]
    ring
  set H : E → ℝ := fun x => w x * u x ^ 2 * ∑ i, (fderiv ℝ ψ x (b i)) ^ 2 with hH_def
  have hHi : Integrable H μ := by
    refine integ_of hψs ?_ ?_
    · simp only [hH_def]
      exact (hwc.mul (huc.pow 2)).mul (continuous_finsetSum _ fun i _ => (hdψc (b i)).pow 2)
    · intro x hx
      have : fderiv ℝ ψ x = 0 := by
        by_contra h
        exact hx (support_fderiv_subset ℝ h)
      simp [hH_def, this]
  have hLi : Integrable (fun x => α * (ψ x ^ 2 * w x * u x ^ 2)) μ :=
    integ_of hψs (by fun_prop) (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hpt : ∀ x, α * (ψ x ^ 2 * w x * u x ^ 2) ≤ G x + H x := by
    intro x
    have e1 : G x + H x = α * (ψ x ^ 2 * w x * u x ^ 2) +
        ∑ i, (f x * (β * (inner ℝ (b i) x * D i x)) + fderiv ℝ f x (b i) * D i x +
          w x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2) := by
      simp only [hG_def, hH_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib, hf_def]
      ring
    have e2 : ∀ i, f x * (β * (inner ℝ (b i) x * D i x)) + fderiv ℝ f x (b i) * D i x +
          w x * u x ^ 2 * (fderiv ℝ ψ x (b i)) ^ 2 =
          w x * (ψ x * D i x + u x * fderiv ℝ ψ x (b i)) ^ 2 := by
      intro i
      rw [hfd', real_inner_comm]
      simp only [hf_def, hD_def]
      ring
    rw [e1, Finset.sum_congr rfl (fun i _ => e2 i)]
    have : 0 ≤ ∑ i, w x * (ψ x * D i x + u x * fderiv ℝ ψ x (b i)) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    linarith
  calc α * ∫ x, ψ x ^ 2 * w x * u x ^ 2 ∂μ = ∫ x, α * (ψ x ^ 2 * w x * u x ^ 2) ∂μ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x, (G x + H x) ∂μ := integral_mono hLi (hGi.add hHi) hpt
    _ = ∫ x, H x ∂μ := by rw [integral_add hGi hHi, hG0, zero_add]

end W213

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_504412.main := by
  intro n α β hα hβ u hu hL2 hpde
  by_contra hne
  obtain ⟨x0, hx0⟩ : ∃ x0, u x0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun R x => φ (R⁻¹ • x)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Real.exp (-(β / 2) * ‖y‖ ^ 2)
  have hw1 : ∀ y, w y ≤ 1 := by
    intro y
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ β / 2 * ‖y‖ ^ 2 := by positivity
    linarith
  have hwpos : ∀ y, 0 < w y := fun y => Real.exp_pos _
  have hψ1 : ∀ R, ContDiff ℝ 1 (ψ R) := fun R =>
    φ.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hψs : ∀ R, 0 < R → HasCompactSupport (ψ R) := fun R hR =>
    φ.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  have hψone : ∀ R, 0 < R → ∀ x, ‖x‖ ≤ R → ψ R x = 1 := by
    intro R hR x hx
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    change R⁻¹ * ‖x‖ ≤ 1
    rw [inv_mul_le_iff₀ hR]; linarith
  have hψzero : ∀ R, 0 < R → ∀ x, 2 * R ≤ ‖x‖ → ψ R x = 0 := by
    intro R hR x hx
    apply φ.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    change 2 ≤ R⁻¹ * ‖x‖
    rw [le_inv_mul_iff₀ hR]; linarith
  have hψ01 : ∀ R x, 0 ≤ ψ R x ∧ ψ R x ≤ 1 := fun R x => ⟨φ.nonneg, φ.le_one⟩
  have hφc : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  obtain ⟨C, hC⟩ := (hφc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hdψ : ∀ R, 0 < R → ∀ x i, |fderiv ℝ (ψ R) x (b i)| ≤ C * R⁻¹ := by
    intro R hR x i
    have hd : HasFDerivAt (ψ R) ((fderiv ℝ φ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _)) x := by
      have h1 : HasFDerivAt φ (fderiv ℝ φ (R⁻¹ • x)) (R⁻¹ • x) :=
        (hφc.differentiable one_ne_zero _).hasFDerivAt
      have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => R⁻¹ • y)
          (R⁻¹ • ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).const_smul R⁻¹
      exact h1.comp x h2
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← Real.norm_eq_abs]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    have e : (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (b i) = R⁻¹ • b i := rfl
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [this, mul_one]
    exact mul_le_mul_of_nonneg_right (hC _) (inv_pos.mpr hR).le
  set I := ∫ x, u x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hbound : ∀ R, 0 < R →
      α * ∫ x, ψ R x ^ 2 * w x * u x ^ 2 ≤ (n * (C * R⁻¹) ^ 2) * I := by
    intro R hR
    refine le_trans (W213.key b α β hu hpde (hψ1 R) (hψs R hR)) ?_
    rw [hI, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      (hL2.integrable_sq.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (mul_nonneg (hwpos x).le (sq_nonneg _))
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · have hs : ∑ i, (fderiv ℝ (ψ R) x (b i)) ^ 2 ≤ n * (C * R⁻¹) ^ 2 := by
        have : ∀ i ∈ Finset.univ, (fderiv ℝ (ψ R) x (b i)) ^ 2 ≤ (C * R⁻¹) ^ 2 := by
          intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdψ R hR x i) 2
        refine le_trans (Finset.sum_le_sum this) ?_
        simp
      have hu2 : 0 ≤ u x ^ 2 := sq_nonneg _
      calc w x * u x ^ 2 * ∑ i, (fderiv ℝ (ψ R) x (b i)) ^ 2
          ≤ 1 * u x ^ 2 * (n * (C * R⁻¹) ^ 2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right (hw1 x) hu2) hs
              (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
        _ = n * (C * R⁻¹) ^ 2 * u x ^ 2 := by ring
  -- lower bound
  set R0 : ℝ := ‖x0‖ + 1 with hR0
  have hR0pos : 0 < R0 := by positivity
  have hcont : ∀ R, Continuous fun x => ψ R x ^ 2 * w x * u x ^ 2 := fun R =>
    (((hψ1 R).continuous.pow 2).mul (W213.w_cont β)).mul (hu.continuous.pow 2)
  have hcs : ∀ R, 0 < R → HasCompactSupport (fun x => ψ R x ^ 2 * w x * u x ^ 2) :=
    fun R hR => (hψs R hR).mono' (fun x hx => subset_tsupport _ (fun h0 => hx (by simp [h0])))
  set c := ∫ x, ψ R0 x ^ 2 * w x * u x ^ 2 with hc
  have hcpos : 0 < c := by
    apply (hcont R0).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x0)
    · exact hcs R0 hR0pos
    · intro x; exact mul_nonneg (mul_nonneg (sq_nonneg _) (hwpos x).le) (sq_nonneg _)
    · rw [hψone R0 hR0pos x0 (by linarith)]
      simp only [one_pow, one_mul]
      exact mul_ne_zero (hwpos x0).ne' (pow_ne_zero 2 hx0)
  have hlow : ∀ R, 2 * R0 ≤ R → c ≤ ∫ x, ψ R x ^ 2 * w x * u x ^ 2 := by
    intro R hR
    have hRpos : 0 < R := by linarith
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hwpos x).le) (sq_nonneg _)) ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (hcont R).integrable_of_hasCompactSupport (hcs R hRpos)
    · show ψ R0 x ^ 2 * w x * u x ^ 2 ≤ ψ R x ^ 2 * w x * u x ^ 2
      have hwu : 0 ≤ w x * u x ^ 2 := mul_nonneg (hwpos x).le (sq_nonneg _)
      by_cases hx : ‖x‖ ≤ R
      · rw [hψone R hRpos x hx]
        have h1 : ψ R0 x ^ 2 ≤ 1 := by
          have := hψ01 R0 x
          nlinarith
        simp only [mul_assoc]
        nlinarith
      · rw [hψzero R0 hR0pos x (by linarith)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (hwpos x).le) (sq_nonneg _)
  set K : ℝ := n * C ^ 2 * I with hK
  have hK0 : 0 ≤ K := by positivity
  set R : ℝ := 2 * R0 + K / (α * c) + 1 with hR
  have hαc : 0 < α * c := mul_pos hα hcpos
  have hq : 0 ≤ K / (α * c) := div_nonneg hK0 hαc.le
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have h1 := hbound R hRpos
  have h2 := hlow R (by linarith)
  have h3 : α * c ≤ K * R⁻¹ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 hα.le
    calc α * c ≤ _ := this
      _ ≤ _ := h1
      _ = K * R⁻¹ ^ 2 := by rw [hK]; ring
  have h4 : α * c * R ^ 2 ≤ K := by
    have hR2 : 0 < R ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h3 hR2.le
    rwa [mul_assoc K, ← mul_pow, inv_mul_cancel₀ hRpos.ne', one_pow, mul_one] at this
  have h5 : K < α * c * R := by
    have : K / (α * c) < R := by linarith
    rwa [div_lt_iff₀ hαc, mul_comm] at this
  nlinarith
