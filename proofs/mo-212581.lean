import OMAStatements.S_mo_212581

namespace OMA.X_mo_212581

open OMA.S_mo_212581 MeasureTheory Set Filter
open scoped Topology

private def opCoeff (k : Fin 2) (x : ℝ) : ℝ := if k = 0 then 0 else x

private noncomputable def step (x : ℝ) : ℝ := (Ioi (0:ℝ)).indicator (fun _ => 1) x

private theorem op_smooth (k : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (opCoeff k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_id

private theorem adjoint_formula (φ : ℝ → ℝ) (x : ℝ) :
    (∑ k : Fin 2, (-1:ℝ)^(k:ℕ) * iteratedDeriv k (fun t => opCoeff k t * φ t) x) =
      -deriv (fun t => t * φ t) x := by
  simp [Fin.sum_univ_two, opCoeff, iteratedDeriv_one]

private theorem test_zero {φ : ℝ → ℝ} (hφ : tsupport φ ⊆ Ioo (-1:ℝ) 1)
    {x : ℝ} (hx : x ∉ Ioo (-1:ℝ) 1) : φ x = 0 := by
  by_contra h
  exact hx (hφ (subset_closure (show x ∈ Function.support φ from h)))

private theorem step_integral (f : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, step x * f x) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : (fun x => step x * f x) = (Ioi (0:ℝ)).indicator f := by
    funext x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simp [step, Set.indicator_of_mem hx]
    · simp [step, Set.indicator_of_notMem hx]
  have hI : Ioi (0:ℝ) ∩ Ioc (-1) 1 = Ioc 0 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,hx'.2⟩
    · intro hx
      exact ⟨hx.1, by constructor <;> linarith [hx.1, hx.2]⟩
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hI]

private theorem step_kernel : InDistKer (-1) 1 opCoeff step := by
  constructor
  · let : IsFiniteMeasure (volume.restrict (Icc (-1:ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
          exact isCompact_Icc.measure_lt_top⟩
    exact (memLp_const (1:ℝ)).indicator measurableSet_Ioi
  · intro φ hφ _ hs
    change (∫ x in (-1:ℝ)..1, step x *
      ∑ k : Fin 2, (-1:ℝ)^(k:ℕ) * iteratedDeriv k (fun t => opCoeff k t * φ t) x) = 0
    simp_rw [adjoint_formula]
    rw [step_integral]
    let H : ℝ → ℝ := fun x => x * φ x
    have hH : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_id.mul hφ
    have hi : IntervalIntegrable (deriv H) volume 0 1 :=
      (hH.continuous_deriv (by simp)).intervalIntegrable _ _
    have he : (∫ x in (0:ℝ)..1, deriv H x) = H 1 - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hH.differentiable (by simp) x).hasDerivAt) hi
    change (∫ x in (0:ℝ)..1, -deriv H x) = 0
    rw [intervalIntegral.integral_neg, he]
    have ht : φ 1 = 0 := test_zero hs (by simp)
    simp [H,ht]

private theorem smooth_kernel_constant {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Icc (-1:ℝ) 1)) (hk : InDistKer (-1) 1 opCoeff v) :
    ∀ x ∈ Icc (-1:ℝ) 1, v x = v 0 := by
  let d := derivWithin v (Icc (-1:ℝ) 1)
  let F : ℝ → ℝ := fun x => x*d x
  have hC : ContinuousOn d (Icc (-1:ℝ) 1) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  have hD : ContinuousOn F (Icc (-1:ℝ) 1) := continuous_id.continuousOn.mul hC
  have hU : Ioo (-1:ℝ) 1 ⊆ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self
  have hpoint : ∀ x ∈ Ioo (-1:ℝ) 1, F x = 0 := by
    have hloc : LocallyIntegrableOn F (Ioo (-1:ℝ) 1) volume :=
      (hD.mono hU).locallyIntegrableOn isOpen_Ioo.measurableSet
    have hnull := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (fun φ hφ hcompact hs => by
        let H : ℝ → ℝ := fun x => x * φ x
        have hH : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_id.mul hφ
        have he₁ : φ (-1) = 0 := test_zero hs (by simp)
        have he₂ : φ 1 = 0 := test_zero hs (by simp)
        have H₁ : H (-1) = 0 := by simp [H,he₁]
        have H₂ : H 1 = 0 := by simp [H,he₂]
        have hab : (-1:ℝ) ≤ 1 := by norm_num
        have hd : IntervalIntegrable d volume (-1) 1 :=
          (by rwa [uIcc_of_le hab] : ContinuousOn d (uIcc (-1:ℝ) 1)).intervalIntegrable
        have hi : IntervalIntegrable (deriv H) volume (-1) 1 :=
          (hH.continuous_deriv (by simp)).intervalIntegrable _ _
        have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
          (u := v) (v := H) (u' := d) (v' := deriv H)
          (fun x hx => by
            rw [uIcc_of_le hab] at hx ⊢
            exact (hv.differentiableOn (by simp) x hx).hasDerivWithinAt)
          (fun x _ => (hH.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt) hd hi
        have htest := hk.2 φ hφ hcompact hs
        change (∫ x in (-1:ℝ)..1, v x *
          ∑ k : Fin 2, (-1:ℝ)^(k:ℕ) * iteratedDeriv k (fun t => opCoeff k t * φ t) x) = 0 at htest
        simp_rw [adjoint_formula, mul_neg] at htest
        rw [intervalIntegral.integral_neg, neg_eq_zero] at htest
        change (∫ x in (-1:ℝ)..1, v x * deriv H x) = 0 at htest
        rw [htest, H₁, H₂, mul_zero, mul_zero, sub_self, zero_sub, eq_comm,
          neg_eq_zero] at ibp
        have hprod : (∫ x in (-1:ℝ)..1, φ x • F x) = 0 := by
          convert ibp using 1
          apply intervalIntegral.integral_congr
          intro x _
          change φ x * (x*d x) = d x*(x*φ x)
          ring
        rw [intervalIntegral.integral_of_le hab] at hprod
        have hoff (x : ℝ) (hx : x ∉ Ioc (-1:ℝ) 1) : φ x • F x = 0 := by
          rw [test_zero hs (fun ht => hx (Ioo_subset_Ioc_self ht)), zero_smul]
        rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hoff] at hprod)
    have hae : F =ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] (fun _ => 0) :=
      (ae_restrict_iff' measurableSet_Ioo).mpr hnull
    exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hD.mono hU) continuousOn_const
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) (hx0 : x ≠ 0) : deriv v x = 0 := by
    have hd0 : d x = 0 := (mul_eq_zero.mp (hpoint x hx)).resolve_left hx0
    rwa [show d x = deriv v x from derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hd0
  have hdiff : DifferentiableOn ℝ v (Ioo (-1:ℝ) 1) :=
    (hv.differentiableOn (by simp)).mono hU
  intro x hx
  rcases lt_trichotomy x 0 with hx' | rfl | hx'
  · obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope v hx'
      (hv.continuousOn.mono fun y hy => ⟨hx.1.trans hy.1, by linarith [hy.2]⟩)
      (hdiff.mono fun y hy => ⟨hx.1.trans_lt hy.1, by linarith [hy.2]⟩)
    rw [hderiv y ⟨hx.1.trans_lt hy.1, by linarith [hy.2]⟩ hy.2.ne] at hy'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hy'.symm).resolve_right (by linarith)) |>.symm
  · rfl
  · obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope v hx'
      (hv.continuousOn.mono fun y hy => ⟨by linarith [hy.1], hy.2.trans hx.2⟩)
      (hdiff.mono fun y hy => ⟨by linarith [hy.1], hy.2.trans_le hx.2⟩)
    rw [hderiv y ⟨by linarith [hy.1], hy.2.trans_le hx.2⟩ hy.1.ne'] at hy'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hy'.symm).resolve_right (by linarith))

private theorem step_distance (c : ℝ) :
    (∫ x in (-1:ℝ)..1, (step x-c)^2) = c^2 + (1-c)^2 := by
  let g : ℝ → ℝ := fun x => (step x-c)^2
  let A := Ioc (-1:ℝ) 0
  let B := Ioc (0:ℝ) 1
  have hA : EqOn g (fun _ => c^2) A := by
    intro x hx
    have h : x ∉ Ioi (0:ℝ) := fun h => (not_lt_of_ge hx.2) h
    simp [g, step, Set.indicator_of_notMem h]
  have hB : EqOn g (fun _ => (1-c)^2) B := by
    intro x hx
    have h : x ∈ Ioi (0:ℝ) := hx.1
    simp [g, step, Set.indicator_of_mem h]
  have hiA : IntegrableOn g A volume := (integrableOn_congr_fun hA measurableSet_Ioc).mpr
    (integrableOn_const (by dsimp [A]; rw [Real.volume_Ioc]; simp))
  have hiB : IntegrableOn g B volume := (integrableOn_congr_fun hB measurableSet_Ioc).mpr
    (integrableOn_const (by dsimp [B]; rw [Real.volume_Ioc]; simp))
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  change (∫ x in Ioc (-1:ℝ) 1, g x) = _
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hiA hiB,
    setIntegral_congr_fun measurableSet_Ioc hA, setIntegral_congr_fun measurableSet_Ioc hB,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simp

theorem result : type_of% @OMA.S_mo_212581.main := by
  intro h
  obtain ⟨v,hv,hk,he⟩ := h (-1) 1 (by norm_num) 1 opCoeff op_smooth step step_kernel
    (1/2) (by norm_num)
  have hconst := smooth_kernel_constant hv hk
  have heq : (∫ x in (-1:ℝ)..1, (step x-v x)^2) = ∫ x in (-1:ℝ)..1, (step x-v 0)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (step x-v x)^2 = (step x-v 0)^2
    rw [hconst x (by simpa [uIcc_of_le (show (-1:ℝ) ≤ 1 by norm_num)] using hx)]
  rw [heq, step_distance] at he
  nlinarith [sq_nonneg (v 0 - 1/2)]

end OMA.X_mo_212581

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := OMA.X_mo_212581.result
