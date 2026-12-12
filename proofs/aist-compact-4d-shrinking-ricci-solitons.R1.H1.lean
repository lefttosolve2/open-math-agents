import OMAReductions.R_aist_compact_4d_shrinking_ricci_solitons_R1

-- Step aist-compact-4d-shrinking-ricci-solitons.R1.H1: hypothesis H1 of reduction aist-compact-4d-shrinking-ricci-solitons.R1
-- Credit: @walterreade

namespace OMA.P_aist_compact_4d_shrinking_ricci_solitons_R1_H1

open Bundle Matrix
open scoped Bundle ContDiff Manifold
open OMA.S_aist_compact_4d_shrinking_ricci_solitons
  (Model4 basisVec partialDeriv metricInChart invMetricInChart christoffelInChart
   funInChart hessianInChart)
open OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1
  (basisVec_ofLp eq_sum_basisVec linear_combo_basisVec_ofLp ofLp_sum_smul
   fderiv_apply_eq_sum_partialDeriv fderiv_eq_zero_iff_forall_partialDeriv_zero
   partialDeriv_const partialDeriv_comm sum_posDef_mul_nonpos
   deriv2_nonpos_of_isLocalMax directional_deriv2_eq_quad
   metricInChart_isSymm metricInChart_comm christoffelInChart_symm
   mfderiv_extChartAt_comp_symm mfderiv_extChartAt_symm_comp
   metricInChart_posDef invMetricInChart_posDef
   metricInChart_mul_invMetricInChart invMetricInChart_mul_metricInChart
   funInChart_contDiffAt)

/-!
Module 1: Elementary calculus helpers for partialDeriv and smoothness/continuity of
metricInChart, invMetricInChart, and christoffelInChart.
-/

lemma continuousAt_sum {ι : Type*} (s : Finset ι) {f : ι → Model4 → ℝ} {y : Model4}
    (hf : ∀ a ∈ s, ContinuousAt (f a) y) :
    ContinuousAt (fun z => ∑ a ∈ s, f a z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma continuousOn_sum {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {U : Set α} (hf : ∀ a ∈ s, ContinuousOn (f a) U) :
    ContinuousOn (fun z => ∑ a ∈ s, f a z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma partialDeriv_congr_eventuallyEq {φ ψ : Model4 → ℝ} {i : Fin 4} {y : Model4}
    (h : φ =ᶠ[nhds y] ψ) :
    partialDeriv φ i y = partialDeriv ψ i y := by
  simp only [partialDeriv, h.fderiv_eq]

lemma partialDeriv_add {φ ψ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (i : Fin 4) :
    partialDeriv (fun z => φ z + ψ z) i y = partialDeriv φ i y + partialDeriv ψ i y := by
  simp only [partialDeriv]
  rw [fderiv_fun_add hφ hψ]
  rfl

lemma partialDeriv_const_mul {φ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (c : ℝ) (i : Fin 4) :
    partialDeriv (fun z => c * φ z) i y = c * partialDeriv φ i y := by
  simp only [partialDeriv]
  have h : HasFDerivAt (fun z => c * φ z) (c • fderiv ℝ φ y) y :=
    hφ.hasFDerivAt.const_mul c
  rw [h.fderiv]
  rfl

lemma partialDeriv_mul {φ ψ : Model4 → ℝ} {y : Model4}
    (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (i : Fin 4) :
    partialDeriv (fun z => φ z * ψ z) i y =
      partialDeriv φ i y * ψ y + φ y * partialDeriv ψ i y := by
  simp only [partialDeriv]
  have h : HasFDerivAt (fun z => φ z * ψ z) (φ y • fderiv ℝ ψ y + ψ y • fderiv ℝ φ y) y :=
    hφ.hasFDerivAt.fun_mul hψ.hasFDerivAt
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_sum {ι : Type*} (s : Finset ι) {φ : ι → Model4 → ℝ} {y : Model4}
    (hφ : ∀ a ∈ s, DifferentiableAt ℝ (φ a) y) (i : Fin 4) :
    partialDeriv (fun z => ∑ a ∈ s, φ a z) i y = ∑ a ∈ s, partialDeriv (φ a) i y := by
  simp only [partialDeriv]
  have h : HasFDerivAt (fun z => ∑ a ∈ s, φ a z) (∑ a ∈ s, fderiv ℝ (φ a) y) y :=
    HasFDerivAt.fun_sum (fun a ha => (hφ a ha).hasFDerivAt)
  rw [h.fderiv]
  simp

lemma partialDeriv_comp {g : Model4 → ℝ} {Φ : Model4 → Model4} {y : Model4}
    (hg : DifferentiableAt ℝ g (Φ y)) (hΦ : DifferentiableAt ℝ Φ y) (i : Fin 4) :
    partialDeriv (fun z => g (Φ z)) i y =
      ∑ a : Fin 4, partialDeriv (fun w => (Φ w).ofLp a) i y * partialDeriv g a (Φ y) := by
  have hcomp : HasFDerivAt (fun z => g (Φ z)) ((fderiv ℝ g (Φ y)).comp (fderiv ℝ Φ y)) y :=
    hg.hasFDerivAt.comp y hΦ.hasFDerivAt
  have h1 : partialDeriv (fun z => g (Φ z)) i y =
      fderiv ℝ g (Φ y) (fderiv ℝ Φ y (basisVec i)) := by
    simp only [partialDeriv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  rw [h1, fderiv_apply_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl ?_
  intro a _
  congr 1
  let πa : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hproj : HasFDerivAt (fun w => (Φ w).ofLp a) (πa.comp (fderiv ℝ Φ y)) y :=
    πa.hasFDerivAt.comp y hΦ.hasFDerivAt
  simp only [partialDeriv, hproj.fderiv, ContinuousLinearMap.comp_apply]
  rfl

lemma partialDeriv_contDiffAt {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ ∞ φ y) (i : Fin 4) :
    ContDiffAt ℝ ∞ (partialDeriv φ i) y := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := hφ.fderiv_right (m := ∞) (by simp)
  let Li : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  exact Li.contDiff.contDiffAt.comp y hdf

lemma partialDeriv_differentiableAt_of_contDiffAt2 {φ : Model4 → ℝ} {y : Model4}
    (hφ : ContDiffAt ℝ 2 φ y) (i : Fin 4) :
    DifferentiableAt ℝ (partialDeriv φ i) y := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let Li : (Model4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  exact (Li.hasFDerivAt.comp y hdf.hasFDerivAt).differentiableAt

section SmoothMetric

variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓘(ℝ, Model4)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
    (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

omit [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
    (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)] in
lemma contMDiffAt_coordVec (p : M) {y : Model4}
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (i : Fin 4) :
    ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4).tangent) ∞
      (fun z : Model4 =>
        (TotalSpace.mk' Model4 ((extChartAt (𝓘(ℝ, Model4)) p).symm z)
          (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm z
            (basisVec i)) :
          TangentBundle (𝓘(ℝ, Model4)) M)) y := by
  let e := extChartAt (𝓘(ℝ, Model4)) p
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have h_nhds : e.target ∈ nhds y := hopen.mem_nhds hy
  have h_esymm : ContMDiffOn (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm (n := ∞) p
  have h_tm := h_esymm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn
  let sec : Model4 → TangentBundle (𝓘(ℝ, Model4)) Model4 :=
    fun z => TotalSpace.mk' Model4 z (basisVec i)
  have h_sec : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4).tangent) ∞ sec y := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa [sec] using (contMDiffAt_const (c := basisVec i))
  have h_pre_open : IsOpen ((π Model4 (TangentSpace (𝓘(ℝ, Model4)))) ⁻¹' e.target) :=
    hopen.preimage (FiberBundle.continuous_proj Model4 (TangentSpace (𝓘(ℝ, Model4))))
  have h_sec_mem : sec y ∈ (π Model4 (TangentSpace (𝓘(ℝ, Model4)))) ⁻¹' e.target := hy
  have h_tm_at : ContMDiffAt (𝓘(ℝ, Model4).tangent) (𝓘(ℝ, Model4).tangent) ∞
      (tangentMapWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target) (sec y) :=
    h_tm.contMDiffAt (h_pre_open.mem_nhds h_sec_mem)
  have h_comp : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4).tangent) ∞
      (fun z => tangentMapWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target (sec z)) y :=
    h_tm_at.comp y h_sec
  refine h_comp.congr_of_eventuallyEq ?_
  filter_upwards [h_nhds] with z hz
  have hmd : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z :=
    (h_esymm.contMDiffAt (hopen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hmf : mfderivWithin (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm e.target z =
      mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) e.symm z :=
    mfderivWithin_eq_mfderiv (hopen.uniqueMDiffWithinAt hz) hmd
  simp only [tangentMapWithin, sec, TotalSpace.mk', hmf, e]

lemma metricInChart_contDiffAt (p : M) {y : Model4}
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => metricInChart M p z i j) y := by
  have hi := contMDiffAt_coordVec M p hy i
  have hj := contMDiffAt_coordVec M p hy j
  have hinner : ContMDiffAt (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞
      (fun z => inner ℝ
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm z (basisVec i))
        (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) (extChartAt (𝓘(ℝ, Model4)) p).symm z (basisVec j)))
      y :=
    hi.inner_bundle hj
  simpa [metricInChart] using hinner.contDiffAt

lemma invMetricInChart_continuousAt (p : M) {y : Model4}
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (i j : Fin 4) :
    ContinuousAt (fun z => invMetricInChart M p z i j) y := by
  have hmat : ContinuousAt (fun z => metricInChart M p z) y :=
    continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b =>
      (metricInChart_contDiffAt M p hy a b).continuousAt
  have hdet : ContinuousAt (fun z => (metricInChart M p z).det) y :=
    (continuous_id.matrix_det).continuousAt.comp hmat
  have hdet_ne : (metricInChart M p y).det ≠ 0 :=
    ne_of_gt (metricInChart_posDef M p hy).det_pos
  have hadj : ContinuousAt (fun z => (metricInChart M p z).adjugate i j) y := by
    have h1 : ContinuousAt (fun z => (metricInChart M p z).adjugate) y :=
      (continuous_id.matrix_adjugate).continuousAt.comp hmat
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp h1
  have hinv_eq : (fun z => invMetricInChart M p z i j) =
      fun z => ((metricInChart M p z).det)⁻¹ * (metricInChart M p z).adjugate i j := by
    ext z
    simp [invMetricInChart, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet.inv₀ hdet_ne).mul hadj

lemma christoffelInChart_continuousAt (p : M) {y : Model4}
    (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) p).target) (k i j : Fin 4) :
    ContinuousAt (fun z => christoffelInChart M p k i j z) y := by
  unfold christoffelInChart
  refine continuousAt_const.mul ?_
  refine continuousAt_sum Finset.univ ?_
  intro l _
  refine (invMetricInChart_continuousAt M p hy k l).mul ?_
  refine (((partialDeriv_contDiffAt (metricInChart_contDiffAt M p hy j l) i).continuousAt).add
    ((partialDeriv_contDiffAt (metricInChart_contDiffAt M p hy i l) j).continuousAt)).sub
    ((partialDeriv_contDiffAt (metricInChart_contDiffAt M p hy i j) l).continuousAt)

end SmoothMetric

/-!
Module 2: Coordinate invariance of the covariant Hessian and Riemannian Laplacian.
-/

section ChartInvariance

variable (M : Type) [TopologicalSpace M] [ChartedSpace Model4 M]
  [IsManifold (𝓘(ℝ, Model4)) ∞ M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, Model4)) ∞ Model4
    (fun (x : M) ↦ TangentSpace (𝓘(ℝ, Model4)) x)]

lemma laplacian_chart_invariance
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ f)
    (q : M) {y : Model4} (hy : y ∈ (extChartAt (𝓘(ℝ, Model4)) q).target) :
    let p := (extChartAt (𝓘(ℝ, Model4)) q).symm y
    let x := extChartAt (𝓘(ℝ, Model4)) p p
    (∑ i : Fin 4, ∑ j : Fin 4,
      invMetricInChart M q y i j * hessianInChart M f q i j y) =
    (∑ a : Fin 4, ∑ b : Fin 4,
      invMetricInChart M p x a b * hessianInChart M f p a b x) := by
  intro p x
  let eq := extChartAt (𝓘(ℝ, Model4)) q
  let ep := extChartAt (𝓘(ℝ, Model4)) p
  have hp_eq_src : p ∈ eq.source := eq.map_target hy
  have hp_ep_src : p ∈ ep.source := mem_extChartAt_source p
  have hx_ep_tgt : x ∈ ep.target := mem_extChartAt_target p
  have heq_p : eq p = y := eq.right_inv hy
  have hep_symm_x : ep.symm x = p := ep.left_inv hp_ep_src
  let Φ : Model4 → Model4 := ep ∘ eq.symm
  let Ψ : Model4 → Model4 := eq ∘ ep.symm
  have hΦy : Φ y = x := rfl
  have hΨx : Ψ x = y := by
    simp only [Ψ, Function.comp_apply, hep_symm_x, heq_p]
  have hU_open : IsOpen (eq.target ∩ eq.symm ⁻¹' ep.source) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, Model4)) q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (isOpen_extChartAt_source p)
  have hy_U : y ∈ eq.target ∩ eq.symm ⁻¹' ep.source := ⟨hy, hp_ep_src⟩
  have hU_nhds : (eq.target ∩ eq.symm ⁻¹' ep.source) ∈ nhds y := hU_open.mem_nhds hy_U
  have hV_open : IsOpen (ep.target ∩ ep.symm ⁻¹' eq.source) :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, Model4)) p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hx_V : x ∈ ep.target ∩ ep.symm ⁻¹' eq.source :=
    ⟨hx_ep_tgt, by simpa [hep_symm_x] using hp_eq_src⟩
  have hV_nhds : (ep.target ∩ ep.symm ⁻¹' eq.source) ∈ nhds x := hV_open.mem_nhds hx_V
  -- Smoothness of Φ on U and Ψ on V
  have hΦ_cd_on : ∀ z ∈ eq.target ∩ eq.symm ⁻¹' ep.source, ContDiffAt ℝ ∞ Φ z := by
    intro z hz
    have hz_eq : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ eq.symm z :=
      (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz.1)
    have hz_ep_chart : eq.symm z ∈ (chartAt Model4 p).source := by
      rw [← extChartAt_source (𝓘(ℝ, Model4)) p]
      exact hz.2
    have hz_ep : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ ep (eq.symm z) :=
      contMDiffAt_extChartAt' (n := ∞) hz_ep_chart
    exact (hz_ep.comp z hz_eq).contDiffAt
  have hΨ_cd_x : ContDiffAt ℝ ∞ Ψ x := by
    have hx_ep : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ ep.symm x :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx_ep_tgt)
    have hx_eq_chart : ep.symm x ∈ (chartAt Model4 q).source := by
      rw [hep_symm_x, ← extChartAt_source (𝓘(ℝ, Model4)) q]
      exact hp_eq_src
    have hx_eq : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ eq (ep.symm x) :=
      contMDiffAt_extChartAt' (n := ∞) hx_eq_chart
    exact (hx_eq.comp x hx_ep).contDiffAt
  have hΦ_cd_y : ContDiffAt ℝ ∞ Φ y := hΦ_cd_on y hy_U
  have hΦ_diff_y : DifferentiableAt ℝ Φ y := hΦ_cd_y.differentiableAt (by simp)
  have hΨ_diff_x : DifferentiableAt ℝ Ψ x := hΨ_cd_x.differentiableAt (by simp)
  -- Local inverse identities
  have hΨΦ : (Ψ ∘ Φ) =ᶠ[nhds y] id := by
    filter_upwards [hU_nhds] with z hz
    simp only [Function.comp_apply, Ψ, Φ, id]
    rw [ep.left_inv hz.2, eq.right_inv hz.1]
  have hΦΨ : (Φ ∘ Ψ) =ᶠ[nhds x] id := by
    filter_upwards [hV_nhds] with z hz
    simp only [Function.comp_apply, Ψ, Φ, id]
    rw [eq.left_inv hz.2, ep.right_inv hz.1]
  -- Define Jacobian entries as plain functions J z a i = ∂_i Φ_a (z) and K i a = ∂_a Ψ_i (x)
  let J : Model4 → Fin 4 → Fin 4 → ℝ :=
    fun z a i => partialDeriv (fun w => (Φ w).ofLp a) i z
  let K : Fin 4 → Fin 4 → ℝ :=
    fun i a => partialDeriv (fun w => (Ψ w).ofLp i) a x
  let Jmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (J y)
  let Kmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of K
  have hJ_eq : ∀ z ∈ eq.target ∩ eq.symm ⁻¹' ep.source, ∀ a i : Fin 4,
      J z a i = (fderiv ℝ Φ z (basisVec i)).ofLp a := by
    intro z hz a i
    have hdiff : DifferentiableAt ℝ Φ z := (hΦ_cd_on z hz).differentiableAt (by simp)
    let πa : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
    have hproj : HasFDerivAt (fun w => (Φ w).ofLp a) (πa.comp (fderiv ℝ Φ z)) z :=
      πa.hasFDerivAt.comp z hdiff.hasFDerivAt
    simp only [J, partialDeriv, hproj.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hK_eq : ∀ i a : Fin 4, K i a = (fderiv ℝ Ψ x (basisVec a)).ofLp i := by
    intro i a
    let πi : Model4 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hproj : HasFDerivAt (fun w => (Ψ w).ofLp i) (πi.comp (fderiv ℝ Ψ x)) x :=
      πi.hasFDerivAt.comp x hΨ_diff_x.hasFDerivAt
    simp only [K, partialDeriv, hproj.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hJ_cd_y : ∀ a i : Fin 4, ContDiffAt ℝ ∞ (fun z => J z a i) y := by
    intro a i
    let πa : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
    have hΦa : ContDiffAt ℝ ∞ (fun w => (Φ w).ofLp a) y :=
      πa.contDiff.contDiffAt.comp y hΦ_cd_y
    exact partialDeriv_contDiffAt hΦa i
  -- Inverse Jacobian identities: Kmat * Jmat = 1 and Jmat * Kmat = 1
  have hKJ : Kmat * Jmat = 1 := by
    have hcomp : (fderiv ℝ Ψ x).comp (fderiv ℝ Φ y) = ContinuousLinearMap.id ℝ Model4 := by
      have h1 : HasFDerivAt (Ψ ∘ Φ) ((fderiv ℝ Ψ (Φ y)).comp (fderiv ℝ Φ y)) y :=
        (hΦy.symm ▸ hΨ_diff_x).hasFDerivAt.comp y hΦ_diff_y.hasFDerivAt
      have h2 := h1.fderiv
      rw [hΨΦ.fderiv_eq, fderiv_id, hΦy] at h2
      exact h2.symm
    ext i j
    rw [Matrix.mul_apply]
    have hvec : fderiv ℝ Φ y (basisVec j) = ∑ a : Fin 4, J y a j • basisVec a := by
      conv_lhs => rw [eq_sum_basisVec (fderiv ℝ Φ y (basisVec j))]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [hJ_eq y hy_U a j]
    have hid := congr_arg (fun L : Model4 →L[ℝ] Model4 => (L (basisVec j)).ofLp i) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, basisVec_ofLp] at hid
    rw [hvec, map_sum] at hid
    simp only [ContinuousLinearMap.map_smul] at hid
    rw [ofLp_sum_smul] at hid
    have hsum : (∑ a : Fin 4, ((fderiv ℝ Ψ x) (basisVec a)).ofLp i * J y a j) =
        ∑ a : Fin 4, Kmat i a * Jmat a j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Kmat, Jmat, Matrix.of_apply, hK_eq]
    rw [← hsum, hid]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  have hJK : Jmat * Kmat = 1 := by
    have hcomp : (fderiv ℝ Φ y).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ Model4 := by
      have h1 : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
        (hΨx.symm ▸ hΦ_diff_y).hasFDerivAt.comp x hΨ_diff_x.hasFDerivAt
      have h2 := h1.fderiv
      rw [hΦΨ.fderiv_eq, fderiv_id, hΨx] at h2
      exact h2.symm
    ext a b
    rw [Matrix.mul_apply]
    have hvec : fderiv ℝ Ψ x (basisVec b) = ∑ i : Fin 4, K i b • basisVec i := by
      conv_lhs => rw [eq_sum_basisVec (fderiv ℝ Ψ x (basisVec b))]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hK_eq i b]
    have hid := congr_arg (fun L : Model4 →L[ℝ] Model4 => (L (basisVec b)).ofLp a) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, basisVec_ofLp] at hid
    rw [hvec, map_sum] at hid
    simp only [ContinuousLinearMap.map_smul] at hid
    rw [ofLp_sum_smul] at hid
    have hsum : (∑ i : Fin 4, ((fderiv ℝ Φ y) (basisVec i)).ofLp a * K i b) =
        ∑ i : Fin 4, Jmat a i * Kmat i b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Kmat, Jmat, Matrix.of_apply, hJ_eq y hy_U]
    rw [← hsum, hid]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Matrix.one_apply_ne hab]
  -- Metric transformation on U
  have hg_trans : ∀ z ∈ eq.target ∩ eq.symm ⁻¹' ep.source, ∀ i j : Fin 4,
      metricInChart M q z i j =
        ∑ a : Fin 4, ∑ b : Fin 4, J z a i * J z b j * metricInChart M p (Φ z) a b := by
    intro z hz i j
    have hz_Φ_tgt : Φ z ∈ ep.target := ep.map_source hz.2
    have h_eq_loc : eq.symm =ᶠ[nhds z] (ep.symm ∘ Φ) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      simp only [Function.comp_apply, Φ]
      exact (ep.left_inv hw.2).symm
    have hmd_ep_symm : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ep.symm (Φ z) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hz_Φ_tgt)).mdifferentiableAt (by simp)
    have hmd_Φ : MDifferentiableAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) Φ z :=
      ((hΦ_cd_on z hz).differentiableAt (by simp)).mdifferentiableAt
    let dp : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z)) :=
      mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ep.symm (Φ z)
    have hmf_eq : ∀ v : Model4,
        mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm z v = dp (fderiv ℝ Φ z v) := by
      intro v
      have h1 : mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm z =
          (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ep.symm (Φ z)).comp
            (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) Φ z) := by
        rw [h_eq_loc.mfderiv_eq, mfderiv_comp z hmd_ep_symm hmd_Φ]
      rw [h1]
      change dp (mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) Φ z v) = dp (fderiv ℝ Φ z v)
      rw [mfderiv_eq_fderiv]
      rfl
    have hbasis : ∀ k : Fin 4,
        mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm z (basisVec k) =
          ∑ a : Fin 4, J z a k • dp (basisVec a) := by
      intro k
      rw [hmf_eq (basisVec k)]
      have hv : fderiv ℝ Φ z (basisVec k) = ∑ a : Fin 4, J z a k • basisVec a := by
        conv_lhs => rw [eq_sum_basisVec (fderiv ℝ Φ z (basisVec k))]
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [hJ_eq z hz a k]
      rw [hv, map_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      exact dp.map_smul (J z a k) (basisVec a)
    let dq : Model4 →L[ℝ] TangentSpace (𝓘(ℝ, Model4)) (eq.symm z) :=
      mfderiv (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) eq.symm z
    have hinner_pt : ∀ {x₁ x₂ : M} (_ : x₁ = x₂) (u v : Model4),
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) x₁) _ u v =
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) x₂) _ u v := by
      rintro x₁ _ rfl u v; rfl
    have hstep1 :
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) (eq.symm z)) _ (dq (basisVec i)) (dq (basisVec j)) =
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z))) _
          (dq (basisVec i)) (dq (basisVec j)) :=
      hinner_pt (ep.left_inv hz.2).symm (dq (basisVec i)) (dq (basisVec j))
    have hstep2 :
        @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z))) _
          (∑ a : Fin 4, J z a i • dp (basisVec a))
          (∑ b : Fin 4, J z b j • dp (basisVec b)) =
        ∑ a : Fin 4, ∑ b : Fin 4, J z a i * J z b j *
          @inner ℝ (TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z))) _
            (dp (basisVec a)) (dp (basisVec b)) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [metricInChart, Matrix.of_apply]
    refine hstep1.trans ?_
    have hi : (dq (basisVec i) : TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z))) =
        ∑ a : Fin 4, J z a i • dp (basisVec a) := hbasis i
    have hj : (dq (basisVec j) : TangentSpace (𝓘(ℝ, Model4)) (ep.symm (Φ z))) =
        ∑ b : Fin 4, J z b j • dp (basisVec b) := hbasis j
    rw [hi, hj]
    exact hstep2
  -- Inverse metric transformation at y
  have hinv_eq : invMetricInChart M q y = Kmat * invMetricInChart M p x * Kmat.transpose := by
    have hg_mat : metricInChart M q y = Jmat.transpose * metricInChart M p x * Jmat := by
      ext i j
      rw [hg_trans y hy_U i j, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Jmat, Matrix.of_apply, hΦy]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b _
      ring
    have hKTJT : Kmat.transpose * Jmat.transpose = 1 := by
      rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one]
    have hleft : (Kmat * invMetricInChart M p x * Kmat.transpose) * metricInChart M q y = 1 := by
      rw [hg_mat]
      calc (Kmat * invMetricInChart M p x * Kmat.transpose) *
            (Jmat.transpose * metricInChart M p x * Jmat)
          = Kmat * invMetricInChart M p x * (Kmat.transpose * Jmat.transpose) *
              metricInChart M p x * Jmat := by
            simp only [Matrix.mul_assoc]
        _ = Kmat * (invMetricInChart M p x * metricInChart M p x) * Jmat := by
            rw [hKTJT, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Kmat * Jmat := by
            rw [invMetricInChart_mul_metricInChart M p hx_ep_tgt, Matrix.mul_one]
        _ = 1 := hKJ
    calc invMetricInChart M q y
        = 1 * invMetricInChart M q y := (Matrix.one_mul _).symm
      _ = ((Kmat * invMetricInChart M p x * Kmat.transpose) * metricInChart M q y) *
            invMetricInChart M q y := by rw [hleft]
      _ = (Kmat * invMetricInChart M p x * Kmat.transpose) *
            (metricInChart M q y * invMetricInChart M q y) := by rw [Matrix.mul_assoc]
      _ = Kmat * invMetricInChart M p x * Kmat.transpose := by
            rw [metricInChart_mul_invMetricInChart M q hy, Matrix.mul_one]
  -- Useful contractions of invMetricInChart M q y with J y
  have hinv_J : ∀ m c : Fin 4,
      ∑ l : Fin 4, invMetricInChart M q y m l * J y c l =
        ∑ r : Fin 4, K m r * invMetricInChart M p x r c := by
    intro m c
    have hmat : invMetricInChart M q y * Jmat.transpose = Kmat * invMetricInChart M p x := by
      rw [hinv_eq, Matrix.mul_assoc, Matrix.mul_assoc]
      have hKTJT : Kmat.transpose * Jmat.transpose = 1 := by
        rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one]
      rw [hKTJT, Matrix.mul_one]
    have hm := congr_fun (congr_fun hmat m) c
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Jmat, Kmat, Matrix.of_apply] using hm
  have hinv_JJ : ∀ a b : Fin 4,
      ∑ i : Fin 4, ∑ j : Fin 4, invMetricInChart M q y i j * J y a i * J y b j =
        invMetricInChart M p x a b := by
    intro a b
    have hmat : Jmat * invMetricInChart M q y * Jmat.transpose = invMetricInChart M p x := by
      rw [hinv_eq]
      have hKTJT : Kmat.transpose * Jmat.transpose = 1 := by
        rw [← Matrix.transpose_mul, hJK, Matrix.transpose_one]
      calc Jmat * (Kmat * invMetricInChart M p x * Kmat.transpose) * Jmat.transpose
          = (Jmat * Kmat) * invMetricInChart M p x * (Kmat.transpose * Jmat.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = invMetricInChart M p x := by
            rw [hJK, hKTJT, Matrix.one_mul, Matrix.mul_one]
    have hab := congr_fun (congr_fun hmat a) b
    rw [← hab]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Jmat, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  -- Derivative of metricInChart M q at y
  let DJ : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun k a i => partialDeriv (fun z => J z a i) k y
  have hDJ_symm : ∀ k a i : Fin 4, DJ k a i = DJ i a k := by
    intro k a i
    let πa : Model4 →L[ℝ] ℝ := EuclideanSpace.proj a
    have hΦa : ContDiffAt ℝ 2 (fun w => (Φ w).ofLp a) y :=
      (πa.contDiff.contDiffAt.comp y hΦ_cd_y).of_le (by decide)
    exact partialDeriv_comm hΦa k i
  let Dgp : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun c a b => partialDeriv (fun w => metricInChart M p w a b) c x
  have hDgq : ∀ k i j : Fin 4,
      partialDeriv (fun z => metricInChart M q z i j) k y =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (DJ k a i * J y b j * metricInChart M p x a b +
           J y a i * DJ k b j * metricInChart M p x a b +
           J y a i * J y b j * ∑ c : Fin 4, J y c k * Dgp c a b) := by
    intro k i j
    have hev : (fun z => metricInChart M q z i j) =ᶠ[nhds y]
        (fun z => ∑ a : Fin 4, ∑ b : Fin 4, J z a i * J z b j * metricInChart M p (Φ z) a b) := by
      filter_upwards [hU_nhds] with z hz
      exact hg_trans z hz i j
    rw [partialDeriv_congr_eventuallyEq hev]
    have hgp_diff : ∀ a b : Fin 4,
        DifferentiableAt ℝ (fun w => metricInChart M p w a b) x := fun a b =>
      (metricInChart_contDiffAt M p hx_ep_tgt a b).differentiableAt (by simp)
    have hJ_diff : ∀ a r : Fin 4, DifferentiableAt ℝ (fun z => J z a r) y := fun a r =>
      (hJ_cd_y a r).differentiableAt (by simp)
    have hgpΦ_diff : ∀ a b : Fin 4,
        DifferentiableAt ℝ (fun z => metricInChart M p (Φ z) a b) y := fun a b =>
      (hΦy.symm ▸ hgp_diff a b).comp y hΦ_diff_y
    have hterm_diff : ∀ a b : Fin 4,
        DifferentiableAt ℝ (fun z => J z a i * J z b j * metricInChart M p (Φ z) a b) y :=
      fun a b => ((hJ_diff a i).fun_mul (hJ_diff b j)).fun_mul (hgpΦ_diff a b)
    rw [partialDeriv_sum Finset.univ (fun a _ =>
      DifferentiableAt.fun_sum (fun b _ => hterm_diff a b)) k]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [partialDeriv_sum Finset.univ (fun b _ => hterm_diff a b) k]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [partialDeriv_mul ((hJ_diff a i).fun_mul (hJ_diff b j)) (hgpΦ_diff a b) k]
    rw [partialDeriv_mul (hJ_diff a i) (hJ_diff b j) k]
    have hcomp_ab := partialDeriv_comp (g := fun w => metricInChart M p w a b)
      (hΦy.symm ▸ hgp_diff a b) hΦ_diff_y k
    rw [hcomp_ab, hΦy]
    simp only [DJ, Dgp]
    have hJ_rew : ∀ c : Fin 4, partialDeriv (fun w => (Φ w).ofLp c) k y = J y c k := fun _ => rfl
    simp_rw [hJ_rew]
    ring
  -- Christoffel symbol transformation law at y
  have hGamma_trans : ∀ m i j : Fin 4,
      christoffelInChart M q m i j y =
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4,
          K m r * J y a i * J y b j * christoffelInChart M p r a b x) +
        (∑ a : Fin 4, K m a * DJ i a j) := by
    intro m i j
    unfold christoffelInChart
    have hbrack : ∀ l : Fin 4,
        partialDeriv (fun z => metricInChart M q z j l) i y +
        partialDeriv (fun z => metricInChart M q z i l) j y -
        partialDeriv (fun z => metricInChart M q z i j) l y =
          (2 * ∑ a : Fin 4, ∑ b : Fin 4, DJ i a j * J y b l * metricInChart M p x a b) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J y a i * J y b j * J y c l * (Dgp a b c + Dgp b a c - Dgp c a b)) := by
      intro l
      rw [hDgq i j l, hDgq j i l, hDgq l i j]
      have hsplit : ∀ (f1 f2 f3 : Fin 4 → Fin 4 → ℝ),
          (∑ a : Fin 4, ∑ b : Fin 4, (f1 a b + f2 a b + f3 a b)) =
          (∑ a : Fin 4, ∑ b : Fin 4, f1 a b) +
          (∑ a : Fin 4, ∑ b : Fin 4, f2 a b) +
          (∑ a : Fin 4, ∑ b : Fin 4, f3 a b) := by
        intro f1 f2 f3
        simp only [Finset.sum_add_distrib]
      rw [hsplit, hsplit, hsplit]
      have hdj1 : (∑ a : Fin 4, ∑ b : Fin 4, DJ j a i * J y b l * metricInChart M p x a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, DJ i a j * J y b l * metricInChart M p x a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hDJ_symm j a i]
      have hdj2 : (∑ a : Fin 4, ∑ b : Fin 4, J y a j * DJ i b l * metricInChart M p x a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, DJ l a i * J y b j * metricInChart M p x a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hDJ_symm i a l, metricInChart_comm M p x b a]
        ring
      have hdj3 : (∑ a : Fin 4, ∑ b : Fin 4, J y a i * DJ j b l * metricInChart M p x a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, J y a i * DJ l b j * metricInChart M p x a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hDJ_symm j b l]
      have hdg1 : (∑ a : Fin 4, ∑ b : Fin 4,
            J y a j * J y b l * ∑ c : Fin 4, J y c i * Dgp c a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp a b c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      have hdg2 : (∑ a : Fin 4, ∑ b : Fin 4,
            J y a i * J y b l * ∑ c : Fin 4, J y c j * Dgp c a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp b a c := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      have hdg3 : (∑ a : Fin 4, ∑ b : Fin 4,
            J y a i * J y b j * ∑ c : Fin 4, J y c l * Dgp c a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp c a b := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      rw [hdj1, hdj2, hdj3, hdg1, hdg2, hdg3]
      have hdg_comb :
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp a b c) +
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp b a c) -
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, J y a i * J y b j * J y c l * Dgp c a b) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            J y a i * J y b j * J y c l * (Dgp a b c + Dgp b a c - Dgp c a b) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      linarith
    simp_rw [hbrack, mul_add, Finset.sum_add_distrib, mul_add]
    rw [add_comm]
    congr 1
    · calc (1 / 2 : ℝ) * ∑ l : Fin 4, invMetricInChart M q y m l *
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              J y a i * J y b j * J y c l * (Dgp a b c + Dgp b a c - Dgp c a b)
          = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (∑ l : Fin 4, invMetricInChart M q y m l * J y c l) *
                (J y a i * J y b j * (Dgp a b c + Dgp b a c - Dgp c a b)) := by
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
              (∑ r : Fin 4, K m r * invMetricInChart M p x r c) *
                (J y a i * J y b j * (Dgp a b c + Dgp b a c - Dgp c a b)) := by
            simp_rw [hinv_J]
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4,
              K m r * J y a i * J y b j *
                ((1 / 2 : ℝ) * ∑ c : Fin 4, invMetricInChart M p x r c *
                  (Dgp a b c + Dgp b a c - Dgp c a b)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4,
              K m r * J y a i * J y b j *
                ((1 / 2 : ℝ) * ∑ c : Fin 4, invMetricInChart M p x r c *
                  (partialDeriv (fun z => metricInChart M p z b c) a x +
                   partialDeriv (fun z => metricInChart M p z a c) b x -
                   partialDeriv (fun z => metricInChart M p z a b) c x)) := by
            rfl
    · calc (1 / 2 : ℝ) * ∑ l : Fin 4, invMetricInChart M q y m l *
            (2 * ∑ a : Fin 4, ∑ b : Fin 4, DJ i a j * J y b l * metricInChart M p x a b)
          = ∑ a : Fin 4, ∑ b : Fin 4,
              (∑ l : Fin 4, invMetricInChart M q y m l * J y b l) *
                (DJ i a j * metricInChart M p x a b) := by
            rw [Finset.mul_sum]
            have h2 : ∀ l : Fin 4,
                (1 / 2 : ℝ) * (invMetricInChart M q y m l *
                  (2 * ∑ a : Fin 4, ∑ b : Fin 4, DJ i a j * J y b l * metricInChart M p x a b)) =
                ∑ a : Fin 4, ∑ b : Fin 4,
                  invMetricInChart M q y m l * J y b l * (DJ i a j * metricInChart M p x a b) := by
              intro l
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ a : Fin 4, ∑ b : Fin 4,
              (∑ r : Fin 4, K m r * invMetricInChart M p x r b) *
                (DJ i a j * metricInChart M p x a b) := by
            simp_rw [hinv_J]
        _ = ∑ a : Fin 4, ∑ r : Fin 4,
              K m r * ((invMetricInChart M p x * metricInChart M p x) r a) * DJ i a j := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [metricInChart_comm M p x b a]
            ring
        _ = ∑ a : Fin 4, K m a * DJ i a j := by
            rw [invMetricInChart_mul_metricInChart M p hx_ep_tgt]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro r _ hra
              simp [Matrix.one_apply_ne hra]
            · intro ha; exact absurd (Finset.mem_univ a) ha
  -- Derivatives of u = funInChart M f q vs v = funInChart M f p
  let u := funInChart M f q
  let v := funInChart M f p
  have hv_cd : ContDiffAt ℝ ∞ v x := by
    have h_esymm : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ ep.symm x :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx_ep_tgt)
    exact (hf.contMDiffAt.comp x h_esymm).contDiffAt
  have hv_cd_on : ∀ z ∈ ep.target, ContDiffAt ℝ ∞ v z := by
    intro z hz
    have h_esymm : ContMDiffAt (𝓘(ℝ, Model4)) (𝓘(ℝ, Model4)) ∞ ep.symm z :=
      (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hz)
    exact (hf.contMDiffAt.comp z h_esymm).contDiffAt
  have hdu_loc : ∀ j : Fin 4,
      partialDeriv u j =ᶠ[nhds y]
        fun z => ∑ b : Fin 4, J z b j * partialDeriv v b (Φ z) := by
    intro j
    filter_upwards [hU_nhds] with z hz
    have hu_z : u =ᶠ[nhds z] (v ∘ Φ) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      simp only [u, v, funInChart, Function.comp_apply, Φ]
      rw [ep.left_inv hw.2]
    rw [partialDeriv_congr_eventuallyEq hu_z]
    have hv_diff : DifferentiableAt ℝ v (Φ z) :=
      (hv_cd_on (Φ z) (ep.map_source hz.2)).differentiableAt (by simp)
    have hΦ_diff : DifferentiableAt ℝ Φ z := (hΦ_cd_on z hz).differentiableAt (by simp)
    exact partialDeriv_comp hv_diff hΦ_diff j
  have hdu_y : ∀ m : Fin 4, partialDeriv u m y = ∑ s : Fin 4, J y s m * partialDeriv v s x := by
    intro m
    simpa [hΦy] using (hdu_loc m).eq_of_nhds
  have hd2u_y : ∀ i j : Fin 4,
      partialDeriv (partialDeriv u j) i y =
        (∑ b : Fin 4, DJ i b j * partialDeriv v b x) +
        (∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j * partialDeriv (partialDeriv v b) a x) := by
    intro i j
    rw [partialDeriv_congr_eventuallyEq (hdu_loc j)]
    have hJ_diff : ∀ b : Fin 4, DifferentiableAt ℝ (fun z => J z b j) y := fun b =>
      (hJ_cd_y b j).differentiableAt (by simp)
    have hdv_diff : ∀ b : Fin 4, DifferentiableAt ℝ (partialDeriv v b) x := fun b =>
      (partialDeriv_contDiffAt hv_cd b).differentiableAt (by simp)
    have hdvΦ_diff : ∀ b : Fin 4, DifferentiableAt ℝ (fun z => partialDeriv v b (Φ z)) y :=
      fun b => (hΦy.symm ▸ hdv_diff b).comp y hΦ_diff_y
    rw [partialDeriv_sum Finset.univ (fun b _ => (hJ_diff b).fun_mul (hdvΦ_diff b)) i]
    have hterm : ∀ b : Fin 4,
        partialDeriv (fun z => J z b j * partialDeriv v b (Φ z)) i y =
          DJ i b j * partialDeriv v b x +
          ∑ a : Fin 4, J y a i * J y b j * partialDeriv (partialDeriv v b) a x := by
      intro b
      rw [partialDeriv_mul (hJ_diff b) (hdvΦ_diff b) i,
          partialDeriv_comp (hΦy.symm ▸ hdv_diff b) hΦ_diff_y i, hΦy]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      change J y b j * (J y a i * partialDeriv (partialDeriv v b) a x) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  -- Hessian transformation law at y
  have hhess_trans : ∀ i j : Fin 4,
      hessianInChart M f q i j y =
        ∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j * hessianInChart M f p a b x := by
    intro i j
    unfold hessianInChart
    change partialDeriv (partialDeriv u j) i y -
      ∑ m : Fin 4, christoffelInChart M q m i j y * partialDeriv u m y = _
    rw [hd2u_y i j]
    have hconn : (∑ m : Fin 4, christoffelInChart M q m i j y * partialDeriv u m y) =
        (∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j *
          ∑ r : Fin 4, christoffelInChart M p r a b x * partialDeriv v r x) +
        (∑ b : Fin 4, DJ i b j * partialDeriv v b x) := by
      simp_rw [hGamma_trans, hdu_y, add_mul, Finset.sum_add_distrib]
      congr 1
      · calc ∑ m : Fin 4,
              (∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4,
                K m r * J y a i * J y b j * christoffelInChart M p r a b x) *
              (∑ s : Fin 4, J y s m * partialDeriv v s x)
            = ∑ a : Fin 4, ∑ b : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
                (∑ m : Fin 4, J y s m * K m r) *
                  (J y a i * J y b j * christoffelInChart M p r a b x * partialDeriv v s x) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j *
                ∑ r : Fin 4, christoffelInChart M p r a b x * partialDeriv v r x := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_eq_single r]
              · have h1 : (∑ m : Fin 4, J y r m * K m r) = 1 := by
                  have := congr_fun (congr_fun hJK r) r
                  simpa [Matrix.mul_apply, Jmat, Kmat, Matrix.of_apply] using this
                rw [h1]; ring
              · intro s _ hsr
                have h0 : (∑ m : Fin 4, J y s m * K m r) = 0 := by
                  have := congr_fun (congr_fun hJK s) r
                  simpa [Matrix.mul_apply, Jmat, Kmat, Matrix.of_apply,
                    Matrix.one_apply_ne hsr] using this
                rw [h0, zero_mul]
              · intro hr; exact absurd (Finset.mem_univ r) hr
      · calc ∑ m : Fin 4, (∑ b : Fin 4, K m b * DJ i b j) *
              (∑ s : Fin 4, J y s m * partialDeriv v s x)
            = ∑ b : Fin 4, ∑ s : Fin 4,
                (∑ m : Fin 4, J y s m * K m b) * (DJ i b j * partialDeriv v s x) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ b : Fin 4, DJ i b j * partialDeriv v b x := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single b]
              · have h1 : (∑ m : Fin 4, J y b m * K m b) = 1 := by
                  have := congr_fun (congr_fun hJK b) b
                  simpa [Matrix.mul_apply, Jmat, Kmat, Matrix.of_apply] using this
                rw [h1, one_mul]
              · intro s _ hsb
                have h0 : (∑ m : Fin 4, J y s m * K m b) = 0 := by
                  have := congr_fun (congr_fun hJK s) b
                  simpa [Matrix.mul_apply, Jmat, Kmat, Matrix.of_apply,
                    Matrix.one_apply_ne hsb] using this
                rw [h0, zero_mul]
              · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hconn]
    have hsub :
        (∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j * partialDeriv (partialDeriv v b) a x) -
        (∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j *
          ∑ r : Fin 4, christoffelInChart M p r a b x * partialDeriv v r x) =
        ∑ a : Fin 4, ∑ b : Fin 4, J y a i * J y b j *
          (partialDeriv (partialDeriv v b) a x -
            ∑ r : Fin 4, christoffelInChart M p r a b x * partialDeriv v r x) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    linarith
  -- Contract Hessian with inverse metric
  simp_rw [hhess_trans, Finset.mul_sum]
  calc ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        invMetricInChart M q y i j * (J y a i * J y b j * hessianInChart M f p a b x)
      = ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ i : Fin 4, ∑ j : Fin 4, invMetricInChart M q y i j * J y a i * J y b j) *
            hessianInChart M f p a b x := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a : Fin 4, ∑ b : Fin 4,
          invMetricInChart M p x a b * hessianInChart M f p a b x := by
        simp_rw [hinv_JJ]

end ChartInvariance

/-!
Module 3: Hopf Strong Maximum Principle on an open subset of Model4.
-/

lemma hopf_strong_max_principle
    {U : Set Model4} (hU : IsOpen U) {y₀ : Model4} (hy₀ : y₀ ∈ U)
    {a : Model4 → Matrix (Fin 4) (Fin 4) ℝ}
    (ha_pd : ∀ z ∈ U, (a z).PosDef)
    (ha_cont : ∀ j k : Fin 4, ContinuousOn (fun z => a z j k) U)
    {b : Model4 → Fin 4 → ℝ}
    (hb_cont : ∀ l : Fin 4, ContinuousOn (fun z => b z l) U)
    {u : Model4 → ℝ}
    (hu_cd : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    {m : ℝ} (hu_le : ∀ z ∈ U, u z ≤ m) (hu_eq : u y₀ = m)
    (hsub : ∀ z ∈ U,
      0 ≤ (∑ j : Fin 4, ∑ k : Fin 4, a z j k * partialDeriv (partialDeriv u k) j z) +
          (∑ l : Fin 4, b z l * partialDeriv u l z)) :
    ∀ᶠ z in nhds y₀, u z = m := by
  rcases Metric.isOpen_iff.mp hU y₀ hy₀ with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let R : ℝ := R₀ / 4
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let K : Set Model4 := Metric.closedBall y₀ (3 * R)
  have hKU : K ⊆ U := by
    intro z hz
    apply hR₀_sub
    rw [Metric.mem_ball]
    have hdz : dist z y₀ ≤ 3 * R := Metric.mem_closedBall.mp hz
    dsimp [R] at hdz
    linarith
  have hK_compact : IsCompact K := isCompact_closedBall y₀ (3 * R)
  suffices hall : ∀ z ∈ Metric.ball y₀ R, u z = m by
    filter_upwards [Metric.ball_mem_nhds y₀ hR_pos] with z hz
    exact hall z hz
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₀, hz₀_ball, hz₀_ne⟩
  have hz₀_K : z₀ ∈ K := by
    rw [Metric.mem_closedBall]
    have hd : dist z₀ y₀ < R := Metric.mem_ball.mp hz₀_ball
    linarith
  have hz₀_lt : u z₀ < m := lt_of_le_of_ne (hu_le z₀ (hKU hz₀_K)) hz₀_ne
  -- Closest point z₁ in K_max = K ∩ {z | u z = m} to z₀
  let K_max : Set Model4 := K ∩ {z : Model4 | u z = m}
  have hK_max_closed : IsClosed K_max := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hzK : z ∈ K :=
      Metric.isClosed_closedBall.closure_subset (closure_mono Set.inter_subset_left hz)
    refine ⟨hzK, ?_⟩
    by_contra hne
    have hpos : 0 < |u z - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcont_z : ContinuousAt u z := (hu_cd z (hKU hzK)).continuousAt
    have hnhds : {w : Model4 | dist (u w) (u z) < |u z - m|} ∈ nhds z :=
      hcont_z.preimage_mem_nhds (Metric.ball_mem_nhds (u z) hpos)
    rcases mem_closure_iff_nhds.mp hz _ hnhds with ⟨w, hw_ball, hw_mem⟩
    have huw : u w = m := hw_mem.2
    have hdist : |m - u z| < |u z - m| := by
      simpa [Real.dist_eq, huw] using hw_ball
    rw [abs_sub_comm] at hdist
    linarith
  have hK_max_compact : IsCompact K_max :=
    hK_compact.of_isClosed_subset hK_max_closed Set.inter_subset_left
  have hy₀_K_max : y₀ ∈ K_max := ⟨Metric.mem_closedBall_self (by linarith), hu_eq⟩
  have hdist_cont : ContinuousOn (fun z : Model4 => dist z z₀) K_max :=
    (continuous_id.dist continuous_const).continuousOn
  rcases hK_max_compact.exists_isMinOn ⟨y₀, hy₀_K_max⟩ hdist_cont with ⟨z₁, hz₁_mem, hz₁_min⟩
  let r : ℝ := dist z₁ z₀
  have hr_pos : 0 < r := by
    by_contra hle
    have hr0 : dist z₁ z₀ = 0 := le_antisymm (le_of_not_gt hle) dist_nonneg
    have hzeq : z₁ = z₀ := dist_eq_zero.mp hr0
    have h1 : u z₁ = m := hz₁_mem.2
    rw [hzeq] at h1
    linarith
  have hr_lt_R : r < R := by
    have hle : r ≤ dist y₀ z₀ := hz₁_min hy₀_K_max
    have hlt : dist y₀ z₀ < R := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz₀_ball
    linarith
  have hball_z₀_K : Metric.ball z₀ r ⊆ K := by
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 : dist z z₀ < r := Metric.mem_ball.mp hz
    have h2 : dist z₀ y₀ < R := Metric.mem_ball.mp hz₀_ball
    have h3 : dist z y₀ ≤ dist z z₀ + dist z₀ y₀ := dist_triangle z z₀ y₀
    linarith
  have hball_z₀_lt : ∀ z ∈ Metric.ball z₀ r, u z < m := by
    intro z hz
    refine lt_of_le_of_ne (hu_le z (hKU (hball_z₀_K hz))) ?_
    intro heq
    have hz_max : z ∈ K_max := ⟨hball_z₀_K hz, heq⟩
    have hge : r ≤ dist z z₀ := hz₁_min hz_max
    have hlt : dist z z₀ < r := Metric.mem_ball.mp hz
    linarith
  -- Interior tangent ball centered at midpoint z₀' of radius ρ = r / 2
  let z₀' : Model4 := (1 / 2 : ℝ) • (z₀ + z₁)
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  have hz₁_sub_z₀' : z₁ - z₀' = (1 / 2 : ℝ) • (z₁ - z₀) := by
    dsimp [z₀']; module
  have hdist_z₁_z₀' : ‖z₁ - z₀'‖ = ρ := by
    rw [hz₁_sub_z₀', norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hnr : ‖z₁ - z₀‖ = r := (dist_eq_norm z₁ z₀).symm
    rw [hnr]
    dsimp [ρ]; ring
  -- Parallelogram law: closedBall z₀' ρ \ {z₁} ⊆ ball z₀ r
  have hstrict_in : ∀ z ∈ Metric.closedBall z₀' ρ, z ≠ z₁ → u z < m := by
    intro z hz hne
    apply hball_z₀_lt
    rw [Metric.mem_ball, dist_eq_norm]
    let w : Model4 := z - z₀'
    let d : Model4 := z₁ - z₀'
    have h1 : z - z₀ = w + d := by dsimp [w, d, z₀']; module
    have h2 : z - z₁ = w - d := by dsimp [w, d]; module
    have hpara : ‖w + d‖ ^ 2 + ‖w - d‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 * ‖d‖ ^ 2 := by
      have ha := norm_add_sq_real w d
      have hs := norm_sub_sq_real w d
      linarith
    have hw_le : ‖w‖ ≤ ρ := by
      simpa [w, dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hd_eq : ‖d‖ = ρ := hdist_z₁_z₀'
    have hwd_pos : 0 < ‖w - d‖ ^ 2 := by
      apply sq_pos_of_ne_zero
      rw [← h2, norm_ne_zero_iff]
      exact sub_ne_zero.mpr hne
    have hsq_lt : ‖z - z₀‖ ^ 2 < r ^ 2 := by
      rw [h1]
      have hw2 : ‖w‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg w]
      have hr2 : 4 * ρ ^ 2 = r ^ 2 := by dsimp [ρ]; ring
      nlinarith
    nlinarith [norm_nonneg (z - z₀)]
  -- Small closed ball B₁ = closedBall z₁ (ρ / 2) ⊆ K ⊆ U
  let B₁ : Set Model4 := Metric.closedBall z₁ (ρ / 2)
  have hB₁_K : B₁ ⊆ K := by
    intro z hz
    rw [Metric.mem_closedBall]
    have h1 : dist z z₁ ≤ ρ / 2 := Metric.mem_closedBall.mp hz
    have h2 : dist z₁ z₀ = r := rfl
    have h3 : dist z₀ y₀ < R := Metric.mem_ball.mp hz₀_ball
    have h4 : dist z y₀ ≤ dist z z₁ + dist z₁ z₀ + dist z₀ y₀ := by
      linarith [dist_triangle z z₁ y₀, dist_triangle z₁ z₀ y₀]
    dsimp [ρ] at h1
    linarith
  have hB₁_U : B₁ ⊆ U := Set.Subset.trans hB₁_K hKU
  have hB₁_compact : IsCompact B₁ := isCompact_closedBall z₁ (ρ / 2)
  have hB₁_lower : ∀ z ∈ B₁, ρ / 2 ≤ ‖z - z₀'‖ := by
    intro z hz
    have h1 : ‖z₁ - z‖ ≤ ρ / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_closedBall.mp hz
    have h2 : ‖z₁ - z₀'‖ ≤ ‖z₁ - z‖ + ‖z - z₀'‖ := by
      have heq : z₁ - z₀' = (z₁ - z) + (z - z₀') := by abel
      rw [heq]
      exact norm_add_le _ _
    rw [hdist_z₁_z₀'] at h2
    linarith
  -- Uniform ellipticity constant lam > 0 on B₁ × sphere 0 1
  let Q : Model4 × Model4 → ℝ :=
    fun p => ∑ j : Fin 4, ∑ k : Fin 4, a p.1 j k * p.2.ofLp j * p.2.ofLp k
  have hQ_cont : ContinuousOn Q (B₁ ×ˢ Metric.sphere (0 : Model4) 1) := by
    refine continuousOn_sum Finset.univ fun j _ => continuousOn_sum Finset.univ fun k _ => ?_
    have ha_jk : ContinuousOn (fun p : Model4 × Model4 => a p.1 j k)
        (B₁ ×ˢ Metric.sphere (0 : Model4) 1) :=
      (ha_cont j k).comp continuous_fst.continuousOn (fun p hp => hB₁_U hp.1)
    have hxj : ContinuousOn (fun p : Model4 × Model4 => p.2.ofLp j)
        (B₁ ×ˢ Metric.sphere (0 : Model4) 1) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    have hxk : ContinuousOn (fun p : Model4 × Model4 => p.2.ofLp k)
        (B₁ ×ˢ Metric.sphere (0 : Model4) 1) :=
      ((EuclideanSpace.proj k).continuous.comp continuous_snd).continuousOn
    exact (ha_jk.mul hxj).mul hxk
  have hQ_ne : (B₁ ×ˢ Metric.sphere (0 : Model4) 1).Nonempty := by
    refine ⟨(z₁, basisVec 0), Metric.mem_closedBall_self (by linarith), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [basisVec]
  rcases (hB₁_compact.prod (isCompact_sphere (0 : Model4) 1)).exists_isMinOn hQ_ne hQ_cont with
    ⟨⟨z_lam, ξ_lam⟩, hlam_mem, hlam_min⟩
  let lam : ℝ := Q (z_lam, ξ_lam)
  have hlam_pos : 0 < lam := by
    have hξ_norm : ‖ξ_lam‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hlam_mem.2
    have hξ_ne : ξ_lam.ofLp ≠ 0 := by
      intro h0
      have hξ0 : ξ_lam = 0 := by
        ext i; exact congr_fun h0 i
      rw [hξ0, norm_zero] at hξ_norm
      linarith
    have hpd := (Matrix.posDef_iff_dotProduct_mulVec.mp (ha_pd z_lam (hB₁_U hlam_mem.1))).2 hξ_ne
    have hQ_eq : star ξ_lam.ofLp ⬝ᵥ (a z_lam *ᵥ ξ_lam.ofLp) = lam := by
      simp only [lam, Q, dotProduct, mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [← hQ_eq]
  have hQ_lower : ∀ z ∈ B₁, ∀ w : Model4,
      lam * ‖w‖ ^ 2 ≤ ∑ j : Fin 4, ∑ k : Fin 4, a z j k * w.ofLp j * w.ofLp k := by
    intro z hz w
    by_cases hw : w = 0
    · subst hw; simp
    · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let ξ : Model4 := (‖w‖)⁻¹ • w
      have hξ_mem : ξ ∈ Metric.sphere (0 : Model4) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        simp only [ξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnw_pos))]
        field_simp
      have hle : lam ≤ Q (z, ξ) := hlam_min ⟨hz, hξ_mem⟩
      have hscale : Q (z, ξ) = (‖w‖ ^ 2)⁻¹ * ∑ j : Fin 4, ∑ k : Fin 4,
          a z j k * w.ofLp j * w.ofLp k := by
        simp only [Q, ξ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have h1 : ((‖w‖)⁻¹ • w).ofLp j = (‖w‖)⁻¹ * w.ofLp j := rfl
        have h2 : ((‖w‖)⁻¹ • w).ofLp k = (‖w‖)⁻¹ * w.ofLp k := rfl
        rw [h1, h2]
        ring
      rw [hscale] at hle
      have hsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hnw_pos
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hsq_pos)
      have hcancel : ‖w‖ ^ 2 * ((‖w‖ ^ 2)⁻¹ * ∑ j : Fin 4, ∑ k : Fin 4,
          a z j k * w.ofLp j * w.ofLp k) =
          ∑ j : Fin 4, ∑ k : Fin 4, a z j k * w.ofLp j * w.ofLp k := by
        field_simp [ne_of_gt hsq_pos]
      linarith
  -- Uniform upper bound M_coef on the linear term on B₁
  let Cfun : Model4 → ℝ := fun z =>
    (∑ j : Fin 4, a z j j) + (∑ l : Fin 4, b z l * (z - z₀').ofLp l)
  have hCfun_cont : ContinuousOn Cfun B₁ := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_sum Finset.univ fun j _ => (ha_cont j j).mono hB₁_U
    · refine continuousOn_sum Finset.univ fun l _ => ?_
      refine ((hb_cont l).mono hB₁_U).mul ?_
      exact ((EuclideanSpace.proj l).continuous.comp (continuous_id.sub continuous_const)).continuousOn
  rcases hB₁_compact.exists_isMaxOn ⟨z₁, Metric.mem_closedBall_self (by linarith)⟩ hCfun_cont with
    ⟨z_C, _, hz_C_max⟩
  let M_coef : ℝ := Cfun z_C
  -- Hopf barrier v(z) = exp(-α ‖z - z₀'‖^2) - exp(-α ρ^2)
  let α : ℝ := max 1 ((2 * |M_coef| + 1) / (lam * ρ ^ 2))
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hα_large : 2 * M_coef < α * lam * ρ ^ 2 := by
    have hden_pos : 0 < lam * ρ ^ 2 := mul_pos hlam_pos (sq_pos_of_pos hρ_pos)
    have h1 : (2 * |M_coef| + 1) / (lam * ρ ^ 2) ≤ α := le_max_right _ _
    have h2 : 2 * |M_coef| + 1 ≤ α * (lam * ρ ^ 2) := (div_le_iff₀ hden_pos).mp h1
    have h3 : M_coef ≤ |M_coef| := le_abs_self M_coef
    linarith
  let φ : Model4 → ℝ := fun z => -α * ∑ m : Fin 4, (z.ofLp m - z₀'.ofLp m) ^ 2
  have hφ_eq : ∀ z : Model4, φ z = -α * ‖z - z₀'‖ ^ 2 := by
    intro z
    dsimp [φ]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  let v : Model4 → ℝ := fun z => Real.exp (φ z) - Real.exp (-α * ρ ^ 2)
  have hcoord_cd : ∀ m : Fin 4, ContDiff ℝ ∞ (fun z : Model4 => z.ofLp m - z₀'.ofLp m) := by
    intro m
    let πm : Model4 →L[ℝ] ℝ := EuclideanSpace.proj m
    exact πm.contDiff.sub contDiff_const
  have hφ_cd : ContDiff ℝ ∞ φ := by
    refine contDiff_const.mul ?_
    refine ContDiff.sum fun m _ => ?_
    exact (hcoord_cd m).pow 2
  have hv_cd : ContDiff ℝ ∞ v := (Real.contDiff_exp.comp hφ_cd).sub contDiff_const
  -- Explicit 1st and 2nd partial derivatives of v
  have hcoord_pd : ∀ (m k : Fin 4) (z : Model4),
      partialDeriv (fun w : Model4 => w.ofLp m - z₀'.ofLp m) k z =
        if m = k then (1 : ℝ) else 0 := by
    intro m k z
    let πm : Model4 →L[ℝ] ℝ := EuclideanSpace.proj m
    have hhas : HasFDerivAt (fun w : Model4 => w.ofLp m - z₀'.ofLp m) πm z :=
      πm.hasFDerivAt.sub_const (z₀'.ofLp m)
    simp only [partialDeriv, hhas.fderiv]
    change (basisVec k).ofLp m = _
    exact basisVec_ofLp k m
  have hφ_pd : ∀ (k : Fin 4) (z : Model4),
      partialDeriv φ k z = -2 * α * (z - z₀').ofLp k := by
    intro k z
    have hsq_diff : ∀ m : Fin 4,
        DifferentiableAt ℝ (fun w : Model4 => (w.ofLp m - z₀'.ofLp m) ^ 2) z := fun m =>
      ((hcoord_cd m).pow 2).differentiable (by simp) z
    have hsum_diff : DifferentiableAt ℝ (fun w : Model4 => ∑ m : Fin 4, (w.ofLp m - z₀'.ofLp m) ^ 2) z :=
      DifferentiableAt.fun_sum fun m _ => hsq_diff m
    change partialDeriv (fun w => -α * ∑ m : Fin 4, (w.ofLp m - z₀'.ofLp m) ^ 2) k z = _
    rw [partialDeriv_const_mul hsum_diff (-α) k]
    rw [partialDeriv_sum Finset.univ (fun m _ => hsq_diff m) k]
    have hterm : ∀ m : Fin 4,
        partialDeriv (fun w : Model4 => (w.ofLp m - z₀'.ofLp m) ^ 2) k z =
          if m = k then 2 * (z.ofLp k - z₀'.ofLp k) else 0 := by
      intro m
      have heq : (fun w : Model4 => (w.ofLp m - z₀'.ofLp m) ^ 2) =
          fun w => (w.ofLp m - z₀'.ofLp m) * (w.ofLp m - z₀'.ofLp m) := by
        ext w; ring
      rw [heq, partialDeriv_mul ((hcoord_cd m).differentiable (by simp) z)
        ((hcoord_cd m).differentiable (by simp) z) k, hcoord_pd m k z]
      split_ifs with hmk
      · subst hmk; ring
      · ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change -α * (2 * (z.ofLp k - z₀'.ofLp k)) = -2 * α * (z.ofLp k - z₀'.ofLp k)
    ring
  have hv_pd1 : ∀ (k : Fin 4) (z : Model4),
      partialDeriv v k z = Real.exp (φ z) * (-2 * α * (z - z₀').ofLp k) := by
    intro k z
    have hφ_diff : DifferentiableAt ℝ φ z := hφ_cd.differentiable (by simp) z
    have hexp_has : HasFDerivAt (fun w => Real.exp (φ w)) (Real.exp (φ z) • fderiv ℝ φ z) z :=
      (Real.hasDerivAt_exp (φ z)).comp_hasFDerivAt z hφ_diff.hasFDerivAt
    have hv_has : HasFDerivAt v (Real.exp (φ z) • fderiv ℝ φ z) z :=
      hexp_has.sub_const (Real.exp (-α * ρ ^ 2))
    simp only [partialDeriv, hv_has.fderiv, _root_.smul_apply, smul_eq_mul]
    rw [← hφ_pd k z]
    rfl
  have hv_pd2 : ∀ (j k : Fin 4) (z : Model4),
      partialDeriv (partialDeriv v k) j z =
        Real.exp (φ z) *
          (4 * α ^ 2 * (z - z₀').ofLp j * (z - z₀').ofLp k -
            2 * α * (if k = j then (1 : ℝ) else 0)) := by
    intro j k z
    have hfun : partialDeriv v k =
        fun w => Real.exp (φ w) * (-2 * α * (w.ofLp k - z₀'.ofLp k)) := by
      ext w; exact hv_pd1 k w
    rw [hfun]
    have hexp_diff : DifferentiableAt ℝ (fun w => Real.exp (φ w)) z :=
      (Real.contDiff_exp.comp hφ_cd).differentiable (by simp) z
    have hlin_diff : DifferentiableAt ℝ (fun w : Model4 => -2 * α * (w.ofLp k - z₀'.ofLp k)) z :=
      (contDiff_const.mul (hcoord_cd k)).differentiable (by simp) z
    rw [partialDeriv_mul hexp_diff hlin_diff j]
    have hexp_pd : partialDeriv (fun w => Real.exp (φ w)) j z =
        Real.exp (φ z) * (-2 * α * (z - z₀').ofLp j) := by
      have hφ_diff : DifferentiableAt ℝ φ z := hφ_cd.differentiable (by simp) z
      have hexp_has : HasFDerivAt (fun w => Real.exp (φ w)) (Real.exp (φ z) • fderiv ℝ φ z) z :=
        (Real.hasDerivAt_exp (φ z)).comp_hasFDerivAt z hφ_diff.hasFDerivAt
      simp only [partialDeriv, hexp_has.fderiv, _root_.smul_apply, smul_eq_mul]
      rw [← hφ_pd j z]
      rfl
    have hlin_pd : partialDeriv (fun w : Model4 => -2 * α * (w.ofLp k - z₀'.ofLp k)) j z =
        -2 * α * (if k = j then (1 : ℝ) else 0) := by
      rw [partialDeriv_const_mul ((hcoord_cd k).differentiable (by simp) z) (-2 * α) j,
          hcoord_pd k j z]
    rw [hexp_pd, hlin_pd]
    change Real.exp (φ z) * (-2 * α * (z - z₀').ofLp j) * (-2 * α * (z - z₀').ofLp k) +
      Real.exp (φ z) * (-2 * α * if k = j then 1 else 0) = _
    ring
  -- Strict positivity of L v on B₁
  have hLv_pos : ∀ z ∈ B₁,
      0 < (∑ j : Fin 4, ∑ k : Fin 4, a z j k * partialDeriv (partialDeriv v k) j z) +
          (∑ l : Fin 4, b z l * partialDeriv v l z) := by
    intro z hz
    have hcalc :
        (∑ j : Fin 4, ∑ k : Fin 4, a z j k * partialDeriv (partialDeriv v k) j z) +
        (∑ l : Fin 4, b z l * partialDeriv v l z) =
        Real.exp (φ z) *
          (4 * α ^ 2 * (∑ j : Fin 4, ∑ k : Fin 4,
              a z j k * (z - z₀').ofLp j * (z - z₀').ofLp k) -
            2 * α * Cfun z) := by
      simp_rw [hv_pd2, hv_pd1]
      have h1 : (∑ j : Fin 4, ∑ k : Fin 4,
            a z j k * (Real.exp (φ z) *
              (4 * α ^ 2 * (z - z₀').ofLp j * (z - z₀').ofLp k -
                2 * α * (if k = j then (1 : ℝ) else 0)))) =
          Real.exp (φ z) *
            (4 * α ^ 2 * (∑ j : Fin 4, ∑ k : Fin 4,
                a z j k * (z - z₀').ofLp j * (z - z₀').ofLp k) -
              2 * α * (∑ j : Fin 4, a z j j)) := by
        have hdiag : (∑ j : Fin 4, ∑ k : Fin 4,
              a z j k * (if k = j then (1 : ℝ) else 0)) = ∑ j : Fin 4, a z j j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [← hdiag]
        simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ l : Fin 4, b z l * (Real.exp (φ z) * (-2 * α * (z - z₀').ofLp l))) =
          Real.exp (φ z) * (-(2 * α * ∑ l : Fin 4, b z l * (z - z₀').ofLp l)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, h2]
      dsimp [Cfun]
      ring
    rw [hcalc]
    apply mul_pos (Real.exp_pos (φ z))
    have hnorm : ρ / 2 ≤ ‖z - z₀'‖ := hB₁_lower z hz
    have hnorm_sq : ρ ^ 2 / 4 ≤ ‖z - z₀'‖ ^ 2 := by nlinarith only [hnorm, hρ_pos]
    have hQ := hQ_lower z hz (z - z₀')
    have hC : Cfun z ≤ M_coef := hz_C_max hz
    have hmain : α ^ 2 * lam * ρ ^ 2 ≤
        4 * α ^ 2 * ∑ j : Fin 4, ∑ k : Fin 4,
          a z j k * (z - z₀').ofLp j * (z - z₀').ofLp k := by
      have h1 : lam * (ρ ^ 2 / 4) ≤ lam * ‖z - z₀'‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm_sq (le_of_lt hlam_pos)
      have h2 : lam * (ρ ^ 2 / 4) ≤ ∑ j : Fin 4, ∑ k : Fin 4,
          a z j k * (z - z₀').ofLp j * (z - z₀').ofLp k := le_trans h1 hQ
      have h3 : 4 * α ^ 2 * (lam * (ρ ^ 2 / 4)) = α ^ 2 * lam * ρ ^ 2 := by ring
      nlinarith only [h2, h3, sq_nonneg α]
    have hbrack : 0 < α * (α * lam * ρ ^ 2 - 2 * M_coef) :=
      mul_pos hα_pos (by linarith only [hα_large])
    have hCmul : 2 * α * Cfun z ≤ 2 * α * M_coef :=
      mul_le_mul_of_nonneg_left hC (by linarith only [hα_pos])
    linarith only [hmain, hbrack, hCmul]
  -- Boundary comparison on S₁ = sphere z₁ (ρ / 2)
  let S₁ : Set Model4 := Metric.sphere z₁ (ρ / 2)
  let S₁_in : Set Model4 := S₁ ∩ Metric.closedBall z₀' ρ
  have hS₁_B₁ : S₁ ⊆ B₁ := Metric.sphere_subset_closedBall
  have hS₁_in_compact : IsCompact S₁_in :=
    (isCompact_sphere z₁ (ρ / 2)).inter_right Metric.isClosed_closedBall
  have hS₁_in_lt : ∀ z ∈ S₁_in, u z < m := by
    intro z hz
    have hne : z ≠ z₁ := by
      intro heq
      have h0 : dist z z₁ = ρ / 2 := Metric.mem_sphere.mp hz.1
      rw [heq, dist_self] at h0
      linarith
    exact hstrict_in z hz.2 hne
  have hu_cont_B₁ : ContinuousOn u B₁ := fun z hz => (hu_cd z (hB₁_U hz)).continuousAt.continuousWithinAt
  have hv_le_one : ∀ z : Model4, v z ≤ 1 := by
    intro z
    dsimp [v]
    rw [hφ_eq]
    have h1 : Real.exp (-α * ‖z - z₀'‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith only [hα_pos, sq_nonneg ‖z - z₀'‖]
    have h2 : 0 < Real.exp (-α * ρ ^ 2) := Real.exp_pos _
    linarith only [h1, h2]
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ S₁, u z + ε * v z < m := by
    by_cases hne : S₁_in.Nonempty
    · have hu_cont_in : ContinuousOn u S₁_in :=
        hu_cont_B₁.mono (Set.Subset.trans Set.inter_subset_left hS₁_B₁)
      rcases hS₁_in_compact.exists_isMaxOn hne hu_cont_in with ⟨zb, hzb_mem, hzb_max⟩
      let δ : ℝ := m - u zb
      have hδ_pos : 0 < δ := sub_pos.mpr (hS₁_in_lt zb hzb_mem)
      refine ⟨δ / 2, half_pos hδ_pos, fun z hz => ?_⟩
      by_cases hzin : z ∈ Metric.closedBall z₀' ρ
      · have huz : u z ≤ u zb := hzb_max ⟨hz, hzin⟩
        have hvz : v z ≤ 1 := hv_le_one z
        have hmul : δ / 2 * v z ≤ δ / 2 := by nlinarith only [hδ_pos, hvz]
        have hδ_eq : δ = m - u zb := rfl
        linarith only [huz, hmul, hδ_pos, hδ_eq]
      · have hgt : ρ < ‖z - z₀'‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzin
          exact hzin
        have hvz_neg : v z < 0 := by
          dsimp [v]
          rw [hφ_eq, sub_neg]
          apply Real.exp_lt_exp.mpr
          have hsq : ρ ^ 2 < ‖z - z₀'‖ ^ 2 := by nlinarith only [hρ_pos, hgt]
          nlinarith only [hα_pos, hsq]
        have huz : u z ≤ m := hu_le z (hB₁_U (hS₁_B₁ hz))
        have hmul : δ / 2 * v z < 0 := mul_neg_of_pos_of_neg (half_pos hδ_pos) hvz_neg
        linarith only [huz, hmul]
    · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      have hzin : z ∉ Metric.closedBall z₀' ρ := fun hc => hne ⟨z, hz, hc⟩
      have hgt : ρ < ‖z - z₀'‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hzin
        exact hzin
      have hvz_neg : v z < 0 := by
        dsimp [v]
        rw [hφ_eq, sub_neg]
        apply Real.exp_lt_exp.mpr
        have hsq : ρ ^ 2 < ‖z - z₀'‖ ^ 2 := by nlinarith only [hρ_pos, hgt]
        nlinarith only [hα_pos, hsq]
      have huz : u z ≤ m := hu_le z (hB₁_U (hS₁_B₁ hz))
      linarith only [huz, hvz_neg]
  rcases hex_eps with ⟨ε, hε_pos, hS₁_lt⟩
  let w : Model4 → ℝ := fun z => u z + ε * v z
  have hw_cont_B₁ : ContinuousOn w B₁ :=
    hu_cont_B₁.add (continuousOn_const.mul hv_cd.continuous.continuousOn)
  have hw_z₁ : w z₁ = m := by
    have hvz₁ : v z₁ = 0 := by
      dsimp [v]
      rw [hφ_eq, hdist_z₁_z₀', sub_self]
    have huz₁ : u z₁ = m := hz₁_mem.2
    simp [w, huz₁, hvz₁]
  rcases hB₁_compact.exists_isMaxOn ⟨z₁, Metric.mem_closedBall_self (by linarith)⟩ hw_cont_B₁ with
    ⟨z_star, hz_star_B₁, hz_star_max⟩
  have hw_star_ge : m ≤ w z_star := by
    rw [← hw_z₁]
    exact hz_star_max (Metric.mem_closedBall_self (by linarith))
  have hz_star_ball : z_star ∈ Metric.ball z₁ (ρ / 2) := by
    rw [Metric.mem_ball]
    refine lt_of_le_of_ne (Metric.mem_closedBall.mp hz_star_B₁) ?_
    intro heq
    have hlt := hS₁_lt z_star (Metric.mem_sphere.mpr heq)
    change w z_star < m at hlt
    linarith
  -- Interior local maximum of w at z_star yields L w z_star ≤ 0
  have hw_loc_max : IsLocalMax w z_star := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_star_ball] with z hz
    exact hz_star_max (Metric.ball_subset_closedBall hz)
  have hz_star_U : z_star ∈ U := hB₁_U hz_star_B₁
  have hw_cd : ContDiffAt ℝ 2 w z_star :=
    (hu_cd z_star hz_star_U).add
      (contDiffAt_const.mul ((hv_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt))
  have hw_grad : ∀ l : Fin 4, partialDeriv w l z_star = 0 :=
    (fderiv_eq_zero_iff_forall_partialDeriv_zero w z_star).mp hw_loc_max.fderiv_eq_zero
  let Hw : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun j k => partialDeriv (partialDeriv w k) j z_star
  have hHw_nsd : ∀ c : Fin 4 → ℝ, c ⬝ᵥ (Hw *ᵥ c) ≤ 0 := by
    intro c
    let dir : Model4 := ∑ i : Fin 4, c i • basisVec i
    have h1d_max : IsLocalMax (fun t : ℝ => w (z_star + t • dir)) 0 := by
      have hcont : ContinuousAt (fun t : ℝ => z_star + t • dir) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hlim : Filter.Tendsto (fun t : ℝ => z_star + t • dir) (nhds 0) (nhds z_star) := by
        have h0 : z_star + (0 : ℝ) • dir = z_star := by simp
        simpa [h0] using hcont.tendsto
      exact (hlim.eventually hw_loc_max).mono (fun t ht => by simpa using ht)
    have h1d_cd : ContDiffAt ℝ 2 (fun t : ℝ => w (z_star + t • dir)) 0 := by
      have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => z_star + t • dir) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContDiffAt.comp (g := w) (f := fun t : ℝ => z_star + t • dir) 0
        (by simpa using hw_cd) hline_cd
    have hd2 := deriv2_nonpos_of_isLocalMax h1d_max h1d_cd
    rw [directional_deriv2_eq_quad hw_cd c] at hd2
    have hquad_eq : c ⬝ᵥ (Hw *ᵥ c) =
        ∑ j : Fin 4, ∑ k : Fin 4, c j * partialDeriv (partialDeriv w k) j z_star * c k := by
      simp only [dotProduct, mulVec, Hw, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [hquad_eq]
  have hLw_le :
      (∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * partialDeriv (partialDeriv w k) j z_star) +
      (∑ l : Fin 4, b z_star l * partialDeriv w l z_star) ≤ 0 := by
    have h1 : ∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * Hw j k ≤ 0 :=
      sum_posDef_mul_nonpos (ha_pd z_star hz_star_U) hHw_nsd
    have h2 : ∑ l : Fin 4, b z_star l * partialDeriv w l z_star = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hw_grad l, mul_zero]
    simpa [Hw, h2] using h1
  -- Linearity of L gives L w z_star = L u z_star + ε * L v z_star > 0
  have hdw_eq : ∀ k : Fin 4,
      partialDeriv w k =ᶠ[nhds z_star]
        fun z => partialDeriv u k z + ε * partialDeriv v k z := by
    intro k
    filter_upwards [hU.mem_nhds hz_star_U] with z hz
    have hu_diff : DifferentiableAt ℝ u z := (hu_cd z hz).differentiableAt (by norm_num)
    have hv_diff : DifferentiableAt ℝ v z := hv_cd.differentiable (by simp) z
    change partialDeriv (fun z' => u z' + ε * v z') k z = _
    rw [partialDeriv_add hu_diff (hv_diff.const_mul ε) k, partialDeriv_const_mul hv_diff ε k]
  have hd2w_eq : ∀ j k : Fin 4,
      partialDeriv (partialDeriv w k) j z_star =
        partialDeriv (partialDeriv u k) j z_star +
        ε * partialDeriv (partialDeriv v k) j z_star := by
    intro j k
    rw [partialDeriv_congr_eventuallyEq (hdw_eq k)]
    have hdu_diff : DifferentiableAt ℝ (partialDeriv u k) z_star :=
      partialDeriv_differentiableAt_of_contDiffAt2 (hu_cd z_star hz_star_U) k
    have hdv_diff : DifferentiableAt ℝ (partialDeriv v k) z_star :=
      (partialDeriv_contDiffAt hv_cd.contDiffAt k).differentiableAt (by simp)
    rw [partialDeriv_add hdu_diff (hdv_diff.const_mul ε) j,
        partialDeriv_const_mul hdv_diff ε j]
  have hLw_eq :
      (∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * partialDeriv (partialDeriv w k) j z_star) +
      (∑ l : Fin 4, b z_star l * partialDeriv w l z_star) =
      ((∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * partialDeriv (partialDeriv u k) j z_star) +
        (∑ l : Fin 4, b z_star l * partialDeriv u l z_star)) +
      ε * ((∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * partialDeriv (partialDeriv v k) j z_star) +
        (∑ l : Fin 4, b z_star l * partialDeriv v l z_star)) := by
    have h1 : ∀ l : Fin 4,
        partialDeriv w l z_star = partialDeriv u l z_star + ε * partialDeriv v l z_star :=
      fun l => (hdw_eq l).eq_of_nhds
    simp_rw [hd2w_eq, h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hfact1 : (∑ j : Fin 4, ∑ k : Fin 4,
          a z_star j k * (ε * partialDeriv (partialDeriv v k) j z_star)) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          ε * (a z_star j k * partialDeriv (partialDeriv v k) j z_star) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hfact2 : (∑ l : Fin 4, b z_star l * (ε * partialDeriv v l z_star)) =
        ∑ l : Fin 4, ε * (b z_star l * partialDeriv v l z_star) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [hfact1, hfact2]
    have hmul_add : ε * ((∑ j : Fin 4, ∑ k : Fin 4,
            a z_star j k * partialDeriv (partialDeriv v k) j z_star) +
          (∑ l : Fin 4, b z_star l * partialDeriv v l z_star)) =
        (∑ j : Fin 4, ∑ k : Fin 4,
          ε * (a z_star j k * partialDeriv (partialDeriv v k) j z_star)) +
        (∑ l : Fin 4, ε * (b z_star l * partialDeriv v l z_star)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    linarith
  have hLu_ge := hsub z_star hz_star_U
  have hLv_gt := hLv_pos z_star hz_star_B₁
  have hLw_pos : 0 <
      (∑ j : Fin 4, ∑ k : Fin 4, a z_star j k * partialDeriv (partialDeriv w k) j z_star) +
      (∑ l : Fin 4, b z_star l * partialDeriv w l z_star) := by
    rw [hLw_eq]
    have hmul : 0 < ε * ((∑ j : Fin 4, ∑ k : Fin 4,
          a z_star j k * partialDeriv (partialDeriv v k) j z_star) +
        (∑ l : Fin 4, b z_star l * partialDeriv v l z_star)) :=
      mul_pos hε_pos hLv_gt
    linarith only [hLu_ge, hmul]
  linarith only [hLw_pos, hLw_le]

end OMA.P_aist_compact_4d_shrinking_ricci_solitons_R1_H1

/-!
Module 4: Global compactness + connectedness yields constant f and vanishing first partials.
-/

open scoped ContDiff Manifold in
theorem OMA.solution : OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1.H1 := by
  intro M _ _ _ _ _ _ _ _ _ _ f hf hsub
  open OMA.S_aist_compact_4d_shrinking_ricci_solitons in
  open OMA.R_aist_compact_4d_shrinking_ricci_solitons_R1 in
  open OMA.P_aist_compact_4d_shrinking_ricci_solitons_R1_H1 in
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuous.continuousOn with
    ⟨p_max, _, hmax_on⟩
  let m : ℝ := f p_max
  have hmax : ∀ q : M, f q ≤ m := fun q => hmax_on (Set.mem_univ q)
  let S : Set M := {q : M | f q = m}
  have hS_closed : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let eq := extChartAt (𝓘(ℝ, Model4)) q
    let y₀ := eq q
    have hy₀_tgt : y₀ ∈ eq.target := mem_extChartAt_target q
    have hq_src : q ∈ eq.source := mem_extChartAt_source q
    have hU_open : IsOpen eq.target := isOpen_extChartAt_target q
    let a : Model4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => invMetricInChart M q z
    let b : Model4 → Fin 4 → ℝ := fun z l =>
      -(∑ j : Fin 4, ∑ k : Fin 4,
          invMetricInChart M q z j k * christoffelInChart M q l j k z)
    have ha_pd : ∀ z ∈ eq.target, (a z).PosDef := fun z hz => invMetricInChart_posDef M q hz
    have ha_cont : ∀ j k : Fin 4, ContinuousOn (fun z => a z j k) eq.target := fun j k z hz =>
      (invMetricInChart_continuousAt M q hz j k).continuousWithinAt
    have hb_cont : ∀ l : Fin 4, ContinuousOn (fun z => b z l) eq.target := by
      intro l z hz
      have hcont : ContinuousAt (fun w => b w l) z := by
        dsimp [b]
        refine ContinuousAt.neg ?_
        refine continuousAt_sum Finset.univ fun j _ => continuousAt_sum Finset.univ fun k _ => ?_
        exact (invMetricInChart_continuousAt M q hz j k).mul
          (christoffelInChart_continuousAt M q hz l j k)
      exact hcont.continuousWithinAt
    have hu_cd : ∀ z ∈ eq.target, ContDiffAt ℝ 2 (funInChart M f q) z :=
      fun z hz => funInChart_contDiffAt M hf q hz
    have hu_le : ∀ z ∈ eq.target, funInChart M f q z ≤ m := fun z _ => hmax (eq.symm z)
    have hu_eq : funInChart M f q y₀ = m := by
      change f (eq.symm (eq q)) = m
      rw [eq.left_inv hq_src]
      exact hq
    have hu_sub : ∀ z ∈ eq.target,
        0 ≤ (∑ j : Fin 4, ∑ k : Fin 4,
              a z j k * partialDeriv (partialDeriv (funInChart M f q) k) j z) +
            (∑ l : Fin 4, b z l * partialDeriv (funInChart M f q) l z) := by
      intro z hz
      have hinv := laplacian_chart_invariance M hf q hz
      dsimp only at hinv
      have hpt := hsub (eq.symm z)
      dsimp only at hpt
      have hge : 0 ≤ ∑ j : Fin 4, ∑ k : Fin 4,
          invMetricInChart M q z j k * hessianInChart M f q j k z := by
        rw [hinv]; exact hpt
      have hrew :
          (∑ j : Fin 4, ∑ k : Fin 4,
            invMetricInChart M q z j k * hessianInChart M f q j k z) =
          (∑ j : Fin 4, ∑ k : Fin 4,
            a z j k * partialDeriv (partialDeriv (funInChart M f q) k) j z) +
          (∑ l : Fin 4, b z l * partialDeriv (funInChart M f q) l z) := by
        simp only [hessianInChart, mul_sub, Finset.sum_sub_distrib, a, b]
        have hconn :
            (∑ j : Fin 4, ∑ k : Fin 4, invMetricInChart M q z j k *
              ∑ l : Fin 4, christoffelInChart M q l j k z *
                partialDeriv (funInChart M f q) l z) =
            -(∑ l : Fin 4, (-(∑ j : Fin 4, ∑ k : Fin 4,
              invMetricInChart M q z j k * christoffelInChart M q l j k z)) *
              partialDeriv (funInChart M f q) l z) := by
          simp_rw [neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext k
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      linarith
    have hev : ∀ᶠ z in nhds y₀, funInChart M f q z = m :=
      hopf_strong_max_principle hU_open hy₀_tgt ha_pd ha_cont hb_cont hu_cd hu_le hu_eq hu_sub
    have hcont_eq : ContinuousAt eq q := continuousAt_extChartAt q
    have hpre : ∀ᶠ x in nhds q, funInChart M f q (eq x) = m :=
      hcont_eq.tendsto.eventually hev
    have hsrc_nhds : ∀ᶠ x in nhds q, x ∈ eq.source :=
      (isOpen_extChartAt_source q).mem_nhds hq_src
    filter_upwards [hpre, hsrc_nhds] with x hx_eq hx_src
    change f x = m
    change f (eq.symm (eq x)) = m at hx_eq
    rwa [eq.left_inv hx_src] at hx_eq
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨p_max, rfl⟩
  have hconst : ∀ q : M, f q = m := fun q => by
    have hq : q ∈ S := by rw [hS_univ]; trivial
    exact hq
  intro p i
  have hfun : funInChart M f p = fun _ : Model4 => m := by
    ext z
    exact hconst ((extChartAt (𝓘(ℝ, Model4)) p).symm z)
  rw [hfun, partialDeriv_const]
