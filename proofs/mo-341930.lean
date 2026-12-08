import OMAStatements.S_mo_341930

/-
Crux. For every real normed vector space E, maps F : ℝ × ℝ → E and
a : E → E →L[ℝ] ℝ, and s t : ℝ, assume F is C² at (s,t) and a is
differentiable at F(s,t). Write D for the Fréchet derivative and put
u = D F(s,t)(1,0), v = D F(s,t)(0,1). Then
  deriv (fun r => a (F (r,t)) (D F(r,t)(0,1))) s
  = D a (F(s,t)) u v - D a (F(s,t)) v u
    + deriv (fun r => a (F (s,r)) (D F(s,r)(1,0))) t.
The chain and product rules give the terms on the right after the two
second derivatives of F cancel by symmetry.
-/

open scoped Manifold ContDiff Topology
open Filter Set OMA.S_mo_341930

namespace RabinowitzProof

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private theorem first_slice_deriv {F : ℝ × ℝ → E} {s t : ℝ}
    (hF : DifferentiableAt ℝ F (s, t)) :
    deriv (fun r => F (r, t)) s = fderiv ℝ F (s, t) (1, 0) := by
  have h : HasDerivAt (fun r : ℝ => (r, t)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact (hF.hasFDerivAt.comp_hasDerivAt s h).deriv

private theorem second_slice_deriv {F : ℝ × ℝ → E} {s t : ℝ}
    (hF : DifferentiableAt ℝ F (s, t)) :
    deriv (fun r => F (s, r)) t = fderiv ℝ F (s, t) (0, 1) := by
  have h : HasDerivAt (fun r : ℝ => (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hF.hasFDerivAt.comp_hasDerivAt t h).deriv

private theorem coordinate_variation (F : ℝ × ℝ → E) (a : E → E →L[ℝ] ℝ)
    (s t : ℝ) (hF : ContDiffAt ℝ 2 F (s, t))
    (ha : DifferentiableAt ℝ a (F (s, t))) :
    let u := fderiv ℝ F (s, t) (1, 0)
    let v := fderiv ℝ F (s, t) (0, 1)
    deriv (fun r => a (F (r, t)) (fderiv ℝ F (r, t) (0, 1))) s =
      fderiv ℝ a (F (s, t)) u v - fderiv ℝ a (F (s, t)) v u +
      deriv (fun r => a (F (s, r)) (fderiv ℝ F (s, r) (1, 0))) t := by
  dsimp only
  have h₁ := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have haF := ha.hasFDerivAt.comp (s, t) h₁
  have hEval (d : ℝ × ℝ) :
      HasFDerivAt (fun q => a (F q) (fderiv ℝ F q d))
        ((a (F (s, t))).comp ((fderiv ℝ (fderiv ℝ F) (s, t)).flip d) +
          ((fderiv ℝ a (F (s, t))).comp (fderiv ℝ F (s, t))).flip
            (fderiv ℝ F (s, t) d)) (s, t) := by
    have hd := (ContinuousLinearMap.apply ℝ E d).hasFDerivAt.comp (s, t) h₂.hasFDerivAt
    exact haF.clm_apply hd
  rw [first_slice_deriv (hEval (0, 1)).differentiableAt,
    second_slice_deriv (hEval (1, 0)).differentiableAt, (hEval (0, 1)).fderiv,
    (hEval (1, 0)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [hF.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)]
  ring

private noncomputable def chartForm (α : OneForm (E := E) (M := M)) (p : M)
    (z : E) : E →L[ℝ] ℝ :=
  (α ((chartAt E p).symm z)).comp
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => (chartAt E p).symm w) z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem differentiableAt_chartForm
    (α : OneForm (E := E) (M := M))
    (hα : ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ) ∞
      (fun p : TangentBundle 𝓘(ℝ, E) M => α p.1 p.2))
    (p : M) :
    DifferentiableAt ℝ (chartForm α p) (chartAt E p p) := by
  let q : TangentBundle 𝓘(ℝ, E) M := ⟨p, 0⟩
  let e := chartAt (ModelProd E E) q
  let z := chartAt E p p
  have hz : z ∈ (chartAt E p).target :=
    (chartAt E p).map_source (mem_chart_source E p)
  have hzt : (z, 0) ∈ e.target := by
    change (z, 0) ∈ (chartAt (ModelProd E E) q).target
    rw [TangentBundle.mem_chart_target_iff]
    exact hz
  have hcModel : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      (fun x : ModelProd E E => e.symm x) (z, 0) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hzt)
  have hc : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).tangent) ∞
      (fun x : E × E => e.symm x) (z, 0) := by
    rw [modelWithCornersSelf_prod]
    exact hcModel
  have hComp : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ) ∞
      (fun x : E × E => α (e.symm x).1 (e.symm x).2) (z, 0) :=
    (hα.contMDiffAt (x := e.symm (z, 0))).comp (z, 0) hc
  -- Evaluation in the chart agrees locally with evaluation in the tangent bundle.
  have hEval : ContDiffAt ℝ ∞ (Function.uncurry (fun x v => chartForm α p x v)) (z, 0) := by
    apply ContMDiffAt.contDiffAt
    refine hComp.congr_of_eventuallyEq ?_
    have he : ∀ᶠ x : E × E in 𝓝 (z, 0), x.1 ∈ (chartAt E p).target :=
      continuous_fst.continuousAt (show (chartAt E p).target ∈ 𝓝 z from
        (chartAt E p).open_target.mem_nhds hz)
    filter_upwards [he] with x hx
    let y : TangentBundle 𝓘(ℝ, E) E := ⟨x.1, x.2⟩
    have hy := tangentMap_chart_symm (I := 𝓘(ℝ, E)) (p := q) (q := y) hx
    change (chartForm α p x.1) x.2 = α (e.symm x).1 (e.symm x).2
    rw [← show tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm y = e.symm x from hy]
    rfl
  -- Differentiating a linear function in the fiber variable recovers its coefficient.
  have h := hEval.fderiv (m := 1) (g := fun _ : E => (0 : E)) contDiffAt_const (by decide)
  simpa only [ContinuousLinearMap.fderiv] using h.differentiableAt (by norm_num)

private theorem chart_velocity {c : ℝ → M} {r : ℝ} {p : M}
    (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) c r)
    (hr : c r ∈ (chartAt E p).source) :
    deriv (fun w => chartAt E p (c w)) r =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (chartAt E p (c r))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => chartAt E p x) (c r) (velocity c r)) := by
  have hd := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).mdifferentiableAt hr
  have h := mfderiv_comp_apply r hd hc (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  exact h

private theorem chartForm_velocity (α : OneForm (E := E) (M := M))
    {c : ℝ → M} {r : ℝ} {p : M}
    (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) c r)
    (hr : c r ∈ (chartAt E p).source) :
    chartForm α p (chartAt E p (c r)) (deriv (fun w => chartAt E p (c w)) r) =
      α (c r) (velocity c r) := by
  rw [chart_velocity hc hr]
  have h := (mdifferentiable_chart (I := 𝓘(ℝ, E)) p).symm_comp_deriv hr
  have hv := congrArg (fun L => L (velocity c r)) h
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p (c r))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (c r) (velocity c r)) = velocity c r at hv
  change α ((chartAt E p).symm (chartAt E p (c r)))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm (chartAt E p (c r))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) (c r) (velocity c r))) = _
  rw [hv, (chartAt E p).left_inv hr]

end RabinowitzProof

open RabinowitzProof

theorem OMA.solution : type_of% @OMA.S_mo_341930.main := by
  intro E M _ _ _ _ _ _ _ _ α hα _ _ _ Γ δ hδ hΓ _
  dsimp only
  refine congrArg (fun f : ℝ → ℝ => ∫ t in (0 : ℝ)..1, f t) ?_
  funext t
  let p := Γ (0, t)
  let F : ℝ × ℝ → E := fun q => chartAt E p (Γ q)
  let S := Metric.ball (0 : ℝ) δ ×ˢ (Set.univ : Set ℝ)
  have hS : IsOpen S := Metric.isOpen_ball.prod isOpen_univ
  have h0 : ((0 : ℝ), t) ∈ S := ⟨Metric.mem_ball_self hδ, Set.mem_univ t⟩
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hAt (q : ℝ × ℝ) (hq : q ∈ S) :=
    (hΓ q hq).contMDiffAt (hS.mem_nhds hq)
  have hF (q : ℝ × ℝ) (hq : q ∈ S) (hqp : Γ q ∈ (chartAt E p).source) :
      ContDiffAt ℝ ∞ F q := by
    have hc := (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hqp)
    exact (hc.comp q (hAt q hq)).contDiffAt
  have hFirst (q : ℝ × ℝ) (hq : q ∈ S) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => Γ (r, q.2)) q.1 := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => (r, q.2)) := by fun_prop
    exact ((hAt q hq).comp q.1 h.contMDiff.contMDiffAt).mdifferentiableAt (by decide)
  have hSecond (q : ℝ × ℝ) (hq : q ∈ S) :
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => Γ (q.1, r)) q.2 := by
    have h : ContDiff ℝ ∞ (fun r : ℝ => (q.1, r)) := by fun_prop
    exact ((hAt q hq).comp q.2 h.contMDiff.contMDiffAt).mdifferentiableAt (by decide)
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), t), q ∈ S ∧ Γ q ∈ (chartAt E p).source :=
    Filter.Eventually.and (hS.mem_nhds h0) ((hAt _ h0).continuousAt.tendsto.eventually
      ((chartAt E p).open_source.mem_nhds hp))
  have hPull (q : ℝ × ℝ) (hq : q ∈ S) (hqp : Γ q ∈ (chartAt E p).source) :
      (α (Γ q) (velocity (fun r => Γ (q.1, r)) q.2) =
        chartForm α p (F q) (fderiv ℝ F q (0, 1))) ∧
      (α (Γ q) (velocity (fun r => Γ (r, q.2)) q.1) =
        chartForm α p (F q) (fderiv ℝ F q (1, 0))) := by
    obtain ⟨s, r⟩ := q
    have hd := (hF (s, r) hq hqp).differentiableAt (by decide)
    constructor
    · rw [← second_slice_deriv hd]
      exact (chartForm_velocity α (hSecond (s, r) hq) hqp).symm
    · rw [← first_slice_deriv hd]
      exact (chartForm_velocity α (hFirst (s, r) hq) hqp).symm
  -- Both scalar evaluations agree with their coordinate expressions near the base point.
  have hEq1 :
      (fun s => α (Γ (s, t)) (velocity (fun r => Γ (s, r)) t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => chartForm α p (F (s, t)) (fderiv ℝ F (s, t) (0, 1))) := by
    have hb : ContinuousAt (fun s : ℝ => (s, t)) 0 := by fun_prop
    filter_upwards [hb.tendsto.eventually hnear] with s hs
    exact (hPull (s, t) hs.1 hs.2).1
  have hEq2 :
      (fun r => α (Γ (0, r)) (velocity (fun s => Γ (s, r)) 0)) =ᶠ[𝓝 t]
      (fun r => chartForm α p (F (0, r)) (fderiv ℝ F (0, r) (1, 0))) := by
    have hb : ContinuousAt (fun r : ℝ => ((0 : ℝ), r)) t := by fun_prop
    filter_upwards [hb.tendsto.eventually hnear] with r hr
    exact (hPull (0, r) hr.1 hr.2).2
  have hExterior :
      exteriorDerivative α p (velocity (fun s => Γ (s, t)) 0)
          (velocity (fun r => Γ (0, r)) t) =
        fderiv ℝ (chartForm α p) (F (0, t)) (fderiv ℝ F (0, t) (1, 0))
            (fderiv ℝ F (0, t) (0, 1)) -
          fderiv ℝ (chartForm α p) (F (0, t)) (fderiv ℝ F (0, t) (0, 1))
            (fderiv ℝ F (0, t) (1, 0)) := by
    unfold exteriorDerivative
    dsimp only
    rw [← chart_velocity (hFirst (0, t) h0) hp, ← chart_velocity (hSecond (0, t) h0) hp]
    have hd := (hF (0, t) h0 hp).differentiableAt (by decide)
    rw [first_slice_deriv hd, second_slice_deriv hd]
    rfl
  rw [hEq1.deriv_eq, hEq2.deriv_eq, hExterior]
  exact coordinate_variation F (chartForm α p) 0 t ((hF (0, t) h0 hp).of_le (by decide))
    (differentiableAt_chartForm α hα p)
