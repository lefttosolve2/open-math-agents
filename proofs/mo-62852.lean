import OMAStatements.S_mo_62852
import Mathlib

-- Problem: mo-62852
-- Upstream: https://mathoverflow.net/questions/62852
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_62852

open OMA.S_mo_62852
open Filter Set MeasureTheory Topology
open scoped Manifold ContDiff
noncomputable section

abbrev E := Coord 2
abbrev T := UnitAddTorus (Fin 2)
universe u
abbrev W := ULift.{u} T

def q0 : E →+ T where
  toFun x i := (x i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma q0_surj : Function.Surjective q0 := by
  intro x
  choose a ha using (fun i => QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) (x i))
  exact ⟨WithLp.toLp 2 a, funext ha⟩

lemma q0_cont : Continuous q0 := by
  apply continuous_pi
  intro i
  exact (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).continuous.comp
    ((continuous_apply i).comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).continuous)

lemma q0_open : IsOpenMap q0 := by
  let f : (Fin 2 → ℝ) → T := Pi.map (fun _ => ((↑) : ℝ → UnitAddCircle))
  have hf : IsOpenMap f := IsOpenMap.piMap
    (fun _ => (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isOpenMap) (by simp)
  exact hf.comp (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap

lemma q0_disc : IsDiscrete (q0.ker : Set E) := by
  rw [isDiscrete_iff_discreteTopology]
  change DiscreteTopology q0.ker
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have h : ({(0 : q0.ker)} : Set q0.ker) =
      Subtype.val ⁻¹' Metric.ball (0 : E) (1 / 2) := by
    ext x
    constructor
    · rintro rfl
      simp
    · intro hx
      have hx' : ‖(x : E)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hk : q0 (x : E) = 0 := x.property
      have he : (x : E) = 0 := by
        ext i
        have hqi : ((x : E) i : UnitAddCircle) = 0 := congrFun hk i
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hqi
        have hcoord : ‖(x : E) i‖ ≤ ‖(x : E)‖ := PiLp.norm_apply_le _ _
        simp only [zsmul_eq_mul, mul_one] at hk
        rw [← hk, Real.norm_eq_abs] at hcoord
        have : |(k : ℝ)| < 1 := lt_of_le_of_lt hcoord (by linarith)
        have hki : |k| < 1 := by exact_mod_cast this
        have : k = 0 := by
          rw [abs_lt] at hki
          omega
        simp [← hk, this]
      exact Set.mem_singleton_iff.mpr (Subtype.ext he)
  rw [h]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

lemma q0_cover : IsCoveringMap q0 := by
  exact ((q0_open.isQuotientMap q0_cont q0_surj).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom q0_disc).isCoveringMap

def q : E → W.{u} := fun x => ⟨q0 x⟩

lemma q_surj : Function.Surjective (q : E → W.{u}) := Homeomorph.ulift.symm.surjective.comp q0_surj
lemma q_cover : IsCoveringMap (q : E → W.{u}) := q0_cover.homeomorph_comp Homeomorph.ulift.symm
lemma q_local : IsLocalHomeomorph (q : E → W.{u}) := q_cover.isLocalHomeomorph

lemma local_translate {A : Type*} [TopologicalSpace A] {f g : A → E} {x : A}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, q0 (f y) = q0 (g y)) :
    f =ᶠ[𝓝 x] fun y => g y + (f x - g x) := by
  let a := f x - g x
  let e := q0_cover.isLocalHomeomorph.localInverseAt a
  have ha : a ∈ e.target := q0_cover.isLocalHomeomorph.self_mem_localInverseAt_target
  have hnear : ∀ᶠ y in 𝓝 x, f y - g y ∈ e.target :=
    (hf.sub hg) (e.open_target.mem_nhds ha)
  have ha0 : q0 a = 0 := by rw [map_sub, h.self_of_nhds, sub_self]
  filter_upwards [hnear, h] with y hy hqy
  have heq := q0_cover.isLocalHomeomorph.injOn_localInverseAt_target hy ha
    (show q0 (f y - g y) = q0 a by rw [map_sub, hqy, sub_self, ha0])
  change f y - g y = f x - g x at heq
  calc
    f y = (f y - g y) + g y := by abel
    _ = g y + (f x - g x) := by rw [heq]; abel

def c (p : W.{u}) : OpenPartialHomeomorph W.{u} E :=
  q_local.localInverseAt (Function.surjInv q_surj p)

lemma c_symm (p : W.{u}) : ⇑(c p).symm = q := q_local.localInverseAt_symm _

lemma mem_c (p : W.{u}) : p ∈ (c p).source := by
  have h := q_local.apply_self_mem_localInverseAt_source (x := Function.surjInv q_surj p)
  unfold c
  have heq : q.{u} (Function.surjInv q_surj p) = p := Function.surjInv_eq q_surj p
  rw [heq] at h
  exact h

abbrev charts : ChartedSpace E W.{u} where
  atlas := Set.range c.{u}
  chartAt := c.{u}
  mem_chart_source := mem_c.{u}
  chart_mem_atlas p := ⟨p, rfl⟩

local instance torusChart : ChartedSpace E W.{u} := charts.{u}

lemma chart_eq (p : W.{u}) : chartAt E p = c p := rfl

lemma chart_translate (r : W.{u}) {a : E}
    (hm : q a ∈ (c r).source) :
    (fun y => c r (q y)) =ᶠ[𝓝 a] (fun y => y + (c r (q a) - a)) := by
  have hcon : ContinuousAt (fun y => c r (q y)) a :=
    ((c r).continuousAt hm).comp q_local.continuous.continuousAt
  refine local_translate (f := fun y => c r (q y)) (g := fun y => y) hcon continuousAt_id ?_
  have hmem : ∀ᶠ y in 𝓝 a, q y ∈ (c r).source :=
    q_local.continuous.continuousAt ((c r).open_source.mem_nhds hm)
  filter_upwards [hmem] with y hy
  have he := (c r).left_inv hy
  rw [c_symm r] at he
  exact congrArg ULift.down he

lemma trans_smooth (p r : W.{u}) :
    ContDiffOn ℝ ∞ ((c p).symm.trans (c r)) ((c p).symm.trans (c r)).source := by
  apply (OpenPartialHomeomorph.open_source _).contDiffOn_iff.mpr
  intro a ha
  have hm : q a ∈ (c r).source := by simpa [c_symm] using ha.2
  have ht := chart_translate r hm
  apply (contDiffAt_id.add (contDiffAt_const (c := c r (q a) - a))).congr_of_eventuallyEq
  change (fun y => c r ((c p).symm y)) =ᶠ[𝓝 a] _
  rw [c_symm]
  exact ht

local instance torusSmooth : IsManifold (𝓘(ℝ, E)) ∞ W.{u} where
  compatible := by
    rintro e e' ⟨p, rfl⟩ ⟨r, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using trans_smooth p r
    · simpa [contDiffPregroupoid] using trans_smooth r p

lemma q_smooth : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (q : E → W.{u}) := by
  intro a
  rw [contMDiffAt_iff]
  refine ⟨q_local.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps,
    Function.comp_def, chart_eq]
  apply (contDiffAt_id.add (contDiffAt_const (c := c (q a) (q a) - a))).contDiffWithinAt.congr_of_eventuallyEq
  · exact (chart_translate (q a) (mem_c (q a))).filter_mono nhdsWithin_le_nhds
  · simp

lemma q_hasMFDeriv (a : E) :
    HasMFDerivAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) (q : E → W.{u}) a (ContinuousLinearMap.id ℝ E) := by
  refine ⟨q_local.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps,
    Function.comp_def, chart_eq]
  have h := (hasFDerivAt_id (𝕜 := ℝ) a).add_const (c (q.{u} a) (q a) - a)
  exact (h.congr_of_eventuallyEq (chart_translate (q a) (mem_c (q a)))).hasFDerivWithinAt

lemma q_deriv (a : E) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (q : E → W.{u}) a = ContinuousLinearMap.id ℝ E :=
  (q_hasMFDeriv a).mfderiv

def om : E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := v 0 0 * v 1 1 - v 0 1 * v 1 0
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update, PiLp.add_apply] <;> ring
  map_update_smul' v i t x := by
    fin_cases i <;> simp [Function.update, PiLp.smul_apply] <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  cont := by
    apply Continuous.sub <;> apply Continuous.mul
    all_goals exact (EuclideanSpace.proj (𝕜 := ℝ) (_ : Fin 2)).continuous.comp (continuous_apply (_ : Fin 2))

lemma om_eval (v w : E) : om ![v,w] = v 0 * w 1 - v 1 * w 0 := rfl

def symp : Form W.{u} 2 := fun _ => om

lemma symp_ok : IsSymplectic (symp : Form W.{u} 2) := by
  constructor
  · intro p
    have h : chartForm symp p = fun _ => om := by
      funext a
      change om.compContinuousLinearMap
        (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) ((c p).symm : E → W.{u}) a : E →L[ℝ] E) = om
      have he : ((c p).symm : E → W.{u}) = q := c_symm p
      have hd : (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) ((c p).symm : E → W.{u}) a : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E := by
        let D : (E → W.{u}) → (E →L[ℝ] E) :=
          fun f => mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) f a
        change D _ = _
        rw [he]
        exact q_deriv.{u} a
      rw [hd]
      ext v
      rfl
    rw [h]
    exact ⟨contDiff_const.contDiffOn, fun a _ => by simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]⟩
  · intro p v h
    have h0 := h (EuclideanSpace.single 1 1)
    have h1 := h (EuclideanSpace.single 0 1)
    simp [symp, om_eval] at h0 h1
    ext i
    fin_cases i <;> simp_all

def jj : E →L[ℝ] E :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (-1)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

lemma jj_zero (v : E) : jj v 0 = -v 1 := by
  simp [jj, PiLp.add_apply, PiLp.smul_apply]
lemma jj_one (v : E) : jj v 1 = v 0 := by
  simp [jj, PiLp.add_apply, PiLp.smul_apply]

lemma trivialization_snd (p : W.{u}) (z : TangentBundle (𝓘(ℝ, E)) W.{u})
    (hz : z.1 ∈ (c p).source) :
    (trivializationAt E (TangentSpace (𝓘(ℝ, E))) p z).2 = z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  simp only [chart_eq, OpenPartialHomeomorph.extend, mfld_simps, Function.comp_def, c_symm]
  let a := c z.1 z.1
  have haq : q a = z.1 := by
    have h := (c z.1).left_inv (mem_c z.1)
    rwa [c_symm] at h
  have hh : q a ∈ (c p).source := haq ▸ hz
  have ht := chart_translate p hh
  have hd := (hasFDerivAt_id (𝕜 := ℝ) a).add_const (c p (q a) - a)
  have he := (hd.congr_of_eventuallyEq ht).fderiv
  simp [he, a, Function.id_def]
  rfl

lemma fiber_smooth :
    ContMDiff ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (𝓘(ℝ, E)) ∞
      (fun z : TangentBundle (𝓘(ℝ, E)) W.{u} => (z.2 : E)) := by
  intro z
  have h := (contMDiffAt_extChartAt (I := (𝓘(ℝ, E)).prod (𝓘(ℝ, E))) (n := ∞) (x := z))
  have h' := (contDiff_snd (𝕜 := ℝ) (E := E) (F := E) (n := ∞)).contMDiff.contMDiffAt.comp z h
  apply h'.congr_of_eventuallyEq
  have hmem : ∀ᶠ y : TangentBundle (𝓘(ℝ, E)) W.{u} in 𝓝 z, y.1 ∈ (c z.1).source :=
    (FiberBundle.continuous_proj E (TangentSpace (𝓘(ℝ, E)))).continuousAt ((c z.1).open_source.mem_nhds (mem_c z.1))
  filter_upwards [hmem] with y hy
  change y.2 = ((chartAt (ModelProd E E) z) y).2
  rw [TangentBundle.chartAt]
  exact (trivialization_snd z.1 y hy).symm

lemma compat_smooth :
    ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))))
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))) ∞
      (fun a : ℝ × TangentBundle (𝓘(ℝ, E)) W.{u} =>
        (⟨a.2.proj, jj a.2.2⟩ : TangentBundle (𝓘(ℝ, E)) W)) := by
  intro a
  rw [Bundle.contMDiffAt_totalSpace]
  have hproj : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))))
      (𝓘(ℝ, E)) ∞ (fun b : ℝ × TangentBundle (𝓘(ℝ, E)) W.{u} => b.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace (𝓘(ℝ, E)) : W.{u} → Type)).comp contMDiff_snd
  refine ⟨hproj.contMDiffAt, ?_⟩
  have hf : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, E))))
      (𝓘(ℝ, E)) ∞ (fun b : ℝ × TangentBundle (𝓘(ℝ, E)) W.{u} => jj b.2.2) :=
    jj.contDiff.contMDiff.comp (fiber_smooth.comp contMDiff_snd)
  apply hf.contMDiffAt.congr_of_eventuallyEq
  have hmem : ∀ᶠ b : ℝ × TangentBundle (𝓘(ℝ, E)) W.{u} in 𝓝 a, b.2.proj ∈ (c a.2.proj).source :=
    hproj.continuous.continuousAt ((c a.2.proj).open_source.mem_nhds (mem_c a.2.proj))
  filter_upwards [hmem] with b hb
  exact trivialization_snd a.2.proj ⟨b.2.proj, jj b.2.2⟩ hb

lemma compatible : IsCompatible (symp : Form W.{u} 2) (fun _ _ => jj) := by
  refine ⟨compat_smooth, ?_⟩
  intro s p
  refine ⟨?_, ?_, ?_⟩
  · intro v
    ext i
    fin_cases i <;> simp [jj_zero, jj_one, PiLp.neg_apply]
  · intro v w
    change om ![jj v, jj w] = om ![v,w]
    simp [om_eval, jj_zero, jj_one]
    ring
  · intro v hv
    change 0 < om ![v, jj v]
    rw [om_eval, jj_zero, jj_one]
    have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp_all
    rcases hn with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0)]

abbrev P := ℝ × ℝ

lemma lifted_smooth {f : P → W.{u}} (hf : ContMDiff (𝓘(ℝ, P)) (𝓘(ℝ, E)) ∞ f)
    (g : C(P,E)) (hg : q ∘ g = f) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro a
  let p := f a
  have hc : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (c p) p :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((c p).open_source.mem_nhds (mem_c p))
  have hcf := (hc.comp a (hf a)).contDiffAt
  have hnear : ∀ᶠ b in 𝓝 a, f b ∈ (c p).source :=
    hf.continuous.continuousAt ((c p).open_source.mem_nhds (mem_c p))
  have ht : (g : P → E) =ᶠ[𝓝 a] fun b => c p (f b) + (g a - c p (f a)) := by
    refine local_translate g.continuous.continuousAt hcf.continuousAt ?_
    filter_upwards [hnear] with b hb
    have hq : q (g b) = f b := congrFun hg b
    have hq' := (c p).left_inv hb
    rw [c_symm] at hq'
    exact congrArg ULift.down (hq.trans hq'.symm)
  exact (hcf.add contDiffAt_const).congr_of_eventuallyEq ht

lemma integral_det_zero (g : P → E) (hg : ContDiff ℝ ∞ g) (R : ℝ)
    (hz : ∀ a, R < ‖a‖ → fderiv ℝ g a = 0) :
    (∫ a : P, om ![fderiv ℝ g a (1,0), fderiv ℝ g a (0,1)]) = 0 := by
  let l : P → ℝ := fun a => g a 0
  let r : P → ℝ := fun a => g a 1
  have hl : ContDiff ℝ ∞ l := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hg
  have hr : ContDiff ℝ ∞ r := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hg
  have hld (a v : P) : fderiv ℝ l a v = fderiv ℝ g a v 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp a
      ((hg.differentiable (by simp)) a).hasFDerivAt
    exact congrArg (fun L : P →L[ℝ] ℝ => L v) h.fderiv
  have hrd (a v : P) : fderiv ℝ r a v = fderiv ℝ g a v 1 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp a
      ((hg.differentiable (by simp)) a).hasFDerivAt
    exact congrArg (fun L : P →L[ℝ] ℝ => L v) h.fderiv
  let A : P → ℝ := fun a => l a * fderiv ℝ r a (0,1)
  let B : P → ℝ := fun a => -(l a * fderiv ℝ r a (1,0))
  have hrdiff : ContDiff ℝ ∞ (fderiv ℝ r) := hr.fderiv_right (by simp)
  have hA : ContDiff ℝ ∞ A := hl.mul (hrdiff.clm_apply contDiff_const)
  have hB : ContDiff ℝ ∞ B := (hl.mul (hrdiff.clm_apply contDiff_const)).neg
  have heq (a : P) : fderiv ℝ A a (1,0) + fderiv ℝ B a (0,1) =
      om ![fderiv ℝ g a (1,0), fderiv ℝ g a (0,1)] := by
    have h1 (v : P) := ((hrdiff.differentiable (by simp)) a).hasFDerivAt.clm_apply
      (hasFDerivAt_const v a)
    have h2 := ((hl.differentiable (by simp)) a).hasFDerivAt.mul (h1 (0,1))
    have h3 := (((hl.differentiable (by simp)) a).hasFDerivAt.mul (h1 (1,0))).neg
    change fderiv ℝ A a (1,0) + fderiv ℝ B a (0,1) = _
    have h2' : HasFDerivAt A _ a := h2
    have h3' : HasFDerivAt B _ a := h3
    rw [h2'.fderiv, h3'.fderiv]
    simp only [add_apply, smul_apply,
      smul_eq_mul, neg_apply, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply]
    rw [(hr.contDiffAt (x := a)).isSymmSndFDerivAt (by simpa using (ENat.LEInfty.out (m := 2))) |>.eq (1,0) (0,1)]
    rw [om_eval, ← hld, ← hrd, ← hld, ← hrd]
    ring
  let M := max R 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : R < M := by dsimp [M]; linarith [le_max_left R 0]
  let a₀ : P := (-M,-M)
  let b₀ : P := (M,M)
  have hab : a₀ ≤ b₀ := by change -M ≤ M ∧ -M ≤ M; constructor <;> linarith
  have hbound (a : P) (ha : a ∉ Icc a₀ b₀) : R < ‖a‖ := by
    by_contra! h
    apply ha
    have hx : |a.1| ≤ R := (le_max_left _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h)
    have hy : |a.2| ≤ R := (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h)
    rw [abs_le] at hx hy
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le A B
    (fderiv ℝ A) (fderiv ℝ B) a₀ b₀ hab hA.continuous.continuousOn hB.continuous.continuousOn
    (fun a _ => ((hA.differentiable (by simp)) a).hasFDerivAt)
    (fun a _ => ((hB.differentiable (by simp)) a).hasFDerivAt)
    (((hA.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hB.continuous_fderiv (by simp)).clm_apply continuous_const)).integrableOn_Icc
  have hzero (a : P) (ha : R < ‖a‖) : A a = 0 ∧ B a = 0 := by
    simp [A, B, hrd, hz a ha]
  have hA1 : (fun y => A (M,y)) = fun _ => 0 := by
    funext y
    exact (hzero (M,y) (hMR.trans_le (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hM]))).1
  have hA2 : (fun y => A (-M,y)) = fun _ => 0 := by
    funext y
    exact (hzero (-M,y) (hMR.trans_le (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hM]))).1
  have hB1 : (fun y => B (y,M)) = fun _ => 0 := by
    funext y
    exact (hzero (y,M) (hMR.trans_le (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hM]))).2
  have hB2 : (fun y => B (y,-M)) = fun _ => 0 := by
    funext y
    exact (hzero (y,-M) (hMR.trans_le (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hM]))).2
  change (∫ a in Icc a₀ b₀, fderiv ℝ A a (1,0) + fderiv ℝ B a (0,1)) =
    (((∫ x in -M..M, B (x,M)) - ∫ x in -M..M, B (x,-M)) + ∫ y in -M..M, A (M,y)) -
      ∫ y in -M..M, A (-M,y) at hdiv
  simp only [hA1, hA2, hB1, hB2, intervalIntegral.integral_zero, sub_zero, add_zero] at hdiv
  simp only [heq] at hdiv
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a₀ b₀)
    (fun a ha => by simp [hz a (hbound a ha), om_eval])]
  exact hdiv

lemma aspherical : IsSymplecticallyAspherical (symp : Form W.{u} 2) := by
  intro f hf hfconst
  obtain ⟨R,p,hR⟩ := hfconst
  obtain ⟨e,he⟩ := q_surj (f (0,0))
  obtain ⟨g,⟨_,hg⟩,_⟩ := q_cover.existsUnique_continuousMap_lifts
    (⟨f,hf.continuous⟩ : C(P,W.{u})) (0,0) e he
  have hg' : q ∘ g = f := hg
  have hs := lifted_smooth hf g hg'
  have hd (a : P) :
      (mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) f a : P →L[ℝ] E) = fderiv ℝ g a := by
    have h := mfderiv_comp a (q_smooth.mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp))
    let D : (P → W.{u}) → (P →L[ℝ] E) := fun f => mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) f a
    have h' : D (q ∘ g) = _ := h
    rw [hg'] at h'
    simp only [q_deriv, mfderiv_eq_fderiv] at h'
    change D f = _
    refine h'.trans ?_
    rfl
  have hz (a : P) (ha : R < ‖a‖) : fderiv ℝ g a = 0 := by
    have hnear : ∀ᶠ b in 𝓝 a, R < ‖b‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds ha
    have ht : (g : P → E) =ᶠ[𝓝 a] fun _ => g a := by
      have h := local_translate g.continuous.continuousAt
        (continuousAt_const (y := g a)) (x := a) (by
          filter_upwards [hnear] with b hb
          have hq : q (g b) = q (g a) := (congrFun hg' b).trans
            ((hR b hb.le).trans ((hR a ha.le).symm.trans (congrFun hg' a).symm))
          exact congrArg ULift.down hq)
      simpa using h
    rw [ht.fderiv_eq]
    simp
  change (∫ a : P, om ![(mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) f a) (1,0),
    (mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) f a) (0,1)]) = 0
  simp only [hd]
  exact integral_det_zero g hs R hz


def bb : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def b (s : ℝ) : ℝ := bb s / 8

lemma b_smooth : ContDiff ℝ ∞ b := bb.contDiff.div_const 8

lemma b_der_smooth : ContDiff ℝ ∞ (deriv b) := b_smooth.deriv'

lemma b_zero {s : ℝ} (hs : 2 ≤ |s|) : b s = 0 := by
  have hz : bb s = 0 := bb.zero_of_le_dist (by simpa [bb, Real.dist_eq] using hs)
  simp [b, hz]

lemma b_at_zero : b 0 = 1 / 8 := by
  have hh : bb 0 = 1 := bb.one_of_mem_closedBall (by simp [bb])
  simp [b, hh]

lemma b_der_zero {s : ℝ} (hs : 2 < |s|) : deriv b s = 0 := by
  have he : b =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with t ht
    exact b_zero ht.le
  rw [he.deriv_eq]
  simp

def e0 : E := EuclideanSpace.single 0 1

def path (s : ℝ) : E := b s • e0

lemma path_zero {s : ℝ} (hs : 2 ≤ |s|) : path s = 0 := by simp [path, b_zero hs]

lemma path0 (s : ℝ) : path s 0 = b s := by simp [path, e0, PiLp.smul_apply]

lemma path1 (s : ℝ) : path s 1 = 0 := by simp [path, e0, PiLp.smul_apply]

def hp (s r : ℝ) : ℝ := -(deriv b s) * Real.sin (2 * Real.pi * (r - b s)) / (2 * Real.pi)

lemma hp_periodic (s : ℝ) : Function.Periodic (hp s) 1 := by
  intro r
  unfold hp
  rw [show 2 * Real.pi * (r + 1 - b s) = 2 * Real.pi * (r - b s) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

def HS (s : ℝ) (p : W.{u}) (_ : ℝ) : ℝ := (hp_periodic s).lift (p.down 0)

lemma HS_q (s : ℝ) (y : E) (t : ℝ) : HS s (q.{u} y) t = hp s (y 0) := rfl

lemma hp_smooth : ContDiff ℝ ∞ (fun a : ℝ × E => hp a.1 (a.2 0)) := by
  unfold hp
  have h1 : ContDiff ℝ ∞ (fun a : ℝ × E => a.2 0 - b a.1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).sub
      (b_smooth.comp contDiff_fst)
  exact (((b_der_smooth.comp contDiff_fst).neg.mul
    (Real.contDiff_sin.comp (contDiff_const.mul h1))).div_const _)

lemma HS_smooth : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
        (fun a : ℝ × (W.{u} × ℝ) => HS a.1 a.2.1 a.2.2) := by
  intro a
  let p := a.2.1
  have hc : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (c p) p :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((c p).open_source.mem_nhds (mem_c p))
  have hpr : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, E)) ∞
      (fun a : ℝ × (W.{u} × ℝ) => a.2.1) a := contMDiffAt_fst.comp a contMDiffAt_snd
  have hpair : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ × E)) ∞
      (fun a : ℝ × (W.{u} × ℝ) => (a.1,c p a.2.1)) a :=
    contMDiffAt_fst.prodMk_space (hc.comp a hpr)
  apply (hp_smooth.contMDiff.contMDiffAt.comp a hpair).congr_of_eventuallyEq
  have hmem : ∀ᶠ b : ℝ × (W.{u} × ℝ) in 𝓝 a, b.2.1 ∈ (c p).source :=
    hpr.continuousAt ((c p).open_source.mem_nhds (mem_c p))
  filter_upwards [hmem] with a' ha'
  have hh := (c p).left_inv ha'
  rw [c_symm] at hh
  change HS a'.1 a'.2.1 a'.2.2 = hp a'.1 (c p a'.2.1 0)
  exact (congrArg (fun p => HS a'.1 p a'.2.2) hh.symm).trans (HS_q _ _ _)

lemma HS_p_smooth (s t : ℝ) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun p : W.{u} => HS s p t) := by
  have h : ContMDiff (𝓘(ℝ, E)) ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))) ∞
      (fun p : W.{u} => (s, (p,t))) := contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
  exact HS_smooth.comp h

lemma hp_deriv (s : ℝ) :
    HasFDerivAt (fun y : E => hp s (y 0))
      (-(deriv b s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (path s) := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * Real.pi * (r - b s)) (2 * Real.pi) (b s) := by
    simpa only [id, mul_one] using ((hasDerivAt_id (b s)).sub_const (b s)).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (hp s) (-(deriv b s)) (b s) := by
    have h := ((h1.sin.const_mul (-(deriv b s))).div_const (2 * Real.pi))
    have he : -(deriv b s) * (Real.cos (2 * Real.pi * (b s - b s)) * (2 * Real.pi)) /
        (2 * Real.pi) = -(deriv b s) := by
      rw [sub_self, mul_zero, Real.cos_zero, one_mul, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    rw [he] at h
    exact h
  rw [← path0 s] at h2
  have h3 := h2.hasFDerivAt.comp (path s) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (-(deriv b s))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
      -(deriv b s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    ext v
    simp [mul_comm]
  rw [he] at h3
  exact h3

lemma HS_deriv (s t : ℝ) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (fun p : W.{u} => HS s p t) (q (path s)) : E →L[ℝ] ℝ)
      = -(deriv b s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  have hm := mfderiv_comp (path s) ((HS_p_smooth.{u} s t).mdifferentiableAt (by simp))
    (q_smooth.{u}.mdifferentiableAt (by simp))
  have hl : (fun p : W.{u} => HS s p t) ∘ q = fun y : E => hp s (y 0) := rfl
  rw [hl, mfderiv_eq_fderiv, (hp_deriv s).fderiv, q_deriv] at hm
  exact hm.symm

def sol (a : P) : W.{u} := q (path a.1)

lemma path_smooth : ContDiff ℝ ∞ path := b_smooth.smul contDiff_const

lemma sol_smooth : ContMDiff (𝓘(ℝ, P)) (𝓘(ℝ, E)) ∞ (sol : P → W.{u}) :=
  q_smooth.comp (path_smooth.comp contDiff_fst).contMDiff

lemma sol_deriv (s t : ℝ) :
    (mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) (sol : P → W.{u}) (s,t) : P →L[ℝ] E) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv b s • e0)) := by
  have hh := (((b_smooth.differentiable (by simp)) s).hasDerivAt.smul_const e0).hasFDerivAt
  have hd := hh.comp (s,t) (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,t)))
  have hmd := (q_hasMFDeriv.{u} (path s)).comp (s,t) hd.hasMFDerivAt
  have hmd' : HasMFDerivAt (𝓘(ℝ, P)) (𝓘(ℝ, E)) (sol : P → W.{u}) (s,t)
    ((ContinuousLinearMap.id ℝ E).comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv b s • e0)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ))) := hmd
  have he : (ContinuousLinearMap.id ℝ E).comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv b s • e0)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) =
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv b s • e0)) := by
    apply ContinuousLinearMap.ext
    intro a
    rfl
  exact hmd'.mfderiv.trans he

lemma loop_lim {A : Type*} {l : Filter A} {f : A → ℝ → W.{u}} {p : W.{u}}
    (hf : ∀ᶠ a in l, f a = fun _ => p) : SmoothLoopLimit (d := 2) l f (fun _ => p) := by
  intro t
  refine ⟨1, by norm_num, ?_, ?_, ?_⟩
  · intro r hr
    exact mem_chart_source _ p
  · filter_upwards [hf] with a ha
    rw [ha]
    intro r hr
    exact mem_chart_source _ p
  · intro k V hV
    filter_upwards [hf] with a ha r hr
    rw [ha]
    exact refl_mem_uniformity hV

lemma orbit (p : W.{u}) : IsHamiltonianOrbit (symp : Form W.{u} 2) (fun _ _ => 0) (fun _ => p) := by
  refine ⟨fun _ => rfl, contMDiff_const, ?_⟩
  intro t v
  rw [mfderiv_const, mfderiv_const]
  change om ![(0 : ℝ →L[ℝ] E) 1,v] = -((0 : E →L[ℝ] ℝ) v)
  simp [om_eval]

lemma solution_prop : IsContinuationSolution (symp : Form W.{u} 2) HS (fun _ _ => jj)
    (fun _ => q 0) sol := by
  refine ⟨sol_smooth, fun s t => rfl, ?_, ?_, ?_⟩
  · intro s t v
    let D : P →L[ℝ] E := mfderiv (𝓘(ℝ, P)) (𝓘(ℝ, E)) (sol : P → W.{u}) (s,t)
    let G : E →L[ℝ] ℝ := mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) (fun p : W.{u} => HS s p t) (q (path s))
    change om ![D (1,0) + jj (D (0,1)), jj v] + G v = 0
    have hd : D = _ := sol_deriv.{u} s t
    have hg : G = _ := HS_deriv.{u} s t
    rw [hd, hg]
    simp [om_eval, jj_one, jj_zero, e0, PiLp.smul_apply]
  · apply loop_lim
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with s hs
    funext t
    have habs : 2 ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
    simp [sol, path_zero habs]
  · apply loop_lim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    funext t
    have habs : 2 ≤ |s| := hs.trans (le_abs_self s)
    simp [sol, path_zero habs]

lemma z_ne_x : (fun _ : ℝ => q.{u} (path 0)) ≠ (fun _ => q 0) := by
  intro he
  have hh : (path 0 0 : UnitAddCircle) = 0 := congrFun (congrArg ULift.down (congrFun he 0)) 0
  rw [path0, b_at_zero] at hh
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
  simp only [zsmul_eq_mul, mul_one] at hk
  have h1 : (0 : ℝ) < k := by linarith
  have h2 : (k : ℝ) < 1 := by linarith
  exact (by omega : ¬ (0 < k ∧ k < 1)) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end

end OMA.Aux_mo_62852

open OMA.Aux_mo_62852
open Filter Set MeasureTheory Topology
open scoped Manifold ContDiff

universe u

theorem OMA.Aux_mo_62852.result : type_of% @OMA.S_mo_62852.main.{u} := by
  refine ⟨2, W.{u}, inferInstance, charts.{u}, torusSmooth.{u}, ?_, ?_, ?_, ?_⟩
  · exact (Homeomorph.ulift.{u,0} : W.{u} ≃ₜ T).symm.compactSpace
  · exact (Homeomorph.ulift.{u,0} : W.{u} ≃ₜ T).symm.t2Space
  · exact (Homeomorph.ulift.{u,0} : W.{u} ≃ₜ T).secondCountableTopology
  · refine ⟨symp, fun _ _ => 0, fun _ => jj, HS, fun _ _ => jj,
      fun _ => q 0, fun _ => q (path 0), fun _ => sol, fun _ => 0,
      symp_ok, aspherical, compatible, HS_smooth, ?_, ?_, orbit _, orbit _, z_ne_x,
      fun _ => solution_prop, ?_, ?_⟩
    · intro s p t
      rfl
    · refine ⟨3, ?_⟩
      intro s hs
      refine ⟨?_, rfl⟩
      funext p t
      obtain ⟨y, rfl⟩ := q_surj p
      rw [HS_q, hp, b_der_zero (by linarith)]
      simp
    · exact ⟨0, fun _ => by simp⟩
    · exact loop_lim (Filter.Eventually.of_forall fun n => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_62852.main := by
  exact OMA.Aux_mo_62852.result
