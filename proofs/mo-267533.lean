import OMAStatements.S_mo_267533
import Mathlib

open Set Filter Topology OMA.S_mo_267533

private lemma vertical_inv (G : ℝ × ℝ → ℝ) (x y : ℝ) (h : ContDiff ℝ 1 G)
    (hd : 0 < partialY G x y) :
    ((fderiv ℝ G (x,y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  have hpair := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hv := ((h.differentiable (by decide)).differentiableAt (x := (x,y))).hasFDerivAt.comp_hasDerivAt y hpair
  have he : partialY G x y = fderiv ℝ G (x,y) (0,1) := hv.deriv
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (partialY G x y) hd.ne'), ContinuousLinearMap.ext_ring ?_⟩
  change 1 * partialY G x y = _
  simpa using he

private lemma failure : ∃ F : Parameter → ℝ × ℝ → ℝ,
    (∀ r, ContDiff ℝ 1 (F r) ∧ F r (0,0) = 0 ∧ partialY (F r) 0 0 = 1) ∧ ¬ CommonDomains F := by
  let F : Parameter → ℝ × ℝ → ℝ := fun r p => (1 - p.1 / r.1) * p.2 - p.1
  refine ⟨F, ?_, ?_⟩
  · intro r
    refine ⟨?_, by simp [F], by simp [partialY, F, deriv_id'']⟩
    dsimp [F]
    fun_prop
  · rintro ⟨U,V,hU,_,h0,_,hf⟩
    obtain ⟨a,ha,hb⟩ := Metric.isOpen_iff.1 hU 0 h0
    let t : ℝ := min (a/2) 1
    have ht : 0 < t := lt_min (by linarith) one_pos
    have hta : t < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htU : t ∈ U := hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using hta)
    let r : Parameter := ⟨t, ht.le, min_le_right _ _⟩
    obtain ⟨f,_,_,_,hz⟩ := hf r
    have hh := hz t htU
    simp [F,r,ht.ne'] at hh

theorem OMA.solution : type_of% @OMA.S_mo_267533.main := by
  classical
  refine ⟨failure, ?_⟩
  intro F ε δ m hε hδ hm hF hsmall hder
  have hu : (0:ℝ) ∈ Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hv : (0:ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hδ⟩
  refine ⟨Ioo (-ε) ε,Ioo (-δ) δ,isOpen_Ioo,isOpen_Ioo,hu,hv,?_⟩
  intro r
  let G := F r
  have hc : ContDiff ℝ 1 G := (hF r).1
  have sec (x : ℝ) : ContDiff ℝ 1 (fun y => G (x,y)) := hc.comp (contDiff_const.prodMk contDiff_id)
  have slope (x : ℝ) (hx : x ∈ Ioo (-ε) ε) (a : ℝ) (ha : a ∈ Icc (-δ) δ)
      (b : ℝ) (hb : b ∈ Icc (-δ) δ) (hab : a ≤ b) : m * (b-a) ≤ G (x,b) - G (x,a) := by
    apply (convex_Icc (-δ) δ).mul_sub_le_image_sub_of_le_deriv (f := fun y => G (x,y)) (sec x).continuous.continuousOn ((sec x).differentiable (by decide)).differentiableOn _ a ha b hb hab
    intro y hy
    have hy' : y ∈ Icc (-δ) δ := interior_subset hy
    exact hder r x y (abs_lt.mpr hx) (abs_le.mpr hy')
  have inj (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : InjOn (fun y => G (x,y)) (Icc (-δ) δ) := by
    apply StrictMonoOn.injOn
    intro a ha b hb hab
    have hh := slope x hx a ha b hb hab.le
    dsimp
    nlinarith [mul_pos hm (sub_pos.mpr hab)]
  have roots (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : ∃ y ∈ Ioo (-δ) δ, G (x,y) = 0 := by
    have hle : -δ ≤ δ := by linarith
    have hs := abs_lt.mp (hsmall r x (abs_lt.mpr hx))
    change - (m * δ) < G (x,0) ∧ G (x,0) < m * δ at hs
    have h1 := slope x hx (-δ) ⟨le_rfl,hle⟩ 0 (Ioo_subset_Icc_self hv) hv.1.le
    have h2 := slope x hx 0 (Ioo_subset_Icc_self hv) δ ⟨hle,le_rfl⟩ hv.2.le
    have hL : G (x,-δ) < 0 := by linarith
    have hR : 0 < G (x,δ) := by linarith
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hle (sec x).continuous.continuousOn (show (0:ℝ) ∈ Icc (G (x,-δ)) (G (x,δ)) from ⟨hL.le,hR.le⟩)
    refine ⟨y, ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩,he⟩ <;> rintro rfl <;> linarith
  let f : ℝ → ℝ := fun x => if hx : x ∈ Ioo (-ε) ε then (roots x hx).choose else 0
  have spec (x : ℝ) (hx : x ∈ Ioo (-ε) ε) : f x ∈ Ioo (-δ) δ ∧ G (x,f x) = 0 := by
    simpa only [f,dif_pos hx] using (roots x hx).choose_spec
  refine ⟨f, ?_, fun x hx => (spec x hx).1, ?_, fun x hx => (spec x hx).2⟩
  · intro x hx
    have hy := (spec x hx).1
    have cd := hc.contDiffAt (x := (x,f x))
    have hi := vertical_inv G x (f x) hc (lt_of_lt_of_le hm (hder r x (f x) (abs_lt.mpr hx) (abs_le.mpr (Ioo_subset_Icc_self hy))))
    let g := cd.implicitFunction one_ne_zero hi
    have cg : ContDiffAt ℝ 1 g x := cd.contDiffAt_implicitFunction one_ne_zero hi
    have hgf : g x = f x := cd.implicitFunction_apply_self one_ne_zero hi
    have hgy : ∀ᶠ z in 𝓝 x, g z ∈ Ioo (-δ) δ := cg.continuousAt (isOpen_Ioo.mem_nhds (hgf ▸ hy))
    have hge : ∀ᶠ z in 𝓝 x, G (z,g z) = G (x,f x) := cd.eventually_apply_implicitFunction one_ne_zero hi
    apply ContDiffAt.contDiffWithinAt
    apply cg.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx,hgy,hge] with z hz hgz he
    exact inj z hz (Ioo_subset_Icc_self (spec z hz).1) (Ioo_subset_Icc_self hgz) ((spec z hz).2.trans (he.trans (spec x hx).2).symm)
  · exact inj 0 hu (Ioo_subset_Icc_self (spec 0 hu).1) (Ioo_subset_Icc_self hv) ((spec 0 hu).2.trans (hF r).2.symm)
