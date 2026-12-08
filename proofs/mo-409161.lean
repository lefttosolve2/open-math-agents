import OMAStatements.S_mo_409161

open scoped ContDiff Matrix.Norms.Elementwise Topology
open OMA.S_mo_409161
open Set MeasureTheory Filter

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private def mat : M := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
private abbrev X (x : V) : V := mat.mulVec x

private theorem mat_det : mat.det ≠ 0 := by
  rw [Matrix.det_fin_three]
  change (0 : ℝ) * 0 * 1 - 0 * 0 * 0 - (-1) * 1 * 1 + (-1) * 0 * 0 + 0 * 1 * 0 - 0 * 0 * 0 ≠ 0
  norm_num

private theorem xpos (x : V) (hx : x ∈ punctured 3) : X x ≠ 0 := by
  intro h
  exact hx ((Matrix.mulVec_injective_of_det_ne_zero mat_det) (h.trans (Matrix.mulVec_zero _).symm))

private theorem gpos (u : V) (g : M) (h : g.PosDef) (hu : u ≠ 0) : 0 < dotProduct u (g.mulVec u) := by
  simpa only [star_trivial] using h.dotProduct_mulVec_pos hu

private theorem gsym (g : M) (h : g.PosDef) (u v : V) : dotProduct u (g.mulVec v) = dotProduct v (g.mulVec u) := by
  have hs : g.transpose = g := by
    ext i j
    have e := congrArg (fun a : M => a i j) h.1.eq
    simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.transpose_apply] using e
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]

private noncomputable def db : V →L[ℝ] V →L[ℝ] ℝ := (dotProductBilin ℝ ℝ).toContinuousBilinearMap
private noncomputable def mb : M →L[ℝ] V →L[ℝ] V := (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap
private noncomputable def xc : V →L[ℝ] V := mb mat

private noncomputable def P (g : V → M) (x : V) := (g x).mulVec (X x)
private noncomputable def Q (g : V → M) (x : V) := dotProduct (X x) (P g x)
private noncomputable def B (g : V → M) (x : V) : V := (Real.sqrt (Q g x))⁻¹ • P g x

private theorem pn : IsOpen (punctured 3) := isClosed_singleton.isOpen_compl

private theorem alg (a b c d e s : ℝ) (hs : s ≠ 0) (h : a - d / 2 = c * e) :
    s⁻¹ * a + (-(s ^ 2)⁻¹ * (c * s)) * e =
      s⁻¹ * (b + d) + (-(s ^ 2)⁻¹ * ((2 * b + d) / (2 * s))) * s ^ 2 := by
  rw [show a = d / 2 + c * e by linarith]
  field_simp
  ring

-- Normalize the metric dual of the velocity by its speed.
private theorem forms (g : V → M) (hg : ContDiffOn ℝ ∞ g (punctured 3))
    (hp : ∀ x ∈ punctured 3, (g x).PosDef)
    (he : ∀ x ∈ punctured 3, ∃ c : ℝ, ∀ w : V,
      dotProduct w ((g x).mulVec (X (X x))) +
      dotProduct w (((fderivWithin ℝ g (punctured 3) x) (X x)).mulVec (X x)) -
      dotProduct (X x) (((fderivWithin ℝ g (punctured 3) x) w).mulVec (X x)) / 2 =
        c * dotProduct w (P g x)) :
    (∀ x ∈ punctured 3, DifferentiableAt ℝ (B g) x) ∧
    (∀ x ∈ punctured 3, 0 < dotProduct (X x) (B g x)) ∧
    (∀ x ∈ punctured 3, ∀ w : V, dotProduct w (fderiv ℝ (B g) x (X x)) =
        dotProduct (X x) (fderiv ℝ (B g) x w)) := by
  have hq (x) (hx : x ∈ punctured 3) : 0 < Q g x := gpos _ _ (hp x hx) (xpos x hx)
  have hder (x) (hx : x ∈ punctured 3) :
      DifferentiableAt ℝ (B g) x ∧ ∀ w : V, dotProduct w (fderiv ℝ (B g) x (X x)) =
        dotProduct (X x) (fderiv ℝ (B g) x w) := by
    let D := fderivWithin ℝ g (punctured 3) x
    have hd : HasFDerivAt g D x := ((hg.differentiableOn (by simp) x hx).hasFDerivWithinAt).hasFDerivAt (pn.mem_nhds hx)
    have hX : HasFDerivAt X xc x := xc.hasFDerivAt
    have hP := mb.hasFDerivAt_of_bilinear hd hX
    let DP := (mb.precompR V (g x)) xc + (mb.precompL V D) (X x)
    change HasFDerivAt (P g) DP x at hP
    have ep (w : V) : DP w = (g x).mulVec (X w) + (D w).mulVec (X x) := rfl
    have hQ := db.hasFDerivAt_of_bilinear hX hP
    let DQ := (db.precompR V (X x)) DP + (db.precompL V xc) (P g x)
    change HasFDerivAt (Q g) DQ x at hQ
    have eq (w : V) : DQ w = dotProduct (X x) (DP w) + dotProduct (X w) (P g x) := rfl
    let s := Real.sqrt (Q g x)
    have hs : 0 < s := Real.sqrt_pos.2 (hq x hx)
    have hss : s ^ 2 = Q g x := Real.sq_sqrt (hq x hx).le
    have hS := (Real.hasDerivAt_sqrt (ne_of_gt (hq x hx))).comp_hasFDerivAt x hQ
    let DS : V →L[ℝ] ℝ := (1 / (2 * s)) • DQ
    change HasFDerivAt (fun y => Real.sqrt (Q g y)) DS x at hS
    have es (w : V) : DS w = DQ w / (2 * s) := by
      change (1 / (2 * s)) * DQ w = _
      ring
    have hInv := (hasDerivAt_inv (ne_of_gt hs)).comp_hasFDerivAt x hS
    let DI : V →L[ℝ] ℝ := (-(s ^ 2)⁻¹) • DS
    change HasFDerivAt (fun y => (Real.sqrt (Q g y))⁻¹) DI x at hInv
    have ei (w : V) : DI w = -(s ^ 2)⁻¹ * DS w := rfl
    have hB := hInv.smul hP
    change HasFDerivAt (B g) _ x at hB
    refine ⟨hB.differentiableAt, fun w => ?_⟩
    obtain ⟨c, hc⟩ := he x hx
    have epV (w : V) : dotProduct w (DP (X x)) -
        dotProduct (X x) ((D w).mulVec (X x)) / 2 = c * dotProduct w (P g x) := by
      rw [ep, dotProduct_add]
      exact hc w
    have esym (w : V) : dotProduct (X x) (DP w) = dotProduct (X w) (P g x) +
        dotProduct (X x) ((D w).mulVec (X x)) := by
      rw [ep, dotProduct_add, gsym (g x) (hp x hx) (X x) (X w)]
      rfl
    have eqW (w : V) : DQ w = 2 * dotProduct (X w) (P g x) +
        dotProduct (X x) ((D w).mulVec (X x)) := by
      rw [eq, esym]
      ring
    have eqV : DQ (X x) = 2 * c * Q g x := by
      have e := epV (X x)
      rw [esym] at e
      rw [eqW]
      change _ = 2 * c * dotProduct (X x) (P g x)
      linarith
    have esV : DS (X x) = c * s := by
      rw [es, eqV, ← hss]
      field_simp
    rw [hB.fderiv]
    change dotProduct w (s⁻¹ • DP (X x) + DI (X x) • P g x) =
      dotProduct (X x) (s⁻¹ • DP w + DI w • P g x)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ei, esV]
    rw [es, eqW, esym]
    change _ = _ + _ * Q g x
    rw [← hss]
    exact alg _ _ _ _ _ _ hs.ne' (epV w)
  refine ⟨fun x hx => (hder x hx).1, ?_, fun x hx => (hder x hx).2⟩
  intro x hx
  change 0 < dotProduct (X x) ((Real.sqrt (Q g x))⁻¹ • P g x)
  rw [dotProduct_smul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hq x hx))) (hq x hx)

private noncomputable def R (t : ℝ) : V := ![Real.cos t, Real.sin t, 0]
private noncomputable def T (t : ℝ) : V := ![-Real.sin t, Real.cos t, 0]
private def Z : V := ![0, 0, 1]
private noncomputable def path (r z t : ℝ) : V := r • R t + z • Z

private theorem derivR (t : ℝ) : HasDerivAt R (T t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

private theorem derivT (t : ℝ) : HasDerivAt T (-R t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin t).neg
  · exact Real.hasDerivAt_cos t
  · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(0 : ℝ)) t
    rw [neg_zero]
    exact hasDerivAt_const t (0 : ℝ)

private theorem path_mem (r z t : ℝ) (h : r ≠ 0 ∨ z ≠ 0) : path r z t ∈ punctured 3 := by
  intro he
  have h0 : r * Real.cos t = 0 := by
    have e := congrFun he (0 : Fin 3)
    change r * Real.cos t + z * 0 = 0 at e
    simpa using e
  have h1 : r * Real.sin t = 0 := by
    have e := congrFun he (1 : Fin 3)
    change r * Real.sin t + z * 0 = 0 at e
    simpa using e
  have h2 : z = 0 := by
    have e := congrFun he (2 : Fin 3)
    change r * 0 + z * 1 = 0 at e
    simpa using e
  rcases h with hr | hz
  · have hcos := (mul_eq_zero.mp h0).resolve_left hr
    have hsin := (mul_eq_zero.mp h1).resolve_left hr
    have e := Real.sin_sq_add_cos_sq t
    simp [hsin, hcos] at e
  · exact hz h2

private theorem xpath (r z t : ℝ) : X (path r z t) = r • T t + z • Z := by
  ext i
  fin_cases i <;> simp [mat, path, R, T, Z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private noncomputable def period : ℝ := 2 * Real.pi
private theorem period_pos : 0 < period := by unfold period; positivity
private theorem endsR : R period = R 0 := by simp [R, period]
private noncomputable def I (b : V → V) (r z : ℝ) : ℝ := ∫ t in 0..period, dotProduct (r • T t) (b (path r z t))

-- Stokes on an annulus or cylinder, using a rectangle whose seam cancels.
set_option maxHeartbeats 1000000 in
private theorem strip (b : V → V) (hb : ∀ x ∈ punctured 3, DifferentiableAt ℝ b x)
    (ra za dr dz a c : ℝ) (hac : a ≤ c)
    (hn : ∀ u ∈ Icc a c, ra + dr * u ≠ 0 ∨ za + dz * u ≠ 0)
    (hs : ∀ u ∈ Icc a c, ∀ t : ℝ,
      let r := ra + dr * u
      let z := za + dz * u
      let x := path r z t
      let L := fderiv ℝ b x
      dotProduct (r • T t) (L (dr • R t + dz • Z)) =
        dotProduct (dr • R t + dz • Z) (L (r • T t))) :
    I b (ra + dr * c) (za + dz * c) = I b (ra + dr * a) (za + dz * a) := by
  let r (p : ℝ × ℝ) := ra + dr * p.1
  let z (p : ℝ × ℝ) := za + dz * p.1
  let J (p : ℝ × ℝ) := path (r p) (z p) p.2
  let U (p : ℝ × ℝ) : V := r p • T p.2
  let W (p : ℝ × ℝ) : V := dr • R p.2 + dz • Z
  let f (p : ℝ × ℝ) := dotProduct (U p) (b (J p))
  let g (p : ℝ × ℝ) := -dotProduct (W p) (b (J p))
  let Df (p : ℝ × ℝ) := fderiv ℝ f p
  let Dg (p : ℝ × ℝ) := fderiv ℝ g p
  let Lf := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Ls := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hr (p : ℝ × ℝ) : HasFDerivAt r (dr • Lf) p := (Lf.hasFDerivAt.const_mul dr).const_add ra
  have hz (p : ℝ × ℝ) : HasFDerivAt z (dz • Lf) p := (Lf.hasFDerivAt.const_mul dz).const_add za
  have hR (p : ℝ × ℝ) := (derivR p.2).hasFDerivAt.comp p Ls.hasFDerivAt
  have hT (p : ℝ × ℝ) := (derivT p.2).hasFDerivAt.comp p Ls.hasFDerivAt
  have hJ (p : ℝ × ℝ) := ((hr p).smul (hR p)).add ((hz p).smul (hasFDerivAt_const (c := Z) p))
  have hU (p : ℝ × ℝ) := (hr p).smul (hT p)
  have hW (p : ℝ × ℝ) := ((hR p).const_smul dr).add_const (dz • Z)
  have hf (p : ℝ × ℝ) (hp : p.1 ∈ Icc a c) : HasFDerivAt f (Df p) p := by
    have h := hb (J p) (path_mem _ _ _ (hn _ hp))
    exact (db.hasFDerivAt_of_bilinear (hU p) (h.hasFDerivAt.comp p (hJ p))).differentiableAt.hasFDerivAt
  have hg (p : ℝ × ℝ) (hp : p.1 ∈ Icc a c) : HasFDerivAt g (Dg p) p := by
    have h := hb (J p) (path_mem _ _ _ (hn _ hp))
    exact (db.hasFDerivAt_of_bilinear (hW p) (h.hasFDerivAt.comp p (hJ p))).neg.differentiableAt.hasFDerivAt
  have hzero (p : ℝ × ℝ) (hp : p.1 ∈ Icc a c) : Df p (1, 0) + Dg p (0, 1) = 0 := by
    have h := hb (J p) (path_mem _ _ _ (hn _ hp))
    have ef := (db.hasFDerivAt_of_bilinear (hU p) (h.hasFDerivAt.comp p (hJ p))).fderiv
    have eg := (db.hasFDerivAt_of_bilinear (hW p) (h.hasFDerivAt.comp p (hJ p))).neg.fderiv
    change fderiv ℝ f p _ + fderiv ℝ g p _ = _
    change fderiv ℝ f p = _ at ef
    change fderiv ℝ g p = _ at eg
    rw [ef, eg]
    have f10 : Lf (1, 0) = 1 := rfl
    have f01 : Lf (0, 1) = 0 := rfl
    have s10 : Ls (1, 0) = 0 := rfl
    have s01 : Ls (0, 1) = 1 := rfl
    simp only [add_apply, neg_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, f10, f01, s10, s01,
      smul_eq_mul, mul_zero, mul_one, zero_smul, one_smul, smul_zero, zero_add, add_zero]
    have e := hs p.1 hp p.2
    change dotProduct (U p) (fderiv ℝ b (J p) (W p)) = dotProduct (W p) (fderiv ℝ b (J p) (U p)) at e
    change dotProduct (U p) (fderiv ℝ b (J p) (W p)) + dotProduct (dr • T p.2) (b (J p)) +
      -(dotProduct (W p) (fderiv ℝ b (J p) (U p)) + dotProduct (dr • T p.2) (b (J p))) = 0
    rw [e, add_neg_cancel]
  have hle : (a, (0 : ℝ)) ≤ (c, period) := ⟨hac, period_pos.le⟩
  have hInt : IntegrableOn (fun p => Df p (1, 0) + Dg p (0, 1)) (Icc (a, 0) (c, period)) :=
    (integrableOn_zero (μ := volume)).congr_fun (fun p hp => (hzero p ⟨hp.1.1, hp.2.1⟩).symm) measurableSet_Icc
  have e := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g Df Dg (a, 0) (c, period) hle
    (fun p hp => (hf p ⟨hp.1.1, hp.2.1⟩).continuousAt.continuousWithinAt)
    (fun p hp => (hg p ⟨hp.1.1, hp.2.1⟩).continuousAt.continuousWithinAt)
    (fun p hp => hf p ⟨hp.1.1.le, hp.1.2.le⟩) (fun p hp => hg p ⟨hp.1.1.le, hp.1.2.le⟩) hInt
  have ez : (∫ p in Icc (a, 0) (c, period), Df p (1, 0) + Dg p (0, 1)) = 0 := by
    have ep (p : ℝ × ℝ) (hp : p ∈ Icc (a, 0) (c, period)) : Df p (1, 0) + Dg p (0, 1) = (fun _ => (0 : ℝ)) p :=
      hzero p ⟨hp.1.1, hp.2.1⟩
    rw [setIntegral_congr_fun measurableSet_Icc ep]
    simp
  rw [ez] at e
  have eend (u : ℝ) : g (u, period) = g (u, 0) := by
    simp only [g, W, J, path, r, z, endsR]
  simp only [eend, sub_self, zero_add] at e
  change 0 = I b (ra + dr * c) (za + dz * c) - I b (ra + dr * a) (za + dz * a) at e
  linarith

private theorem obstruction (b : V → V) (hb : ∀ x ∈ punctured 3, DifferentiableAt ℝ b x)
    (hp : ∀ x ∈ punctured 3, 0 < dotProduct (X x) (b x))
    (hs : ∀ x ∈ punctured 3, ∀ w : V, dotProduct w (fderiv ℝ b x (X x)) =
        dotProduct (X x) (fderiv ℝ b x w)) : False := by
  have hv (r : ℝ) (hr : 0 < r) : I b r 1 = I b r 0 := by
    have e := strip b hb r 0 0 1 0 1 (by norm_num) (fun u hu => Or.inl (by simpa using hr.ne'))
    simp only [zero_mul, add_zero, one_mul, zero_add, zero_smul, one_smul] at e
    apply e
    intro u hu t
    have h := hs (path r u t) (path_mem _ _ _ (Or.inl hr.ne')) Z
    rw [xpath] at h
    simp only [map_add, map_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h ⊢
    linarith
  have hh (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : I b 1 0 = I b r 0 := by
    have e := strip b hb 0 0 1 0 r 1 hr1 (fun u hu => Or.inl (by simpa using (hr.trans_le hu.1).ne'))
    simp only [one_mul, zero_add, zero_mul, one_smul, zero_smul, add_zero] at e
    apply e
    intro u hu t
    have h := hs (path u 0 t) (path_mem _ _ _ (Or.inl (hr.trans_le hu.1).ne')) (R t)
    rw [xpath, zero_smul, add_zero] at h
    exact h.symm
  have cR : Continuous R := continuous_iff_continuousAt.mpr fun t => (derivR t).continuousAt
  have cT : Continuous T := continuous_iff_continuousAt.mpr fun t => (derivT t).continuousAt
  let J (p : ℝ × ℝ) := path p.1 1 p.2
  have c1 : Continuous J := (continuous_fst.smul (cR.comp continuous_snd)).add continuous_const
  have cb1 : Continuous (fun p : ℝ × ℝ => b (J p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have e : ContinuousAt b (J p) := (hb (J p) (path_mem _ _ _ (Or.inr one_ne_zero))).continuousAt
    exact e.comp (c1.continuousAt : ContinuousAt J p)
  have ci : Continuous (fun r => I b r 1) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 period
    exact db.isBoundedBilinearMap.continuous.comp ((continuous_fst.smul (cT.comp continuous_snd)).prodMk cb1)
  have constI : (fun r => I b r 1) =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] fun _ => I b 1 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr hr1
    exact (hv r hr).trans (hh r hr hr1.le).symm
  have iz : I b 0 1 = I b 1 0 := by
    have hlim : Tendsto (fun r => I b r 1) (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 (I b 0 1)) := ci.continuousAt.continuousWithinAt
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' constI.symm)
  have e0 : I b 0 1 = 0 := by simp [I, zero_dotProduct]
  have hcont : Continuous (fun t => dotProduct ((1 : ℝ) • T t) (b (path 1 0 t))) := by
    have cpath : Continuous (path 1 0) := by
      change Continuous (fun t => (1 : ℝ) • R t + (0 : ℝ) • Z)
      simpa only [one_smul, zero_smul, add_zero] using cR
    have cb : Continuous (fun t => b (path 1 0 t)) := continuous_iff_continuousAt.mpr fun t =>
      (hb (path 1 0 t) (path_mem _ _ _ (Or.inl one_ne_zero))).continuousAt.comp cpath.continuousAt
    simp only [one_smul]
    exact db.isBoundedBilinearMap.continuous.comp (cT.prodMk cb)
  have hi : 0 < I b 1 0 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _) (fun t _ => ?_) period_pos
    have h := hp (path 1 0 t) (path_mem _ _ _ (Or.inl one_ne_zero))
    simpa only [xpath, zero_smul, add_zero] using h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409161.main) := by
  intro H
  obtain ⟨g, hg, hp, he⟩ := H 3 mat (by norm_num) mat_det
  obtain ⟨hb, hpos, hsym⟩ := forms g hg (fun x hx => hp ⟨x, hx⟩) (fun x hx => he ⟨x, hx⟩)
  exact obstruction (B g) hb hpos hsym
