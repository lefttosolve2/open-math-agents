import OMAStatements.S_mo_87050
import Mathlib
open OMA.S_mo_87050 Filter Topology
open scoped ContDiff
noncomputable section
private def X (p : P) : P := (p.1,2*p.2+p.1*p.1)
private lemma jx (p : P) : J X p = (p.1,2*p.2) := by
  have a := @hasFDerivAt_fst ℝ _ ℝ _ _ ℝ _ _ (0:P)
  have b := @hasFDerivAt_snd ℝ _ ℝ _ _ ℝ _ _ (0:P)
  have c := a.prodMk ((b.const_mul 2).add (a.mul a))
  have e : J X = _ := c.fderiv
  rw [e]; simp
private lemma hyperX : Hyperbolic (J X) := by
  intro z hz hzero
  simp [jx] at hzero
  rcases hzero with h | h <;> have hr := congrArg Complex.re h <;> simp at hr <;> linarith
private lemma obs (u v : ℝ → ℝ) (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (u0 : u 0 = 0) (v0 : v 0 = 0)
    (h : (fun t => deriv u t*(2*v t+u t*u t)-deriv v t*u t) =ᶠ[𝓝 0] fun _ => 0) : deriv u 0 = 0 := by
  let D := deriv (𝕜 := ℝ) (F := ℝ)
  have reg (w : ℝ → ℝ) (s : ContDiffAt ℝ ∞ w 0) : ContDiffAt ℝ ∞ (D w) 0 := s.derivWithin (by simp)
  have A (w : ℝ → ℝ) (s : ContDiffAt ℝ ∞ w 0) : ∀ᶠ t in 𝓝 0, HasDerivAt w (D w t) t := by
    filter_upwards [(s.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  let z := fun t => D (D u) t*(2*v t+u t*u t)+D u t*(2*D v t+(D u t*u t+u t*D u t))-(D (D v) t*u t+D v t*D u t)
  have hz : z =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.deriv,A u hu,A v hv,A _ (reg u hu),A _ (reg v hv)] with t ht a b c d
    have s := ((c.mul ((b.const_mul 2).add (a.mul a))).sub (d.mul a)).deriv
    simp only [deriv_const] at ht
    exact s.symm.trans ht
  have s0 := hz.eq_of_nhds
  change _ = (0 : ℝ) at s0
  dsimp only [z] at s0
  rw [u0,v0] at s0
  have B (w : ℝ → ℝ) (s : ContDiffAt ℝ ∞ w 0) := (A w s).self_of_nhds
  have a := B u hu
  have b := B v hv
  have c := B _ (reg u hu)
  have d := B _ (reg v hv)
  have e := B _ (reg _ (reg u hu))
  have k := B _ (reg _ (reg v hv))
  have s := (((e.mul ((b.const_mul 2).add (a.mul a))).add (c.mul ((d.const_mul 2).add ((c.mul a).add (a.mul c))))).sub ((k.mul a).add (d.mul c))).deriv
  have hz' : deriv z 0 = 0 := hz.deriv_eq.trans (deriv_const ..)
  change deriv z 0 = _ at s
  simp only [hz',Pi.add_apply,Pi.mul_apply,u0,v0] at s
  change D u 0 = 0
  by_contra hn
  have hb : D v 0 = 0 := (mul_eq_zero.mp (show D u 0 * D v 0 = 0 by linarith only [s0])).resolve_left hn
  rw [hb] at s
  exact (pow_ne_zero 3 hn) (by linarith only [s])
private lemma axis {U : Set P} {f : P → P} (hU : IsOpen U) (h0 : 0 ∈ U) (hf0 : f 0 = 0) (hf : ContDiffOn ℝ ∞ f U)
    (hw : ∀ p ∈ U, wedge (fderiv ℝ f p (J X p)) (X (f p)) = 0)
    (e : P) (l : ℝ) (hl : l ≠ 0) (he : J X e = l • e) : (fderiv ℝ f 0 e).1 = 0 := by
  let r := fun t : ℝ => t • e
  let u := fun t => (f (r t)).1
  let v := fun t => (f (r t)).2
  have r0 : r 0 = 0 := zero_smul ..
  have hr : ContDiff ℝ ∞ r := by dsimp [r]; fun_prop
  have R (t : ℝ) : HasDerivAt r e t := by simpa [r] using (hasDerivAt_id' t).smul_const e
  have near : ∀ᶠ t in 𝓝 0, r t ∈ U := hr.continuous.continuousAt (hU.mem_nhds (r0 ▸ h0))
  have S (t : ℝ) (ht : r t ∈ U) := hf.contDiffAt (hU.mem_nhds ht)
  have du (t : ℝ) (ht : r t ∈ U) : deriv u t = (fderiv ℝ f (r t) e).1 := by
    have H := hasFDerivAt_fst.comp_hasDerivAt t (((S t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (R t))
    simpa [u,r,Function.comp_def] using H.deriv
  have dv (t : ℝ) (ht : r t ∈ U) : deriv v t = (fderiv ℝ f (r t) e).2 := by
    have H := hasFDerivAt_snd.comp_hasDerivAt t (((S t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (R t))
    simpa [v,r,Function.comp_def] using H.deriv
  have n0 := near.self_of_nhds
  have sm := (S 0 n0).comp 0 hr.contDiffAt
  have H := obs u v sm.fst sm.snd (by simp [u,r0,hf0]) (by simp [v,r0,hf0]) (by
    filter_upwards [near] with t ht
    rw [du t ht,dv t ht]
    have w := hw (r t) ht
    have E : J X (r t) = (t*l) • e := by change J X (t • e) = _; rw [map_smul,he,mul_smul]
    rw [E,map_smul] at w
    change (t*l)*(fderiv ℝ f (r t) e).1*(2*v t+u t*u t)-(t*l)*(fderiv ℝ f (r t) e).2*u t = 0 at w
    have : (t*l) * ((fderiv ℝ f (r t) e).1*(2*v t+u t*u t)-(fderiv ℝ f (r t) e).2*u t) = 0 := by linarith only [w]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [u,v,r0,hf0]
    · exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ht0 hl))
  rw [du 0 n0,r0] at H
  exact H

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87050.main) := by
  intro h
  obtain ⟨U,V,f,g,hU,hV,h0,hf0,hUV,hVU,hgf,hfg,hf,hg,hw⟩ := h X (by unfold X; fun_prop) (by norm_num [X]) hyperX
  have a := axis hU h0 hf0 hf hw (1,0) 1 one_ne_zero (by simp [jx])
  have b := axis hU h0 hf0 hf hw (0,1) 2 (by norm_num) (by simp [jx,Prod.smul_mk])
  have hV0 : (0:P) ∈ V := hf0 ▸ hUV h0
  have g0 : g 0 = 0 := by simpa [hf0] using hgf h0
  have E : f ∘ g =ᶠ[𝓝 0] id := by
    filter_upwards [hV.mem_nhds hV0] with t ht using hfg ht
  have d := E.fderiv_eq (𝕜 := ℝ)
  have dg : DifferentiableAt ℝ g 0 := (hg.contDiffAt (hV.mem_nhds hV0)).differentiableAt (by simp)
  have df : DifferentiableAt ℝ f (g 0) := (hf.contDiffAt (hU.mem_nhds (hVU hV0))).differentiableAt (by simp)
  rw [fderiv_comp 0 df dg,g0,fderiv_id] at d
  let p := fderiv ℝ g 0 (1,0)
  have t := congrArg (fun L : P →L[ℝ] P => (L (1,0)).1) d
  change (fderiv ℝ f 0 p).1 = 1 at t
  have ep : p = p.1 • ((1,0):P) + p.2 • ((0,1):P) := by ext <;> simp
  rw [ep,map_add,map_smul,map_smul] at t
  simpa [a,b] using t
