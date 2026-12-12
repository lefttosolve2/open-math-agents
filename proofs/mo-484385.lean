import OMAStatements.S_mo_484385

/-!
Lozio. Source https://mathoverflow.net/questions/484385 by Sam Blitz.

Curl each column of the equation. For the trace-free right hand side
this gives (Δl) ∇f = 2(x,y). At zero the derivative on the left must
either have rank at most one or have trace zero. Both are impossible.
-/

open Filter Topology OMA.S_mo_484385
namespace Obstruction484385
noncomputable section

def regular (g : Fn) (z : Plane) : Prop :=
  HasDerivAt (fun s => g (s,z.2)) (X g z) z.1 ∧
  HasDerivAt (fun s => g (z.1,s)) (Y g z) z.2

def second (g : Fn) (z : Plane) : Prop :=
  regular g z ∧ regular (X g) z ∧ regular (Y g) z ∧ X (Y g) z = Y (X g) z

def third (g : Fn) (z : Plane) : Prop :=
  second g z ∧ second (X g) z ∧ second (Y g) z


lemma one_regular {g : Fn} {z : Plane} (hg : ContDiffAt ℝ 1 g z) : regular g z := by
  have hd := (hg.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hd.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const _ z.2)),
    hd.comp_hasDerivAt z.2 ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' z.2))⟩

lemma two_second {g : Fn} {z : Plane} (hg : ContDiffAt ℝ 2 g z) : second g z := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
  refine ⟨one_regular (hg.of_le (by norm_num)), one_regular (hd.clm_apply contDiffAt_const),
    one_regular (hd.clm_apply contDiffAt_const), ?_⟩
  have he := hg.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  have heval (a b : Plane) :
      fderiv ℝ (fun p => fderiv ℝ g p b) z a = fderiv ℝ (fderiv ℝ g) z a b := by
    have hab := fderiv_clm_apply (hd.differentiableAt one_ne_zero)
      (differentiableAt_const (c := b))
    simpa using congrArg (fun L : Plane →L[ℝ] ℝ => L a) hab
  unfold X Y
  rw [heval, heval]
  exact he

lemma three_third {g : Fn} {z : Plane} (hg : ContDiffAt ℝ 3 g z) : third g z := by
  have hd : ContDiffAt ℝ 2 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
  exact ⟨two_second (hg.of_le (by norm_num)), two_second (hd.clm_apply contDiffAt_const),
    two_second (hd.clm_apply contDiffAt_const)⟩

def lap (l : Fn) (z : Plane) := X (X l) z + Y (Y l) z

lemma curls (f l : Fn) (z : Plane)
    (h : ∀ᶠ p in 𝓝 z, third f p ∧ third l p ∧ solves f l p) :
    lap l z * X f z = 2 * z.1 ∧ lap l z * Y f z = 2 * z.2 := by
  obtain ⟨hf, hl, h₁, _, _, h₄⟩ := h.self_of_nhds
  obtain ⟨_, hp, hq, hpq⟩ := hf.1
  obtain ⟨_, ha, hb, hab⟩ := hl.1
  have ht : X (X f) z + Y (Y f) z = 0 := by linarith
  have hx : ∀ᶠ s in 𝓝 z.1, solves f l (s,z.2) := by
    have hc : Tendsto (fun s => (s,z.2)) (𝓝 z.1) (𝓝 z) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact hc.eventually (h.mono fun _ e => e.2.2)
  have hy : ∀ᶠ s in 𝓝 z.2, solves f l (z.1,s) := by
    have hc : Tendsto (fun s => (z.1,s)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact hc.eventually (h.mono fun _ e => e.2.2)
  have hax : HasDerivAt (fun s => -a (s,z.2)) (-(2*z.1)) z.1 := by
    convert ((((hasDerivAt_id' z.1).pow 2).const_add 1).sub_const (z.2^2)).neg using 1 <;> try rfl
    norm_num
  have hay : HasDerivAt (fun s => a (z.1,s)) (-(2*z.2)) z.2 := by
    convert (((hasDerivAt_id' z.2).pow 2).const_sub (1+z.1^2)) using 1 <;> try rfl
    norm_num
  have e1 := ((hf.2.1.2.1.2.add (ha.2.mul hp.2)).sub (hb.2.mul hq.2)).unique
    (hay.congr_of_eventuallyEq (hy.mono fun _ e => e.1))
  have e2 := ((hf.2.1.2.2.1.1.add (ha.1.mul hq.1)).add (hb.1.mul hp.1)).unique
    ((hasDerivAt_const z.1 (0:ℝ)).congr_of_eventuallyEq (hx.mono fun _ e => e.2.1))
  have e3 := ((hf.2.2.2.1.2.add (ha.2.mul hq.2)).add (hb.2.mul hp.2)).unique
    ((hasDerivAt_const z.2 (0:ℝ)).congr_of_eventuallyEq (hy.mono fun _ e => e.2.2.1))
  have e4 := ((hf.2.2.2.2.1.1.sub (ha.1.mul hp.1)).add (hb.1.mul hq.1)).unique
    (hax.congr_of_eventuallyEq (hx.mono fun _ e => e.2.2.2))
  unfold lap
  constructor
  · linear_combination e3 - e4 + hf.2.2.2.2.2 + Y f z * hab - X l z * ht + Y l z * hpq
  · linear_combination e2 - e1 - hf.2.1.2.2.2 - X f z * hab - Y l z * ht - X l z * hpq

lemma impossible (f l : Fn)
    (h : ∀ᶠ p in 𝓝 (0 : Plane), third f p ∧ third l p ∧ solves f l p) : False := by
  obtain ⟨hf, hl, h₁, _, _, h₄⟩ := h.self_of_nhds
  obtain ⟨_, hp, hq, _⟩ := hf.1
  have ht : X (X f) 0 + Y (Y f) 0 = 0 := by linarith
  have hc : ∀ᶠ p in 𝓝 (0:Plane),
      lap l p * X f p = 2 * p.1 ∧ lap l p * Y f p = 2 * p.2 :=
    (eventually_eventually_nhds.mpr h).mono (curls f l)
  have hc₀ := hc.self_of_nhds
  have hx : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hy : Tendsto (fun s : ℝ => ((0:ℝ),s)) (𝓝 0) (𝓝 (0:Plane)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hi : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2
  have hj : HasDerivAt (fun _ : ℝ => 2 * (0:ℝ)) 0 0 := hasDerivAt_const _ _
  have hxU := hl.2.1.2.1.1.add hl.2.2.2.2.1.1
  have hyU := hl.2.1.2.1.2.add hl.2.2.2.2.1.2
  have e1 := (hxU.mul hp.1).unique
    (hi.congr_of_eventuallyEq ((hx.eventually hc).mono fun _ e => e.1))
  have e2 := (hxU.mul hq.1).unique
    (hj.congr_of_eventuallyEq ((hx.eventually hc).mono fun _ e => e.2))
  have e3 := (hyU.mul hq.2).unique
    (hi.congr_of_eventuallyEq ((hy.eventually hc).mono fun _ e => e.2))
  simp only [Pi.add_apply, Prod.mk.eta] at e1 e2 e3
  simp only [lap, Prod.fst_zero, Prod.snd_zero, mul_zero] at hc₀
  by_cases hu : X (X l) 0 + Y (Y l) 0 = 0
  · rw [hu, zero_mul, add_zero] at e1 e2 e3
    rcases mul_eq_zero.mp e2 with hdx | hq'
    · rw [hdx, zero_mul] at e1
      norm_num at e1
    · rw [hq', mul_zero] at e3
      norm_num at e3
  · have hm := (mul_eq_zero.mp hc₀.1).resolve_left hu
    have hn := (mul_eq_zero.mp hc₀.2).resolve_left hu
    rw [hm, mul_zero, zero_add] at e1
    rw [hn, mul_zero, zero_add] at e3
    linarith [congrArg (fun s => (X (X l) 0 + Y (Y l) 0) * s) ht]

end
end Obstruction484385

theorem OMA.solution : type_of% @OMA.S_mo_484385.main := by
  constructor
  · have hc : Continuous a := by unfold a; fun_prop
    have hn : a 0 ≠ 0 := by norm_num [a]
    filter_upwards [hc.continuousAt.eventually (isOpen_ne.mem_nhds hn)] with z hz
    exact mul_ne_zero hz (neg_ne_zero.mpr hz)
  · rintro ⟨f, Ω, hf, hΩ, hp, h⟩
    have hl := hΩ.log hp.ne'
    apply Obstruction484385.impossible f (fun p => Real.log (Ω p))
    filter_upwards [hf.eventually (by simp), hl.eventually (by simp), h] with z h1 h2 h3
    exact ⟨Obstruction484385.three_third h1, Obstruction484385.three_third h2, h3⟩

