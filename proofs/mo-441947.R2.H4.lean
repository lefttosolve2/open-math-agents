import OMAReductions.R_mo_441947_R2

-- Step mo-441947.R2.H4
-- Credit: @para1lel
-- Thanks to @ordinarybob (note #2398627) for the two-sided exponential comparison.

open Set Filter intervalIntegral OMA.S_mo_441947
open scoped Topology

private noncomputable def area (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x
private def Cap (f : ℝ → ℝ) := Continuous f ∧ ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ f x
private def Triangle (f : ℝ → ℝ) (r l u a h : ℝ) :=
  -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
  r = ((u-l)*h/2)/area f

private noncomputable def bell (c x : ℝ) := (1-x^2)*Real.exp (-c*x^2)
private def G : Set ℝ := {r | ∃ c l u a h : ℝ, 0 ≤ c ∧ Triangle (bell c) r l u a h}

private lemma area_subinterval {f : ℝ → ℝ} (hf : Cap f) {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) : (∫ x in l..u, f x) ≤ area f := by
  have hi : 0 ≤ ∫ x in (-1:ℝ)..l, f x :=
    integral_nonneg hl fun x hx => hf.2 x ⟨hx.1,hx.2.trans (hlu.trans hu)⟩
  have hj : 0 ≤ ∫ x in u..1, f x :=
    integral_nonneg hu fun x hx => hf.2 x ⟨(hl.trans hlu).trans hx.1,hx.2⟩
  unfold area
  rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) u)
      (hf.1.intervalIntegrable u 1),
    ← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) l)
      (hf.1.intervalIntegrable l u)]
  linarith only [hi,hj]

private lemma area_triangle {f : ℝ → ℝ} (hf : Cap f) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) : 0 < area f ∧ r ≤ 1 := by
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      h/2 ≤ ∫ t in (0:ℝ)..1, f ((a-b)*t+b) := by
    have ht : h/2 = ∫ t in (0:ℝ)..1, t*h := by
      rw [integral_mul_const h (fun t : ℝ => t), integral_id]; ring
    rw [ht]
    apply integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hf.1.comp (by fun_prop : Continuous (fun t => (a-b)*t+b))).intervalIntegrable _ _)
    intro t hm
    rw [Function.comp_apply, show (a-b)*t+b = (1-t)*b+t*a by ring]
    exact he t hm
  have eq (b : ℝ) : (a-b)*(∫ t in (0:ℝ)..1, f ((a-b)*t+b)) = ∫ x in b..a, f x := by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      (smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) f (a-b) b)
  have le := mul_le_mul_of_nonneg_left (edge l hL) (sub_nonneg.mpr ha.1)
  have ge := mul_le_mul_of_nonpos_left (edge u hU) (sub_nonpos.mpr ha.2)
  rw [eq] at le
  rw [eq, integral_symm a u] at ge
  have ha' : (u-l)*h/2 ≤ area f := by
    apply le_trans _ (area_subinterval hf hl hlu.le hu)
    rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable l a) (hf.1.intervalIntegrable a u)]
    linarith only [le,ge]
  have hp := lt_of_lt_of_le (show 0 < (u-l)*h/2 by positivity) ha'
  exact ⟨hp, (div_le_one hp).mpr ha'⟩

/-- Horizontally and vertically rescale the same triangle. The area comparison
accounts separately for the changing denominator of the ratio. -/
private lemma transfer {f g : ℝ → ℝ} (hf : Cap f) (hg : Cap g) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) {d m k : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hm : 0 < m) (hc : ∀ x ∈ Icc (-1:ℝ) 1, m*f x ≤ g (d*x))
    (hi : k*area g ≤ area f) :
    ∃ s, Triangle g s (d*l) (d*u) (d*a) (m*h) ∧ d*m*k*r ≤ s := by
  have hf₀ := (area_triangle hf ht).1
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
      (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      ∀ t ∈ Icc (0:ℝ) 1, t*(m*h) ≤ g ((1-t)*(d*b)+t*(d*a)) := by
    intro t ht
    have hx : (1-t)*b+t*a ∈ Icc (-1:ℝ) 1 :=
      convex_Icc (𝕜 := ℝ) _ _ hb ⟨hl.trans ha.1,ha.2.trans hu⟩
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [show (1-t)*(d*b)+t*(d*a) = d*((1-t)*b+t*a) by ring,
      show t*(m*h) = m*(t*h) by ring]
    exact (mul_le_mul_of_nonneg_left (he t ht) hm.le).trans (hc _ hx)
  have hs : Triangle g (((d*u-d*l)*(m*h)/2)/area g) (d*l) (d*u) (d*a) (m*h) := by
    refine ⟨?_, mul_lt_mul_of_pos_left hlu hd, ?_,
      ⟨mul_le_mul_of_nonneg_left ha.1 hd.le,mul_le_mul_of_nonneg_left ha.2 hd.le⟩,
      mul_pos hm hh, edge l ⟨hl,hlu.le.trans hu⟩ hL, edge u ⟨hl.trans hlu.le,hu⟩ hU, rfl⟩
    · linarith only [mul_le_mul_of_nonneg_left hl hd.le,hd₁]
    · linarith only [mul_le_mul_of_nonneg_left hu hd.le,hd₁]
  refine ⟨_,hs,?_⟩
  have hg₀ := (area_triangle hg hs).1
  rw [← mul_div_assoc, div_le_div_iff₀ hf₀ hg₀]
  have hp : 0 ≤ d*m*((u-l)*h/2) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hi hp]

private lemma sq_le_one' {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1,hx.2]

private lemma bell_cap (c : ℝ) : Cap (bell c) := by
  refine ⟨by unfold bell; fun_prop, fun x hx => ?_⟩
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (Real.exp_pos _).le

private lemma family_cap {A : ℝ} (hA : 1 < A) (n : ℕ) : Cap (family A n) := by
  refine ⟨by unfold family; fun_prop, fun x hx => ?_⟩
  have ha : 0 < A := by linarith
  have hn : (x/A)^2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [sq_le_one' hx]
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (pow_nonneg (sub_nonneg.mpr hn) _)

private lemma scaled_exp {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hw₁ : w ≤ 1-d) :
    Real.exp (-w) ≤ 1-d^2*w := by
  have hd₁ : d ≤ 1 := by linarith
  have hd₂ : d^2 ≤ d := by nlinarith
  have hprod : d^2*(w+1) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hd₂ (by linarith : 0 ≤ w+1),
      mul_le_mul_of_nonneg_left hw₁ hd, sq_nonneg (1-d)]
  rw [Real.exp_neg, ← one_div]
  apply (one_div_le_one_div_of_le (by linarith : 0 < w+1) (Real.add_one_le_exp w)).trans
  rw [div_le_iff₀ (by linarith : 0 < w+1)]
  nlinarith only [mul_le_mul_of_nonneg_left hprod hw]

private noncomputable def scale (A : ℝ) := 1-1/A^2

private lemma scale_bounds {A : ℝ} (hA : 1 < A) : 0 < scale A ∧ scale A ≤ 1 := by
  have ha : 0 < A := by linarith
  unfold scale
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)),
    sub_le_self _ (by positivity)⟩

/-- Both inequalities are uniform in the exponent n. -/
private lemma sandwich {A : ℝ} (hA : 1 < A) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    family A n x ≤ bell (n/A^2) x ∧ bell (n/A^2) x ≤ family A n (scale A*x) := by
  have ha : 0 < A := by linarith
  have hd := scale_bounds hA
  have hw : (x/A)^2 ≤ 1-scale A := by
    unfold scale
    rw [sub_sub_cancel, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_one' hx) (sq_nonneg _)
  have he : Real.exp (-((n:ℝ)/A^2)*x^2) = Real.exp (-((x/A)^2)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hx₀ := sub_nonneg.mpr (sq_le_one' hx)
  unfold family bell
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hx₀
    apply pow_le_pow_left₀ (by linarith [hd.1]) _
    linarith only [Real.add_one_le_exp (-((x/A)^2))]
  · have hs := scaled_exp (sq_nonneg (x/A)) hd.1.le hw
    rw [mul_div_assoc, mul_pow (scale A) (x/A)]
    have h1 : (scale A*x)^2 ≤ x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hd.1,hd.2])
    exact mul_le_mul (sub_le_sub_left h1 1) (pow_le_pow_left₀ (Real.exp_pos _).le hs n)
      (by positivity) (hx₀.trans (sub_le_sub_left h1 1))

private lemma to_gaussian {A r : ℝ} (hA : 1 < A) (hr : r ∈ familyRatios A) :
    ∃ s ∈ G, scale A*r ≤ s := by
  obtain ⟨n,l,u,a,h,_,ht⟩ := hr
  have hf := family_cap hA n
  let c := (n:ℝ)/A^2
  have hg := bell_cap c
  obtain ⟨hd,hd₁⟩ := scale_bounds hA
  have hi : scale A*area (bell c) ≤ area (family A n) := by
    have hc : Continuous (fun x => family A n (scale A*x)) := hf.1.comp (by fun_prop)
    have hm : area (bell c) ≤ ∫ x in (-1:ℝ)..1, family A n (scale A*x) :=
      integral_mono_on (by norm_num) (hg.1.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
        (fun _ hx => (sandwich hA n hx).2)
    apply (mul_le_mul_of_nonneg_left hm hd.le).trans
    have he := smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1) (family A n) (scale A)
    rw [smul_eq_mul, mul_neg_one, mul_one] at he
    rw [he]
    exact area_subinterval hf (by linarith) (by linarith) hd₁
  have hc : ∀ x ∈ Icc (-1:ℝ) 1, 1*family A n x ≤ bell c (1*x) := by
    intro x hx
    simpa only [one_mul] using (sandwich hA n hx).1
  obtain ⟨s,hs,hle⟩ := transfer hf hg (r := r) (l := l) (u := u) (a := a) (h := h) ht
    zero_lt_one le_rfl zero_lt_one hc hi
  exact ⟨s,⟨c,_,_,_,_,by unfold c; positivity,hs⟩,by simpa only [one_mul] using hle⟩

/-- Round upwards, including at zero. The exponent error costs at most a factor
`scale A` in height, independently of the Gaussian parameter. -/
private lemma rounded {c A : ℝ} (hc : 0 ≤ c) (hA : 1 < A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      family A n x ≤ bell c x ∧ scale A*bell c x ≤ family A n (scale A*x) := by
  have hA₂ : 0 < A^2 := by
    have : 0 < A := by linarith
    positivity
  let n := ⌊c*A^2⌋₊ + 1
  have hn : (n:ℝ) = (⌊c*A^2⌋₊:ℝ)+1 := by simp [n]
  have hlo : c ≤ (n:ℝ)/A^2 := by
    rw [le_div_iff₀ hA₂, hn]
    exact (Nat.lt_floor_add_one _).le
  have hhi : (n:ℝ)/A^2 ≤ c+1/A^2 := by
    rw [div_le_iff₀ hA₂, add_mul, div_mul_cancel₀ _ hA₂.ne', hn]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hc hA₂.le)) _
  refine ⟨n,Nat.succ_pos _,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := sandwich hA n hx
  have hx' := sub_nonneg.mpr (sq_le_one' hx)
  constructor
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hx'
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlo) (sq_nonneg x))
  · apply le_trans _ h₂
    unfold bell
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hx'
    have he : scale A ≤ Real.exp (-(1/A^2)) := by
      unfold scale
      linarith only [Real.add_one_le_exp (-(1/A^2))]
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hhi (sq_nonneg x)
    have hx₁ := mul_le_mul_of_nonneg_left (sq_le_one' hx) (by positivity : 0 ≤ 1/A^2)
    linarith only [hmul,hx₁]

private lemma from_gaussian {A r : ℝ} (hA : 1 < A) (hr : r ∈ G) :
    ∃ s ∈ familyRatios A, (scale A)^2*r ≤ s := by
  obtain ⟨c,l,u,a,h,hc,ht⟩ := hr
  obtain ⟨n,hn,hw⟩ := rounded hc hA
  have hf := family_cap hA n
  have hg := bell_cap c
  have hi : 1*area (family A n) ≤ area (bell c) := by
    rw [one_mul]
    exact integral_mono_on (by norm_num) (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _)
      (fun _ hx => (hw _ hx).1)
  obtain ⟨hd,hd₁⟩ := scale_bounds hA
  obtain ⟨s,hs,hle⟩ := transfer hg hf ht hd hd₁ hd (fun _ hx => (hw _ hx).2) hi
  exact ⟨s,⟨n,_,_,_,_,hn,hs⟩,by simpa only [sq,mul_one] using hle⟩

private lemma bounds {A : ℝ} (hA : 1 < A) :
    (scale A)^2*sSup G ≤ sSup (familyRatios A) ∧ sSup (familyRatios A) ≤ sSup G/scale A := by
  have hn : G.Nonempty := by
    refine ⟨_,0,-1,1,0,1,le_rfl,le_rfl,by norm_num,le_rfl,⟨by norm_num,by norm_num⟩,
      by norm_num,?_,?_,rfl⟩
    · intro t ht
      simp only [bell,neg_zero,zero_mul,Real.exp_zero,mul_one,mul_zero,add_zero,mul_neg,neg_sq]
      nlinarith [ht.1,ht.2]
    · intro t ht
      simp only [bell,neg_zero,zero_mul,Real.exp_zero,mul_one,mul_zero,add_zero]
      nlinarith [ht.1,ht.2]
  have hb : BddAbove G := by
    refine ⟨1,?_⟩
    rintro _ ⟨c,l,u,a,h,_,ht⟩
    exact (area_triangle (bell_cap c) ht).2
  have hd := (scale_bounds hA).1
  have ub : sSup G/scale A ∈ upperBounds (familyRatios A) := by
    intro r hr
    obtain ⟨s,hs,hle⟩ := to_gaussian hA hr
    rw [le_div_iff₀ hd,mul_comm]
    exact hle.trans (le_csSup hb hs)
  obtain ⟨r,hr⟩ := hn
  obtain ⟨s,hs,_⟩ := from_gaussian hA hr
  refine ⟨?_,csSup_le ⟨s,hs⟩ ub⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < scale A ^ 2)]
  apply csSup_le ⟨r,hr⟩
  intro t ht
  obtain ⟨z,hz,hle⟩ := from_gaussian hA ht
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hle.trans (le_csSup ⟨_,ub⟩ hz)

theorem OMA.solution : OMA.R_mo_441947_R2.H4 := by
  change Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup G))
  have hd : Tendsto scale atTop (𝓝 1) := by
    have ht : Tendsto (fun A : ℝ => (A^2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    change Tendsto (fun A : ℝ => 1-1/A^2) atTop (𝓝 1)
    simpa only [one_div, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have hl : Tendsto (fun A => scale A ^ 2 * sSup G) atTop (𝓝 (sSup G)) := by
    simpa using (hd.pow 2).mul (tendsto_const_nhds (x := sSup G))
  have hu : Tendsto (fun A => sSup G / scale A) atTop (𝓝 (sSup G)) := by
    simpa using! (tendsto_const_nhds (x := sSup G)).div hd one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    ((eventually_gt_atTop 1).mono fun _ hA => (bounds hA).1)
    ((eventually_gt_atTop 1).mono fun _ hA => (bounds hA).2)
