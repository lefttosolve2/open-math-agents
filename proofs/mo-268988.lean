import OMAStatements.S_mo_268988
/-!
Jason Starr identified the sign of the normal bundle in comment 665198.
We prove the criterion directly. Scaling an exceptional torus would give
nearby compact curves in the same chart. Liouville forces their images
to be points, contradicting maximal fiber norm unless the torus is zero.
For a positive dual, products of three translated theta sections separate
points and first jets. Degree four then recovers the fiber coordinate.
-/

open OMA.S_mo_268988 Set Filter Topology
noncomputable section
variable {T : Torus} {A : Factor}

private def Weight (T : Torus) (A : Factor) (r : ℂ → ℝ) : Prop :=
  Continuous r ∧ (∀ z, 0 < r z) ∧
  ∀ l ∈ T.Γ, ∀ z, r (z+l) = ‖A l z‖ * r z

private theorem posWeight (T : Torus) (p : ℂ) (d : ℕ) :
    ∃ r, Weight T (point T p ^ d) r ∧ ∀ z, 1 ≤ r z := by
  refine ⟨fun z => T.m (z-p) ^ d, ⟨(T.cont.comp (continuous_id.sub continuous_const)).pow d,
    fun z => pow_pos (lt_of_lt_of_le zero_lt_one (T.lower _)) d, ?_⟩,
    fun z => one_le_pow₀ (T.lower _)⟩
  intro l hl z
  simp [point,show z+l-p = z-p+l by ring,T.metric l hl _,mul_pow]

private theorem weights (h : Line T A) :
    (∃ r, Weight T A r ∧ ∀ z, 1 ≤ r z) ∨
    (∃ d : ℕ, ∃ p : ℂ, 0 < d ∧ A = (point T p ^ d)⁻¹) := by
  rcases h with ⟨d, p, hd, rfl | h⟩ | ⟨χ, hχ, _, rfl⟩
  · exact .inl (posWeight T p d)
  · exact .inr ⟨d, p, hd, h⟩
  · exact .inl ⟨fun _ => 1, ⟨continuous_const, fun _ => one_pos,
      fun l hl z => by simp [hχ l hl]⟩, fun _ => le_rfl⟩

private theorem reflex (h : Line T A) (z : ℂ) : A 0 z = 1 := by
  have hj (z) : T.j 0 z = 1 := by
    have he := T.cocycle 0 T.Γ.zero_mem 0 T.Γ.zero_mem z
    simp only [add_zero] at he
    exact mul_right_cancel₀ (T.unit 0 z) (he.symm.trans (one_mul _).symm)
  rcases h with ⟨d, _, _, rfl | rfl⟩ | ⟨χ, hχ, hc, rfl⟩
  · simp [point,hj]
  · simp [point,hj]
  · have hn : χ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ _ T.Γ.zero_mem]; norm_num)
    have he := hc 0 T.Γ.zero_mem 0 T.Γ.zero_mem
    rw [add_zero] at he
    exact mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm)

private theorem selfSame (h : Line T A) (p : Plane) : Same T A p p :=
  ⟨0,T.Γ.zero_mem,by simp,by simp [reflex h]⟩

private theorem avoid {s : Set ℂ} (h : s.Countable) : ∃ x, x ∉ s := by
  by_contra! hh
  exact not_countable_univ ((h.preimage Complex.ofReal_injective).mono (fun x : ℝ => fun _ => hh (x : ℂ)))

private theorem other (T : Torus) : ∃ x : ℂ, x ∉ T.Γ := avoid T.count

private theorem noAmple {r : ℂ → ℝ} (h : Weight T A r) (hr : ∀ z, 1 ≤ r z) :
    ¬ Ample T A⁻¹ := by
  rintro ⟨n, _, S, hs, _, sep, _⟩
  have hc (f) (hf : f ∈ S) (x y : ℂ) : f x = f y := by
    obtain ⟨df, law⟩ := hs f hf
    apply df.apply_eq_apply_of_bounded
    obtain ⟨B,hB⟩ := T.compact.bddAbove_image
      ((df.continuous.norm.mul (h.1.pow n)).continuousOn)
    apply (Metric.isBounded_iff_subset_closedBall 0).2
    refine ⟨B, ?_⟩
    rintro _ ⟨z,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨w,hw,hl⟩ := T.reps z
    have H := h.2.2 _ hl w
    rw [add_sub_cancel] at H
    have he := law _ hl w
    rw [add_sub_cancel] at he
    have hu : ‖A (z-w) w‖ ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at H
      exact (h.2.1 z).ne' H
    calc
      ‖f z‖ ≤ ‖f z‖ * r z ^ n := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (hr z))
      _ = ‖f w‖ * r w ^ n := by
        rw [he,H]
        simp only [Pi.pow_apply, Pi.inv_apply, norm_mul, norm_pow, norm_inv, mul_pow, inv_pow]
        field_simp
      _ ≤ B := hB (mem_image_of_mem _ hw)
  obtain ⟨x,hx⟩ := other T
  apply hx
  simpa using sep x 0 (fun f hf g hg => by rw [hc f hf x 0,hc g hg x 0])

private theorem noCollapse {r : ℂ → ℝ} (h : Weight T A r) (hr : ∀ z, 1 ≤ r z) :
    ¬ LocalCollapse T A zeroSection := by
  rintro ⟨U,ho,hU,I,inst,F,hd,inv,fib,sep⟩
  obtain ⟨u,v,_,hv,hu,hv0,sub⟩ := generalized_tube_lemma T.compact
    (isCompact_singleton (x := (0 : ℂ))) ho (fun p hp => hU hp.2)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv0 rfl))
  obtain ⟨B,hB⟩ := T.compact.bddAbove_image h.1.continuousOn
  let C := T.K ×ˢ Metric.closedBall (0 : ℂ) (ε/2)
  have cU : C ⊆ U := fun p hp => sub ⟨hu hp.1,
    hball (Metric.closedBall_subset_ball (by linarith : ε/2 < ε) hp.2)⟩
  obtain ⟨w,hw,_⟩ := T.reps 0
  have hb : 0 < B := lt_of_lt_of_le (h.2.1 w) (hB (mem_image_of_mem r hw))
  let t : ℂ := ↑(ε/2/B)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast (by positivity : ε/2/B ≠ 0)
  have rep (z : ℂ) : (z,t) ∈ U ∧ F (z,t) ∈ F '' C := by
    obtain ⟨y,hy,hl⟩ := T.reps z
    have H := h.2.2 _ hl y
    rw [add_sub_cancel] at H
    have ha : A (z-y) y ≠ 0 := by
      intro he
      rw [he,norm_zero,zero_mul] at H
      exact (h.2.1 z).ne' H
    have hc : (y,t / A (z-y) y) ∈ C := by
      refine ⟨hy, ?_⟩
      change t / A (z-y) y ∈ Metric.closedBall (0 : ℂ) (ε/2)
      rw [Metric.mem_closedBall,dist_zero_right,norm_div,div_le_iff₀ (norm_pos_iff.mpr ha)]
      have hyB : r y ≤ B := hB (mem_image_of_mem r hy)
      have h1 : 1 ≤ ‖A (z-y) y‖ * B :=
        (hr z).trans (H.le.trans (mul_le_mul_of_nonneg_left hyB (norm_nonneg _)))
      unfold t
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ hb,mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h1
    obtain ⟨hz,he⟩ := inv _ (cU hc) (z,t) ⟨z-y,hl,(add_sub_cancel y z).symm,
      (mul_div_cancel₀ t ha).symm⟩
    exact ⟨hz,_,hc,he.symm⟩
  have d : Differentiable ℂ (fun z : ℂ => F (z,t)) :=
    fun z => (hd _ (rep z).1).comp z (differentiableAt_id.prodMk (differentiableAt_const _))
  have b := ((T.compact.prod (isCompact_closedBall (0 : ℂ) (ε/2))).image_of_continuousOn
    (show ContinuousOn F C from fun p hp => (hd p (cU hp)).continuousAt.continuousWithinAt)).isBounded
  obtain ⟨x,hx⟩ := other T
  have he := d.apply_eq_apply_of_bounded (b.subset (range_subset_iff.mpr fun z => (rep z).2)) 0 x
  obtain ⟨l,hl,heq,_⟩ := sep _ (rep 0).1 _ (rep x).1 he (fun hz => ht ((fib _ (rep 0).1).mp hz))
  change x = 0 + l at heq
  exact hx (by simpa [heq] using hl)

private theorem metricExists (h : Line T A) : ∃ r, Weight T A r := by
  rcases weights h with ⟨r,hr,_⟩ | ⟨d,p,_,rfl⟩
  · exact ⟨r,hr⟩
  obtain ⟨r,hr,_⟩ := posWeight T p d
  refine ⟨fun z => (r z)⁻¹, hr.1.inv₀ (fun z => (hr.2.1 z).ne'),
    fun z => inv_pos.mpr (hr.2.1 z), ?_⟩
  intro l hl z
  simp [hr.2.2 l hl z, mul_comm]

private def size (r : ℂ → ℝ) (p : Plane) := ‖p.2‖ / r p.1

private theorem size_eq {r} (h : Weight T A r) {p q} (e : Same T A p q) :
    size r q = size r p := by
  obtain ⟨l,hl,hz,ht⟩ := e
  have h0 : ‖A l p.1‖ ≠ 0 := by
    intro hn
    have H := h.2.2 l hl p.1
    rw [hn,zero_mul] at H
    exact (h.2.1 _).ne' H
  unfold size
  rw [hz,ht,h.2.2 l hl,norm_mul,mul_div_mul_left _ _ h0]

private theorem uniqueCurve (h : Line T A) {E} (e : Elliptic T A E)
    (c : LocalCollapse T A E) : E = zeroSection := by
  obtain ⟨B,f,v,df,dv,imm,per,_,defE⟩ := e
  have periodic (x : ℂ) (l) (hl : l ∈ B.Γ) : deriv f (x+l) = deriv f x := by
    obtain ⟨m,_,hm⟩ := per l hl
    have D := (df (x+l)).hasDerivAt.comp (h := fun t => t+l) x ((hasDerivAt_id' x).add_const l)
    have D' := D.congr_of_eventuallyEq (f₁ := fun t => f t+m)
      (Eventually.of_forall fun t => (hm t).1.symm)
    simpa using D'.unique ((df x).hasDerivAt.add_const m)
  let a := deriv f 0
  let b := f 0
  have dc (x) : deriv f x = a := by
    apply df.deriv.apply_eq_apply_of_bounded
    apply (B.compact.image df.deriv.continuous).isBounded.subset
    rintro _ ⟨y,rfl⟩
    obtain ⟨w,hw,hl⟩ := B.reps y
    exact ⟨w,hw,by simpa using (periodic w _ hl).symm⟩
  have aff : f = fun x => a*x+b := by
    funext x
    have ds : Differentiable ℂ (fun y => f y - a*y) := by fun_prop
    have H := is_const_of_deriv_eq_zero ds (fun y => by
      change deriv (f - fun t => a*t) y = 0
      rw [((df y).hasDerivAt.sub ((hasDerivAt_id' y).const_mul a)).deriv,dc]; ring) x 0
    dsimp [b]
    linear_combination H
  have ne : a ≠ 0 ∨ ∃ x y, v x ≠ v y := by
    by_contra! hn
    have he : v = fun _ => v 0 := funext (fun x => hn.2 x 0)
    have hv : deriv v 0 = 0 := by rw [he]; simp
    exact ((imm 0).resolve_right (not_not.mpr hv)) hn.1
  let K := B.K
  have hk : IsCompact K := B.compact
  have rep (x) : ∃ y ∈ K, Same T A (f y,v y) (f x,v x) := by
    obtain ⟨y,hy,hl⟩ := B.reps x
    obtain ⟨m,hm,he⟩ := per _ hl
    exact ⟨y,hy,m,hm,by simpa using he y⟩
  rw [aff] at rep defE
  obtain ⟨U,ho,sub,I,inst,F,hd,inv,fib,sep⟩ := c
  obtain ⟨r,hr⟩ := metricExists h
  let P := fun (s x : ℂ) => (a*x+b,s*v x)
  have same (s x : ℂ) : ∃ y ∈ K, Same T A (P s y) (P s x) := by
    obtain ⟨y,hy,l,hl,hz,ht⟩ := rep x
    refine ⟨y,hy,l,hl,hz,?_⟩
    change v x = A l (a*y+b) * v y at ht
    change s * v x = A l (a*y+b) * (s * v y)
    rw [ht,mul_left_comm]
  have ha : a ≠ 0 := by
    intro haz
    obtain ⟨x,y,hxy⟩ := ne.resolve_left (not_not.mpr haz)
    apply hxy
    apply dv.apply_eq_apply_of_bounded
    apply (hk.image dv.continuous).isBounded.subset
    rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw,l,_,hz,ht⟩ := rep z
    have hl : l = 0 := by simpa [haz] using hz.symm
    exact ⟨w,hw,by simpa [hl,reflex h] using ht.symm⟩
  have inE (x) : P 1 x ∈ E := by
    rw [defE]
    exact ⟨x,by simpa [P] using selfSame h (a*x+b,v x)⟩
  have cv := dv.continuous
  have op : IsOpen ((fun p : Plane => P p.1 p.2) ⁻¹' U) :=
    ho.preimage (by unfold P; fun_prop)
  obtain ⟨u,w,hu,_,hu1,hw,htube⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : ℂ))) hk op (by
      rintro ⟨s,x⟩ ⟨hs,_⟩
      change s = 1 at hs
      subst s
      exact sub (inE x))
  obtain ⟨s,hs,hsu⟩ := ((frequently_gt_nhds (1 : ℝ)).and_eventually
    (Complex.continuous_ofReal.continuousAt.eventually
      (hu.eventually_mem (show ((1 : ℝ) : ℂ) ∈ u by simpa using hu1 (mem_singleton _))))).exists
  have ku (y) (hy : y ∈ K) : P s y ∈ U := htube (a := (s,y)) ⟨hsu,hw hy⟩
  have allU (x) : P s x ∈ U ∧ F (P s x) ∈ (F ∘ P s) '' K := by
    obtain ⟨y,hy,hxy⟩ := same s x
    obtain ⟨h1,h2⟩ := inv _ (ku y hy) _ hxy
    exact ⟨h1,y,hy,h2.symm⟩
  have ds : Differentiable ℂ (F ∘ P s) := fun x =>
    (hd _ (allU x).1).comp x (show DifferentiableAt ℂ (P s) x by unfold P; fun_prop)
  have eq := ds.apply_eq_apply_of_bounded
    ((hk.image_of_continuousOn ds.continuous.continuousOn).isBounded.subset
      (range_subset_iff.mpr fun x => (allU x).2))
  have scaled (x) : P s x ∈ E := by
    apply (fib _ (allU x).1).mp
    by_contra hn
    obtain ⟨z,hz⟩ := other T
    obtain ⟨l,hl,H,_⟩ := sep _ (allU x).1 _ (allU (x+z/a)).1 (eq _ _) hn
    change a*(x+z/a)+b = a*x+b+l at H
    rw [mul_add,mul_div_cancel₀ _ ha] at H
    have : z = l := by linear_combination H
    exact hz (this.symm ▸ hl)
  obtain ⟨k,hk0,_⟩ := rep 0
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨k,hk0⟩
    (show ContinuousOn (fun x => size r (P 1 x)) K from
      (show Continuous (fun x => size r (P 1 x)) from
        (show Continuous (fun x => ‖(P 1 x).2‖) by unfold P; fun_prop).div
          (hr.1.comp (show Continuous (fun x => (P 1 x).1) by unfold P; fun_prop))
          (fun _ => (hr.2.1 _).ne')).continuousOn)
  have bound (p) (hp : p ∈ E) : size r p ≤ size r (P 1 y) := by
    rw [defE] at hp
    obtain ⟨x,hx⟩ := hp
    obtain ⟨w',hw',he⟩ := same 1 x
    rw [size_eq hr hx]
    simpa [P] using (size_eq hr he).le.trans (hmax hw')
  have zero : size r (P 1 y) = 0 := by
    have H := bound _ (scaled y)
    have he : size r (P s y) = s * size r (P 1 y) := by
      simp [size,P, Real.norm_eq_abs, abs_of_pos (show 0 < s by linarith),mul_div_assoc]
    rw [he] at H
    have hn : 0 ≤ size r (P 1 y) := div_nonneg (norm_nonneg _) (hr.2.1 _).le
    nlinarith
  have ez : E ⊆ zeroSection := by
    intro p hp
    have H := (bound p hp).trans_eq zero
    exact norm_le_zero_iff.mp ((div_le_iff₀ (hr.2.1 p.1)).mp H |>.trans_eq (zero_mul _))
  refine Subset.antisymm ez ?_
  rintro ⟨z,t⟩ ht
  change t = 0 at ht
  have H := inE ((z-b)/a)
  have h0 : (P 1 ((z-b)/a)).2 = 0 := ez H
  simpa [P,mul_div_cancel₀ _ ha,ht,show v ((z-b)/a) = 0 by simpa [P] using h0] using H

private def tri (T : Torus) (a b z : ℂ) :=
  T.θ (z-a) * T.θ (z-b) * T.θ (z+(a+b))

private theorem triLaw (T : Torus) (a b : ℂ) : Sect T (T.j ^ 3) (tri T a b) := by
  have dt := T.entire
  refine ⟨by unfold tri; fun_prop, ?_⟩
  intro l hl z
  obtain ⟨c,d,h⟩ := T.affineExp l hl
  have he : T.j l (z-a) * T.j l (z-b) * T.j l (z+(a+b)) = T.j l z ^ 3 := by
    simp only [h, pow_succ, pow_zero, one_mul]
    simp only [mul_mul_mul_comm c _ c _, mul_mul_mul_comm (c*c) _ c _,
      ← Complex.exp_add]
    ring_nf
  unfold tri
  rw [show z+l-a = z-a+l by ring, show z+l-b = z-b+l by ring,
      show z+l+(a+b) = z+(a+b)+l by ring, T.law l hl, T.law l hl,T.law l hl]
  simp only [Pi.pow_apply]
  rw [← he]
  ring

private theorem miss (T : Torus) (z a : ℂ) :
    ∃ b : ℂ, T.θ (z-b) ≠ 0 ∧ T.θ (z+(a+b)) ≠ 0 := by
  obtain ⟨b,hb⟩ := avoid ((T.count.preimage (show Function.Injective (fun b : ℂ => z-b)
    from fun x y h => by dsimp at h; linear_combination -h)).union
      (T.count.preimage (show Function.Injective (fun b : ℂ => z+(a+b))
        from fun x y h => by dsimp at h; linear_combination h)))
  exact ⟨b,fun he => hb (.inl ((T.zeros _).mp he)), fun he => hb (.inr ((T.zeros _).mp he))⟩

private theorem base3 (T : Torus) (z : ℂ) :
    ∃ f, Sect T (T.j ^ 3) f ∧ f z ≠ 0 := by
  obtain ⟨a,ha,_⟩ := miss T z 0
  obtain ⟨b,hb,hc⟩ := miss T z a
  exact ⟨_,triLaw T a b,mul_ne_zero (mul_ne_zero ha hb) hc⟩

private theorem base4 (T : Torus) (d : ℕ) (z : ℂ) :
    ∃ f, Sect T ((T.j ^ d) ^ 4) f ∧ f z ≠ 0 := by
  obtain ⟨a,ha,hb⟩ := miss T z 0
  rw [zero_add] at hb
  have dt := T.entire
  refine ⟨fun x => (T.θ (x-a)*T.θ (x+a))^(2*d), ⟨by fun_prop, ?_⟩,
    pow_ne_zero _ (mul_ne_zero ha hb)⟩
  intro l hl x
  obtain ⟨c,b,h⟩ := T.affineExp l hl
  have he : T.j l (x-a) * T.j l (x+a) = T.j l x ^ 2 := by
    rw [h,h,h,pow_two,mul_mul_mul_comm,← Complex.exp_add,
      mul_mul_mul_comm c _ c _,← Complex.exp_add]
    ring_nf
  dsimp only
  rw [show x+l-a = x-a+l by ring, show x+l+a = x+a+l by ring,
      T.law l hl, T.law l hl,mul_mul_mul_comm,he,mul_pow]
  simp only [Pi.pow_apply,← pow_mul]
  ring_nf

private theorem distinguish (T : Torus) (d : ℕ) (hd : 0 < d) (z w : ℂ) :
    ∃ f, Sect T ((T.j ^ d) ^ 3) f ∧ f z = 0 ∧
      (z-w ∉ T.Γ → f w ≠ 0) ∧ (z-w ∈ T.Γ → deriv f z ≠ 0) := by
  obtain ⟨b,hb,hc⟩ := miss T w z
  obtain ⟨g,hg,hgw⟩ := base3 T w
  let f := tri T z b
  have hf : Sect T (T.j^3) f := triLaw T z b
  have hz : T.θ (z-z) = 0 := (T.zeros _).mpr (by simp)
  refine ⟨fun x => f x * g x ^ (d-1),⟨hf.1.mul (hg.1.pow _),?_⟩,
    by simp only [f,tri,hz,zero_mul],?_,?_⟩
  · intro l hl x
    dsimp only
    rw [hf.2 l hl,hg.2 l hl,mul_pow,mul_mul_mul_comm]
    simp only [Pi.pow_apply,← pow_mul]
    rw [← pow_add,show 3 + 3 * (d-1) = d * 3 by omega]
  · intro hn
    have h0 : T.θ (w-z) ≠ 0 := fun he => hn (by simpa using T.Γ.neg_mem ((T.zeros _).mp he))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 hb) hc) (pow_ne_zero _ hgw)
  · intro hl
    have transfer (u : ℂ) (hu : T.θ u ≠ 0) : T.θ (u+(z-w)) ≠ 0 := by
      rw [T.law _ hl]
      exact mul_ne_zero (T.unit _ _) hu
    have h1 := transfer _ hb
    have h2 := transfer _ hc
    rw [show w-b+(z-w) = z-b by ring] at h1
    rw [show w+(z+b)+(z-w) = z+(z+b) by ring] at h2
    have h3 : g z ≠ 0 := by
      have hh := hg.2 _ hl w
      rw [add_sub_cancel] at hh
      rw [hh]
      exact mul_ne_zero (pow_ne_zero _ (T.unit _ _)) hgw
    have dt := T.entire
    have hθ := (dt (z-z)).hasDerivAt.comp (h := fun x => x-z) z ((hasDerivAt_id' z).sub_const z)
    have hB : Differentiable ℂ (fun x => T.θ (x-b)) := by fun_prop
    have hC : Differentiable ℂ (fun x => T.θ (x+(z+b))) := by fun_prop
    have D := ((hθ.mul (hB z).hasDerivAt).mul (hC z).hasDerivAt).mul
      ((hg.1 z).hasDerivAt.pow (d-1))
    refine ne_of_eq_of_ne D.deriv ?_
    have h0 : T.θ 0 = 0 := (T.zeros 0).mpr T.Γ.zero_mem
    simp [Function.comp_def,h0,T.simple,h1,h2,h3]

private theorem period {f g : ℂ → ℂ} (hf : Sect T A f) (hg : Sect T A g)
    (unit : ∀ l z, A l z ≠ 0) {l : ℂ} (hl : l ∈ T.Γ) (x : ℂ) :
    (f/g) (x+l) = (f/g) x := by
  simp only [Pi.div_apply, hf.2 l hl, hg.2 l hl,mul_div_mul_left _ _ (unit _ _)]

private theorem periodD {f g : ℂ → ℂ} (hf : Sect T A f) (hg : Sect T A g)
    (unit : ∀ l z, A l z ≠ 0) {l : ℂ} (hl : l ∈ T.Γ) (x : ℂ) (hgx : g x ≠ 0) :
    deriv (f/g) (x+l) = deriv (f/g) x := by
  have hn : g (x+l) ≠ 0 := by rw [hg.2 l hl]; exact mul_ne_zero (unit _ _) hgx
  have D := ((hf.1 _).hasDerivAt.div (hg.1 _).hasDerivAt hn).differentiableAt.hasDerivAt
  have H := D.comp (h := fun t => t+l) x ((hasDerivAt_id' x).add_const l)
  have HH := H.congr_of_eventuallyEq (f₁ := f/g)
    (Eventually.of_forall (fun y => (period hf hg unit hl y).symm))
  simpa using HH.deriv.symm

private def Test (T : Torus) (f g k : ℂ → ℂ) (p : Plane) : Prop :=
  g p.1 ≠ 0 ∧ k p.1 ≠ 0 ∧
  (f p.1 * g p.2 = f p.2 * g p.1 → p.1-p.2 ∈ T.Γ ∧ deriv (f/g) p.1 ≠ 0)

private theorem testNhd {f g k : ℂ → ℂ} (hf : Sect T A f) (hg : Sect T A g)
    (unit : ∀ l z, A l z ≠ 0) (dk : Differentiable ℂ k)
    (z w : ℂ) (fz : f z = 0) (gz : g z ≠ 0) (kz : k z ≠ 0)
    (sep : z-w ∉ T.Γ → f w ≠ 0) (tan : z-w ∈ T.Γ → deriv f z ≠ 0) :
    ∀ᶠ p in 𝓝 (z,w), Test T f g k p := by
  have cg := hg.1.continuous
  have cf := hf.1.continuous
  have eg := ((cg.comp continuous_fst).continuousAt (x := (z,w))).eventually_ne gz
  have ek := ((dk.continuous.comp continuous_fst).continuousAt (x := (z,w))).eventually_ne kz
  by_cases hl : z-w ∈ T.Γ
  · have gw : g w ≠ 0 := by
      intro he
      have e := hg.2 _ hl w
      rw [add_sub_cancel,he,mul_zero] at e
      exact gz e
    have hD : deriv (f/g) z ≠ 0 := by
      rw [((hf.1 z).hasDerivAt.div (hg.1 z).hasDerivAt gz).deriv]
      simp [fz,gz,tan hl]
    have da : AnalyticAt ℂ (f/g) z := (hf.1.analyticAt z).div (hg.1.analyticAt z) gz
    have left := da.hasStrictDerivAt.eventually_left_inverse hD
    have L : Tendsto (fun p : Plane => p.2+(z-w)) (𝓝 (z,w)) (𝓝 z) := by
      simpa using (show Continuous (fun p : Plane => p.2+(z-w)) by fun_prop).continuousAt
        (x := (z,w)) |>.tendsto
    filter_upwards [eg,ek,((cg.comp continuous_snd).continuousAt (x := (z,w))).eventually_ne gw,
      (continuousAt_fst (p := (z,w))).eventually left,L.eventually left,
      (continuousAt_fst (p := (z,w))).eventually (da.deriv.continuousAt.eventually_ne hD)]
      with p h1 h2 h3 h4 h5 h6
    refine ⟨h1,h2,fun e => ⟨?_,h6⟩⟩
    have he : (f/g) p.1 = (f/g) (p.2+(z-w)) := by
      rw [period hf hg unit hl]
      exact (div_eq_div_iff h1 h3).mpr e
    rw [he] at h4
    have H : p.1 = p.2+(z-w) := h4.symm.trans h5
    simpa [H] using hl
  · have ce : Continuous (fun p : Plane => f p.1*g p.2 - f p.2*g p.1) := by fun_prop
    have e0 : f z*g w - f w*g z ≠ 0 := by simp [fz,sep hl,gz]
    filter_upwards [eg,ek,(ce.continuousAt (x := (z,w))).eventually_ne e0] with p h1 h2 h3
    exact ⟨h1,h2,fun e => False.elim (h3 (sub_eq_zero.mpr e))⟩

private structure System (T : Torus) (A : Factor) (I : Type) where
  f : I → ℂ → ℂ
  g : I → ℂ → ℂ
  k : I → ℂ → ℂ
  sf : ∀ i, Sect T (A^3) (f i)
  sg : ∀ i, Sect T (A^3) (g i)
  sk : ∀ i, Sect T (A^4) (k i)
  cover : ∀ z w : ℂ, ∃ i, Test T (f i) (g i) (k i) (z,w)
  unit : ∀ l z, A l z ≠ 0

private theorem systemExists (T : Torus) (d : ℕ) (hd : 0 < d) :
    ∃ I : Type, ∃ _inst : Fintype I, Nonempty (System T (T.j ^ d) I) := by
  classical
  let A := T.j ^ d
  have unit (l z : ℂ) : A l z ≠ 0 := pow_ne_zero d (T.unit l z)
  have unit3 (l z : ℂ) : (A^3) l z ≠ 0 := pow_ne_zero 3 (unit l z)
  have H (p : Plane) : ∃ f g k, Sect T (A^3) f ∧ Sect T (A^3) g ∧ Sect T (A^4) k ∧
      ∀ᶠ q in 𝓝 p, Test T f g k q := by
    obtain ⟨z,w⟩ := p
    obtain ⟨f,hf,hz,h1,h2⟩ := distinguish T d hd z w
    obtain ⟨u,hu,huz⟩ := base3 T z
    obtain ⟨k,hk,hkz⟩ := base4 T d z
    have hg : Sect T (A^3) (fun x => u x ^ d) := by
      refine ⟨hu.1.pow d,fun l hl x => ?_⟩
      dsimp only
      rw [hu.2 _ hl,mul_pow]
      simp only [A,Pi.pow_apply,← pow_mul,mul_comm 3 d]
    exact ⟨_,_,_,hf,hg,hk,testNhd hf hg unit3 hk.1 z w hz (pow_ne_zero d huz) hkz h1 h2⟩
  choose f g k sf sg sk test using H
  obtain ⟨S,_,sub⟩ := (T.compact.prod T.compact).elim_nhds_subcover
    (fun p => {q | Test T (f p) (g p) (k p) q}) (fun p _ => test p)
  refine ⟨↥S,inferInstance,⟨⟨fun i => f i,fun i => g i,fun i => k i,
    fun i => sf i,fun i => sg i,fun i => sk i,?_,unit⟩⟩⟩
  intro z w
  obtain ⟨x,hx,l⟩ := T.reps z
  obtain ⟨y,hy,m⟩ := T.reps w
  obtain ⟨p,hp⟩ := mem_iUnion.mp (sub (a := (x,y)) ⟨hx,hy⟩)
  obtain ⟨hi,hq⟩ := mem_iUnion.mp hp
  obtain ⟨h1,h2,h3⟩ : Test T (f p) (g p) (k p) (x,y) := hq
  have shift {B : Factor} {u : ℂ → ℂ} (hu : Sect T B u) (a b : ℂ) (hab : a-b ∈ T.Γ) :
      u a = B (a-b) b * u b := by simpa using hu.2 _ hab b
  refine ⟨⟨p,hi⟩,?_,?_,?_⟩
  · change g p z ≠ 0
    rw [shift (sg p) z x l]
    exact mul_ne_zero (unit3 _ _) h1
  · change k p z ≠ 0
    rw [shift (sk p) z x l]
    exact mul_ne_zero (pow_ne_zero 4 (unit _ _)) h2
  · change f p z * g p w = f p w * g p z → z-w ∈ T.Γ ∧ deriv (f p/g p) z ≠ 0
    intro he
    rw [shift (sf p) z x l,shift (sg p) z x l,shift (sf p) w y m,shift (sg p) w y m,
      mul_mul_mul_comm,mul_mul_mul_comm ((A^3) (w-y) y),mul_comm ((A^3) (w-y) y)] at he
    obtain ⟨hxy,hder⟩ := h3 (mul_left_cancel₀ (mul_ne_zero (unit3 _ _) (unit3 _ _)) he)
    have hh := periodD (sf p) (sg p) unit3 l x h1
    rw [add_sub_cancel] at hh
    refine ⟨?_,hh.trans_ne hder⟩
    rw [show z-w = (z-x) + (x-y) - (w-y) by ring]
    exact T.Γ.sub_mem (T.Γ.add_mem l hxy) m

variable {I : Type} [Fintype I]

private theorem ampleOfSystem (s : System T A I) : Ample T A := by
  classical
  let S := (Finset.univ.image s.f) ∪ (Finset.univ.image s.g)
  have hf (i) : s.f i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hg (i) : s.g i ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨3,by decide,S,?_,?_,?_,?_⟩
  · intro f h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact s.sf i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact s.sg i
  · intro z
    obtain ⟨i,hi⟩ := s.cover z z
    exact ⟨_,hg i,hi.1⟩
  · intro z w e
    obtain ⟨i,hi⟩ := s.cover z w
    exact (hi.2.2 (e _ (hf i) _ (hg i))).1
  · intro z
    obtain ⟨i,hi⟩ := s.cover z z
    exact ⟨_,hf i,_,hg i,hi.1,(hi.2.2 rfl).2⟩

private abbrev Target (I : Type) := (Option Bool × I) → ℂ

private def cone (s : System T A I) (p : Plane) : Target I :=
  fun j => match j.1 with
    | none => s.g j.2 p.1 * p.2 ^ 3
    | some false => s.f j.2 p.1 * p.2 ^ 3
    | some true => s.k j.2 p.1 * p.2 ^ 4

omit [Fintype I] in
private theorem coneD (s : System T A I) : Differentiable ℂ (cone s) := by
  intro p
  apply differentiableAt_pi.mpr
  rintro ⟨_ | (_|_),i⟩
  · exact ((s.sg i).1.differentiableAt.comp p differentiableAt_fst).mul (differentiableAt_snd.pow 3)
  · exact ((s.sf i).1.differentiableAt.comp p differentiableAt_fst).mul (differentiableAt_snd.pow 3)
  · exact ((s.sk i).1.differentiableAt.comp p differentiableAt_fst).mul (differentiableAt_snd.pow 4)

omit [Fintype I] in
private theorem coneInv (s : System T A I) (p q) (he : Same T A⁻¹ p q) :
    cone s q = cone s p := by
  obtain ⟨l,hl,hz,ht⟩ := he
  have e {f} {n : ℕ} (hf : Sect T (A^n) f) : f q.1 * q.2^n = f p.1 * p.2^n := by
    rw [hz,ht,hf.2 _ hl,mul_pow]
    simp only [Pi.pow_apply, Pi.inv_apply,inv_pow]
    have h := s.unit l p.1
    field_simp
  funext j
  rcases j with ⟨_ | (_|_),i⟩
  · exact e (s.sg i)
  · exact e (s.sf i)
  · exact e (s.sk i)

omit [Fintype I] in
private theorem coneZero (s : System T A I) (p) : cone s p = 0 ↔ p ∈ zeroSection := by
  change _ ↔ p.2 = 0
  constructor
  · intro h
    obtain ⟨i,hi⟩ := s.cover p.1 p.1
    have he : s.g i p.1 * p.2 ^ 3 = 0 := congrFun h (none,i)
    exact by_contra fun hn => mul_ne_zero hi.1 (pow_ne_zero 3 hn) he
  · intro h
    funext j
    rcases j with ⟨_ | (_|_),i⟩ <;> simp [cone,h]

omit [Fintype I] in
private theorem coneSep (s : System T A I) (p q) (he : cone s p = cone s q)
    (hn : cone s p ≠ 0) : Same T A⁻¹ p q := by
  have hp : p.2 ≠ 0 := mt (coneZero s p).mpr hn
  have hq : q.2 ≠ 0 := mt (coneZero s q).mpr (he ▸ hn)
  obtain ⟨i,hi⟩ := s.cover q.1 p.1
  have ef : s.f i p.1 * p.2 ^ 3 = s.f i q.1 * q.2 ^ 3 := congrFun he (some false,i)
  have eg : s.g i p.1 * p.2 ^ 3 = s.g i q.1 * q.2 ^ 3 := congrFun he (none,i)
  have ek : s.k i p.1 * p.2 ^ 4 = s.k i q.1 * q.2 ^ 4 := congrFun he (some true,i)
  have hl := (hi.2.2 (by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp)
    change s.f i q.1 * s.g i p.1 * p.2^3 = s.f i p.1 * s.g i q.1 * p.2^3
    rw [mul_assoc,eg,mul_right_comm (s.f i p.1),ef]
    ring)).1
  let l := q.1-p.1
  have hz : q.1 = p.1+l := (add_sub_cancel _ _).symm
  refine ⟨l,hl,hz,?_⟩
  have hg := (s.sg i).2 l hl p.1
  have hk := (s.sk i).2 l hl p.1
  rw [← hz] at hg hk
  have gp : s.g i p.1 ≠ 0 := fun h0 => hi.1 (hg.trans (by rw [h0,mul_zero]))
  have kp : s.k i p.1 ≠ 0 := fun h0 => hi.2.1 (hk.trans (by rw [h0,mul_zero]))
  rw [hg, mul_comm _ (s.g i p.1),mul_assoc] at eg
  rw [hk, mul_comm _ (s.k i p.1),mul_assoc] at ek
  have e3 : p.2 ^ 3 = (A l p.1 * q.2) ^ 3 := by
    rw [mul_pow]; exact mul_left_cancel₀ gp eg
  have e4 : p.2 ^ 4 = (A l p.1 * q.2) ^ 4 := by
    rw [mul_pow]; exact mul_left_cancel₀ kp ek
  rw [pow_succ,pow_succ (A l p.1 * q.2) 3,← e3] at e4
  have e1 := mul_left_cancel₀ (pow_ne_zero 3 hp) e4
  change q.2 = (A l p.1)⁻¹ * p.2
  rw [e1,inv_mul_cancel_left₀ (s.unit l p.1)]

private theorem coneProper (s : System T A I) (C : Set (Target I)) (hc : IsCompact C) :
    IsCompact {p | p.1 ∈ T.K ∧ cone s p ∈ C} := by
  let u := fun z i => s.g i z
  have hu : Continuous u := continuous_pi fun i => (s.sg i).1.continuous
  obtain ⟨x,hx,_⟩ := T.reps 0
  obtain ⟨y,_,hy⟩ := T.compact.exists_isMinOn ⟨x,hx⟩ hu.norm.continuousOn
  obtain ⟨i,hi⟩ := s.cover y y
  have hp : 0 < ‖u y‖ := norm_pos_iff.mpr (fun he => hi.1 (congrFun he i))
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  apply (T.compact.prod (isCompact_closedBall (0 : ℂ) (max 1 (B / ‖u y‖)))).of_isClosed_subset
  · exact (T.compact.isClosed.preimage continuous_fst).inter
      (hc.isClosed.preimage (coneD s).continuous)
  intro p h
  refine ⟨h.1,?_⟩
  change p.2 ∈ Metric.closedBall (0 : ℂ) _
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases le_total ‖p.2‖ 1 with he | he
  · exact le_max_of_le_left he
  apply le_max_of_le_right
  rw [le_div_iff₀ hp]
  calc
    ‖p.2‖ * ‖u y‖ ≤ ‖p.2‖ ^ 3 * ‖u p.1‖ :=
      mul_le_mul (le_self_pow₀ he (by decide)) (hy h.1) hp.le (by positivity)
    _ = ‖p.2 ^ 3 • u p.1‖ := by rw [norm_smul,norm_pow]
    _ ≤ ‖cone s p‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro j
      change ‖p.2 ^ 3 * s.g j p.1‖ ≤ _
      rw [mul_comm]
      exact norm_le_pi_norm (cone s p) (none,j)
    _ ≤ B := hB _ h.2

private theorem coneInverse (s : System T A I) (p : Plane) (hp : p ∉ zeroSection) :
    ∃ G : Target I → Plane,
      DifferentiableAt ℂ G (cone s p) ∧ ∀ᶠ q in 𝓝 p, G (cone s q) = q := by
  obtain ⟨i,hi⟩ := s.cover p.1 p.1
  have hg : s.g i p.1 ≠ 0 := hi.1
  have hk : s.k i p.1 ≠ 0 := hi.2.1
  have ht : p.2 ≠ 0 := hp
  let r := s.f i / s.g i
  have dr : deriv r p.1 ≠ 0 := (hi.2.2 rfl).2
  have da : AnalyticAt ℂ r p.1 :=
    ((s.sf i).1.analyticAt _).div ((s.sg i).1.analyticAt _) hg
  let L := da.hasStrictDerivAt.localInverse r _ _ dr
  let R := fun X : Target I => X (some false,i) / X (none,i)
  have hR (q : Plane) (hn : q.2 ≠ 0) : R (cone s q) = r q.1 :=
    mul_div_mul_right _ _ (pow_ne_zero 3 hn)
  let Z := L ∘ R
  have hz : Z (cone s p) = p.1 := by
    unfold Z
    rw [Function.comp_apply,hR p ht]
    exact (da.hasStrictDerivAt.eventually_left_inverse dr).self_of_nhds
  have hg0 : cone s p (none,i) ≠ 0 := mul_ne_zero hg (pow_ne_zero 3 ht)
  have dR : DifferentiableAt ℂ R (cone s p) := by
    unfold R
    simp only [div_eq_mul_inv]
    exact (differentiableAt_apply _ _).mul ((differentiableAt_apply _ _).inv hg0)
  have dZ : DifferentiableAt ℂ Z (cone s p) := by
    apply DifferentiableAt.comp _ _ dR
    rw [hR p ht]
    exact (da.hasStrictDerivAt.to_localInverse dr).hasDerivAt.differentiableAt
  let V := fun X : Target I => X (some true,i) * s.g i (Z X) *
    (X (none,i) * s.k i (Z X))⁻¹
  refine ⟨fun X => (Z X,V X),dZ.prodMk ?_,?_⟩
  · have hkn : s.k i (Z (cone s p)) ≠ 0 := by rwa [hz]
    exact ((differentiableAt_apply _ _).mul (((s.sg i).1 _).comp _ dZ)).mul
      (((differentiableAt_apply _ _).mul (((s.sk i).1 _).comp _ dZ)).inv (mul_ne_zero hg0 hkn))
  · filter_upwards [continuousAt_snd.eventually_ne ht,
      continuousAt_fst.eventually (da.hasStrictDerivAt.eventually_left_inverse dr),
      continuousAt_fst.eventually ((s.sg i).1.continuous.continuousAt.eventually_ne hg),
      continuousAt_fst.eventually ((s.sk i).1.continuous.continuousAt.eventually_ne hk)]
      with q hq hL h1 h2
    have he : Z (cone s q) = q.1 := by
      unfold Z
      rw [Function.comp_apply,hR q hq]
      exact hL
    refine Prod.ext he ?_
    change V (cone s q) = q.2
    unfold V
    rw [he]
    change s.k i q.1 * q.2^4 * s.g i q.1 * (s.g i q.1 * q.2^3 * s.k i q.1)⁻¹ = q.2
    field_simp

omit [Fintype I] in
private theorem shiftSystem (d : ℕ) (p : ℂ) (s : System T (T.j ^ d) I) :
    Nonempty (System T (point T p ^ d) I) := by
  let τ : ℂ → ℂ := fun z => z-p
  have dt : Differentiable ℂ τ := differentiable_id.sub_const p
  have tr {n : ℕ} {f : ℂ → ℂ} (hf : Sect T ((T.j ^ d)^n) f) :
      Sect T ((point T p ^ d)^n) (f ∘ τ) := by
    refine ⟨hf.1.comp dt,fun l hl z => ?_⟩
    simp [τ,point,show z+l-p = z-p+l by ring,hf.2 _ hl]
  refine ⟨⟨fun i => s.f i ∘ τ, fun i => s.g i ∘ τ, fun i => s.k i ∘ τ,
    fun i => tr (s.sf i),fun i => tr (s.sg i),fun i => tr (s.sk i),
    ?_,fun l z => s.unit l (z-p)⟩⟩
  intro z w
  obtain ⟨i,hi⟩ := s.cover (z-p) (w-p)
  refine ⟨i,hi.1,hi.2.1,fun e => ?_⟩
  obtain ⟨hl,hd⟩ := hi.2.2 e
  have D := ((s.sf i).1 (z-p)).hasDerivAt.div ((s.sg i).1 (z-p)).hasDerivAt
    (show s.g i (z-p) ≠ 0 from hi.1)
  have H := D.differentiableAt.hasDerivAt.comp (h := τ) z ((hasDerivAt_id' z).sub_const p)
  refine ⟨?_,ne_of_eq_of_ne H.deriv (by simpa only [mul_one] using hd)⟩
  change z-p-(w-p) ∈ T.Γ at hl
  rwa [sub_sub_sub_cancel_right] at hl

private theorem logForm (h : Line T A) : normal A = A ∧ LogVolume T A := by
  constructor
  · funext l z
    simp [normal]
  refine ⟨fun _ => 1,differentiable_const _,fun _ => one_ne_zero,?_⟩
  intro l hl z t ht
  have ha : A l z ≠ 0 := by
    obtain ⟨r,hr⟩ := metricExists h
    intro he
    have H := hr.2.2 l hl z
    rw [he,norm_zero,zero_mul] at H
    exact (hr.2.1 _).ne' H
  simp [jac]
  field_simp

private theorem zeroElliptic (T : Torus) (A : Factor) : Elliptic T A zeroSection := by
  refine ⟨T,id,fun _ => 0,differentiable_id,differentiable_const _,fun x => .inl (by simp),
    fun l hl => ⟨l,hl,fun x => ⟨rfl,by simp⟩⟩,?_,?_⟩
  · rintro x y ⟨l,hl,he,_⟩
    change y = x+l at he
    simpa [he] using hl
  ext p
  constructor
  · intro hp
    change p.2 = 0 at hp
    exact ⟨p.1,0,T.Γ.zero_mem,by simp,by simp [hp]⟩
  · rintro ⟨x,l,_,_,ht⟩
    exact ht.trans (mul_zero _)

private theorem localOfGlobal (h : Blowdown T A zeroSection) :
    LocalCollapse T A zeroSection := by
  obtain ⟨J,inst,F,hd,inv,fib,sep,_⟩ := h
  exact ⟨univ,isOpen_univ,subset_univ _,J,inst,F,fun p _ => hd p,
    fun p _ q he => ⟨mem_univ _,inv p q he⟩,fun p _ => fib p,fun p _ q _ => sep p q⟩

private theorem quotientProper (s : System T A I) :
    ∃ π : Quot (Same T A⁻¹) → Target I, IsProperMap π ∧
      ∀ p, π (Quot.mk _ p) = cone s p := by
  let π := Quot.lift (cone s) (fun p q (e : Same T A⁻¹ p q) => (coneInv s p q e).symm)
  refine ⟨π,isProperMap_iff_isCompact_preimage.mpr ⟨continuous_quot_lift _ (coneD s).continuous,?_⟩,
    fun _ => rfl⟩
  intro C hc
  have eq : π ⁻¹' C = Quot.mk (Same T A⁻¹) '' {p | p.1 ∈ T.K ∧ cone s p ∈ C} := by
    ext u
    induction u using Quot.inductionOn with
    | h p =>
      constructor
      · intro hp
        obtain ⟨y,hy,hl⟩ := T.reps p.1
        let q := (y,A (p.1-y) y * p.2)
        have he : Same T A⁻¹ q p := ⟨_,hl,(add_sub_cancel _ _).symm,
          (inv_mul_cancel_left₀ (s.unit _ _) _).symm⟩
        exact ⟨q,⟨hy,by rw [← coneInv s q p he]; exact hp⟩,Quot.sound he⟩
      · rintro ⟨q,⟨_,hq⟩,he⟩
        rw [← he]
        exact hq
  rw [eq]
  exact (coneProper s C hc).image continuous_quot_mk

private theorem negative (T : Torus) (p : ℂ) (d : ℕ) (hd : 0 < d) :
    Ample T (point T p ^ d) ∧ ¬ Ample T (point T p ^ d)⁻¹ ∧
    Blowdown T (point T p ^ d)⁻¹ zeroSection := by
  obtain ⟨J,inst,⟨s⟩⟩ := systemExists T d hd
  obtain ⟨u⟩ := shiftSystem d p s
  obtain ⟨r,hr,h1⟩ := posWeight T p d
  exact ⟨ampleOfSystem u,noAmple hr h1,Option Bool × J,inferInstance,cone u,coneD u,
    coneInv u,coneZero u,coneSep u,quotientProper u,coneInverse u⟩

private theorem quotientEq (h : Line T A) (p q : Plane) :
    Quot.mk (Same T A) p = Quot.mk _ q ↔ Same T A p q := by
  have law (l) (hl : l ∈ T.Γ) (k) (hk : k ∈ T.Γ) (z) :
      A (l+k) z = A l (z+k) * A k z := by
    rcases h with ⟨d,u,_,rfl | rfl⟩ | ⟨χ,_,hc,rfl⟩
    · simp [point,T.cocycle l hl k hk (z-u),show z+k-u = z-u+k by ring,mul_pow]
    · simp [point,T.cocycle l hl k hk (z-u),show z+k-u = z-u+k by ring,mul_pow,mul_comm]
    · exact hc _ hl _ hk
  have trans {a b c} (ab : Same T A a b) (bc : Same T A b c) : Same T A a c := by
    obtain ⟨k,hk,h1,h2⟩ := ab
    obtain ⟨l,hl,h3,h4⟩ := bc
    refine ⟨l+k,T.Γ.add_mem hl hk,?_,?_⟩
    · rw [h3,h1]; ring
    · rw [h4,h2,h1,law l hl k hk,mul_assoc]
  have sym {a b} (ab : Same T A a b) : Same T A b a := by
    obtain ⟨l,hl,hz,ht⟩ := ab
    have he := law (-l) (T.Γ.neg_mem hl) l hl a.1
    rw [neg_add_cancel,reflex h] at he
    exact ⟨-l,T.Γ.neg_mem hl,by simp [hz],by rw [hz,ht,← mul_assoc,← he,one_mul]⟩
  let F : Quot (Same T A) → Prop := Quot.lift (Same T A p) (fun _ _ e =>
    propext ⟨fun a => trans a e,fun b => trans b (sym e)⟩)
  exact ⟨fun he => Eq.mp (congrArg F he) (selfSame h p),Quot.sound⟩

private theorem pointDivisor (T : Torus) (p : ℂ) :
    ∃ f, Sect T (point T p) f ∧ (∀ z, f z = 0 ↔ z-p ∈ T.Γ) ∧ deriv f p ≠ 0 := by
  refine ⟨fun z => T.θ (z-p),⟨T.entire.comp (differentiable_id.sub_const p),?_⟩,
    fun z => T.zeros _,?_⟩
  · intro l hl z
    dsimp only [point]
    rw [show z+l-p = z-p+l by ring,T.law l hl]
  · have D := (T.entire (p-p)).hasDerivAt.comp (h := fun x => x-p) p
      ((hasDerivAt_id' p).sub_const p)
    exact ne_of_eq_of_ne D.deriv (by simpa using T.simple)

theorem OMA.solution : type_of% @OMA.S_mo_268988.main := by
  intro T A h
  have criterion : Ample T A⁻¹ ↔ ∃ d : ℕ, ∃ p : ℂ, 0 < d ∧ A = (point T p ^ d)⁻¹ := by
    constructor
    · intro ha
      exact (weights h).resolve_left (fun ⟨_,hr,h1⟩ => noAmple hr h1 ha)
    · rintro ⟨d,p,hd,rfl⟩
      rw [inv_inv]
      exact (negative T p d hd).1
  have nec (hc : LocalCollapse T A zeroSection) : Ample T A⁻¹ ∧ ¬ Ample T A := by
    obtain ⟨d,p,hd,he⟩ := (weights h).resolve_left (fun ⟨_,hr,h1⟩ => noCollapse hr h1 hc)
    exact ⟨criterion.mpr ⟨d,p,hd,he⟩,he.symm ▸ (negative T p d hd).2.1⟩
  have suff (ha : Ample T A⁻¹) : Blowdown T A zeroSection := by
    obtain ⟨d,p,hd,rfl⟩ := criterion.mp ha
    exact (negative T p d hd).2.2
  exact ⟨quotientEq h,pointDivisor T,(logForm h).1,(logForm h).2,fun E => by
    constructor
    · rintro ⟨he,hc⟩
      have H := uniqueCurve h he hc
      exact ⟨H,nec (H ▸ hc)⟩
    · rintro ⟨rfl,ha,_⟩
      exact ⟨zeroElliptic T A,localOfGlobal (suff ha)⟩,
    ⟨suff,fun hc => (nec (localOfGlobal hc)).1⟩,criterion⟩
