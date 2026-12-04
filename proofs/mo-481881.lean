import OMAStatements.S_mo_481881
open Set Filter Complex
open scoped Topology
namespace OMA.S_mo_481881
abbrev S := Icc (0 : ℝ) 1
abbrev A := Icc (0 : ℝ) (1/2)
abbrev B := Icc (1/2 : ℝ) 1
lemma uS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by norm_num)
lemma uA : UniqueDiffOn ℝ A := uniqueDiffOn_Icc (by norm_num)
lemma uB : UniqueDiffOn ℝ B := uniqueDiffOn_Icc (by norm_num)
lemma sAB : A ∪ B = S := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
lemma aS : A ⊆ S := by rw [← sAB]; exact subset_union_left
lemma bS : B ⊆ S := by rw [← sAB]; exact subset_union_right

lemma energy_deriv {s : Set ℝ} {f g : ℝ → ℂ} {x : ℝ} {w : ℂ}
    (hf : HasDerivWithinAt f (g x) s x) (hg : HasDerivWithinAt g w s x) :
    HasDerivWithinAt (fun y => (g y).re * (f y).re + (g y).im * (f y).im)
      ((g x).re ^ 2 + (g x).im ^ 2 + (w.re * (f x).re + w.im * (f x).im)) s x := by
  have hr {j : ℝ → ℂ} {k : ℂ} (h : HasDerivWithinAt j k s x) : HasDerivWithinAt (fun y => (j y).re) k.re s x :=
    reCLM.hasFDerivAt.comp_hasDerivWithinAt x h
  have hi {j : ℝ → ℂ} {k : ℂ} (h : HasDerivWithinAt j k s x) : HasDerivWithinAt (fun y => (j y).im) k.im s x :=
    imCLM.hasFDerivAt.comp_hasDerivWithinAt x h
  convert ((hr hg).mul (hr hf)).add ((hi hg).mul (hi hf)) using 1 <;> first | rfl | ring

lemma energy_eq {ε r : ℝ} {z f w : ℂ} (he : 0 < ε)
    (h : (ε : ℂ)^2 * w + Complex.I * (r : ℂ) * f = z * f) :
    w.re * f.re + w.im * f.im = (z.re / ε^2) * (f.re^2 + f.im^2) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 he.ne')]
  linear_combination f.re * h1 + f.im * h2

lemma energy_upper {ε : ℝ} (he : 0 < ε) {z : ℂ} (hz : z ∈ neumannEigenvalues ε) : z.re ≤ 0 := by
  obtain ⟨f, h1, hA, hB, h0, hE, ⟨x, hx, hnx⟩, hh⟩ := hz
  by_contra! hp
  let g := derivWithin f S
  let Q := fun y => (g y).re * (f y).re + (g y).im * (f y).im
  have hf : DifferentiableOn ℝ f S := h1.differentiableOn (by norm_num)
  have cg : ContinuousOn g S := by
    simpa [g, iteratedDerivWithin_one] using h1.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) uS
  have cQ : ContinuousOn Q S := ((continuous_re.comp_continuousOn cg).mul (continuous_re.comp_continuousOn h1.continuousOn)).add ((continuous_im.comp_continuousOn cg).mul (continuous_im.comp_continuousOn h1.continuousOn))
  have step (s : Set ℝ) (hs : s ⊆ S) (us : UniqueDiffOn ℝ s) (h2 : ContDiffOn ℝ 2 f s) (y : ℝ) (hy : y ∈ s) (hy' : (if y < (1/2 : ℝ) then A else B) = s) :
      HasDerivWithinAt Q ((g y).re^2 + (g y).im^2 + (z.re / ε^2)*((f y).re^2 + (f y).im^2)) s y := by
    have hfg : HasDerivWithinAt f (g y) s y := (hf y (hs hy)).hasDerivWithinAt.mono hs
    have dg : DifferentiableOn ℝ (derivWithin f s) s := by
      simpa [iteratedDerivWithin_one] using h2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) us
    have hg : HasDerivWithinAt g (iteratedDerivWithin 2 f s y) s y := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      apply (dg y hy).hasDerivWithinAt.congr_of_mem _ hy
      intro t ht
      exact ((hf t (hs ht)).hasDerivWithinAt.mono hs).derivWithin (us t ht) |>.symm
    have eqn := hh y (hs hy)
    change (ε : ℂ)^2 * (if y < (1/2 : ℝ) then iteratedDerivWithin 2 f A y else iteratedDerivWithin 2 f B y) + Complex.I * (V y : ℂ) * f y = z * f y at eqn
    have eqn' : (ε : ℂ)^2 * iteratedDerivWithin 2 f s y + Complex.I * (V y : ℂ) * f y = z * f y := by
      split at hy' <;> rename_i H <;> subst s
      · rwa [if_pos H] at eqn
      · rwa [if_neg H] at eqn
    rw [← energy_eq he eqn']
    exact energy_deriv hfg hg
  have qm (s : Set ℝ) (hs : s ⊆ S) (us : UniqueDiffOn ℝ s) (h2 : ContDiffOn ℝ 2 f s)
      (cv : Convex ℝ s) (hside : ∀ y ∈ interior s, (if y < (1/2 : ℝ) then A else B) = s) : MonotoneOn Q s := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg cv (cQ.mono hs)
    · intro y hy
      exact (step s hs us h2 y (interior_subset hy) (hside y hy)).mono interior_subset
    · intro y hy
      positivity
  have qA := qm A aS uA hA (convex_Icc ..) (by intro y hy; rw [interior_Icc] at hy; exact if_pos hy.2)
  have qB := qm B bS uB hB (convex_Icc ..) (by intro y hy; rw [interior_Icc] at hy; exact if_neg (not_lt.mpr hy.1.le))
  have q0 : Q 0 = 0 := by simp [Q, g, h0]
  have q1 : Q 1 = 0 := by simp [Q, g, hE]
  have midA : (1/2 : ℝ) ∈ A := by norm_num [A]
  have midB : (1/2 : ℝ) ∈ B := by norm_num [B]
  have hmid : Q (1/2) = 0 := le_antisymm (qB midB (by norm_num [B]) (by norm_num) |>.trans_eq q1) (q0.symm.le.trans (qA (by norm_num [A]) midA (by norm_num)))
  have qAz : EqOn Q (fun _ => 0) A := by
    intro y hy
    exact le_antisymm ((qA hy midA hy.2).trans_eq hmid) (q0.symm.le.trans (qA (by norm_num [A]) hy hy.1))
  have qBz : EqOn Q (fun _ => 0) B := by
    intro y hy
    exact le_antisymm ((qB hy (by norm_num [B]) hy.2).trans_eq q1) (hmid.symm.le.trans (qB midB hy hy.1))
  have vanish (s : Set ℝ) (hs : s ⊆ S) (us : UniqueDiffOn ℝ s) (h2 : ContDiffOn ℝ 2 f s)
      (qz : EqOn Q (fun _ => 0) s) (y : ℝ) (hy : y ∈ s) (hside : (if y < (1/2 : ℝ) then A else B) = s) : f y = 0 := by
    have d := (step s hs us h2 y hy hside).derivWithin (us y hy)
    have d0 := ((hasDerivWithinAt_const y s (0 : ℝ)).congr_of_mem qz hy).derivWithin (us y hy)
    rw [d0] at d
    by_contra hn
    have hj : 0 < (f y).re^2 + (f y).im^2 := by
      by_contra! hle
      apply hn
      apply Complex.ext <;> simp only [zero_re, zero_im] <;> nlinarith [sq_nonneg (f y).re, sq_nonneg (f y).im]
    have hpos : 0 < (z.re / ε^2) * ((f y).re^2 + (f y).im^2) := by positivity
    linarith [sq_nonneg (g y).re, sq_nonneg (g y).im]
  apply hnx
  by_cases h : x < (1/2 : ℝ)
  · exact vanish A aS uA hA qAz x ⟨hx.1, h.le⟩ (if_pos h)
  · exact vanish B bS uB hB qBz x ⟨le_of_not_gt h, hx.2⟩ (if_neg h)

lemma cosh_derivs (k c d : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => d * cosh (k * (y : ℂ) + c)) (d * (sinh (k * (x : ℂ) + c) * k)) x ∧
    HasDerivAt (fun y : ℝ => d * (sinh (k * (y : ℂ) + c) * k)) (k^2 * (d * cosh (k * (x : ℂ) + c))) x := by
  have h : HasDerivAt (fun y : ℂ => k * y + c) k (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul k).add_const c
  constructor
  · exact (((Complex.hasDerivAt_cosh _).comp _ h).const_mul d).comp_ofReal
  · exact (((((Complex.hasDerivAt_sinh _).comp _ h).mul_const k).const_mul d).congr_deriv (by ring)).comp_ofReal

lemma cosh_smooth (k c d : ℂ) : ContDiff ℝ 2 (fun y : ℝ => d * cosh (k * (y : ℂ) + c)) := by
  have h : ContDiff ℂ 2 (fun y : ℂ => d * cosh (k * y + c)) := by fun_prop
  have h' : ContDiff ℝ 2 (fun y : ℝ => (y : ℂ)) := ofRealCLM.contDiff
  exact (h.restrict_scalars ℝ).comp h'

lemma glue_eigen {ε : ℝ} {z : ℂ} {l r l' r' : ℝ → ℂ}
    (cl : ContDiff ℝ 2 l) (cr : ContDiff ℝ 2 r)
    (hl : ∀ x, HasDerivAt l (l' x) x) (hr : ∀ x, HasDerivAt r (r' x) x)
    (hl2 : ∀ x, HasDerivAt l' (((z - Complex.I) / (ε : ℂ)^2) * l x) x)
    (hr2 : ∀ x, HasDerivAt r' (((z + Complex.I) / (ε : ℂ)^2) * r x) x)
    (he : (ε : ℂ) ≠ 0) (h0 : l' 0 = 0) (h1 : r' 1 = 0)
    (hv : l (1/2) = r (1/2)) (hd : l' (1/2) = r' (1/2)) (hn : l 0 ≠ 0) :
    z ∈ neumannEigenvalues ε := by
  let f := fun x : ℝ => if x < 1/2 then l x else r x
  let g := fun x : ℝ => if x < 1/2 then l' x else r' x
  have side (p q : ℝ → ℂ) (h : p (1/2) = q (1/2)) :
      EqOn (fun x : ℝ => if x < 1/2 then p x else q x) p A ∧
      EqOn (fun x : ℝ => if x < 1/2 then p x else q x) q B := by
    constructor
    · intro x hx
      rcases lt_or_eq_of_le hx.2 with hx | rfl
      · exact if_pos hx
      · exact (if_neg (lt_irrefl (1/2 : ℝ))).trans h.symm
    · intro x hx
      exact if_neg (not_lt.mpr hx.1)
  have fl : EqOn f l A := (side l r hv).1
  have fr : EqOn f r B := (side l r hv).2
  have gl : EqOn g l' A := (side l' r' hd).1
  have gr : EqOn g r' B := (side l' r' hd).2
  have dS (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt f (g x) S x := by
    rcases lt_trichotomy x (1/2 : ℝ) with H | rfl | H
    · have hE : f =ᶠ[𝓝 x] l := by
        filter_upwards [Iio_mem_nhds H] with y hy
        exact if_pos hy
      change HasDerivWithinAt f (if x < 1/2 then l' x else r' x) S x
      rw [if_pos H]
      exact ((hl x).congr_of_eventuallyEq hE).hasDerivWithinAt
    · rw [← sAB]
      have xA : (1/2 : ℝ) ∈ A := by norm_num [A]
      have xB : (1/2 : ℝ) ∈ B := by norm_num [B]
      rw [gr xB]
      exact ((hd ▸ (hl _).hasDerivWithinAt.congr_of_mem fl xA) : HasDerivWithinAt f (r' (1/2)) A (1/2)).union ((hr _).hasDerivWithinAt.congr_of_mem fr xB)
    · have hE : f =ᶠ[𝓝 x] r := by
        filter_upwards [Ioi_mem_nhds H] with y hy
        exact if_neg (not_lt.mpr (le_of_lt hy))
      change HasDerivWithinAt f (if x < 1/2 then l' x else r' x) S x
      rw [if_neg (not_lt.mpr H.le)]
      exact ((hr x).congr_of_eventuallyEq hE).hasDerivWithinAt
  have dg : EqOn (derivWithin f S) g S := fun x hx => (dS x hx).derivWithin (uS x hx)
  have cL : ContinuousOn l' A := fun x _ => (hl2 x).continuousAt.continuousWithinAt
  have cR : ContinuousOn r' B := fun x _ => (hr2 x).continuousAt.continuousWithinAt
  have cg : ContinuousOn g S := by
    rw [← sAB]
    exact (cL.congr gl).union_of_isClosed (cR.congr gr) isClosed_Icc isClosed_Icc
  have df : ContDiffOn ℝ 1 f S := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_derivWithin uS]
    exact ⟨fun x hx => (dS x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr (cg.congr dg)⟩
  have d2 (s : Set ℝ) (us : UniqueDiffOn ℝ s) (p p' : ℝ → ℂ) (k : ℂ)
      (ep : EqOn f p s) (hp : ∀ x, HasDerivAt p (p' x) x) (hp' : ∀ x, HasDerivAt p' (k * p x) x)
      (x : ℝ) (hx : x ∈ s) : iteratedDerivWithin 2 f s x = k * f x := by
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one, ep hx]
    refine ((hp' x).hasDerivWithinAt.congr_of_mem (fun y hy => ?_) hx).derivWithin (us x hx)
    exact ((hp y).hasDerivWithinAt.congr_of_mem ep hy).derivWithin (us y hy)
  refine ⟨f, df, cl.contDiffOn.congr fl, cr.contDiffOn.congr fr, ?_, ?_, ⟨0, by norm_num [S], ?_⟩, ?_⟩
  · exact (dg (x := 0) (by norm_num [S])).trans ((gl (x := 0) (by norm_num [A])).trans h0)
  · exact (dg (x := 1) (by norm_num [S])).trans ((gr (x := 1) (by norm_num [B])).trans h1)
  · simpa [f] using hn
  · intro x hx
    change (ε : ℂ)^2 * (if x < (1/2 : ℝ) then iteratedDerivWithin 2 f A x else iteratedDerivWithin 2 f B x) + Complex.I * (V x : ℂ) * f x = z * f x
    by_cases H : x < (1/2 : ℝ)
    · rw [if_pos H, d2 A uA l l' _ fl hl hl2 x ⟨hx.1, H.le⟩]
      simp only [V, if_pos H, ofReal_one, mul_one]
      field_simp
      ring
    · rw [if_neg H, d2 B uB r r' _ fr hr hr2 x ⟨le_of_not_gt H, hx.2⟩]
      simp only [V, if_neg H, ofReal_neg, ofReal_one]
      field_simp
      ring

lemma exp_cosh_sinh (v q : ℂ) (hq : q = exp (-(2*v))) :
    cosh v = exp v * (1 + q) / 2 ∧ sinh v = exp v * (1 - q) / 2 := by
  have hh : exp (-v) = exp v * q := by rw [hq, ← exp_add]; congr 1; ring
  rw [Complex.cosh, Complex.sinh, hh]
  constructor <;> ring

lemma explicit_eigen {ε : ℝ} {a b q : ℂ} (he : (ε : ℂ) ≠ 0)
    (hb : b^2 = (2*(ε : ℂ)*a)^2 + 2*Complex.I) (hq : q = exp (-b/(ε : ℂ))) (hq1 : 1+q ≠ 0)
    (hm : b*(1-q)*cosh a + 2*(ε : ℂ)*a*(1+q)*sinh a = 0) :
    (Complex.I + (2*(ε : ℂ)*a)^2) ∈ neumannEigenvalues ε := by
  let k := -b/(ε : ℂ)
  let v := b/(2*(ε : ℂ))
  let z := Complex.I + (2*(ε : ℂ)*a)^2
  have hqv : q = exp (-(2*v)) := by rw [hq]; congr 1; dsimp [v]; ring
  obtain ⟨hc,hs⟩ := exp_cosh_sinh v q hqv
  have hv : cosh v ≠ 0 := by rw [hc]; exact div_ne_zero (mul_ne_zero (exp_ne_zero _) hq1) (by norm_num)
  have ha : (2*a)^2 = (z-Complex.I)/(ε : ℂ)^2 := by dsimp [z]; field_simp; ring
  have hk : k^2 = (z+Complex.I)/(ε : ℂ)^2 := by dsimp [k,z]; field_simp; rw [hb]; ring
  have hd : cosh v * (sinh a * (2*a)) = cosh a * (sinh v * k) := by
    rw [hc,hs]
    dsimp [k]
    field_simp
    linear_combination hm
  have harg : k * ((↑(1/2 : ℝ)) : ℂ) + -k = v := by
    dsimp [k,v]
    push_cast
    ring
  have hargL : 2*a*((↑(1/2 : ℝ)) : ℂ)+0 = a := by push_cast; ring
  refine glue_eigen (z := z) (cosh_smooth (2*a) 0 (cosh v)) (cosh_smooth k (-k) (cosh a))
    (fun x => (cosh_derivs (2*a) 0 (cosh v) x).1) (fun x => (cosh_derivs k (-k) (cosh a) x).1) ?_ ?_ he ?_ ?_ ?_ ?_ ?_
  · intro x; rw [← ha]; exact (cosh_derivs (2*a) 0 (cosh v) x).2
  · intro x; rw [← hk]; exact (cosh_derivs k (-k) (cosh a) x).2
  · simp
  · simp
  · rw [hargL, harg, mul_comm]
  · rw [hargL, harg]; exact hd
  · simpa using hv

lemma generic_root {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    {F : ℂ × P → ℂ} {a : ℂ} {p : P} {d : ℂ}
    (hF : ContDiffAt ℂ 1 F (a,p)) (hzero : F (a,p) = 0)
    (hder : HasDerivAt (fun u => F (u,p)) d a) (hd : d ≠ 0)
    {s : Set (ℂ × P)} (hs : s ∈ 𝓝 (a,p)) :
    ∀ᶠ q in 𝓝 p, ∃ u, (u,q) ∈ s ∧ F (u,q) = 0 := by
  let D := fderiv ℂ F (a,p)
  have hD : HasStrictFDerivAt F D (a,p) := hF.hasStrictFDerivAt one_ne_zero
  have ha (z : ℂ) : D (z,0) = z*d := by
    have h₀ : HasDerivAt (fun u : ℂ => (u,p)) (1,0) a := by
      exact (hasDerivAt_id a).prodMk (hasDerivAt_const a p)
    have hh := hD.hasFDerivAt.comp_hasDerivAt a h₀
    have heq : D (1,0) = d := hh.unique hder
    have hs' : (z, (0 : P)) = z • ((1 : ℂ),(0 : P)) := by simp
    rw [hs', map_smul, heq, smul_eq_mul]
  let G := fun x : ℂ × P => (F x, x.2)
  let E := D.prod (ContinuousLinearMap.snd ℂ ℂ P)
  have hG : HasStrictFDerivAt G E (a,p) := hD.prodMk (ContinuousLinearMap.snd ℂ ℂ P).hasStrictFDerivAt
  have hsurj : Function.Surjective E := by
    rintro ⟨z,q⟩
    refine ⟨((z - D (0,q))/d, q), ?_⟩
    change (D ((z - D (0,q))/d, q), q) = (z,q)
    congr 1
    conv_lhs => rw [show ((z - D (0,q))/d,q) = ((z - D (0,q))/d,0) + (0,q) by simp]
    rw [map_add, ha, div_mul_cancel₀ _ hd, sub_add_cancel]
  have H := hG.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  have hi : G '' s ∈ 𝓝 (0,p) := by
    change Filter.map G (𝓝 (a,p)) = 𝓝 (F (a,p),p) at H
    rw [← hzero, ← H]
    exact image_mem_map hs
  filter_upwards [(continuous_const.prodMk continuous_id : Continuous (fun q : P => ((0 : ℂ),q))).continuousAt (x := p) hi] with q hq
  rcases hq with ⟨⟨u,v⟩, huv, hv⟩
  change (F (u,v),v) = (0,q) at hv
  obtain ⟨h1,h2⟩ := Prod.mk.inj hv
  subst v
  exact ⟨u,huv,h1⟩

abbrev b0 : ℂ := 1 + Complex.I
noncomputable abbrev a0 : ℂ := ((Real.pi : ℂ) / 2) * Complex.I
noncomputable abbrev den (x : ℂ × (ℂ × ℂ)) : ℂ := 1 - x.2.1^2 * x.1^2
noncomputable abbrev aa (x : ℂ × (ℂ × ℂ)) : ℂ := b0*x.1 / den x
noncomputable abbrev hfun (x : ℂ × (ℂ × ℂ)) : ℂ := 2*b0*x.1^2 / den x
noncomputable abbrev bb (x : ℂ × (ℂ × ℂ)) : ℂ := b0 + x.2.1^2 * hfun x
noncomputable abbrev qq (x : ℂ × (ℂ × ℂ)) : ℂ := x.2.2 * exp (-x.2.1 * hfun x)
noncomputable abbrev zz (x : ℂ × (ℂ × ℂ)) : ℂ := Complex.I + (2*x.2.1*aa x)^2
noncomputable def matching (x : ℂ × (ℂ × ℂ)) : ℂ :=
  bb x * (1 - qq x) * cosh (aa x) + 2*x.2.1*aa x * (1+qq x) * sinh (aa x)
lemma b0ne : b0 ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num at this
lemma b0sq : b0^2 = 2*Complex.I := by
  calc
    b0^2 = 1 + 2*Complex.I + Complex.I^2 := by ring
    _ = 2*Complex.I := by rw [I_sq]; ring
lemma root_ab (x : ℂ × (ℂ × ℂ)) (hd : den x ≠ 0) : bb x ^ 2 = (2*x.2.1*aa x)^2 + 2*Complex.I := by
  trans (2*x.2.1*aa x)^2 + b0^2
  · unfold bb hfun aa
    field_simp [hd]
    try unfold den
    ring
  · rw [b0sq]
lemma root_qq {e u : ℂ} (he : e ≠ 0) :
    qq (u,e,exp (-b0/e)) = exp (-bb (u,e,exp (-b0/e))/e) := by
  unfold qq bb
  dsimp only
  rw [← exp_add]
  congr 1
  field_simp
  ring
lemma q_tendsto : Tendsto (fun ε : ℝ => exp (-b0/(ε : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [b0, Function.comp_def, Complex.norm_exp, div_eq_mul_inv, ← ofReal_inv, Complex.mul_re] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))))
lemma center_a : b0*(a0/b0) = a0 := by field_simp [b0ne]
lemma center_cosh : cosh a0 = 0 := by rw [a0, cosh_mul_I, cos_pi_div_two]
lemma center_sinh : sinh a0 = Complex.I := by rw [a0, sinh_mul_I, sin_pi_div_two, one_mul]
lemma matching_center : matching (a0/b0,0,0) = 0 := by
  simp [matching, aa, den, bb, qq, center_a, center_cosh]
lemma matching_deriv : HasDerivAt (fun u : ℂ => matching (u,0,0)) (b0*(Complex.I*b0)) (a0/b0) := by
  have h : HasDerivAt (fun u : ℂ => b0*u) b0 (a0/b0) := by simpa using (hasDerivAt_id (a0/b0)).const_mul b0
  have h' := ((hasDerivAt_cosh (b0*(a0/b0))).comp (a0/b0) h).const_mul b0
  rw [center_a, center_sinh] at h'
  simpa [matching, aa, den, bb, qq, Function.comp_def] using h'
lemma matching_smooth : ContDiffAt ℂ 1 matching (a0/b0,0,0) := by
  unfold matching aa bb qq hfun den
  fun_prop (disch := norm_num)
lemma zcontinuous : ContinuousAt zz (a0/b0,0,0) := by
  unfold zz aa den
  fun_prop (disch := norm_num)
lemma qcontinuous : ContinuousAt qq (a0/b0,0,0) := by
  unfold qq hfun den
  fun_prop (disch := norm_num)

set_option maxHeartbeats 3000000 in
lemma near_eigen (r : ℝ) (hr : r < 0) : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ),
    ∃ a b q : ℂ, 0 < ε ∧ b^2 = (2*(ε : ℂ)*a)^2 + 2*Complex.I ∧ q = exp (-b/(ε : ℂ)) ∧
      1+q ≠ 0 ∧ b*(1-q)*cosh a + 2*(ε : ℂ)*a*(1+q)*sinh a = 0 ∧
      r < (Complex.I + (2*(ε : ℂ)*a)^2).re := by
  let s := {x : ℂ × (ℂ × ℂ) | den x ≠ 0 ∧ 1 + qq x ≠ 0 ∧ r < (zz x).re}
  have hden : Continuous den := by unfold den; fun_prop
  have hD : ∀ᶠ x in 𝓝 (a0/b0, (0 : ℂ), (0 : ℂ)), den x ≠ 0 :=
    hden.continuousAt.eventually_ne (by simp [den])
  have hcq : ContinuousAt (fun x => (1 : ℂ) + qq x) (a0/b0, (0 : ℂ), (0 : ℂ)) := continuousAt_const.add qcontinuous
  have hQ : ∀ᶠ x in 𝓝 (a0/b0, (0 : ℂ), (0 : ℂ)), 1 + qq x ≠ 0 :=
    hcq.eventually_ne (by simp [qq])
  have hcz : ContinuousAt (fun x => (zz x).re) (a0/b0, (0 : ℂ), (0 : ℂ)) := continuous_re.continuousAt.comp zcontinuous
  have hZ : ∀ᶠ x in 𝓝 (a0/b0, (0 : ℂ), (0 : ℂ)), r < (zz x).re :=
    hcz.tendsto.eventually (Ioi_mem_nhds (by simpa [zz] using hr))
  have hh := generic_root matching_smooth matching_center matching_deriv (mul_ne_zero b0ne (mul_ne_zero I_ne_zero b0ne)) (s := s) (hD.and (hQ.and hZ))
  have tc : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [(tc.prodMk_nhds q_tendsto).eventually hh, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε he
  obtain ⟨u, ⟨h1,h2,h3⟩, hm⟩ := hε
  let x : ℂ × (ℂ × ℂ) := (u, (ε : ℂ), exp (-b0/(ε : ℂ)))
  exact ⟨aa x, bb x, qq x, he, root_ab x h1, root_qq (ofReal_ne_zero.mpr (ne_of_gt he)), h2, hm, h3⟩

lemma spectrum_bdd {ε : ℝ} (he : 0 < ε) : BddAbove (Complex.re '' neumannEigenvalues ε) := by
  refine ⟨0, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  exact energy_upper he hz

lemma ev_lower (r : ℝ) (hr : r < 0) : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), r < L ε := by
  filter_upwards [near_eigen r hr] with ε hε
  obtain ⟨a,b,q,he,hb,hq,hq1,hm,hlt⟩ := hε
  have hz := explicit_eigen (ofReal_ne_zero.mpr he.ne') hb hq hq1 hm
  exact hlt.trans_le (le_csSup (spectrum_bdd he) (mem_image_of_mem Complex.re hz))

lemma ev_upper : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), L ε ≤ 0 := by
  filter_upwards [near_eigen (-1) (by norm_num)] with ε hε
  obtain ⟨a,b,q,he,hb,hq,hq1,hm,_⟩ := hε
  have hz := explicit_eigen (ofReal_ne_zero.mpr he.ne') hb hq hq1 hm
  have hn : (Complex.re '' neumannEigenvalues ε).Nonempty := ⟨_, mem_image_of_mem Complex.re hz⟩
  change sSup (Complex.re '' neumannEigenvalues ε) ≤ 0
  apply csSup_le hn
  rintro x ⟨z, hz, rfl⟩
  exact energy_upper he hz
end OMA.S_mo_481881

open OMA.S_mo_481881

theorem OMA.solution : type_of% @OMA.S_mo_481881.main := by
  apply tendsto_order.mpr
  exact ⟨ev_lower, fun r hr => ev_upper.mono (fun _ h => h.trans_lt hr)⟩