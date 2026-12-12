import OMAStatements.S_mo_215692
open OMA.S_mo_215692 Set MeasureTheory Real Filter
open scoped Topology

private def SmallAtInfinity (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ b : ℝ, ∃ t, b < t ∧ |f t| < ε

private lemma small_of_sq {f : ℝ → ℝ}
    (hi : IntegrableOn (fun t => f t ^ 2) (Ioi 0)) : SmallAtInfinity f := by
  intro ε he b
  by_contra! hn
  let c := max b 0 + 1
  have hb : b < c := by unfold c; linarith [le_max_left b 0]
  have hc : 0 < c := by unfold c; linarith [le_max_right b 0]
  have hi' := hi.mono_set (show Ici c ⊆ Ioi 0 from fun _ ht => hc.trans_le ht)
  have hk : IntegrableOn (fun _ : ℝ => ε^2) (Ici c) := by
    apply Integrable.mono' hi' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg ε)]
    simpa using pow_le_pow_left₀ he.le (hn t (hb.trans_le ht)) 2
  simp [integrableOn_const_iff,he.ne'] at hk

private lemma anti {D : Set ℝ} (hD : Ioi 0 ⊆ D) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ D f) (hs : SmallAtInfinity f) : AntitoneOn f D := by
  intro x hx y _ hxy
  by_contra! h
  have hlt : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ h)
  let m := (f y - f x) / (y-x)
  have hm : 0 < m := div_pos (sub_pos.mpr h) (sub_pos.mpr hlt)
  obtain ⟨z,hz,hz'⟩ := hs 1 zero_lt_one (max 0 (y + (1+|f y|)/m))
  have h0 : 0 < z := (le_max_left _ _).trans_lt hz
  have hyz : (1+|f y|)/m < z-y := by linarith [lt_of_le_of_lt (le_max_right _ _) hz]
  have hz2 : y < z := by linarith [show 0 < (1+|f y|)/m by positivity]
  have hsec : m ≤ (f z - f y) / (z-y) := hf.slope_mono_adjacent hx (hD h0) hlt hz2
  linarith [(le_div_iff₀ (sub_pos.mpr hz2)).mp hsec, (div_lt_iff₀ hm).mp hyz,
    neg_le_abs (f y), le_abs_self (f z)]

private lemma nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hs : SmallAtInfinity f)
    {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := hs (-f x) (by linarith) x
  linarith [anti (Subset.refl _) hf hs hx (hx.trans hy) hy.le, neg_le_abs (f y)]

private lemma monoD {f g : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x ∧ ∃ y, 0 ≤ y ∧ HasDerivAt g y x) :
    MonotoneOn (deriv f) (Ioi 0) := by
  have hg : MonotoneOn g (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · intro x hx
      obtain ⟨_,_,hh⟩ := (h x hx).2
      exact hh.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,_,hh⟩ := (h x (interior_subset hx)).2
      exact hh.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,h0,hh⟩ := (h x (interior_subset hx)).2
      rwa [hh.deriv]
  intro x hx y hy hxy
  rw [(h x hx).1.deriv,(h y hy).1.deriv]
  exact hg hx hy hxy

theorem OMA.solution : type_of% @OMA.S_mo_215692.main := by
  intro a ha C w v Y hw hY hc hd hp
  have hy (x : ℝ) (hx : 0 < x) := nonneg hc (small_of_sq hY) hx
  have hca : a^2 < C := by unfold C; nlinarith [sq_nonneg a]
  have hC : 0 < C := lt_of_le_of_lt (sq_nonneg _) hca
  constructor
  · intro hcont hzero x hx
    have hcv : ConvexOn ℝ (Ici 0) w := by
      apply MonotoneOn.convexOn_of_deriv (convex_Ici _) hcont
      · rw [interior_Ici]
        exact fun t ht => (hd t ht).1.differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        apply monoD (g := v)
        intro t ht
        exact ⟨(hd t ht).1,_,add_nonneg (hy t ht) (mul_nonneg hC.le (hp t ht)),(hd t ht).2⟩
    exact le_antisymm ((anti Ioi_subset_Ici_self hcv (small_of_sq hw)
      (by simp : (0:ℝ) ∈ Ici 0) (Ioi_subset_Ici_self hx) (le_of_lt hx)).trans_eq hzero) (hp x hx)
  rintro ⟨δ,hδ,hlo⟩
  let S := (fun x => w x / exp (-a*x)) '' Ioi (0:ℝ)
  have hne : S.Nonempty := ⟨_,(1:ℝ),by simp,rfl⟩
  have hlow : δ ∈ lowerBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (le_div_iff₀ (exp_pos _)).mpr (hlo x hx)
  let m := sInf S
  have hm : 0 < m := hδ.trans_le (le_csInf hne hlow)
  have hw0 (x : ℝ) (hx : 0 < x) : m * exp (-a*x) ≤ w x :=
    (le_div_iff₀ (exp_pos _)).mp (csInf_le ⟨δ,hlow⟩ (show w x / exp (-a*x) ∈ S from ⟨x,hx,rfl⟩))
  let d := C * m / a^2
  have hd0 : 0 < d := by unfold d; positivity
  have hd1 : d * a^2 = C * m := div_mul_cancel₀ _ (by positivity)
  let F := fun x => w x - d * exp (-a*x)
  have hh (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (v x - d * (exp (-a*x) * -a)) x ∧
      ∃ y, 0 ≤ y ∧ HasDerivAt (fun t => v t - d * (exp (-a*t) * -a)) y x := by
    have de : HasDerivAt (fun t => exp (-a*t)) (exp (-a*x) * -a) x := by
      simpa using ((hasDerivAt_id' x).const_mul (-a)).exp
    refine ⟨(hd x hx).1.sub (de.const_mul d),_,?_,(hd x hx).2.sub ((de.mul_const (-a)).const_mul d)⟩
    linarith [hy x hx,mul_le_mul_of_nonneg_left (hw0 x hx) hC.le,
      congrArg (fun z => z * exp (-a*x)) hd1]
  have hconv : ConvexOn ℝ (Ioi 0) F := by
    have hdiff : DifferentiableOn ℝ F (Ioi 0) :=
      fun x hx => (hh x hx).1.differentiableAt.differentiableWithinAt
    exact MonotoneOn.convexOn_of_deriv (convex_Ioi _) hdiff.continuousOn
      (hdiff.mono interior_subset) ((monoD hh).mono interior_subset)
  have hsmall : SmallAtInfinity F := by
    intro ε he b
    have ht : Tendsto (fun t : ℝ => d * exp (-a*t)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).const_mul d
    obtain ⟨r,hr⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
    obtain ⟨x,hx,hx'⟩ := small_of_sq hw (ε/2) (half_pos he) (max b r)
    refine ⟨x,(le_max_left _ _).trans_lt hx,?_⟩
    unfold F
    rw [abs_lt]
    have h2 := hr x ((le_max_right _ _).trans hx.le)
    constructor <;> linarith [(abs_lt.mp hx').1,(abs_lt.mp hx').2,
      show 0 < d * exp (-a*x) by positivity]
  have hdm : d ≤ m := by
    apply le_csInf hne
    rintro _ ⟨x,hx,rfl⟩
    apply (le_div_iff₀ (exp_pos _)).mpr
    exact sub_nonneg.mp (nonneg hconv hsmall hx)
  nlinarith [mul_le_mul_of_nonneg_right hdm (sq_nonneg a), mul_lt_mul_of_pos_right hca hm]


