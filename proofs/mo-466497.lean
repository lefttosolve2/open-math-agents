import OMAStatements.S_mo_466497

/- Crux (ambient_rotation).
For every θ : ℝ → ℝ such that Continuous θ and ∀ x : ℝ, 8 ≤ |x| → θ x = 0,
there exists H : unitInterval → (Space ≃ₜ Space) satisfying
  Continuous (fun tp : unitInterval × Space => H tp.1 tp.2)
  ∧ (∀ (t : unitInterval) (p : Space), p ∉ interior outerBall → H t p = p)
  ∧ (∀ p : Space, H 0 p = p)
  ∧ (∀ p : Space, ‖p.2‖ ≤ 4 → H 1 p = (p.1, Complex.exp (↑(θ p.1) * Complex.I) * p.2)).
-/

noncomputable section

open Set
open OMA.S_mo_466497

private def cis (a : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.I)

private theorem cis_zero : cis 0 = 1 := by simp [cis]

private theorem cis_pi : cis Real.pi = -1 := Complex.exp_pi_mul_I

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

private theorem cis_coordinates (a : ℝ) :
    cis a = ⟨Real.cos a, Real.sin a⟩ := by
  apply Complex.ext <;> simp [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

-- The radial cutoff fixes the lateral boundary and is constant on the mutation ball.
private def cutoff (r : ℝ) : ℝ := max 0 (min 1 (5 - r))

private theorem cutoff_one {r : ℝ} (hr : r ≤ 4) : cutoff r = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem cutoff_zero {r : ℝ} (hr : 5 ≤ r) : cutoff r = 0 := by
  unfold cutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private def twist (θ : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1, cis (t * θ p.1 * cutoff ‖p.2‖) * p.2)

private theorem continuous_twist {θ : ℝ → ℝ} (hθ : Continuous θ) :
    Continuous (fun tp : ℝ × Space => twist θ tp.1 tp.2) := by
  unfold twist cis cutoff
  fun_prop

private theorem twist_norm (θ : ℝ → ℝ) (t : ℝ) (p : Space) :
    ‖(twist θ t p).2‖ = ‖p.2‖ := by simp [twist, norm_cis]

private theorem twist_zero (θ : ℝ → ℝ) (p : Space) : twist θ 0 p = p := by
  simp [twist, cis_zero]

private theorem twist_add (θ : ℝ → ℝ) (t s : ℝ) (p : Space) :
    twist θ t (twist θ s p) = twist θ (t+s) p := by
  have hx : (twist θ s p).1 = p.1 := rfl
  change ((twist θ s p).1, cis (t * θ (twist θ s p).1 * cutoff ‖(twist θ s p).2‖) *
    (twist θ s p).2) = twist θ (t + s) p
  rw [twist_norm, hx]
  change (p.1, cis (t * θ p.1 * cutoff ‖p.2‖) *
    (cis (s * θ p.1 * cutoff ‖p.2‖) * p.2)) = twist θ (t + s) p
  rw [← mul_assoc, ← cis_add]
  simp only [twist, add_mul]

private def twistHomeomorph (θ : ℝ → ℝ) (hθ : Continuous θ) (t : ℝ) :
    Space ≃ₜ Space where
  toFun := twist θ t
  invFun := twist θ (-t)
  left_inv p := by rw [twist_add, neg_add_cancel, twist_zero]
  right_inv p := by rw [twist_add, add_neg_cancel, twist_zero]
  continuous_toFun := (continuous_twist hθ).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_twist hθ).comp (continuous_const.prodMk continuous_id)

private theorem cylinder_product (a r : ℝ) :
    cylinder a r = Icc (-a) a ×ˢ Metric.closedBall 0 r := by
  ext p
  simp [cylinder, abs_le, Metric.mem_closedBall, dist_zero_right]

private theorem cylinder_interior {a r : ℝ} (hr : r ≠ 0) (p : Space) :
    p ∈ interior (cylinder a r) ↔ |p.1| < a ∧ ‖p.2‖ < r := by
  rw [cylinder_product, interior_prod_eq, interior_Icc, interior_closedBall _ hr]
  simp [abs_lt, Metric.mem_ball, dist_zero_right]

private theorem ambient_rotation (θ : ℝ → ℝ) (hθ : Continuous θ)
    (hzero : ∀ x : ℝ, 8 ≤ |x| → θ x = 0) :
    ∃ H : unitInterval → (Space ≃ₜ Space),
      Continuous (fun tp : unitInterval × Space => H tp.1 tp.2) ∧
      (∀ t p, p ∉ interior outerBall → H t p = p) ∧
      (∀ p, H 0 p = p) ∧
      (∀ p : Space, ‖p.2‖ ≤ 4 → H 1 p = (p.1, cis (θ p.1) * p.2)) := by
  refine ⟨fun t => twistHomeomorph θ hθ t.val, ?_, ?_, twist_zero θ, ?_⟩
  · exact (continuous_twist hθ).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  · intro t p hp
    have hnot : ¬ (|p.1| < 8 ∧ ‖p.2‖ < 5) := by
      simpa only [outerBall, cylinder_interior (by norm_num : (5:ℝ) ≠ 0)] using hp
    change twist θ t.val p = p
    by_cases hx : 8 ≤ |p.1|
    · simp [twist, hzero p.1 hx, cis_zero]
    · have hr : 5 ≤ ‖p.2‖ := le_of_not_gt fun hr => hnot ⟨lt_of_not_ge hx, hr⟩
      simp [twist, cutoff_zero hr, cis_zero]
  · intro p hp
    change twist θ 1 p = _
    simp [twist, cutoff_one hp]

private def horizontal (a b : ℝ) (z : ℂ) : Set Space :=
  {p | p.1 ∈ Icc a b ∧ p.2 = z}

private theorem horizontal_segment (a b : ℝ) (z : ℂ) :
    segment ℝ ((a,z) : Space) (b,z) = horizontal (min a b) (max a b) z := by
  let f : ℝ →ᵃ[ℝ] Space := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ z)
  change segment ℝ (f a) (f b) = _
  rw [← image_segment ℝ, segment_eq_Icc']
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hz⟩
    exact ⟨p.1, hx, Prod.ext rfl hz.symm⟩

private theorem point_real (x y : ℝ) : point x y 0 = (x, (y : ℂ)) := rfl

private theorem cylinder_convex (a r : ℝ) : Convex ℝ (cylinder a r) := by
  rw [cylinder_product]
  exact (convex_Icc _ _).prod (convex_closedBall _ _)

private theorem cylinder_closed (a r : ℝ) : IsClosed (cylinder a r) := by
  rw [cylinder_product]
  exact isClosed_Icc.prod Metric.isClosed_closedBall

private theorem cylinder_mono {a b r s : ℝ} (hab : a ≤ b) (hrs : r ≤ s) :
    cylinder a r ⊆ cylinder b s :=
  fun _ h => ⟨h.1.trans hab, h.2.trans hrs⟩

private theorem point_mem_cylinder {a r x y z : ℝ}
    (hx : |x| ≤ a) (hyz : |y| + |z| ≤ r) : point x y z ∈ cylinder a r :=
  ⟨hx, (Complex.norm_le_abs_re_add_abs_im _).trans hyz⟩

private theorem sixBox_in_cylinder : sixBox ⊆ cylinder 5 3 := by
  intro p hp
  exact ⟨hp.1.trans (by norm_num),
    (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hp.2.1, hp.2.2])⟩

private def terminal : Set Space :=
  horizontal (-6) (-5) 1 ∪ horizontal (-6) (-3) (-1) ∪
    horizontal 5 6 1 ∪ horizontal 1 6 (-1)

-- Each segment lies in the inner cylinder or is one of the four terminal segments.
private theorem core_cover {T : Set Space} (hT : T ⊆ sixBox) :
    cappedCore T ⊆ cylinder 5 3 ∪ terminal := by
  simp only [cappedCore, polyline, union_subset_iff, singleton_subset_iff]
  refine ⟨⟨⟨⟨⟨hT.trans (sixBox_in_cylinder.trans subset_union_left), ?_⟩, ?_⟩,
    ?_⟩, ?_⟩, ?_⟩
  all_goals repeat' apply And.intro
  all_goals
    first
    | apply (cylinder_convex 5 3).segment_subset _ _ |>.trans subset_union_left
      all_goals apply point_mem_cylinder <;> norm_num <;> done
    | apply Or.inl
      apply point_mem_cylinder <;> norm_num <;> done
    | rw [point_real, point_real, horizontal_segment]
      norm_num [terminal]
      intro p hp
      simp only [mem_union]
      tauto
    | simp only [mem_union, terminal, horizontal, mem_ofPred_eq, mem_Icc, point_real]
      norm_num

private theorem terminal_in_core (T : Set Space) : terminal ⊆ cappedCore T := by
  have e₁ : segment ℝ (point (-5) 1 0) (point (-6) 1 0) = horizontal (-6) (-5) 1 := by
    rw [point_real, point_real, horizontal_segment]
    norm_num
  have e₂ : segment ℝ (point (-6) (-1) 0) (point (-3) (-1) 0) =
      horizontal (-6) (-3) (-1) := by
    rw [point_real, point_real, horizontal_segment]
    norm_num
  have e₃ : segment ℝ (point 5 1 0) (point 6 1 0) = horizontal 5 6 1 := by
    rw [point_real, point_real, horizontal_segment]
    norm_num
  have e₄ : segment ℝ (point 1 (-1) 0) (point 6 (-1) 0) = horizontal 1 6 (-1) := by
    rw [point_real, point_real, horizontal_segment]
    norm_num
  intro p hp
  simp only [terminal, mem_union] at hp
  simp only [cappedCore, polyline, mem_union, e₁, e₂, e₃, e₄]
  tauto

private theorem terminal_bounds {p : Space} (hp : p ∈ terminal) :
    |p.1| ≤ 6 ∧ (p.2 = 1 ∨ p.2 = -1) := by
  simp only [terminal, horizontal, mem_union, mem_ofPred_eq, mem_Icc] at hp
  rcases hp with ((h | h) | h) | h
  all_goals exact ⟨abs_le.mpr ⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
    by first | exact Or.inl h.2 | exact Or.inr h.2⟩

private theorem end_mem_terminal {p : Space} (hx : 5 < |p.1|) (hx' : |p.1| ≤ 6)
    (hz : p.2 = 1 ∨ p.2 = -1) : p ∈ terminal := by
  have h := abs_le.mp hx'
  have h' : p.1 < -5 ∨ 5 < p.1 := by
    by_contra! hn
    exact (not_le_of_gt hx) (abs_le.mpr hn)
  simp only [terminal, horizontal, mem_union, mem_ofPred_eq, mem_Icc]
  rcases h' with h' | h' <;> rcases hz with hz | hz
  · exact Or.inl (Or.inl (Or.inl ⟨⟨h.1, by linarith⟩, hz⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨h.1, by linarith⟩, hz⟩))
  · exact Or.inl (Or.inr ⟨⟨h'.le, h.2⟩, hz⟩)
  · exact Or.inr ⟨⟨by linarith, h.2⟩, hz⟩

private theorem core_bounds {T : Set Space} (hT : T ⊆ sixBox) {p : Space}
    (hp : p ∈ cappedCore T) : |p.1| ≤ 6 ∧ ‖p.2‖ ≤ 3 := by
  rcases core_cover hT hp with h | h
  · exact cylinder_mono (by norm_num : (5 : ℝ) ≤ 6) le_rfl h
  · obtain ⟨hx, hz⟩ := terminal_bounds h
    refine ⟨hx, ?_⟩
    rcases hz with hz | hz <;> rw [hz] <;> simp

private theorem fourEnds_iff (p : Space) :
    p ∈ fourEnds 6 ↔ |p.1| = 6 ∧ (p.2 = 1 ∨ p.2 = -1) := by
  rcases p with ⟨x,z⟩
  rw [abs_eq (by norm_num : 0 ≤ (6 : ℝ))]
  simp only [fourEnds, mem_insert_iff, mem_singleton_iff, point_real, Prod.mk.injEq,
    Complex.ofReal_one, Complex.ofReal_neg]
  tauto

private theorem mem_collar_iff (a b : ℝ) (φ : ℝ → ℝ) (p : Space) :
    p ∈ collar a b φ ↔
      p.1 ∈ Icc a b ∧ (p.2 = cis (φ p.1) ∨ p.2 = -cis (φ p.1)) := by
  simp only [collar, mem_ofPred_eq, cis_coordinates]

private theorem collar_image {f : Space → Space} {θ : ℝ → ℝ}
    (hf : ∀ p : Space, ‖p.2‖ ≤ 4 → f p = (p.1, cis (θ p.1) * p.2))
    {a b : ℝ} {φ ψ : ℝ → ℝ} (hφ : ∀ x ∈ Icc a b, θ x + φ x = ψ x) :
    f '' collar a b φ = collar a b ψ := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hx,hz⟩ := (mem_collar_iff _ _ _ _).mp hq
    have hn : ‖q.2‖ ≤ 4 := by rcases hz with hz | hz <;> simp [hz, norm_cis]
    rw [hf q hn, mem_collar_iff]
    refine ⟨hx, ?_⟩
    change cis (θ q.1) * q.2 = cis (ψ q.1) ∨ cis (θ q.1) * q.2 = -cis (ψ q.1)
    rcases hz with hz | hz
    · left
      rw [hz, ← cis_add, hφ _ hx]
    · right
      rw [hz, mul_neg, ← cis_add, hφ _ hx]
  · intro hp
    obtain ⟨hx,hz⟩ := (mem_collar_iff _ _ _ _).mp hp
    rcases hz with hz | hz
    · refine ⟨(p.1, cis (φ p.1)), (mem_collar_iff _ _ _ _).mpr ⟨hx, Or.inl rfl⟩, ?_⟩
      rw [hf _ (by simp [norm_cis])]
      exact Prod.ext rfl (show cis (θ p.1) * cis (φ p.1) = p.2 by
        rw [← cis_add, hφ _ hx, hz])
    · refine ⟨(p.1, -cis (φ p.1)), (mem_collar_iff _ _ _ _).mpr ⟨hx, Or.inr rfl⟩, ?_⟩
      rw [hf _ (by simp [norm_cis])]
      exact Prod.ext rfl (show cis (θ p.1) * -cis (φ p.1) = p.2 by
        rw [mul_neg, ← cis_add, hφ _ hx, hz])

private def straightCollars : Set Space :=
  collar (-8) (-6) (fun _ => 0) ∪ collar 6 8 (fun _ => 0)

private def straightTangle (T : Set Space) : Set Space :=
  cappedCore T ∪ straightCollars

private def turnedTangle (T : Set Space) : Set Space :=
  halfTurn Axis.longitudinal '' cappedCore T ∪ straightCollars

private def untwistAngle (x : ℝ) : ℝ := Real.pi * max 0 (1 - |x + 7|)

private theorem untwist_zero {x : ℝ} (hx : x ≤ -8 ∨ -6 ≤ x) :
    untwistAngle x = 0 := by
  have h : 1 ≤ |x + 7| := by
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith : x + 7 ≤ 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x + 7)]
      linarith
  simp [untwistAngle, max_eq_left (sub_nonpos.mpr h)]

private theorem untwist_left (x : ℝ) (hx : x ∈ Icc (-8 : ℝ) (-6)) :
    untwistAngle x + Real.pi * (|x + 7| - 1) = 0 := by
  have h : |x+7| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [untwistAngle, max_eq_right (sub_nonneg.mpr h)]
  ring

private def spreadAngle (x : ℝ) : ℝ := Real.pi * max 0 (min 1 ((8 - |x|) / 2))

private theorem spread_zero (x : ℝ) (hx : 8 ≤ |x|) : spreadAngle x = 0 := by
  have h : (8 - |x|) / 2 ≤ 0 := by linarith
  rw [spreadAngle, max_eq_left ((min_le_right _ _).trans h), mul_zero]

private theorem spread_core {x : ℝ} (hx : |x| ≤ 6) : spreadAngle x = Real.pi := by
  rw [spreadAngle, min_eq_left (by linarith), max_eq_right (by norm_num), mul_one]

private theorem spread_collar {x : ℝ} (h₁ : 6 ≤ |x|) (h₂ : |x| ≤ 8) :
    spreadAngle x = Real.pi * (8 - |x|) / 2 := by
  rw [spreadAngle, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private theorem upper_to_straight {T : Set Space} (hT : T ⊆ sixBox) :
    AmbientIsotopic (upperTangle T) (straightTangle T) := by
  obtain ⟨H,hcont,hout,hstart,hend⟩ := ambient_rotation untwistAngle
    (by unfold untwistAngle; fun_prop) (fun x h => by
      rcases le_total x 0 with hx | hx
      · exact untwist_zero (Or.inl (by linarith [abs_of_nonpos hx]))
      · exact untwist_zero (Or.inr (by linarith [abs_of_nonneg hx])))
  refine ⟨H,hcont,hout,hstart,?_⟩
  have hc : H 1 '' cappedCore T = cappedCore T := by
    apply EqOn.image_eq_self
    intro p hp
    have h := core_bounds hT hp
    have hx : -6 ≤ p.1 := (abs_le.mp h.1).1
    rw [hend p (h.2.trans (by norm_num)), untwist_zero (Or.inr hx), cis_zero, one_mul]
    rfl
  have hl := collar_image hend untwist_left
  have hr : H 1 '' collar 6 8 (fun _ => 0) = collar 6 8 (fun _ => 0) :=
    collar_image hend (fun x hx => by
      rw [untwist_zero (Or.inr (by linarith [hx.1])), add_zero])
  rw [upperTangle, straightTangle, straightCollars, image_union, image_union, hc, hl, hr]
  exact union_assoc _ _ _

private theorem turned_to_lower {T : Set Space} (hT : T ⊆ sixBox) :
    AmbientIsotopic (turnedTangle T) (lowerTangle T) := by
  obtain ⟨H,hcont,hout,hstart,hend⟩ := ambient_rotation spreadAngle
    (by unfold spreadAngle; fun_prop) spread_zero
  refine ⟨H,hcont,hout,hstart,?_⟩
  have hc : H 1 '' (halfTurn Axis.longitudinal '' cappedCore T) = cappedCore T := by
    rw [image_image]
    apply EqOn.image_eq_self
    intro p hp
    have h := core_bounds hT hp
    change H 1 (p.1, -p.2) = p
    rw [hend _ (by simpa using h.2.trans (by norm_num : (3 : ℝ) ≤ 4))]
    change (p.1, cis (spreadAngle p.1) * (-p.2)) = p
    simp [spread_core h.1, cis_pi]
  have hl : H 1 '' collar (-8) (-6) (fun _ => 0) =
      collar (-8) (-6) (fun x => Real.pi * (x + 8) / 2) :=
    collar_image hend (fun x hx => by
      have h₁ : 6 ≤ |x| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
      have h₂ : |x| ≤ 8 := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
      rw [add_zero, spread_collar h₁ h₂, abs_of_nonpos (by linarith [hx.2])]
      ring)
  have hr : H 1 '' collar 6 8 (fun _ => 0) =
      collar 6 8 (fun x => Real.pi * (8 - x) / 2) :=
    collar_image hend (fun x hx => by
      have hx₀ : 0 ≤ x := by linarith [hx.1]
      have h₁ : 6 ≤ |x| := by simpa [abs_of_nonneg hx₀] using hx.1
      have h₂ : |x| ≤ 8 := by simpa [abs_of_nonneg hx₀] using hx.2
      rw [add_zero, spread_collar h₁ h₂, abs_of_nonneg hx₀])
  rw [turnedTangle, straightCollars, lowerTangle, image_union, image_union, hc, hl, hr]
  exact (union_assoc _ _ _).symm

private theorem straightCollars_iff (p : Space) :
    p ∈ straightCollars ↔ 6 ≤ |p.1| ∧ |p.1| ≤ 8 ∧ (p.2 = 1 ∨ p.2 = -1) := by
  simp only [straightCollars, mem_union, mem_collar_iff, cis_zero, mem_Icc]
  constructor
  · rintro (⟨⟨ha,hb⟩,hz⟩ | ⟨⟨ha,hb⟩,hz⟩)
    · rw [abs_of_nonpos (by linarith)]
      exact ⟨by linarith, by linarith, hz⟩
    · rw [abs_of_nonneg (by linarith)]
      exact ⟨ha, hb, hz⟩
  · rintro ⟨ha,hb,hz⟩
    by_cases h : 0 ≤ p.1
    · rw [abs_of_nonneg h] at ha hb
      exact Or.inr ⟨⟨ha,hb⟩,hz⟩
    · rw [abs_of_nonpos (le_of_not_ge h)] at ha hb
      exact Or.inl ⟨⟨by linarith, by linarith⟩,hz⟩

private theorem straight_far {T : Set Space} (hT : T ⊆ sixBox) {p : Space}
    (hx : 5 < |p.1|) :
    p ∈ straightTangle T ↔ |p.1| ≤ 8 ∧ (p.2 = 1 ∨ p.2 = -1) := by
  rw [straightTangle, mem_union, straightCollars_iff]
  constructor
  · rintro (hp | ⟨_,hb,hz⟩)
    · rcases core_cover hT hp with hi | he
      · exact False.elim ((not_le_of_gt hx) hi.1)
      · obtain ⟨hb,hz⟩ := terminal_bounds he
        exact ⟨hb.trans (by norm_num), hz⟩
    · exact ⟨hb,hz⟩
  · rintro ⟨hb,hz⟩
    by_cases hc : |p.1| ≤ 6
    · exact Or.inl (terminal_in_core T (end_mem_terminal hx hc hz))
    · exact Or.inr ⟨(lt_of_not_ge hc).le,hb,hz⟩

private theorem core_has_ends (T : Set Space) : fourEnds 6 ⊆ cappedCore T := by
  intro p hp
  obtain ⟨hx,hz⟩ := (fourEnds_iff p).mp hp
  exact terminal_in_core T (end_mem_terminal (by rw [hx]; norm_num) hx.le hz)

private theorem collar_inside_ends {p : Space} (hp : p ∈ straightCollars)
    (hM : p ∈ mutationBall) : p ∈ fourEnds 6 := by
  obtain ⟨hx,_,hz⟩ := (straightCollars_iff p).mp hp
  exact (fourEnds_iff p).mpr ⟨le_antisymm hM.1 hx,hz⟩

private theorem core_in_mutation {T : Set Space} (hT : T ⊆ sixBox) :
    cappedCore T ⊆ mutationBall := by
  intro p hp
  obtain ⟨hx,hz⟩ := core_bounds hT hp
  exact ⟨hx,hz.trans (by norm_num)⟩

private theorem straight_inside {T : Set Space} (hT : T ⊆ sixBox) :
    straightTangle T ∩ mutationBall = cappedCore T := by
  ext p
  constructor
  · rintro ⟨hp,hM⟩
    rcases hp with hp | hp
    · exact hp
    · exact core_has_ends T (collar_inside_ends hp hM)
  · intro hp
    exact ⟨Or.inl hp,core_in_mutation hT hp⟩

private theorem mutation_frontier (p : Space) :
    p ∈ frontier mutationBall ↔
      p ∈ mutationBall ∧ ¬ (|p.1| < 6 ∧ ‖p.2‖ < 4) := by
  simp only [mutationBall, frontier, (cylinder_closed 6 4).closure_eq, mem_sdiff,
    cylinder_interior (by norm_num : (4 : ℝ) ≠ 0)]

private theorem straight_meets_frontier {T : Set Space} (hT : T ⊆ sixBox) :
    straightTangle T ∩ frontier mutationBall = fourEnds 6 := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    obtain ⟨hm,hni⟩ := (mutation_frontier p).mp hf
    have hc : p ∈ cappedCore T := by
      rw [← straight_inside hT]
      exact ⟨hp,hm⟩
    obtain ⟨hx,hz⟩ := core_bounds hT hc
    have hx' : |p.1| = 6 :=
      le_antisymm hx (le_of_not_gt fun h => hni ⟨h, hz.trans_lt (by norm_num)⟩)
    have hn : 5 < |p.1| := by rw [hx']; norm_num
    exact (fourEnds_iff p).mpr ⟨hx', ((straight_far hT hn).mp hp).2⟩
  · intro hp
    have hc := core_has_ends T hp
    have hx := ((fourEnds_iff p).mp hp).1
    refine ⟨Or.inl hc, (mutation_frontier p).mpr ⟨core_in_mutation hT hc, ?_⟩⟩
    rw [hx]
    exact fun h => (lt_irrefl _) h.1

private theorem straight_at_ends {T : Set Space} (hT : T ⊆ sixBox) :
    StraightAtEnds (straightTangle T) := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro p hp
  obtain ⟨hpx,hpz⟩ := (fourEnds_iff p).mp hp
  ext q
  by_cases hq : q ∈ Metric.ball p (1/2)
  · simp only [mem_inter_iff, hq, and_true, mem_ofPred_eq]
    have hd := Metric.mem_ball.mp hq
    rw [Prod.dist_eq, max_lt_iff] at hd
    have hdx : |q.1 - p.1| < 1/2 := by simpa only [Real.dist_eq] using hd.1
    have hdax := (abs_abs_sub_abs_le_abs_sub q.1 p.1).trans_lt hdx
    rw [hpx, abs_lt] at hdax
    have hqfar := straight_far hT (show 5 < |q.1| by linarith [hdax.1])
    have hqbound : |q.1| ≤ 8 := by linarith [hdax.2]
    rw [hqfar]
    constructor
    · rintro ⟨_,hqz⟩
      have hdzn : ‖q.2 - p.2‖ < 1/2 := by simpa only [dist_eq_norm] using hd.2
      have hdz := (Complex.abs_re_le_norm (q.2 - p.2)).trans_lt hdzn
      rw [Complex.sub_re] at hdz
      rcases hqz with hqz | hqz <;> rcases hpz with hpz | hpz
      all_goals first | exact hqz.trans hpz.symm | norm_num [hqz,hpz] at hdz
    · intro he
      exact ⟨hqbound, hpz.imp (he.trans ·) (he.trans ·)⟩
  · simp only [mem_inter_iff, hq, and_false]

private theorem halfTurn_ends {p : Space} (hp : p ∈ fourEnds 6) :
    halfTurn Axis.longitudinal p ∈ fourEnds 6 := by
  rw [fourEnds_iff] at hp ⊢
  refine ⟨hp.1, ?_⟩
  change -p.2 = 1 ∨ -p.2 = -1
  rcases hp.2 with h | h
  · exact Or.inr (congrArg Neg.neg h)
  · exact Or.inl (by rw [h,neg_neg])

private theorem straight_to_turned {T : Set Space} (hT : T ⊆ sixBox) :
    ConwayMutation (straightTangle T) (turnedTangle T) := by
  refine ⟨Homeomorph.refl Space, Axis.longitudinal, ?_, ?_, ?_, ?_⟩
  · change id '' mutationBall ⊆ interior outerBall
    rw [image_id]
    intro p hp
    exact (cylinder_interior (by norm_num : (5 : ℝ) ≠ 0) p).mpr
      ⟨hp.1.trans_lt (by norm_num), hp.2.trans_lt (by norm_num)⟩
  · change straightTangle T ∩ (id '' frontier mutationBall) = id '' fourEnds 6
    rw [image_id, image_id]
    exact straight_meets_frontier hT
  · change StraightAtEnds (id ⁻¹' straightTangle T)
    rw [preimage_id]
    exact straight_at_ends hT
  · change turnedTangle T = (straightTangle T \ (id '' mutationBall)) ∪
      id '' (halfTurn Axis.longitudinal '' (id ⁻¹' straightTangle T ∩ mutationBall))
    simp only [image_id, preimage_id, straight_inside hT]
    ext p
    constructor
    · rintro (hp | hp)
      · exact Or.inr hp
      · by_cases hm : p ∈ mutationBall
        · right
          have he := collar_inside_ends hp hm
          exact ⟨halfTurn Axis.longitudinal p, core_has_ends T (halfTurn_ends he),
            by simp [halfTurn]⟩
        · exact Or.inl ⟨Or.inr hp,hm⟩
    · rintro (⟨hp,hm⟩ | hp)
      · rcases hp with hp | hp
        · exact False.elim (hm (core_in_mutation hT hp))
        · exact Or.inr hp
      · exact Or.inl hp

-- Straighten the upper collars, turn the core, then rotate it back while twisting the collars.
theorem OMA.solution : type_of% @OMA.S_mo_466497.main := by
  intro T hT
  obtain ⟨n,arcs,loops,_,_,_,_,hT,_⟩ := hT
  exact ⟨straightTangle T, turnedTangle T, upper_to_straight hT,
    straight_to_turned hT, turned_to_lower hT⟩
