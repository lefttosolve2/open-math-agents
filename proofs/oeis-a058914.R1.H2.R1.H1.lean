import OMAReductions.R_oeis_a058914_R1_H2_R1

/-! Confinement of lower-half fixed points in the reduction by William7743.
The two functional equations suffice once compactness bounds the graph. -/

open Set

private abbrev UnitBounds (f : ℝ → ℝ) := ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1

private abbrev Branches (f : ℝ → ℝ) := ∀ x ∈ Icc (0 : ℝ) 1,
    (∃ t ∈ Icc (0 : ℝ) 1, x = t / (1 + t) ∧ 2 * f x = f t) ∨
    (∃ t ∈ Icc (0 : ℝ) 1, x = 1 / (2 - t) ∧ 2 * f x = 1 + f t)

private lemma farey_branches {f : ℝ → ℝ}
    (leftEq : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (symmEq : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) : Branches f := by
  have left (x : ℝ) (hx : 0 ≤ x) (hhalf : x ≤ 1/2) :
      ∃ t ∈ Icc (0 : ℝ) 1, x = t / (1+t) ∧ 2 * f x = f t := by
    let t := x / (1-x)
    have hd : 0 < 1-x := by linarith
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx hd.le, (div_le_one hd).2 (by linarith)⟩
    have hdt : 0 < 1+t := by linarith [ht.1]
    have hx' : x = t / (1+t) := by
      apply (eq_div_iff hdt.ne').2
      dsimp [t]
      field_simp
      ring
    refine ⟨t, ht, hx', ?_⟩
    have h := leftEq t ht
    rw [add_comm t 1, ← hx'] at h
    linarith
  intro x hx
  rcases le_or_gt x (1/2) with h | h
  · exact Or.inl (left x hx.1 h)
  · obtain ⟨t, ht, he, hv⟩ := left (1-x) (by linarith [hx.2]) (by linarith)
    have hu : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd : 0 < 1+t := by linarith [ht.1]
    have he' := (eq_div_iff hd.ne').1 he
    refine Or.inr ⟨1-t, hu, ?_, ?_⟩
    · apply (eq_div_iff (by linarith : 2 - (1-t) ≠ 0)).2
      nlinarith
    · linarith [symmEq x hx, symmEq t ht]

private lemma range_slope {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (br : Branches f)
    (symmEq : ∀ x ∈ Icc (0 : ℝ) 1, f (1-x) = 1-f x) :
    UnitBounds f ∧ ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 2*t ∧ 2*t-1 ≤ f t := by
  have ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ne hc
  have upper (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ 1 := by
    have hxm : f x ≤ f m := hmax hx
    rcases br m hm with ⟨t, ht, _, hv⟩ | ⟨t, ht, _, hv⟩ <;> linarith [show f t ≤ f m from hmax ht]
  have bounds : UnitBounds f := by
    intro x hx
    have hu : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨by linarith [upper (1-x) hu, symmEq x hx], upper x hx⟩
  have cg : ContinuousOn (fun t => f t - 2*t) (Icc (0 : ℝ) 1) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨w, hw, peak⟩ := isCompact_Icc.exists_isMaxOn ne cg
  have upperSlope (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f x ≤ 2*x := by
    have mx : f x - 2*x ≤ f w - 2*w := peak hx
    rcases br w hw with ⟨s, hs, hw', hv⟩ | ⟨s, hs, hw', hv⟩
    · have ms : f s - 2*s ≤ f w - 2*w := peak hs
      have eq := (eq_div_iff (by linarith [hs.1] : 1+s ≠ 0)).1 hw'
      have hs' : s ≤ 2*w := by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hs.2)]
      linarith
    · have eq := (eq_div_iff (by linarith [hs.2] : 2-s ≠ 0)).1 hw'
      linarith [upper w hw, show (1:ℝ) ≤ 2*w by nlinarith [mul_nonneg hw.1 hs.1]]
  refine ⟨bounds, fun t ht => ⟨upperSlope t ht, ?_⟩⟩
  have hu : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith [upperSlope (1-t) hu, symmEq t ht]

/-- A fixed point has horizontal coordinate given by the Farey interval
and vertical coordinate given by the corresponding dyadic interval. -/
private def Cell (f : ℝ → ℝ) (x a b c d i j : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1,
    x * ((1-t)*b + t*d) = (1-t)*a + t*c ∧ x*j = i + f t

private lemma split_cell {f : ℝ → ℝ} (br : Branches f) {x a b c d i j : ℝ}
    (h : Cell f x a b c d i j) :
    Cell f x a b (a+c) (b+d) (2*i) (2*j) ∨
    Cell f x (a+c) (b+d) c d (2*i+1) (2*j) := by
  obtain ⟨t, ht, hcoord, hval⟩ := h
  rcases br t ht with ⟨s, hs, he, hv⟩ | ⟨s, hs, he, hv⟩
  · refine Or.inl ⟨s, hs, ?_, by nlinarith⟩
    rw [he] at hcoord
    field_simp [show 1+s ≠ 0 by linarith [hs.1]] at hcoord
    linear_combination hcoord
  · refine Or.inr ⟨s, hs, ?_, by nlinarith⟩
    rw [he] at hcoord
    field_simp [show 2-s ≠ 0 by linarith [hs.2]] at hcoord
    linear_combination hcoord

private lemma close_cell {f : ℝ → ℝ} (bounds : UnitBounds f) {x a b c d i j : ℝ}
    (hx : x < 1/2) (cell : Cell f x a b c d i j)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (hj : 0 < j) (ord : a*d ≤ c*b)
    (sep : i+1 < j*(a/b) ∨ j*(c/d) < i ∨ (5/12 ≤ a/b ∧ c/d ≤ 3/7) ∨ 1/2 ≤ a/b) :
    x ∈ Icc (5/12 : ℝ) (3/7) := by
  obtain ⟨t, ht, hcoord, hval⟩ := cell
  have u := bounds t ht
  have den : 0 < (1-t)*b + t*d := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb),
      mul_nonneg ht.1 (sub_nonneg.mpr hd)]
  have lx : a/b ≤ x := by
    apply le_of_mul_le_mul_right _ den
    rw [hcoord]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < b)).2
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ord)]
  have ux : x ≤ c/d := by
    apply le_of_mul_le_mul_right _ den
    rw [hcoord, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith : 0 < d)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ord)]
  rcases sep with hl | hr | goal | right
  · linarith [mul_le_mul_of_nonneg_left lx hj.le, u.2]
  · linarith [mul_le_mul_of_nonneg_left ux hj.le, u.1]
  · exact ⟨goal.1.trans lx, ux.trans goal.2⟩
  · linarith

private lemma origin_cell {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (slope : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 2*t ∧ 2*t-1 ≤ f t)
    (cell : Cell f x 0 1 1 5 0 16) : x ∈ Icc (5/12 : ℝ) (3/7) := by
  obtain ⟨t, ht, hcoord, hval⟩ := cell
  have h := (slope t ht).1
  exfalso
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr ht.2)]

private lemma half_cell {f : ℝ → ℝ} {x : ℝ} (hx : x < 1/2)
    (slope : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 2*t ∧ 2*t-1 ≤ f t)
    (cell : Cell f x 5 11 1 2 31 64) : x ∈ Icc (5/12 : ℝ) (3/7) := by
  obtain ⟨t, ht, hcoord, hval⟩ := cell
  have h := (slope t ht).2
  exfalso
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) ht.1]


theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1.H1 := by
  intro f hc leftEq symmEq x hx _ hfx
  have br := farey_branches leftEq symmEq
  obtain ⟨bounds, slope⟩ := range_slope hc br symmEq
  have h : Cell f x 0 1 1 1 0 1 := by
    refine ⟨x, ⟨hx.1.le, by linarith [hx.2]⟩, ?_, ?_⟩
    · ring
    · simp [hfx]
  -- Horizontal intervals are indexed by their Farey endpoints. Their
  -- dyadic vertical intervals either miss the diagonal or lie in the target.
  rcases split_cell br h with h | h
  · rcases split_cell br h with h | h
    · rcases split_cell br h with h | h
      · rcases split_cell br h with h | h
        · exact origin_cell hx.1 slope (by norm_num at h ⊢; exact h)
        · apply close_cell bounds hx.2 h <;> norm_num
      · rcases split_cell br h with h | h
        · apply close_cell bounds hx.2 h <;> norm_num
        · apply close_cell bounds hx.2 h <;> norm_num
    · rcases split_cell br h with h | h
      · rcases split_cell br h with h | h
        · apply close_cell bounds hx.2 h <;> norm_num
        · rcases split_cell br h with h | h
          · apply close_cell bounds hx.2 h <;> norm_num
          · apply close_cell bounds hx.2 h <;> norm_num
      · rcases split_cell br h with h | h
        · rcases split_cell br h with h | h
          · rcases split_cell br h with h | h
            · apply close_cell bounds hx.2 h <;> norm_num
            · apply close_cell bounds hx.2 h <;> norm_num
          · apply close_cell bounds hx.2 h <;> norm_num
        · rcases split_cell br h with h | h
          · rcases split_cell br h with h | h
            · rcases split_cell br h with h | h
              · apply close_cell bounds hx.2 h <;> norm_num
              · apply close_cell bounds hx.2 h <;> norm_num
            · apply close_cell bounds hx.2 h <;> norm_num
          · rcases split_cell br h with h | h
            · apply close_cell bounds hx.2 h <;> norm_num
            · exact half_cell hx.2 slope (by norm_num at h ⊢; exact h)
  · apply close_cell bounds hx.2 h <;> norm_num
