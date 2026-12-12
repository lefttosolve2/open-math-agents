import OMAStatements.S_mo_360301

open OMA.S_mo_360301 Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_360301.main := by
  intro s hs
  let M (t : ℝ) : Set ℝ := Ioo 0 (t^2) ∪ Ioo (2*t - t^2) 1
  let S (t : ℝ) : Set ℝ := Icc 0 (t^2) ∪ Icc (2*t - t^2) 1
  have htop {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : closure (M t) = S t ∧ interior (S t) = M t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num [M, S, closure_Ioo, interior_Icc,
        union_eq_right.mpr (show Icc (0:ℝ) 0 ⊆ Icc 0 1 by intro x h; simp at h; simp [h])]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · norm_num [M, S, closure_Ioo, interior_Icc,
        union_eq_left.mpr (show Icc (1:ℝ) 1 ⊆ Icc 0 1 by intro x h; simp at h; simp [h])]
    have ha : 0 < t^2 := sq_pos_of_pos ht0
    have hb : 2*t - t^2 < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)]
    have hd : Disjoint (Icc 0 (t^2)) (Icc (2*t - t^2) 1) :=
      disjoint_left.mpr fun _ h1 h2 => by nlinarith [h1.2, h2.1, mul_pos ht0 (sub_pos.mpr ht1)]
    exact ⟨by simp [M, S, closure_union, closure_Ioo ha.ne, closure_Ioo hb.ne],
      by rw [show S t = Icc 0 (t^2) ∪ Icc (2*t - t^2) 1 from rfl,
        interior_union_of_disjoint_closure (by simpa [isClosed_Icc.closure_eq] using hd),
        interior_Icc, interior_Icc]⟩
  have hfam {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Family (M t) :=
    ⟨by by_cases h : t = 0
        · subst h; exact ⟨1/2, Or.inr (by norm_num)⟩
        · exact ⟨t^2 / 2, Or.inl ⟨by positivity, by nlinarith [sq_pos_of_pos (lt_of_le_of_ne ht.1 (Ne.symm h))]⟩⟩,
     (isBounded_Ioo _ _).union (isBounded_Ioo _ _), isOpen_Ioo.union isOpen_Ioo,
     by rw [(htop ht).1, (htop ht).2], 0, t^2, 2*t - t^2, 1, rfl⟩
  have hclose {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      hausdorffDist (S u) (S v) ≤ 2 * dist u v := by
    have one {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ S u) :
        ∃ y ∈ S v, dist x y ≤ 2 * dist u v := by
      have ha : |u^2 - v^2| ≤ 2 * dist u v := by
        rw [Real.dist_eq, show u^2 - v^2 = (u - v) * (u + v) by ring, abs_mul,
          abs_of_nonneg (show 0 ≤ u + v by linarith [hu.1, hv.1])]
        nlinarith [abs_nonneg (u - v), hu.2, hv.2]
      have hb : |(2*u - u^2) - (2*v - v^2)| ≤ 2 * dist u v := by
        rw [Real.dist_eq, show 2*u - u^2 - (2*v - v^2) = (u - v) * (2 - u - v) by ring, abs_mul,
          abs_of_nonneg (show 0 ≤ 2 - u - v by linarith [hu.2, hv.2])]
        nlinarith [abs_nonneg (u - v), hu.1, hv.1]
      rcases hx with h | h
      · refine ⟨min x (v^2), Or.inl ⟨le_min h.1 (sq_nonneg _), min_le_right _ _⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        rcases le_total x (v^2) with hl | hl
        · rw [min_eq_left hl, sub_self]; positivity
        · rw [min_eq_right hl]; linarith [h.2, le_abs_self (u^2 - v^2)]
      · refine ⟨max x (2*v - v^2), Or.inr ⟨le_max_right _ _, max_le h.2 (by nlinarith [sq_nonneg (1 - v)])⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (le_max_left _ _))]
        rcases le_total x (2*v - v^2) with hl | hl
        · rw [max_eq_right hl]; linarith [h.1, neg_le_abs (2*u - u^2 - (2*v - v^2))]
        · rw [max_eq_left hl, sub_self, neg_zero]; positivity
    exact hausdorffDist_le_of_mem_dist (by positivity) (one hu hv)
      (fun x hx => by simpa [dist_comm v u] using one hv hu x hx)
  have hdisc : ∃ G, Family G ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ H, Family H ∧ hausdorffDist (closure G) (closure H) < δ ∧ ε ≤ dist (s G) (s H) := by
    by_contra! h
    have hcon : ContinuousOn (fun t => s (M t)) (Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      obtain ⟨δ, hδ, hc⟩ := h _ (hfam hx) ε hε
      refine ⟨δ / 2, by positivity, fun t ht htx => ?_⟩
      rw [dist_comm]
      exact hc (M t) (hfam ht) (by rw [(htop hx).1, (htop ht).1]; linarith [hclose hx ht, dist_comm x t])
    have hf0 : 0 < s (M 0) := by
      have := hs _ (hfam ⟨le_rfl, zero_le_one⟩); change s (M 0) ∈ Ioo 0 (0^2) ∪ Ioo (2*0 - 0^2) 1 at this
      norm_num at this; exact this.1
    have hf1 : s (M 1) < 1 := by
      have := hs _ (hfam ⟨zero_le_one, le_rfl⟩); change s (M 1) ∈ Ioo 0 (1^2) ∪ Ioo (2*1 - 1^2) 1 at this
      norm_num at this; exact this.2
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one (continuousOn_id.sub hcon)
      (show (0:ℝ) ∈ Icc (0 - s (M 0)) (1 - s (M 1)) by constructor <;> linarith)
    have hte : t = s (M t) := by simpa using sub_eq_zero.mp he
    rcases hs _ (hfam ht) with hm | hm <;>
      nlinarith [hm.1, hm.2, ht.1, ht.2, sq_nonneg t, sq_nonneg (1 - t)]
  refine ⟨hdisc, fun C hC => ?_⟩
  obtain ⟨G, hG, ε, hε, hbad⟩ := hdisc
  obtain ⟨H, hH, hD, hd⟩ := hbad (ε / (C + 1)) (by positivity)
  have he := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hD
  exact ⟨G, H, hG, hH, by nlinarith [hausdorffDist_nonneg (s := closure G) (t := closure H)]⟩
