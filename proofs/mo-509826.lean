import OMAStatements.S_mo_509826

open OMA.S_mo_509826

private theorem half_hasSum : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  convert hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num) using 1
  norm_num

private theorem positive_card (M : Set ℝ) (a b : ℕ → ℝ)
    (h : Legal M a b) (n : ℕ) : 0 ≤ a n + b n := by
  have hh := h.1 n
  linarith [hh.1, hh.2.1]

private theorem sum_bound {f : ℕ → ℝ} (c : ℝ)
    (hn : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ c * (1 / 2 : ℝ) ^ n) :
    ∃ s, HasSum f s ∧ s ≤ 2 * c := by
  have hgeom : HasSum (fun n : ℕ => c * (1 / 2 : ℝ) ^ n) (c * 2) := half_hasSum.mul_left c
  have hf := Summable.of_nonneg_of_le hn hb hgeom.summable
  refine ⟨∑' n, f n, hf.hasSum, ?_⟩
  have hle := hf.tsum_le_tsum hb hgeom.summable
  rw [hgeom.tsum_eq] at hle
  simpa [mul_comm] using hle

private theorem rational_between (l u : ℝ) (h : l < u) :
    ∃ q ∈ rationalMoves, l < q ∧ q < u := by
  obtain ⟨q, hl, hu⟩ := exists_rat_btwn h
  exact ⟨(q : ℝ), ⟨q, rfl⟩, hl, hu⟩

theorem OMA.solution : type_of% @OMA.S_mo_509826.main := by
  intro α hα hirr
  constructor
  · let move (n : ℕ) (u v : ℝ) : ℝ :=
      if u < α then min (v / 2) (((α - u) / 8) * (1 / 2 : ℝ) ^ n) else v / 2
    refine ⟨α, move, hα, Set.mem_univ _, ?_, ?_⟩
    · intro n u v hu hv _ _
      have hhalf : 0 < v / 2 := by positivity
      have hl : v / 2 < v := by linarith
      refine ⟨?_, ?_, Set.mem_univ _⟩
      · unfold move
        split_ifs with h
        · apply lt_min hhalf
          positivity
        · exact hhalf
      · unfold move
        split_ifs
        · exact (min_le_left _ _).trans_lt hl
        · exact hl
    · intro a b hlegal hfirst hmove
      have hb := hlegal.1 0
      have hbα : b 0 < α := by simpa [hfirst] using hb.2.1
      obtain ⟨s, hs, hsupper⟩ := sum_bound ((α - b 0) / 4)
        (f := fun n => a (n + 1) + b (n + 1)) (fun n => positive_card _ _ _ hlegal _) (by
          intro n
          have hm : a (n + 1) ≤ ((α - b 0) / 8) * (1 / 2 : ℝ) ^ n := by
            rw [hmove n]
            simp only [move, if_pos hbα]
            exact min_le_right _ _
          have hlt := (hlegal.1 (n + 1)).2.1
          linarith)
      have hsum : HasSum (fun n => a n + b n) (s + (a 0 + b 0)) := by
        simpa using (hasSum_nat_add_iff (f := fun n => a n + b n) 1).mp hs
      have hsn : 0 ≤ s := by
        rw [← hs.tsum_eq]
        exact tsum_nonneg (fun n => positive_card _ _ _ hlegal _)
      exact ⟨_, ⟨by linarith [hb.1], by linarith⟩, hsum⟩
  · classical
    let lower (n : ℕ) (u : ℝ) : ℝ :=
      if n = 0 ∧ α < u then max 0 (2 * α - u) else 0
    let upper (n : ℕ) (u v : ℝ) : ℝ :=
      if u < α then min v (((α - u) / 8) * (1 / 2 : ℝ) ^ n) else v
    have hinterval (n : ℕ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
        (heq : n = 0 → v = u) : lower n u < upper n u v := by
      by_cases h : u < α
      · simp [lower, upper, h, not_lt_of_ge h.le]
        positivity
      · by_cases h' : n = 0 ∧ α < u
        · simp [lower, upper, h, h', heq h'.1, hu]
          linarith [h'.2]
        · simpa [lower, upper, h, h'] using hv
    let move (n : ℕ) (u v : ℝ) :=
      if h : lower n u < upper n u v then (rational_between _ _ h).choose else 0
    have hmove_bounds (n : ℕ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
        (heq : n = 0 → v = u) :
        move n u v ∈ rationalMoves ∧ lower n u < move n u v ∧
          move n u v < upper n u v := by
      have h := hinterval n u v hu hv heq
      simpa [move, h] using (rational_between (lower n u) (upper n u v) h).choose_spec
    have hlower (n : ℕ) (u : ℝ) : 0 ≤ lower n u := by
      unfold lower
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hupper (n : ℕ) (u v : ℝ) : upper n u v ≤ v := by
      unfold upper
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    refine ⟨move, ?_, ?_⟩
    · intro n u v hu hv _ _ heq
      obtain ⟨hm, hl, hh⟩ := hmove_bounds n u v hu hv heq
      exact ⟨(hlower n u).trans_lt hl, hh.trans_le (hupper n u v), hm⟩
    · intro a b hlegal hmove
      rintro ⟨s, hs, hsum⟩
      have happ (n : ℕ) : 0 < a n := (hlegal.1 n).1.trans (hlegal.1 n).2.1
      have hbounds (n : ℕ) : lower n (a 0) < b n ∧ b n < upper n (a 0) (a n) := by
        rw [hmove]
        exact (hmove_bounds n (a 0) (a n) (happ 0) (happ n) (fun h => by subst n; rfl)).2
      have hne : a 0 ≠ α := by
        intro hh
        exact hirr (hh ▸ (hlegal.1 0).2.2.1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let c := (α - a 0) / 8
        have hc (n : ℕ) : b n ≤ c * (1 / 2 : ℝ) ^ n := by
          have hh := (hbounds n).2
          rw [show upper n (a 0) (a n) = min (a n) (c * (1 / 2 : ℝ) ^ n) by
            simp [upper, hlt, c]] at hh
          exact hh.le.trans (min_le_right _ _)
        obtain ⟨t, ht, htu⟩ := sum_bound (2 * c)
          (f := fun n => a (n + 1) + b (n + 1))
          (fun n => positive_card _ _ _ hlegal _) (by
            intro n
            have h₁ := (hlegal.2 n).le
            have h₂ := (hlegal.1 (n + 1)).2.1.le
            linarith [hc n])
        have hsum' : HasSum (fun n => a n + b n) (t + (a 0 + b 0)) := by
          simpa using (hasSum_nat_add_iff (f := fun n => a n + b n) 1).mp ht
        have heq := hsum.unique hsum'
        have hzero : b 0 ≤ c := by simpa using hc 0
        have htarget := hs.1
        dsimp [c] at htu hzero
        linarith
      · have hbig : 2 * α - a 0 < b 0 := by
          have hh := (hbounds 0).1
          have hm : lower 0 (a 0) = max 0 (2 * α - a 0) := by simp [lower, hgt]
          rw [hm] at hh
          exact (le_max_right _ _).trans_lt hh
        have hfirst_le : a 0 + b 0 ≤ s := by
          rw [← hsum.tsum_eq]
          exact hsum.summable.le_tsum 0 (fun n _ => positive_card _ _ _ hlegal n)
        have htarget := hs.2
        linarith
