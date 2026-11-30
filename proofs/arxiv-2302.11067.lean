import OMAStatements.S_arxiv_2302_11067

open OMA.S_arxiv_2302_11067

private def NoCrowdedIsolated (s : ℤ → ℕ) : Prop :=
  ∀ x : ℤ, 2 ≤ s x → 0 < s (x - 1) ∨ 0 < s (x + 1)

private theorem preserve {s t : ℤ → ℕ} (h : Move s t)
    (hs : NoCrowdedIsolated s) : NoCrowdedIsolated t := by
  obtain ⟨i, l, r, hi, hi', hl, hr, hzl, hzr, hleft, hright, hmove⟩ := h
  have hdestL : t l = 1 := by
    have hh := hmove l
    simp [hzl, show l ≠ i by omega, show l ≠ i + 1 by omega] at hh
    exact hh
  have hdestR : t r = 1 := by
    have hh := hmove r
    simp [hzr, show r ≠ i by omega, show r ≠ i + 1 by omega] at hh
    exact hh
  have hzero (x : ℤ) (hx : t x = 0) : s x = 0 ∨ x = i ∨ x = i + 1 := by
    by_cases hdep : x = i ∨ x = i + 1
    · exact Or.inr hdep
    · left
      have hh := hmove x
      rw [if_neg hdep, Nat.sub_zero, hx] at hh
      omega
  intro x hx
  have hxs : 2 ≤ s x := by
    have hh := hmove x
    by_cases hdest : x = l ∨ x = r
    · rcases hdest with rfl | rfl <;> omega
    · rw [if_neg hdest, Nat.add_zero] at hh
      omega
  by_contra! hz
  have hzL : t (x - 1) = 0 := by omega
  have hzR : t (x + 1) = 0 := by omega
  rcases hs x hxs with hsl | hsr
  · have hdep : x - 1 = i ∨ x - 1 = i + 1 := by
      rcases hzero (x - 1) hzL with hz | hz
      · omega
      · exact hz
    have hxr : x < r := by
      rcases hdep with hd | hd
      · omega
      · by_contra! h
        have he : x = r := by omega
        rw [he] at hxs
        omega
    have hx1r : x + 1 < r := by
      by_contra! h
      have he : x + 1 = r := by omega
      rw [he] at hzR
      omega
    have hn := hright (x + 1) (by omega) hx1r
    rcases hzero (x + 1) hzR with hz | hz <;> omega
  · have hdep : x + 1 = i ∨ x + 1 = i + 1 := by
      rcases hzero (x + 1) hzR with hz | hz
      · omega
      · exact hz
    have hlx : l < x := by
      rcases hdep with hd | hd
      · by_contra! h
        have he : x = l := by omega
        rw [he] at hxs
        omega
      · omega
    have hlx1 : l < x - 1 := by
      by_contra! h
      have he : x - 1 = l := by omega
      rw [he] at hzL
      omega
    have hn := hleft (x - 1) hlx1 (by omega)
    rcases hzero (x - 1) hzL with hz | hz <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11067.main := by
  intro s t a b hab hs hreach
  have hinit : NoCrowdedIsolated s := by
    intro x hx
    obtain ⟨hax, hxb⟩ := (hs x).mp (by omega)
    by_cases h : x = a
    · right
      exact (hs (x + 1)).mpr ⟨by omega, by omega⟩
    · left
      exact (hs (x - 1)).mpr ⟨by omega, by omega⟩
  have hinv : NoCrowdedIsolated t := by
    induction hreach with
    | refl => exact hinit
    | tail _ hstep ih => exact preserve hstep ih
  intro hterminal x
  by_contra! hx
  rcases hinv x (by omega) with hleft | hright
  · have h := hterminal (x - 1)
    rw [show x - 1 + 1 = x by omega] at h
    omega
  · have h := hterminal x
    omega
