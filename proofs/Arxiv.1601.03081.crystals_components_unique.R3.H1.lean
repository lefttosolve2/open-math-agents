import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3

-- Based on the proof by @luciusacarr, with a uniform residue argument.
theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1 := by
  intro n a b h hab
  obtain ⟨-, ha, -, -, q, hq⟩ := (Arxiv.«1601.03081».isCrystalWithComponents_iff_sum_sq_dvd ..).1 h
  rcases lt_trichotomy q 4 with _ | rfl | h5
  · interval_cases q <;> (have : b ≤ 12 := by nlinarith) <;> interval_cases b <;> interval_cases a <;> simp_all
  · obtain ⟨k,r,hr,rfl⟩ : ∃ k r, r<4 ∧ b=a+4*k+r := ⟨(b-a)/4,(b-a)%4,by omega⟩
    right;right;left;use k-1
    cases k <;> interval_cases r <;> simp <;> ring_nf at * <;> omega
  by_cases h : 2 * q < a
  · right;right;right;exact ⟨q,h5,h,by grind⟩
  obtain ⟨d, rfl⟩ := Nat.le.dest h5.le
  zify at *
  set c := (d+4 : ℤ)*(a+1)-2*a-b with hc
  have : (a + c) ^ 2 = (d + 4) * ((a + 1) * (c + 1)) := by dsimp [c]; linear_combination hq
  have : 0 ≤ (a + 1) * (c + 1) := by nlinarith
  have : -1 ≤ c := by nlinarith
  have : c ≤ 6 := by nlinarith
  rcases le_or_gt a (d+4) <;> interval_cases c <;> first | nlinarith | exact .inr (.inl ⟨d, by nlinarith, by nlinarith⟩)
