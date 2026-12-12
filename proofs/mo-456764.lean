import OMAStatements.S_mo_456764

-- Credit: @Oceanswave
/-! Direct proof of `mo-456764`: Sylvester-Lipschitz integrality for `k = 1, 2`. -/

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · obtain ⟨m, hm⟩ : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp <|
      by push_cast; exact (by decide : ∀ x : ZMod 12, x ^ 2 * (x ^ 2 - 1) = 0) _
    refine ⟨m, ?_⟩
    have hmq : ((a ^ 2 * (a ^ 2 - 1) : ℤ) : ℚ) = ((12 * m : ℤ) : ℚ) := congrArg Int.cast hm
    push_cast at hmq
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (2 * 1 : ℕ) = 2 from rfl, bernoulli_two]; push_cast; rw [hmq]; ring
  · have hb4 : bernoulli 4 = -1 / 30 := by
      have h := sum_bernoulli 5
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      change ((1 : ℕ) : ℚ) * bernoulli 0 + ((5 : ℕ) : ℚ) * bernoulli 1 + ((10 : ℕ) : ℚ) * bernoulli 2 +
        ((10 : ℕ) : ℚ) * bernoulli 3 + ((5 : ℕ) : ℚ) * bernoulli 4 = 0 at h
      rw [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by decide : 1 < 3)] at h
      norm_num at h; linarith
    obtain ⟨q8, hq8⟩ : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp <| by push_cast; exact (by decide : ∀ x : ZMod 8, x ^ 3 * (x ^ 4 - 1) = 0) _
    obtain ⟨q3, hq3⟩ : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp <| by push_cast; exact (by decide : ∀ x : ZMod 3, x ^ 3 * (x ^ 4 - 1) = 0) _
    obtain ⟨q5, hq5⟩ : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp <| by push_cast; exact (by decide : ∀ x : ZMod 5, x ^ 3 * (x ^ 4 - 1) = 0) _
    refine ⟨-(a ^ 3 * (a ^ 4 - 1) / 120), ?_⟩
    have hm : a ^ 3 * (a ^ 4 - 1) = 120 * (a ^ 3 * (a ^ 4 - 1) / 120) := by omega
    have hmq : ((a ^ 3 * (a ^ 4 - 1) : ℤ) : ℚ) = ((120 * (a ^ 3 * (a ^ 4 - 1) / 120) : ℤ) : ℚ) := congrArg Int.cast hm
    push_cast at hmq
    rw [show (2 + 1 : ℕ) = 3 from rfl, show (2 * 2 : ℕ) = 4 from rfl, hb4]; push_cast; rw [hmq]; ring
