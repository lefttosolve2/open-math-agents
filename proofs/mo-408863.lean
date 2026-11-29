import OMAStatements.S_mo_408863

-- Credit: @Oceanswave
/-! Direct proof of `mo-408863`: mod 4 and mod 16 congruence constraints on the binary cubic discriminant `D t u w`. -/

theorem OMA.solution : type_of% @OMA.S_mo_408863.main := by
  intro t u w
  have hz : ∀ a b c : ZMod 2, a ^ 2 - b * c = 0 → a * (a - b) = 0 ∧ a * (a - c) = 0 := by decide
  have h1 : (u ^ 2 - t * w) % 2 = 1 → OMA.S_mo_408863.D t u w % 4 = 1 := fun hm => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, u ^ 2 - t * w = 2 * k + 1 := ⟨(u ^ 2 - t * w) / 2, by omega⟩
    have : OMA.S_mo_408863.D t u w = 4 * (k ^ 2 + k - u ^ 2 * (u - t) * (u - w)) + 1 := by rw [OMA.S_mo_408863.D, hk]; ring
    omega
  have h2 : (u ^ 2 - t * w) % 2 = 0 → OMA.S_mo_408863.D t u w % 16 = 0 ∨ OMA.S_mo_408863.D t u w % 16 = 4 := fun hm => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, u ^ 2 - t * w = 2 * k := ⟨(u ^ 2 - t * w) / 2, by omega⟩
    have ⟨hp1, hp2⟩ := hz (u : ZMod 2) (t : ZMod 2) (w : ZMod 2) (by have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨k, hk⟩; push_cast at h0; exact h0)
    obtain ⟨p, hp⟩ : (2 : ℤ) ∣ u * (u - t) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact hp1)
    obtain ⟨r, hr⟩ : (2 : ℤ) ∣ u * (u - w) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact hp2)
    have hD : OMA.S_mo_408863.D t u w = 4 * k ^ 2 - 16 * (p * r) := by rw [OMA.S_mo_408863.D, hk, show 4 * u ^ 2 * (u - t) * (u - w) = 4 * (u * (u - t)) * (u * (u - w)) by ring, hp, hr]; ring
    rcases (⟨k / 2, by omega⟩ : ∃ m : ℤ, k = 2 * m ∨ k = 2 * m + 1) with ⟨m, rfl | rfl⟩
    · left; have : 4 * (2 * m) ^ 2 = 16 * m ^ 2 := (by ring); omega
    · right; have : 4 * (2 * m + 1) ^ 2 = 16 * (m ^ 2 + m) + 4 := (by ring); omega
  refine ⟨h1, h2, ?_⟩
  rcases (show (u ^ 2 - t * w) % 2 = 0 ∨ (u ^ 2 - t * w) % 2 = 1 by omega) with h0 | h0
  · rcases h2 h0 with h | h <;> exact ⟨by omega, by omega⟩
  · have := h1 h0; exact ⟨by omega, by omega⟩
