import OMAStatements.S_mo_244317

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  have hprime : ∀ q : ℕ, q.Prime → q < y → IsSquare ((q : ℕ) : ZMod p) := by
    intro q hq hqy
    by_cases h2 : q = 2
    · subst h2
      have := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h8)
      exact_mod_cast this
    · haveI := Fact.mk hq
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) h2]
      have h1 : ((p : ℕ) : ZMod q) = 1 := by
        rw [← ZMod.natCast_mod, hr q hq h2 hqy, Nat.cast_one]
      rw [h1]
      exact ⟨1, by ring⟩
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · have hmf := Nat.minFac_prime (show a ≠ 1 by omega)
      have hdvd := Nat.minFac_dvd a
      obtain ⟨b, hb⟩ := hdvd
      have hq2 := hmf.two_le
      have hbpos : 0 < b := by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · rw [h0, mul_zero] at hb; omega
        · exact h0
      have hblt : b < a := by
        rw [hb]; nlinarith
      have hqa : a.minFac ≤ a := Nat.minFac_le (by omega)
      rw [hb, Nat.cast_mul]
      exact (hprime _ hmf (by omega)).mul (ih b hblt (by omega))
