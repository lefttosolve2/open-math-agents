import OMAStatements.S_mo_244317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  have hprime : ∀ q : ℕ, q.Prime → q < y → IsSquare ((q : ℕ) : ZMod p) := by
    intro q hq hqy
    by_cases hq2 : q = 2
    · subst hq2
      have := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl h8)
      simpa using this
    · have := Fact.mk hq
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hq2]
      have h1 : p % q = 1 := hr q hq hq2 hqy
      have : ((p : ℕ) : ZMod q) = 1 := by
        rw [← ZMod.natCast_mod, h1]; simp
      rw [this]; exact ⟨1, by simp⟩
  have key : ∀ a : ℕ, (∀ q : ℕ, q.Prime → q ∣ a → q < y) → IsSquare ((a : ℕ) : ZMod p) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro hdiv
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · have hm : (Nat.minFac a).Prime := Nat.minFac_prime (by omega)
        obtain ⟨b, hb⟩ := Nat.minFac_dvd a
        have hbpos : 0 < b := by
          rcases Nat.eq_zero_or_pos b with h0 | h0
          · subst h0; omega
          · exact h0
        have hblt : b < a := by
          rw [hb]
          have := hm.two_le
          nlinarith
        have h1 := hprime _ hm (hdiv _ hm (Nat.minFac_dvd a))
        have h2 := ih b hblt (fun q hq hqb => hdiv q hq (hb ▸ Dvd.dvd.mul_left hqb _))
        rw [hb, Nat.cast_mul]
        exact h1.mul h2
  intro a ha
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; exact ⟨0, by simp⟩
  · exact key a (fun q hq hqa => lt_of_le_of_lt (Nat.le_of_dvd h0 hqa) ha)

