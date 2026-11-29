import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1
import Mathlib

-- Credit: @Jauser42

/-! Exclusion of `a^4 + b^4 = c^r` when `c^r ≡ 0, 3, or 4 (mod 5)`. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H2 := by
  intro a b c r _ _ _ hcop _ _ _ hmod heq
  have hnot0 : ¬((a : ZMod 5) = 0 ∧ (b : ZMod 5) = 0) := by
    rintro ⟨ha0, hb0⟩
    rw [ZMod.natCast_eq_zero_iff] at ha0 hb0
    exact Nat.prime_five.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha0 hb0)
  have h5 : (a : ZMod 5) ^ 4 + (b : ZMod 5) ^ 4 = ((c ^ r : ℕ) : ZMod 5) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 5)) heq
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
    exact h
  have htab : ∀ x y : ZMod 5, ¬(x = 0 ∧ y = 0) →
      x ^ 4 + y ^ 4 ≠ 0 ∧ x ^ 4 + y ^ 4 ≠ 3 ∧ x ^ 4 + y ^ 4 ≠ 4 := by decide
  have ⟨h0, h3, h4⟩ := htab (a : ZMod 5) (b : ZMod 5) hnot0
  rw [← ZMod.natCast_mod (c ^ r)] at h5
  rcases hmod with hm | hm | hm
  · exact h0 (by rw [hm] at h5; simpa using h5)
  · exact h3 (by rw [hm] at h5; simpa using h5)
  · exact h4 (by rw [hm] at h5; simpa using h5)
