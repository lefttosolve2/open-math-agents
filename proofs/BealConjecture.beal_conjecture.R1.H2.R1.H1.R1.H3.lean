import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Jauser42

/-! Exclusion of `A^4 + B^4 = C^p` for coprime `A, B` when `C^p ≡ 0, 7, 8, or 11 (mod 13)`. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro A B C p _ _ _ _ _ hcop hmod heq
  have hnot0 : ¬((A : ZMod 13) = 0 ∧ (B : ZMod 13) = 0) := by
    rintro ⟨ha0, hb0⟩
    rw [ZMod.natCast_eq_zero_iff] at ha0 hb0
    exact (by decide : Nat.Prime 13).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha0 hb0)
  have h13 : (A : ZMod 13) ^ 4 + (B : ZMod 13) ^ 4 = ((C ^ p : ℕ) : ZMod 13) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 13)) heq
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
    exact h
  have htab : ∀ x y : ZMod 13, ¬(x = 0 ∧ y = 0) →
      x ^ 4 + y ^ 4 ≠ 0 ∧ x ^ 4 + y ^ 4 ≠ 7 ∧ x ^ 4 + y ^ 4 ≠ 8 ∧ x ^ 4 + y ^ 4 ≠ 11 := by decide
  have ⟨h0, h7, h8, h11⟩ := htab (A : ZMod 13) (B : ZMod 13) hnot0
  rw [← ZMod.natCast_mod (C ^ p)] at h13
  rcases hmod with hm | hm | hm | hm
  · exact h0 (by rw [hm] at h13; simpa using h13)
  · exact h7 (by rw [hm] at h13; simpa using h13)
  · exact h8 (by rw [hm] at h13; simpa using h13)
  · exact h11 (by rw [hm] at h13; simpa using h13)
