import OMAReductions.R_arxiv_1801_04770_R1_H2_R1
import Mathlib

/-! Modulo `8`: an odd base satisfies `A^2 = 1`, so `A^n = A` for odd `n`; the product becomes
`(a - 2)(b - 2)`, an odd residue `≠ 1`, while odd squares are `1 (mod 8)`. -/

lemma q (a n : ℕ) (ha : a % 2 = 1) (hn : Odd n) : ((a : ZMod 8)) ^ n = a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 2 * d + 1 := ⟨a / 2, by omega⟩
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [pow_succ, pow_mul, (by decide : ∀ D : ZMod 8, (2 * D + 1) ^ 2 = 1), one_pow, one_mul]
theorem OMA.solution : OMA.R_arxiv_1801_04770_R1_H2_R1.H2 := by
  intro a b n x ha2 hab _ _ ha hb hn h8 h
  have hz := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at hz
  rw [q a n ha hn, q b n hb hn, show ((a : ZMod 8) - 2) * ((b : ZMod 8) - 2) = (((a - 2) * (b - 2) % 8 : ℕ) : ZMod 8) by
    rw [ZMod.natCast_mod]; push_cast [Nat.cast_sub (show 2 ≤ a by omega), Nat.cast_sub (show 2 ≤ b by omega)]; ring] at hz
  have : (a - 2) * (b - 2) % 2 = 1 := Nat.odd_iff.1 ((Nat.odd_iff.2 (by omega)).mul (Nat.odd_iff.2 (by omega)))
  generalize (a - 2) * (b - 2) = P at this h8 hz
  generalize (x : ZMod 8) = X at hz
  have : P % 8 = 3 ∨ P % 8 = 5 ∨ P % 8 = 7 := by omega
  rcases this with e | e | e <;> rw [e] at hz <;> revert X hz <;> decide
