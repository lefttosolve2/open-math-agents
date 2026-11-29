import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1
import Mathlib

-- Credit: @Jauser42

/-! Exclusion of `a^4 + b^4 = c^r` when `c ≡ 9 (mod 16)` and `r` is odd. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H1 := by
  intro a b c r _ _ _ _ _ hr _ hc9 heq
  obtain ⟨k, rfl⟩ := hr
  have h16 : (a : ZMod 16) ^ 4 + (b : ZMod 16) ^ 4 = (c : ZMod 16) ^ (2 * k + 1) := by
    have h := congrArg (fun n : ℕ => (n : ZMod 16)) heq
    push_cast at h
    exact h
  have hcmod : (c : ZMod 16) = 9 := by
    rw [← ZMod.natCast_mod, hc9]
    decide
  have hpow9 : (9 : ZMod 16) ^ (2 * k + 1) = 9 := by
    rw [pow_succ, pow_mul, (by decide : (9 : ZMod 16) ^ 2 = 1), one_pow, one_mul]
  rw [hcmod, hpow9] at h16
  exact (by decide : ∀ x y : ZMod 16, x ^ 4 + y ^ 4 ≠ 9) (a : ZMod 16) (b : ZMod 16) h16
