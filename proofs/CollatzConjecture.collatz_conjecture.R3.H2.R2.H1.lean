import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

/-!
# Step `CollatzConjecture.collatz_conjecture.R3.H2.R2.H1`

Unified predecessor construction via `2` generating `(ZMod 9)ˣ`: pick `t ≤ 5` with
`2 ^ t * a ≡ 5 (mod 9)`, then `b = (2 ^ (t + 3) * a - 1) / 3 ≡ 13 (mod 24)` reaches `a`
in `t + 4 ≤ 9` Collatz steps.
-/

-- Credit: @hjb-w

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a _ h3
  have ⟨t, ht, h5⟩ := (by decide : ∀ r < 9, r % 3 ≠ 0 → ∃ t ≤ 5, 2 ^ t * r % 9 = 5)
    (a % 9) (by omega) (by omega)
  have hmod : 2 ^ t * a % 9 = 5 := by rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h5
  have hpow : 2 ^ (t + 3) * a = 8 * (2 ^ t * a) := by rw [pow_add]; ring
  refine ⟨(2 ^ (t + 3) * a - 1) / 3, t + 4, by omega, by omega, ?_⟩
  rw [Function.iterate_succ_apply, collatzStep, if_neg (by rintro ⟨k, hk⟩; omega),
    show 3 * ((2 ^ (t + 3) * a - 1) / 3) + 1 = 2 ^ (t + 3) * a by omega]
  induction t + 3 with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, collatzStep,
      if_pos (even_two_mul _), Nat.mul_div_cancel_left _ (by decide), ih]
