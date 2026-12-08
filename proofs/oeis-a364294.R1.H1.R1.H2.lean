import OMAReductions.R_oeis_a364294_R1_H1_R1

/-!
# OEIS A364294, step R1.H1.R1.H2: the large-product regime

Write `P = Nat.nth Nat.Prime`. The left side `P (i+j) ^ (a+1) * P j ^ b` is at least
`(i+j+2) ^ (a+1) * (j+2) ^ b`, because `n + 2 ≤ P n` (`Nat.add_two_le_nth_prime`), and by
hypothesis this is at least `2 ^ (a+b+i+j+1)`.

The right side is strictly below `2 ^ (a+b+i+j+1)`. With `X = 2^a`, `Y = 2^i`, `Z = 2^b`,
`W = 2^j` it reads `W * (Z * (Y * (X+1) - 1) + 1) - 1`. Since `Z ≥ 2` (as `b > 0`) and
`Y ≤ X * Y`, the inner factor satisfies `Z * (Y * (X+1) - 1) + 1 = X*Z*Y + Z*Y - Z + 1 ≤
2*X*Z*Y`, so the right side is at most `2*X*Z*Y*W - 1`. Hence the left side is strictly
larger and the two sides differ.
-/

namespace OMA.Q1_oeis_a364294_R1_H1_R1_H2

theorem rhs_bound (X Y Z W : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 2 ≤ Z) (hW : 1 ≤ W) :
    W * (Z * (Y * (X + 1) - 1) + 1) - 1 < 2 * (X * Z * Y * W) := by
  have e1 : Z * (Y * (X + 1) - 1) = Z * (Y * (X + 1)) - Z := Nat.mul_sub_one _ _
  have e2 : Z * (Y * (X + 1)) = X * Z * Y + Z * Y := by ring
  have e3 : Z * Y ≤ X * Z * Y := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hX
  have e4 : Z ≤ Z * Y := Nat.le_mul_of_pos_right Z hY
  have hT : Z * (Y * (X + 1) - 1) + 1 ≤ 2 * (X * Z * Y) := by omega
  have hW' : W * (Z * (Y * (X + 1) - 1) + 1) ≤ W * (2 * (X * Z * Y)) := Nat.mul_le_mul_left W hT
  have e5 : W * (2 * (X * Z * Y)) = 2 * (X * Z * Y * W) := by ring
  have hpos : 0 < X * Z * Y * W :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  omega

theorem lhs_bound (a i b j : ℕ) :
    (i + j + 2) ^ (a + 1) * (j + 2) ^ b ≤
      Nat.nth Nat.Prime (i + j) ^ (a + 1) * Nat.nth Nat.Prime j ^ b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_two_le_nth_prime _) _)
    (Nat.pow_le_pow_left (Nat.add_two_le_nth_prime _) _)

end OMA.Q1_oeis_a364294_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a364294_R1_H1_R1.H2 := by
  intro a i b j _ hb _ _ _ hbig
  have hZ : 2 ≤ 2 ^ b := by
    have h := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hb
    simpa using h
  have hR : 2 ^ j * (2 ^ b * (2 ^ i * (2 ^ a + 1) - 1) + 1) - 1 < 2 ^ (a + b + i + j + 1) := by
    have hsplit : 2 ^ (a + b + i + j + 1) = 2 * (2 ^ a * 2 ^ b * 2 ^ i * 2 ^ j) := by
      rw [pow_succ, pow_add, pow_add, pow_add]; ring
    rw [hsplit]
    exact OMA.Q1_oeis_a364294_R1_H1_R1_H2.rhs_bound _ _ _ _ Nat.one_le_two_pow
      Nat.one_le_two_pow hZ Nat.one_le_two_pow
  exact (ne_of_lt (lt_of_lt_of_le hR
    (le_trans hbig (OMA.Q1_oeis_a364294_R1_H1_R1_H2.lhs_bound a i b j)))).symm
