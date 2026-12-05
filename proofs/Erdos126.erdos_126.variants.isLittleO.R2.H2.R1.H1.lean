import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1

/-!
Proof of `Erdos126.erdos_126.variants.isLittleO.R2.H2.R1.H1`.

1. **Linear-to-exponential transfer**: since `n < 2 ^ (Nat.log 2 n + 1)` (`Nat.lt_pow_succ_log_self`),
   raising to the `(m * k)`-th power gives
   `n ^ (m * k) ≤ (2 ^ (Nat.log 2 n + 1)) ^ (m * k) = 2 ^ ((Nat.log 2 n + 1) * (m * k)) ≤ 2 ^ n`.
2. **Precision monotonicity**: for `1 ≤ n` and `m₁ ≤ m₂`, `m₁ * k ≤ m₂ * k`, so
   `n ^ (m₁ * k) ≤ n ^ (m₂ * k) ≤ 2 ^ n`.
-/

namespace OMA.P_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1_H1

private lemma linear_to_exp (n m k : ℕ) (_hn : 2 ≤ n)
    (h : m * k * (Nat.log 2 n + 1) ≤ n) : n ^ (m * k) ≤ 2 ^ n := by
  have hlt : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  calc n ^ (m * k)
      ≤ (2 ^ (Nat.log 2 n + 1)) ^ (m * k) := Nat.pow_le_pow_left hlt (m * k)
    _ = 2 ^ ((Nat.log 2 n + 1) * (m * k)) := (pow_mul 2 _ _).symm
    _ = 2 ^ (m * k * (Nat.log 2 n + 1)) := by rw [mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h

private lemma precision_mono (n m₁ m₂ k : ℕ) (hn : 1 ≤ n) (hm : m₁ ≤ m₂)
    (h : n ^ (m₂ * k) ≤ 2 ^ n) : n ^ (m₁ * k) ≤ 2 ^ n :=
  (Nat.pow_le_pow_right hn (Nat.mul_le_mul_right k hm)).trans h

end OMA.P_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1.H1 :=
  ⟨OMA.P_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1_H1.linear_to_exp,
   OMA.P_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1_H1.precision_mono⟩
