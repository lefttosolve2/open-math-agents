import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1

/-!
Proof of `Erdos687.erdos_687.variants.maier_pomerance.R3.H2.R1.H1`.

1. **Power-lifting monotonicity (`0 < k₁ ≤ k₂`)**: for `x ≥ max N 2`, `1 ≤ Nat.log 2 x`, so
   raising `(f x ^ k₁)` to power `k₂` equals `(f x ^ k₂) ^ k₁`, which is bounded by
   `(C ^ k₂ * x ^ k₂ * L ^ (2 * k₂ + 1)) ^ k₁ = C ^ (k₁ * k₂) * x ^ (k₁ * k₂) * L ^ (2 * k₁ * k₂ + k₁)
    ≤ C ^ (k₁ * k₂) * x ^ (k₁ * k₂) * L ^ (2 * k₁ * k₂ + k₂) = (C ^ k₁ * x ^ k₁ * L ^ (2 * k₁ + 1)) ^ k₂`.
   Cancelling the `k₂`-th power via `Nat.pow_le_pow_iff_left` yields the `k₁` bound.
2. **Binary-log dyadic bracket**: immediate from `Nat.le_log_of_pow_le`, `Nat.pow_log_le_self`,
   and `Nat.lt_pow_succ_log_self`.
-/

namespace OMA.P_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1

private lemma log_bracket (x : ℕ) (hx : 2 ≤ x) :
    1 ≤ Nat.log 2 x ∧ 2 ^ Nat.log 2 x ≤ x ∧ x < 2 ^ (Nat.log 2 x + 1) :=
  ⟨Nat.le_log_of_pow_le (by norm_num) (by simpa using hx),
   Nat.pow_log_le_self 2 (by omega),
   Nat.lt_pow_succ_log_self (by norm_num) x⟩

private lemma power_lift (k₁ k₂ C N : ℕ) (f : ℕ → ℕ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (h : ∀ x : ℕ, N ≤ x → f x ^ k₂ ≤ C ^ k₂ * x ^ k₂ * Nat.log 2 x ^ (2 * k₂ + 1)) :
    ∀ x : ℕ, max N 2 ≤ x → f x ^ k₁ ≤ C ^ k₁ * x ^ k₁ * Nat.log 2 x ^ (2 * k₁ + 1) := by
  intro x hx
  have hN : N ≤ x := (le_max_left N 2).trans hx
  have hx2 : 2 ≤ x := (le_max_right N 2).trans hx
  have hL1 : 1 ≤ Nat.log 2 x := (log_bracket x hx2).1
  have hk₂ : k₂ ≠ 0 := by omega
  rw [← Nat.pow_le_pow_iff_left hk₂]
  have hlhs : (f x ^ k₁) ^ k₂ = (f x ^ k₂) ^ k₁ := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hmid : (C ^ k₂ * x ^ k₂ * Nat.log 2 x ^ (2 * k₂ + 1)) ^ k₁ =
      (C * x) ^ (k₁ * k₂) * Nat.log 2 x ^ (2 * k₁ * k₂ + k₁) := by
    simp only [mul_pow, ← pow_mul]
    have e1 : k₂ * k₁ = k₁ * k₂ := by ring
    have e2 : (2 * k₂ + 1) * k₁ = 2 * k₁ * k₂ + k₁ := by ring
    rw [e1, e2]
  have hrhs : (C ^ k₁ * x ^ k₁ * Nat.log 2 x ^ (2 * k₁ + 1)) ^ k₂ =
      (C * x) ^ (k₁ * k₂) * Nat.log 2 x ^ (2 * k₁ * k₂ + k₂) := by
    simp only [mul_pow, ← pow_mul]
    have e2 : (2 * k₁ + 1) * k₂ = 2 * k₁ * k₂ + k₂ := by ring
    rw [e2]
  rw [hlhs, hrhs]
  calc (f x ^ k₂) ^ k₁
      ≤ (C ^ k₂ * x ^ k₂ * Nat.log 2 x ^ (2 * k₂ + 1)) ^ k₁ := Nat.pow_le_pow_left (h x hN) k₁
    _ = (C * x) ^ (k₁ * k₂) * Nat.log 2 x ^ (2 * k₁ * k₂ + k₁) := hmid
    _ ≤ (C * x) ^ (k₁ * k₂) * Nat.log 2 x ^ (2 * k₁ * k₂ + k₂) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))

end OMA.P_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1.H1 :=
  ⟨OMA.P_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1.power_lift,
   OMA.P_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1.log_bracket⟩
