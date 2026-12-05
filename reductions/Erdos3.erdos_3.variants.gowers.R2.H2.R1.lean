import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

/-!
# Monotonicity, Subadditivity, and Dyadic-Scale Reduction for `r_k(N)` (`Erdos3.gowers.R2.H2.R1`)

We deepen `OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2` (the integer iterated-logarithm core of
Gowers's Szemerédi bound `r_k(N)^j log₂ log₂ N ≤ C^j N^j`) by reducing arbitrary lengths `N`
to exact dyadic scales `N = 2 ^ m`:

1. **Monotonicity & Subadditivity of `r_k` (`H1`)**: for every `k, M, N : ℕ`,
   - `M ≤ N → Erdos3.r k M ≤ Erdos3.r k N`;
   - `Erdos3.r k (M + N) ≤ Erdos3.r k M + Erdos3.r k N` (via splitting a `k`-AP-free subset of
     `[1, M + N]` into `[1, M]` and a left-shifted subset of `[1, N]`).
2. **Dyadic-Scale Gowers Core (`H2`)**: restricts the bound to powers of two `N = 2 ^ m`, where
   `Nat.log 2 (Nat.log 2 (2 ^ m)) = Nat.log 2 m`. In `main`, setting `m = Nat.log 2 N` gives
   `2 ^ m ≤ N < 2 ^ (m + 1)` and hence `r_k(N) ≤ 2 * r_k(2 ^ m)` by monotonicity and
   subadditivity, lifting the dyadic bound with constant `2 * C`.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1

/-- Monotonicity and subadditivity of the `k`-AP-free extremal function `Erdos3.r k`. -/
def H1 : Prop :=
  (∀ k M N : ℕ, M ≤ N → Erdos3.r k M ≤ Erdos3.r k N) ∧
  (∀ k M N : ℕ, Erdos3.r k (M + N) ≤ Erdos3.r k M + Erdos3.r k N)

/-- Dyadic-scale integer core: `r_k(2 ^ m)^j log₂ m ≤ C^j (2 ^ m)^j` for all large `m`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ j C M₀ : ℕ, 0 < j ∧ ∀ m : ℕ, M₀ ≤ m →
    Erdos3.r k (2 ^ m) ^ j * Nat.log 2 m ≤ C ^ j * (2 ^ m) ^ j

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2 := by
  rintro ⟨hmono, hsub⟩ h2 k hk
  obtain ⟨j, C, M₀, hj, hdyad⟩ := h2 k hk
  refine ⟨j, 2 * C, 2 ^ M₀, hj, ?_⟩
  intro N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2 ^ M₀) hN
  set m := Nat.log 2 N
  have hm_ge : M₀ ≤ m := Nat.le_log_of_pow_le (by norm_num) hN
  have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hlt_succ : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hr_le : Erdos3.r k N ≤ 2 * Erdos3.r k (2 ^ m) := by
    calc Erdos3.r k N
        ≤ Erdos3.r k (2 ^ (m + 1)) := hmono k N (2 ^ (m + 1)) hlt_succ.le
      _ = Erdos3.r k (2 ^ m + 2 ^ m) := by rw [pow_succ, mul_two]
      _ ≤ Erdos3.r k (2 ^ m) + Erdos3.r k (2 ^ m) := hsub k (2 ^ m) (2 ^ m)
      _ = 2 * Erdos3.r k (2 ^ m) := by ring
  calc Erdos3.r k N ^ j * Nat.log 2 (Nat.log 2 N)
      = Erdos3.r k N ^ j * Nat.log 2 m := rfl
    _ ≤ (2 * Erdos3.r k (2 ^ m)) ^ j * Nat.log 2 m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_le j)
    _ = 2 ^ j * (Erdos3.r k (2 ^ m) ^ j * Nat.log 2 m) := by rw [mul_pow]; ring
    _ ≤ 2 ^ j * (C ^ j * (2 ^ m) ^ j) := Nat.mul_le_mul_left _ (hdyad m hm_ge)
    _ = (2 * C) ^ j * (2 ^ m) ^ j := by rw [mul_pow]; ring
    _ ≤ (2 * C) ^ j * N ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_le j)

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1
