import FormalConjectures.ErdosProblems.«30»
import Mathlib

/-!
# Perfect-square pure-`ℕ` two-sided reduction for Erdős Problem 30

Reduces Erdős Problem 30 (`∀ ε > 0, h(N) - √N = O_ε(N^ε)`) to two independent pure-`ℕ`
perfect-square hypotheses (`H2` upper bound and `H3` construction lower bound) with no
reals, square roots, or `Asymptotics.IsBigO`:
- `H1`: Monotonicity of `Erdos30.h`, classical difference-counting bound
  `h(N) * (h(N) - 1) ≤ 2 * N`, and square-scale interpolation from `m ↦ h(m²) - m = O(m^(2ε))`
  to `N ↦ h(N) - √N = O(N^ε)` via `m² ≤ N < (m + 1)²`. (Provable.)
- `H2`: Open pure-`ℕ` upper-bound core on perfect squares: for every `k ≥ 1`, eventually
  `(h(m²) - m)^k ≤ C^k * m`.
- `H3`: Open pure-`ℕ` lower-bound (construction) core on perfect squares: for every `k ≥ 1`,
  eventually `(m - h(m²))^k ≤ C^k * m`.
-/

namespace OMA.R_Erdos30_erdos_30_R5

open Filter Asymptotics

/-- Monotonicity of `Erdos30.h`, elementary difference-counting bound, and perfect-square
interpolation bridge (provable). -/
def H1 : Prop :=
  Monotone Erdos30.h ∧
  (∀ N : ℕ, Erdos30.h N * (Erdos30.h N - 1) ≤ 2 * N) ∧
  (∀ ε : ℝ, 0 < ε →
    (fun m : ℕ => (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (2 * ε)) →
    (fun N : ℕ => (Erdos30.h N : ℝ) - (N : ℝ).sqrt) =O[atTop] (fun N : ℕ => (N : ℝ) ^ ε))

/-- Open pure-`ℕ` perfect-square upper bound: `h(m²) ≤ m + C * m^(1/k)` eventually for all `k ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (Erdos30.h (m ^ 2) - m) ^ k ≤ C ^ k * m

/-- Open pure-`ℕ` perfect-square lower bound: `m - C * m^(1/k) ≤ h(m²)` eventually for all `k ≥ 1`. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → (m - Erdos30.h (m ^ 2)) ^ k ≤ C ^ k * m

theorem main : H1 → H2 → H3 → type_of% @Erdos30.erdos_30 := by
  intro h1 h2 h3 ε hε
  obtain ⟨_, _, hinterp⟩ := h1
  apply hinterp ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
  have hk1 : 1 ≤ k := by
    have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
    exact_mod_cast (by exact_mod_cast hpos : (0 : ℕ) < k)
  obtain ⟨C₁, M₁, hU⟩ := h2 k hk1
  obtain ⟨C₂, M₂, hL⟩ := h3 k hk1
  let C : ℝ := (max C₁ C₂ : ℕ)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max M₁ M₂) 1)] with m hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hmM1 : M₁ ≤ m := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hmM2 : M₂ ≤ m := (le_max_right M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hm_R1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have h1k_le : (1 : ℝ) / (k : ℝ) ≤ 2 * ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [div_le_iff₀ hk_pos]
    have h1lt : 1 < (k : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp hk
    linarith
  have hpow_le : (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ) ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hm_R1 h1k_le
  have hbound_nat : ∀ a c0 : ℕ, a ^ k ≤ c0 ^ k * m → (a : ℝ) ≤ (c0 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro a c0 hac
    have hR : (a : ℝ) ^ k ≤ ((c0 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_mul (Nat.cast_nonneg m)]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [one_div_mul_cancel hk_ne, Real.rpow_one]
      exact_mod_cast hac
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hR
  have hdiff_le : |(Erdos30.h (m ^ 2) : ℝ) - (m : ℝ)| ≤ C * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    by_cases hcmp : m ≤ Erdos30.h (m ^ 2)
    · have hnn : 0 ≤ (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ) := by
        have : (m : ℝ) ≤ (Erdos30.h (m ^ 2) : ℝ) := by exact_mod_cast hcmp
        linarith
      rw [abs_of_nonneg hnn]
      have hsub : ((Erdos30.h (m ^ 2) - m : ℕ) : ℝ) = (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ) :=
        Nat.cast_sub hcmp
      rw [← hsub]
      have hb := hbound_nat (Erdos30.h (m ^ 2) - m) C₁ (hU m hmM1)
      have hC1 : (C₁ : ℝ) ≤ C := by dsimp only [C]; exact_mod_cast le_max_left C₁ C₂
      exact hb.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
    · push Not at hcmp
      have hnp : (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ) ≤ 0 := by
        have : (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcmp.le
        linarith
      rw [abs_of_nonpos hnp, neg_sub]
      have hsub : ((m - Erdos30.h (m ^ 2) : ℕ) : ℝ) = (m : ℝ) - (Erdos30.h (m ^ 2) : ℝ) :=
        Nat.cast_sub hcmp.le
      rw [← hsub]
      have hb := hbound_nat (m - Erdos30.h (m ^ 2)) C₂ (hL m hmM2)
      have hC2 : (C₂ : ℝ) ≤ C := by dsimp only [C]; exact_mod_cast le_max_right C₁ C₂
      exact hb.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hdiff_le.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))

end OMA.R_Erdos30_erdos_30_R5
