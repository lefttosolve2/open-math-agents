import FormalConjectures.ErdosProblems.«52»
import Mathlib

/-!
# Scale-free primitive positive reduction for Erdős Problem 52 (Sum-Product Conjecture)

Reduces the integer sum-product conjecture (`max |A + A| |A * A| ≥ C * |A|^(2 - ε)` for
arbitrary `A : Finset ℤ` and constant `C > 0`) to a constant-free asymptotic statement
on large primitive sets of positive natural numbers:
- `H1`: Sign, zero, and common-GCD extraction — every `A : Finset ℤ` with `|A| ≥ 3`
  contains a subset whose sign-normalized, GCD-reduced positive `Finset ℕ` `B` satisfies
  `0 ∉ B`, `B.gcd id = 1`, `|A| ≤ 3 * |B|`, `|B + B| ≤ |A + A|`, and `|B * B| ≤ |A * A|`.
- `H2`: Constant-free asymptotic core — for every `ε ∈ (0, 1)`, all sufficiently large
  primitive positive `B : Finset ℕ` satisfy `max |B + B| |B * B| ≥ |B|^(2 - ε)` with
  leading constant `1`.

Inside `main`, trading `ε` for `ε / 2` absorbs the `3^(-(2 - ε/2))` loss from `H1`
into `|A|^(ε/2)` for all `|A| ≥ M`, while the finite range `1 ≤ |A| < M` is covered
uniformly by `C = 1 / M^2`.
-/

namespace OMA.R_Erdos52_erdos_52_R4

open Finset Filter
open scoped Pointwise

/-- Sign, zero, and common-GCD extraction to a primitive positive `Finset ℕ`. -/
def H1 : Prop :=
  ∀ A : Finset ℤ,
    A.card ≤ 2 ∨
      ∃ B : Finset ℕ,
        (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
        A.card ≤ 3 * B.card ∧
        (B + B).card ≤ (A + A).card ∧
        (B * B).card ≤ (A * A).card

/-- Constant-free asymptotic sum-product core on large primitive positive `Finset ℕ`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ N₀ : ℕ, ∀ B : Finset ℕ,
      (∀ b ∈ B, 0 < b) → B.gcd id = 1 → N₀ ≤ B.card →
      (B.card : ℝ) ^ (2 - ε) ≤ (max (B + B).card (B * B).card : ℝ)

theorem main : H1 → H2 → type_of% @Erdos52.erdos_52 := by
  intro h1 h2 ε hε0 hε1
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := h2 δ hδ0 hδ1
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₁, hM₁⟩ := (Filter.tendsto_atTop.mp htend ((3 : ℝ) ^ (2 - δ))).exists_forall_of_atTop
  let M : ℕ := max (max (3 * N₀) M₁) 3
  have hM_ge3 : 3 ≤ M := le_max_right _ _
  have hM_geN0 : 3 * N₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_geM1 : M₁ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let C : ℝ := min 1 (1 / (M : ℝ) ^ 2)
  have hC_pos : 0 < C := lt_min one_pos (by positivity)
  refine ⟨C, hC_pos, fun A => ?_⟩
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, Real.zero_rpow (by linarith : (2 : ℝ) - ε ≠ 0), mul_zero]
    positivity
  · by_cases hAM : A.card < M
    · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hAA : 1 ≤ (A + A).card := Finset.card_pos.mpr (hAne.add hAne)
      have hmax_ge1 : (1 : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
        exact_mod_cast (hAA.trans (le_max_left _ _))
      have hA_le_M : (A.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAM.le
      have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
      have hpow_le : (A.card : ℝ) ^ (2 - ε) ≤ (M : ℝ) ^ 2 := by
        calc (A.card : ℝ) ^ (2 - ε)
            ≤ (A.card : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
          _ = (A.card : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
          _ ≤ (M : ℝ) ^ 2 := by nlinarith
      have hC_le : C ≤ 1 / (M : ℝ) ^ 2 := min_le_right _ _
      calc C * (A.card : ℝ) ^ (2 - ε)
          ≤ (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
            have h1 : C * (A.card : ℝ) ^ (2 - ε) ≤ (1 / (M : ℝ) ^ 2) * (A.card : ℝ) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have h2 : (1 / (M : ℝ) ^ 2) * (A.card : ℝ) ^ (2 - ε) ≤ (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
            exact h1.trans h2
        _ = 1 := by field_simp [hM_pos.ne']
        _ ≤ (max (A + A).card (A * A).card : ℝ) := hmax_ge1
    · push Not at hAM
      have hA_ge3 : 3 ≤ A.card := hM_ge3.trans hAM
      rcases h1 A with hle2 | ⟨B, hB_pos, hB_gcd, hAB_card, hBadd, hBmul⟩
      · omega
      · have hB_geN0 : N₀ ≤ B.card := by omega
        have hB_bound := hN₀ B hB_pos hB_gcd hB_geN0
        have hmax_le : (max (B + B).card (B * B).card : ℝ) ≤
            (max (A + A).card (A * A).card : ℝ) := by
          exact_mod_cast max_le_max hBadd hBmul
        have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
        have hB_ge_div : (A.card : ℝ) / 3 ≤ (B.card : ℝ) := by
          have : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hAB_card
          linarith
        have h3_le_Ad : (3 : ℝ) ^ (2 - δ) ≤ (A.card : ℝ) ^ δ :=
          hM₁ A.card (hM_geM1.trans hAM)
        have hpow_B : (A.card : ℝ) ^ (2 - ε) ≤ (B.card : ℝ) ^ (2 - δ) := by
          have h1 : ((A.card : ℝ) / 3) ^ (2 - δ) ≤ (B.card : ℝ) ^ (2 - δ) :=
            Real.rpow_le_rpow (by positivity) hB_ge_div (by linarith)
          have h2 : ((A.card : ℝ) / 3) ^ (2 - δ) =
              (A.card : ℝ) ^ (2 - δ) / (3 : ℝ) ^ (2 - δ) :=
            Real.div_rpow hA_pos.le (by norm_num) (2 - δ)
          have h3 : (A.card : ℝ) ^ (2 - δ) = (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ δ := by
            rw [← Real.rpow_add hA_pos]
            congr 1; dsimp [δ]; ring
          have h4 : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 - δ) / (3 : ℝ) ^ (2 - δ) := by
            rw [h3, mul_div_assoc]
            have hratio : (1 : ℝ) ≤ (A.card : ℝ) ^ δ / (3 : ℝ) ^ (2 - δ) :=
              (one_le_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr h3_le_Ad
            calc (A.card : ℝ) ^ (2 - ε)
                = (A.card : ℝ) ^ (2 - ε) * 1 := (mul_one _).symm
              _ ≤ (A.card : ℝ) ^ (2 - ε) * ((A.card : ℝ) ^ δ / (3 : ℝ) ^ (2 - δ)) :=
                mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hA_pos.le _)
          exact h4.trans (h2 ▸ h1)
        have hC_le1 : C ≤ 1 := min_le_left _ _
        calc C * (A.card : ℝ) ^ (2 - ε)
            ≤ 1 * (A.card : ℝ) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right hC_le1 (Real.rpow_nonneg hA_pos.le _)
          _ = (A.card : ℝ) ^ (2 - ε) := one_mul _
          _ ≤ (B.card : ℝ) ^ (2 - δ) := hpow_B
          _ ≤ (max (B + B).card (B * B).card : ℝ) := hB_bound
          _ ≤ (max (A + A).card (A * A).card : ℝ) := hmax_le

end OMA.R_Erdos52_erdos_52_R4
