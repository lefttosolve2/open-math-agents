import FormalConjectures.ErdosProblems.«1191»
import Mathlib

/-!
# Pure-`ℕ` Sidon sequence gap reduction for Erdős Problem 1191 (i)

Reduces Erdős Problem 1191 (i) (`liminf |A ∩ [1, x]| / √x * √(log x) = 0` for every
infinite Sidon set `A ⊆ ℕ`) to a pure-`ℕ` sequence gap inequality with no `ENNReal`,
`liminf`, `Real.log`, `Real.rpow`, `Set.ncard`, or `IsSidon`:
- `H1`: Positive enumeration bridge — every infinite Sidon set `A ⊆ ℕ` admits a strictly
  increasing positive sequence `a : ℕ → ℕ` (`1 ≤ a 0`) with distinct positive differences
  such that for every `m ≥ 1`, `(A ∩ Set.Icc 1 (a m - 1)).ncard ≤ m`. (Provable.)
- `H2`: Open pure-`ℕ` Sidon sequence gap core — every strictly increasing positive sequence
  `a : ℕ → ℕ` with distinct positive differences satisfies that for all `D, N₀ : ℕ`,
  there exists `m ≥ N₀` with `D * m ^ 2 * (Nat.log 2 (a m) + 1) ≤ a m`.

Inside `main`, evaluating at `x = a m - 1` (for `m ≥ max N₀ 2`) yields `x ≥ a m / 2`,
`log x ≤ (Nat.log 2 (a m) + 1) * log 2`, and `(|A ∩ [1, x]| / √x * √(log x))² ≤ 2 / D`,
forcing the `ENNReal` liminf to be `≤ ENNReal.ofReal (√(2 / D))` for every `D ≥ 1`, hence `0`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R4

open Filter Real Set
open scoped ENNReal

/-- Positive enumeration bridge for infinite Sidon sets (provable). -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → IsSidon A →
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 ≤ a 0 ∧
      (∀ i j i' j' : ℕ, i < j → i' < j' → a j - a i = a j' - a i' → i = i' ∧ j = j') ∧
      ∀ m : ℕ, 1 ≤ m → (A ∩ Set.Icc 1 (a m - 1)).ncard ≤ m

/-- Open pure-`ℕ` Sidon sequence gap core: every strictly increasing positive sequence with
distinct positive differences satisfies `D * m² * (⌊log₂(a m)⌋ + 1) ≤ a m` infinitely often. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → 1 ≤ a 0 →
    (∀ i j i' j' : ℕ, i < j → i' < j' → a j - a i = a j' - a i' → i = i' ∧ j = j') →
    ∀ D N₀ : ℕ, 1 ≤ D → ∃ m : ℕ, N₀ ≤ m ∧ D * m ^ 2 * (Nat.log 2 (a m) + 1) ≤ a m

theorem main : H1 → H2 → type_of% @Erdos1191.erdos_1191.parts.i := by
  intro h1 h2 A hAinf hAsid
  obtain ⟨a, ha_mono, ha0, hdiff, hcnt⟩ := h1 A hAinf hAsid
  let f : ℕ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ))
  have hle_eps : ∀ ε : ℝ, 0 < ε → liminf f atTop ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨D, hD⟩ := exists_nat_gt (2 / ε ^ 2)
    have hD1 : 1 ≤ D := by
      have hpos : (0 : ℝ) < (D : ℝ) := lt_trans (by positivity) hD
      exact_mod_cast (by exact_mod_cast hpos : (0 : ℕ) < D)
    have hfreq : ∃ᶠ x : ℕ in atTop, f x ≤ ENNReal.ofReal ε := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨m, hm_ge, hgap⟩ := h2 a ha_mono ha0 hdiff D (max N₀ 2) hD1
      have hm_N0 : N₀ ≤ m := (le_max_left N₀ 2).trans hm_ge
      have hm_2 : 2 ≤ m := (le_max_right N₀ 2).trans hm_ge
      have ham_ge : m + 1 ≤ a m := by
        have hstep : ∀ k : ℕ, k + 1 ≤ a k := by
          intro k
          induction k with
          | zero => exact ha0
          | succ k ih =>
            have hlt : a k < a (k + 1) := ha_mono (Nat.lt_succ_self k)
            omega
        exact hstep m
      let x : ℕ := a m - 1
      have hx_ge_N0 : N₀ ≤ x := by dsimp [x]; omega
      have hx_ge2 : 2 ≤ x := by dsimp [x]; omega
      have h2x_ge : a m ≤ 2 * x := by dsimp [x]; omega
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlogx_nonneg : 0 ≤ Real.log (x : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      have hlog_bound : Real.log (x : ℝ) ≤ ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) := by
        have hlt_pow : a m < 2 ^ (Nat.log 2 (a m) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a m)
        have hx_le_pow : (x : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (a m) + 1) := by
          have : x ≤ 2 ^ (Nat.log 2 (a m) + 1) := by dsimp [x]; omega
          exact_mod_cast this
        have hlog_le : Real.log (x : ℝ) ≤ ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) * Real.log 2 := by
          calc Real.log (x : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (a m) + 1)) :=
                Real.log_le_log hx_pos hx_le_pow
            _ = ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
            _ = 1 := Real.log_exp 1
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (a m) + 1)]
      have hval_sq : (((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
          Real.log x ^ (1 / 2 : ℝ)) ^ 2 ≤ ε ^ 2 := by
        have hcnt_R : ((A ∩ Set.Icc 1 x).ncard : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hcnt m (by omega)
        have hrpow_sq : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
          intro y hy
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy]
          norm_num
        have hsq_eq :
            (((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ)) ^ 2 =
            ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) / (x : ℝ) := by
          rw [mul_pow, div_pow, hrpow_sq (x : ℝ) hx_pos.le, hrpow_sq (Real.log (x : ℝ)) hlogx_nonneg]
          ring
        rw [hsq_eq, div_le_iff₀ hx_pos]
        have hgap_R : (D : ℝ) * (m : ℝ) ^ 2 * ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) ≤ (a m : ℝ) := by
          exact_mod_cast hgap
        have h2x_R : (a m : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2x_ge
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        have h2_lt : 2 < (D : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hD
        have hcnt_sq : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (A ∩ Set.Icc 1 x).ncard]
        have hnum_le : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) ≤
            (m : ℝ) ^ 2 * ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) := by
          calc ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ)
              ≤ (m : ℝ) ^ 2 * Real.log (x : ℝ) := mul_le_mul_of_nonneg_right hcnt_sq hlogx_nonneg
            _ ≤ (m : ℝ) ^ 2 * ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_bound (sq_nonneg _)
        have hmulD : (D : ℝ) * (((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ)) ≤
            (D : ℝ) * (ε ^ 2 * (x : ℝ)) := by
          calc (D : ℝ) * (((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ))
              ≤ (D : ℝ) * ((m : ℝ) ^ 2 * ((Nat.log 2 (a m) + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hnum_le hD_pos.le
            _ = (D : ℝ) * (m : ℝ) ^ 2 * ((Nat.log 2 (a m) + 1 : ℕ) : ℝ) := by ring
            _ ≤ (a m : ℝ) := hgap_R
            _ ≤ 2 * (x : ℝ) := h2x_R
            _ ≤ ((D : ℝ) * ε ^ 2) * (x : ℝ) := mul_le_mul_of_nonneg_right h2_lt.le hx_pos.le
            _ = (D : ℝ) * (ε ^ 2 * (x : ℝ)) := by ring
        exact le_of_mul_le_mul_left hmulD hD_pos
      have hval_le : ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
          Real.log x ^ (1 / 2 : ℝ) ≤ ε := by
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (A ∩ Set.Icc 1 x).ncard)
          (Real.rpow_nonneg hx_pos.le (1 / 2 : ℝ)), Real.rpow_nonneg hlogx_nonneg (1 / 2 : ℝ)]
      exact ⟨x, hx_ge_N0, ENNReal.ofReal_le_ofReal hval_le⟩
    exact Filter.liminf_le_of_frequently_le' hfreq
  apply le_antisymm _ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  simp only [bot_eq_zero, zero_add]
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  simpa [f, ENNReal.ofReal_coe_nnreal] using hle_eps (δ : ℝ) hδ_pos

end OMA.R_Erdos1191_erdos_1191_parts_i_R4
