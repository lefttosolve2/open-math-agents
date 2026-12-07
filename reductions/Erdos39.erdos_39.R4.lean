import FormalConjectures.ErdosProblems.«39»
import Mathlib

/-!
# Sequence-growth and distinct-differences reduction for Erdős Problem 39

Reduces Erdős Problem 39 (existence of an infinite Sidon set `A ⊆ ℕ` with
`|A ∩ [1, N]| ≫_ε N^(1/2 - ε)` for all `ε > 0`) to a direct sequence-growth problem:
- `H1`: Equivalence bridge — any strictly increasing sequence `a : ℕ → ℕ` with
  `1 ≤ a 0` and distinct positive differences (`i < j`, `i' < j'`, `a j - a i = a j' - a i'`
  implies `i = i' ∧ j = j'`) generates an infinite Sidon set `A = Set.range a` whose
  counting function satisfies `k + 1 ≤ ((Set.Icc 1 N) ∩ A).ncard` whenever `a k ≤ N`.
  (Provable.)
- `H2`: Open sequence-growth core — existence of a strictly increasing sequence
  `a : ℕ → ℕ` with `1 ≤ a 0`, distinct positive differences, and polynomial growth
  `a k ≤ C * k^(2 + δ)` for every `δ > 0`.

Inside `main`, given `ε > 0`, the case `1 / 2 ≤ ε` is trivial once `N ≥ a 0`, while for
`0 < ε < 1 / 2` setting `δ = 4 * ε` gives `(1 / 2 - ε) * (2 + δ) = 1 - 4 * ε² ≤ 1`,
inverting `a k ≤ C * k^(2 + δ)` into `N^(1 / 2 - ε) = O(|[1, N] ∩ A|)`.
-/

namespace OMA.R_Erdos39_erdos_39_R4

open Filter Set Asymptotics

/-- Bridge from strictly increasing sequences with distinct positive differences to
infinite Sidon sets and counting-function lower bounds. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → 1 ≤ a 0 →
    (∀ i j i' j' : ℕ, i < j → i' < j' → a j - a i = a j' - a i' → i = i' ∧ j = j') →
    (Set.range a).Infinite ∧ IsSidon (Set.range a) ∧
    ∀ k N : ℕ, a k ≤ N → k + 1 ≤ ((Set.Icc 1 N) ∩ Set.range a).ncard

/-- Open sequence-growth core: a strictly increasing positive sequence with distinct
positive differences and growth `a k = O_δ(k^(2 + δ))` for every `δ > 0`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ 1 ≤ a 0 ∧
    (∀ i j i' j' : ℕ, i < j → i' < j' → a j - a i = a j' - a i' → i = i' ∧ j = j') ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → (a k : ℝ) ≤ C * (k : ℝ) ^ (2 + δ)

theorem main : H1 → H2 → type_of% @Erdos39.erdos_39 := by
  intro h1 h2
  obtain ⟨a, ha_mono, ha0, hdiff, hgrowth⟩ := h2
  obtain ⟨hinf, hsid, hcount⟩ := h1 a ha_mono ha0 hdiff
  refine ⟨Set.range a, hinf, hsid, fun ε hε => ?_⟩
  rw [Asymptotics.isBigO_iff]
  by_cases hbig : (1 : ℝ) / 2 ≤ ε
  · refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (max (a 0) 1)] with N hN
    have hNa0 : a 0 ≤ N := (le_max_left _ _).trans hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right (a 0) 1).trans hN
    have hc1 : (1 : ℝ) ≤ (((Set.Icc 1 N) ∩ Set.range a).ncard : ℝ) := by
      exact_mod_cast hcount 0 N hNa0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    calc (N : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = 1 := Real.rpow_zero _
      _ ≤ (((Set.Icc 1 N) ∩ Set.range a).ncard : ℝ) := hc1
  · push Not at hbig
    let δ : ℝ := 4 * ε
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨C, hC, hCbound⟩ := hgrowth δ hδ
    have h2d_pos : (0 : ℝ) < 2 + δ := by linarith
    have hexp_le : (1 : ℝ) / 2 - ε ≤ 1 / (2 + δ) := by
      rw [le_div_iff₀ h2d_pos]
      dsimp [δ]
      nlinarith
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt C
    refine ⟨C ^ (1 / (2 + δ)), ?_⟩
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with N hN
    have hNM0 : M₀ ≤ N := (le_max_left _ _).trans hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right M₀ 1).trans hN
    have hC_lt_N : C < (N : ℝ) := hM₀.trans_le (by exact_mod_cast hNM0)
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / C := (one_le_div hC).mpr hC_lt_N.le
    let x : ℝ := ((N : ℝ) / C) ^ (1 / (2 + δ))
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow hratio_ge1 (by positivity)
    let k : ℕ := ⌊x⌋₊
    have hk_ge1 : 1 ≤ k := Nat.le_floor (by simpa using hx_ge1)
    have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_k1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hak_le_N : a k ≤ N := by
      have h1' : (a k : ℝ) ≤ C * (k : ℝ) ^ (2 + δ) := hCbound k hk_ge1
      have h2' : (k : ℝ) ^ (2 + δ) ≤ x ^ (2 + δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le_x h2d_pos.le
      have h3' : x ^ (2 + δ) = (N : ℝ) / C := by
        dsimp only [x]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2d_pos.ne', Real.rpow_one]
      have h4' : (a k : ℝ) ≤ (N : ℝ) := by
        calc (a k : ℝ) ≤ C * (k : ℝ) ^ (2 + δ) := h1'
          _ ≤ C * x ^ (2 + δ) := mul_le_mul_of_nonneg_left h2' hC.le
          _ = C * ((N : ℝ) / C) := by rw [h3']
          _ = (N : ℝ) := mul_div_cancel₀ _ hC.ne'
      exact_mod_cast h4'
    have hcnt : ((k : ℝ) + 1) ≤ (((Set.Icc 1 N) ∩ Set.range a).ncard : ℝ) := by
      exact_mod_cast hcount k N hak_le_N
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (N : ℝ) ^ ((1 : ℝ) / 2 - ε)
        ≤ (N : ℝ) ^ (1 / (2 + δ)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
      _ = C ^ (1 / (2 + δ)) * x := by
          dsimp only [x]
          rw [Real.div_rpow (by linarith) hC.le,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hC _).ne']
      _ ≤ C ^ (1 / (2 + δ)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hx_lt_k1.le (Real.rpow_nonneg hC.le _)
      _ ≤ C ^ (1 / (2 + δ)) * (((Set.Icc 1 N) ∩ Set.range a).ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hcnt (Real.rpow_nonneg hC.le _)

end OMA.R_Erdos39_erdos_39_R4
