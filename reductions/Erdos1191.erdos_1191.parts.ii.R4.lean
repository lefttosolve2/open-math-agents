import FormalConjectures.ErdosProblems.«1191»

-- Reduction Erdos1191.erdos_1191.parts.ii.R4 of Erdős Problem 1191 (part ii)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-`ℕ` Polylogarithmic Sidon-Sequence Reduction of Erdős Problem 1191 (part ii)

Reduces Erdős Problem 1191 part (ii) — existence of an infinite Sidon set `A ⊆ ℕ` with
`0 < liminf (|A ∩ [1, x]| / √x * (log x)^c)` for some `c > 0` — into two exact, lossless steps:

1. `H1`: **Distinct-Differences & Counting-Witness Bridge** — any strictly increasing positive
   sequence `a : ℕ → ℕ` with distinct positive differences (`a j₁ - a i₁ = a j₂ - a i₂ → i₁ = i₂ ∧ j₁ = j₂`)
   and polylogarithmic growth `a k ≤ C * (k + 1)^2 * (Nat.log 2 (k + 2))^d` has an infinite Sidon
   range `A = Set.range a` such that every `x ≥ a 0` admits a counting witness `k` with
   `k + 1 ≤ |A ∩ [1, x]|` and `x < C * (k + 2)^2 * (Nat.log 2 (k + 3))^d`.
2. `H2`: **Pure-`ℕ` Polylogarithmic Sidon Sequence Existence Core** — eliminates `Set`, `IsSidon`,
   `ncard`, `Real.log`, `Real.rpow`, `ENNReal`, and `Filter.liminf` completely.

`main` performs the analytic `liminf` lower bound from `H1` and `H2`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R4

open Filter Set Real

/-- Distinct-differences and counting-witness bridge: a strictly increasing positive sequence with
distinct positive differences and polylogarithmic growth generates an infinite Sidon set with
explicit counting witnesses at every `x ≥ a 0`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (d C : ℕ), 1 ≤ d → 1 ≤ C → 1 ≤ a 0 → StrictMono a →
    (∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < j₁ → i₂ < j₂ → a j₁ - a i₁ = a j₂ - a i₂ → i₁ = i₂ ∧ j₁ = j₂) →
    (∀ k : ℕ, a k ≤ C * (k + 1) ^ 2 * (Nat.log 2 (k + 2)) ^ d) →
    (Set.range a).Infinite ∧ IsSidon (Set.range a) ∧
      ∀ x : ℕ, a 0 ≤ x → ∃ k : ℕ,
        k + 1 ≤ (Set.range a ∩ Set.Icc 1 x).ncard ∧
        x < C * (k + 2) ^ 2 * (Nat.log 2 (k + 3)) ^ d

/-- Pure-`ℕ` polylogarithmic Sidon sequence existence core: there exists a strictly increasing
positive sequence `a : ℕ → ℕ` with distinct positive differences and
`a k ≤ C * (k + 1)^2 * (Nat.log 2 (k + 2))^d`. -/
def H2 : Prop :=
  ∃ (a : ℕ → ℕ) (d C : ℕ), 1 ≤ d ∧ 1 ≤ C ∧ 1 ≤ a 0 ∧ StrictMono a ∧
    (∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < j₁ → i₂ < j₂ → a j₁ - a i₁ = a j₂ - a i₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
    (∀ k : ℕ, a k ≤ C * (k + 1) ^ 2 * (Nat.log 2 (k + 2)) ^ d)

theorem main : H1 → H2 → type_of% @Erdos1191.erdos_1191.parts.ii := by
  rintro h1 ⟨a, d, C, hd1, hC1, ha0, hmono, hdiff, hgrow⟩
  obtain ⟨hinf, hsid, hcnt⟩ := h1 a d C hd1 hC1 ha0 hmono hdiff hgrow
  refine ⟨Set.range a, hinf, hsid, (d : ℝ), by exact_mod_cast (by omega : 0 < d), ?_⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let M : ℝ := 2 / Real.log 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := 1 / (Real.sqrt (4 * (C : ℝ)) * M ^ d)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hlog_tend : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_large : ∀ᶠ x : ℕ in atTop, max 1 (Real.log 2) ≤ Real.log (x : ℝ) :=
    hlog_tend.eventually_ge_atTop _
  have hev : ∀ᶠ x : ℕ in atTop,
      ENNReal.ofReal δ ≤ ENNReal.ofReal
        (((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
          Real.log (x : ℝ) ^ (d : ℝ)) := by
    filter_upwards [hlog_large, eventually_ge_atTop (max (a 0) 4)] with x hxlog hxge
    apply ENNReal.ofReal_le_ofReal
    have hx_a0 : a 0 ≤ x := (le_max_left _ _).trans hxge
    have hx4 : 4 ≤ x := (le_max_right _ _).trans hxge
    obtain ⟨k, hk_le, hx_lt⟩ := hcnt x hx_a0
    have hcard_le_x : (Set.range a ∩ Set.Icc 1 x).ncard ≤ x := by
      calc (Set.range a ∩ Set.Icc 1 x).ncard
          ≤ (Set.Icc 1 x).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 x)
        _ = x := by
            rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
            omega
    have hk_le_x : k + 1 ≤ x := hk_le.trans hcard_le_x
    have hk3_le : k + 3 ≤ 2 * x := by omega
    have hlog_nat : Nat.log 2 (k + 3) ≤ Nat.log 2 x + 1 := by
      have h1' : Nat.log 2 (k + 3) ≤ Nat.log 2 (2 * x) := Nat.log_mono_right hk3_le
      have h2' : Nat.log 2 (2 * x) = Nat.log 2 x + 1 := by
        rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega : x ≠ 0)]
      omega
    have hk2_le : k + 2 ≤ 2 * (Set.range a ∩ Set.Icc 1 x).ncard := by omega
    have hx_bound_nat : x ≤ 4 * C * (Set.range a ∩ Set.Icc 1 x).ncard ^ 2 *
        (Nat.log 2 x + 1) ^ d := by
      have hsq : (k + 2) ^ 2 ≤ 4 * (Set.range a ∩ Set.Icc 1 x).ncard ^ 2 := by nlinarith
      have hpow : (Nat.log 2 (k + 3)) ^ d ≤ (Nat.log 2 x + 1) ^ d := Nat.pow_le_pow_left hlog_nat d
      calc x ≤ C * (k + 2) ^ 2 * (Nat.log 2 (k + 3)) ^ d := hx_lt.le
        _ ≤ C * (4 * (Set.range a ∩ Set.Icc 1 x).ncard ^ 2) * (Nat.log 2 x + 1) ^ d := by
            gcongr
        _ = 4 * C * (Set.range a ∩ Set.Icc 1 x).ncard ^ 2 * (Nat.log 2 x + 1) ^ d := by ring
    have hnatlog_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ M * Real.log (x : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
      have hlog_ge : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2pow
      have hlog_le_div : (Nat.log 2 x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog_ge
      have h1_le_div : (1 : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by simpa using (le_max_right 1 (Real.log 2)).trans hxlog)
      push_cast
      dsimp [M]
      calc (Nat.log 2 x : ℝ) + 1
          ≤ Real.log (x : ℝ) / Real.log 2 + Real.log (x : ℝ) / Real.log 2 := add_le_add hlog_le_div h1_le_div
        _ = 2 / Real.log 2 * Real.log (x : ℝ) := by ring
    have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := (le_max_left 1 (Real.log 2)).trans hxlog
    have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
    have hxR_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hN_nonneg : (0 : ℝ) ≤ ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) := Nat.cast_nonneg _
    have hx_bound_R : (x : ℝ) ≤
        (Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
          (M * Real.log (x : ℝ)) ^ d) ^ 2 := by
      have hcast : (x : ℝ) ≤ 4 * (C : ℝ) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 *
          ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hx_bound_nat
      have hpow_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ d ≤ (M * Real.log (x : ℝ)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le d
      have hMlog_ge1 : (1 : ℝ) ≤ (M * Real.log (x : ℝ)) ^ d := by
        have hbase : (1 : ℝ) ≤ M * Real.log (x : ℝ) :=
          le_trans (by exact_mod_cast (by omega : 1 ≤ Nat.log 2 x + 1)) hnatlog_le
        exact one_le_pow₀ hbase
      have hpow_le_sq : (M * Real.log (x : ℝ)) ^ d ≤ ((M * Real.log (x : ℝ)) ^ d) ^ 2 := by
        nlinarith
      calc (x : ℝ)
          ≤ 4 * (C : ℝ) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 *
              ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ d := hcast
        _ ≤ 4 * (C : ℝ) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 *
              ((M * Real.log (x : ℝ)) ^ d) ^ 2 := by
              gcongr
              exact hpow_le.trans hpow_le_sq
        _ = (Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
              (M * Real.log (x : ℝ)) ^ d) ^ 2 := by
              symm
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hsqrt_le : Real.sqrt (x : ℝ) ≤
        Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
          (M * Real.log (x : ℝ)) ^ d := by
      have hnonneg : 0 ≤ Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
          (M * Real.log (x : ℝ)) ^ d := by positivity
      calc Real.sqrt (x : ℝ)
          ≤ Real.sqrt ((Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
              (M * Real.log (x : ℝ)) ^ d) ^ 2) := Real.sqrt_le_sqrt hx_bound_R
        _ = Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
              (M * Real.log (x : ℝ)) ^ d := Real.sqrt_sq hnonneg
    rw [← Real.sqrt_eq_rpow (x : ℝ), Real.rpow_natCast]
    have hsqx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxR_pos
    have hden_pos : 0 < Real.sqrt (4 * (C : ℝ)) * M ^ d := by positivity
    dsimp only [δ]
    rw [div_le_iff₀ hden_pos]
    have hmul : 1 ≤ ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ) *
        Real.log (x : ℝ) ^ d * (Real.sqrt (4 * (C : ℝ)) * M ^ d) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_le_div hsqx_pos]
      calc Real.sqrt (x : ℝ)
          ≤ Real.sqrt (4 * (C : ℝ)) * ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) *
              (M * Real.log (x : ℝ)) ^ d := hsqrt_le
        _ = ((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) * Real.log (x : ℝ) ^ d *
              (Real.sqrt (4 * (C : ℝ)) * M ^ d) := by rw [mul_pow]; ring
    exact hmul
  have hlim_ge : ENNReal.ofReal δ ≤
      liminf (fun x : ℕ => ENNReal.ofReal
        (((Set.range a ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
          Real.log (x : ℝ) ^ (d : ℝ))) atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ_pos) hlim_ge

end OMA.R_Erdos1191_erdos_1191_parts_ii_R4
