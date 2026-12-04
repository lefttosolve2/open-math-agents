import FormalConjectures.ErdosProblems.«713»
import Mathlib

/-!
# Forest elimination and dyadic-ratio reduction for Erdős Problem 713 (ii)

Reduces the Erdős–Simonovits rational-exponents conjecture
(`ex(n, G) ~ c * n^α` for bipartite `G` with `≥ 2` edges implies `α ∈ ℚ`)
to cyclic bipartite graphs with superlinear exponent `α ∈ (1, 2)` and explicit
dyadic scaling limit `ex(2n, G) / ex(n, G) → 2^α`:
- `H1`: Classical forest extremal linear bound — every acyclic graph `G` on `q`
  vertices satisfies `extremalNumber n G ≤ q * n` for all `n` (provable via
  minimum-degree peeling and greedy leaf embedding).
- `H2`: Open cyclic superlinear rationality core — for every bipartite graph `G`
  containing a cycle (`¬ G.IsAcyclic`) with `ex(n, G) ~ c * n^α`, `α ∈ (1, 2)`,
  and `ex(2n, G) / ex(n, G) → 2^α`, the exponent `α` is rational.

Inside `main`:
1. If `α = 1`, then `α = ((1 : ℚ) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)` immediately.
2. If `α ∈ (1, 2)` and `G` is acyclic, then `H1` gives `ex(n, G) ≤ q * n`,
   contradicting `ex(n, G) ~ c * n^α` with `c > 0` and `1 < α`.
3. For cyclic `G` and `α ∈ (1, 2)`, the asymptotic equivalence `ex(n, G) ~ c * n^α`
   implies `ex(2n, G) / ex(n, G) → 2^α`, feeding directly into `H2`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R4

open Filter Asymptotics SimpleGraph
open scoped Classical Topology

/-- Classical forest extremal linear bound: every acyclic graph on `q` vertices
has `extremalNumber n G ≤ q * n` for all `n`. -/
def H1 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsAcyclic → ∀ n : ℕ, extremalNumber n G ≤ q * n

/-- Open cyclic superlinear rationality core with dyadic ratio limit `2^α`. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → ¬ G.IsAcyclic →
    ∀ α c : ℝ, α ∈ Set.Ioo 1 2 → 0 < c →
      (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop] (fun n : ℕ => c * (n : ℝ) ^ α) →
      Tendsto (fun n : ℕ => (extremalNumber (2 * n) G : ℝ) / (extremalNumber n G : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ α)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → type_of% @Erdos713.erdos_713.parts.ii := by
  intro h1 h2 q G hbip _hedges α c hα hc hequiv
  by_cases hα1 : α = 1
  · exact ⟨1, by simp [hα1]⟩
  · have hα_ioo : α ∈ Set.Ioo 1 2 := ⟨lt_of_le_of_ne hα.1 (Ne.symm hα1), hα.2⟩
    have hnot_acyc : ¬ G.IsAcyclic := by
      intro hacyc
      have hratio : Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (c * (n : ℝ) ^ α))
          atTop (𝓝 1) := by
        rw [Asymptotics.isEquivalent_iff_tendsto_one] at hequiv
        · exact hequiv
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          exact (mul_pos hc (Real.rpow_pos_of_pos hn_pos α)).ne'
      have hzero : Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (c * (n : ℝ) ^ α))
          atTop (𝓝 0) := by
        have hdom : Tendsto (fun n : ℕ => ((q : ℝ) / c) * ((n : ℝ) ^ (α - 1))⁻¹) atTop (𝓝 0) := by
          have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop atTop :=
            (tendsto_rpow_atTop (by linarith [hα_ioo.1])).comp tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds (x := (q : ℝ) / c)).mul (tendsto_inv_atTop_zero.comp hpow)
        refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hdom
        · exact div_nonneg (Nat.cast_nonneg _)
            (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have hle_R : (extremalNumber n G : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
            exact_mod_cast h1 q G hacyc n
          have hrpow_split : (n : ℝ) ^ α = (n : ℝ) * (n : ℝ) ^ (α - 1) := by
            conv_lhs => rw [show α = 1 + (α - 1) by ring]
            rw [Real.rpow_add hn_pos, Real.rpow_one]
          have hden_pos : 0 < c * (n : ℝ) ^ α := mul_pos hc (Real.rpow_pos_of_pos hn_pos α)
          calc (extremalNumber n G : ℝ) / (c * (n : ℝ) ^ α)
              ≤ ((q : ℝ) * (n : ℝ)) / (c * (n : ℝ) ^ α) :=
                div_le_div_of_nonneg_right hle_R hden_pos.le
            _ = ((q : ℝ) / c) * ((n : ℝ) ^ (α - 1))⁻¹ := by
                rw [hrpow_split]
                have h1' : (n : ℝ) ≠ 0 := hn_pos.ne'
                have h2' : (n : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
                field_simp [hc.ne', h1', h2']
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hratio hzero
      norm_num at h10
    have hdyadic : Tendsto (fun n : ℕ => (extremalNumber (2 * n) G : ℝ) / (extremalNumber n G : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ α)) := by
      have hratio : Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / (c * (n : ℝ) ^ α))
          atTop (𝓝 1) := by
        rw [Asymptotics.isEquivalent_iff_tendsto_one] at hequiv
        · exact hequiv
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          exact (mul_pos hc (Real.rpow_pos_of_pos hn_pos α)).ne'
      have h2n_tend : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
      have hratio2 : Tendsto (fun n : ℕ => (extremalNumber (2 * n) G : ℝ) / (c * ((2 * n : ℕ) : ℝ) ^ α))
          atTop (𝓝 1) := hratio.comp h2n_tend
      have hquot : Tendsto (fun n : ℕ =>
          ((extremalNumber (2 * n) G : ℝ) / (c * ((2 * n : ℕ) : ℝ) ^ α)) /
          ((extremalNumber n G : ℝ) / (c * (n : ℝ) ^ α)) * (2 : ℝ) ^ α)
          atTop (𝓝 ((1 / 1) * (2 : ℝ) ^ α)) :=
        (hratio2.div hratio one_ne_zero).mul tendsto_const_nhds
      rw [div_one, one_mul] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_ge_atTop 1,
        hratio.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hpos_rat
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hden_pos : 0 < c * (n : ℝ) ^ α := mul_pos hc (Real.rpow_pos_of_pos hn_pos α)
      have hex_pos : (0 : ℝ) < (extremalNumber n G : ℝ) := by
        have := (div_pos_iff_of_pos_right hden_pos).mp hpos_rat
        exact this
      have h2pow : ((2 * n : ℕ) : ℝ) ^ α = (2 : ℝ) ^ α * (n : ℝ) ^ α := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hn_pos.le]
      rw [h2pow]
      have h2a_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
      have hna_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      field_simp [hc.ne', h2a_ne, hna_ne, hex_pos.ne']
    exact h2 q G hbip hnot_acyc α c hα_ioo hc hequiv hdyadic

end OMA.R_Erdos713_erdos_713_parts_ii_R4
