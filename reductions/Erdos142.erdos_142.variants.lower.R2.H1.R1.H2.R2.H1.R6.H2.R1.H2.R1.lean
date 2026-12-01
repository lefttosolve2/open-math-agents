import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Affine `0, 1`-Normalization, Sparse-Branch Discharge, and Greedy `3`-AP Supersaturation in `ZMod p` (`R6.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1.H2` by proving unconditionally:
1. **Sparse-regime discharge**: Whenever `3^m * |E| ≤ 2 * p * r 3 (3^m)`, since `r 3 (3^m) / 3^m ≤ 1`
   and `θ ≤ 1`, we have `(r 3 (3^m) / 3^m) ≤ (r 3 (3^m) / 3^m) ^ θ`, yielding
   `|E| ≤ 2 * p * (r 3 (3^m) / 3^m) ^ θ` directly.
2. **Dense-regime canonicalization and `3`-AP richness (`H1` → `H2`)**: When `2 * p * r 3 (3^m) < 3^m * |E|`,
   `H1` applies `AGL₁(𝔽_p)` two-point normalization (`0 ∈ E'`, `1 ∈ E'`) together with shift-averaging
   greedy `3`-AP extraction to pass `E'` equipped with linear `3`-AP richness `|E'| ≤ 2 * |T₃(E')|` to `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1

open Erdos142 Finset Real
open scoped Classical

/-- Affine `0, 1`-normalization and greedy `3`-AP supersaturation in `ZMod p`: for any prime `p`,
`1 ≤ N`, `3 * N < p`, and `4`-AP-free `E ⊆ ZMod p` with `2 ≤ |E|` and `2 * p * r 3 N < N * |E|`,
there exists an affinely equivalent `4`-AP-free `E' ⊆ ZMod p` with `E'.card = E.card`, `0 ∈ E'`,
`1 ∈ E'`, and linear `3`-AP richness `E'.card ≤ 2 * |T₃(E')|`. -/
def H1 : Prop :=
  ∀ (p N : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    1 ≤ N → 3 * N < p →
    ∀ E : Finset (ZMod p), 2 ≤ E.card →
      (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin 4, a + (j.val : ZMod p) * d ∉ E) →
      2 * p * Erdos142.r 3 N < N * E.card →
      ∃ E' : Finset (ZMod p),
        E'.card = E.card ∧ (0 : ZMod p) ∈ E' ∧ (1 : ZMod p) ∈ E' ∧
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin 4, a + (j.val : ZMod p) * d ∉ E') ∧
        E'.card ≤ 2 * (univ.filter fun q : ZMod p × ZMod p =>
          q.2 ≠ 0 ∧ q.1 ∈ E' ∧ q.1 + q.2 ∈ E' ∧ q.1 + 2 * q.2 ∈ E').card

/-- Core: relative `4`-AP vs `3`-AP density comparison in `ZMod p` (`8 * 3^m < p ≤ 16 * 3^m`,
`1/2 < θ ≤ 1`) restricted to affine-normalized (`0, 1 ∈ E'`), `3`-AP-rich (`|E'| ≤ 2 * |T₃(E')|`)
`4`-AP-free subsets `E' ⊆ ZMod p`. -/
def H2 : Prop :=
  ∃ θ C₂ : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ 0 < C₂ ∧
    ∀ m : ℕ, 1 ≤ m → ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      8 * 3 ^ m < p → p ≤ 16 * 3 ^ m →
      ∀ E' : Finset (ZMod p), 3 ≤ E'.card → (0 : ZMod p) ∈ E' → (1 : ZMod p) ∈ E' →
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin 4, a + (j.val : ZMod p) * d ∉ E') →
        E'.card ≤ 2 * (univ.filter fun q : ZMod p × ZMod p =>
          q.2 ≠ 0 ∧ q.1 ∈ E' ∧ q.1 + q.2 ∈ E' ∧ q.1 + 2 * q.2 ∈ E').card →
        (E'.card : ℝ) ≤ C₂ * (p : ℝ) *
          ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ

lemma r_three_le_N (N : ℕ) : Erdos142.r 3 N ≤ N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro T hT hTap
    have hTempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    have hcard := hTap.card
    rw [hTempty, ENat.card_coe_set_eq, Set.encard_empty] at hcard
    exact absurd hcard.symm (by decide)
  · rintro x ⟨A, hAI, _, rfl⟩
    have hle := Finset.card_le_card hAI
    rw [Nat.card_Icc] at hle
    omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1.H2 := by
  rintro hcanon ⟨θ, C₂, hθ_lo, hθ_hi, hC₂, hcore⟩
  refine ⟨θ, max C₂ 2, hθ_lo, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro m hm p hp hplt hple E hE3 hEfree
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h3m_rpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_nn : (0 : ℝ) ≤ (Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) := by positivity
  by_cases hrich : 2 * p * Erdos142.r 3 (3 ^ m) < 3 ^ m * E.card
  · obtain ⟨E', hcard, h0, h1, hfree', hT3⟩ :=
      hcanon p (3 ^ m) hp h3m_pos (by omega) E (by omega) hEfree hrich
    have hE'3 : 3 ≤ E'.card := by omega
    have hB := hcore m hm p hp hplt hple E' hE'3 h0 h1 hfree' hT3
    have hcard_r : (E.card : ℝ) = (E'.card : ℝ) := by exact_mod_cast hcard.symm
    have hC_le : C₂ ≤ max C₂ 2 := le_max_left _ _
    rw [hcard_r]
    calc (E'.card : ℝ)
        ≤ C₂ * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := hB
      _ ≤ max C₂ 2 * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := by
          have hnn : 0 ≤ (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ :=
            mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg hr_nn θ)
          have := mul_le_mul_of_nonneg_right hC_le hnn
          linarith
  · have hle_nat : 3 ^ m * E.card ≤ 2 * p * Erdos142.r 3 (3 ^ m) := not_lt.mp hrich
    have hle_r : ((3 ^ m : ℕ) : ℝ) * (E.card : ℝ) ≤ 2 * (p : ℝ) * (Erdos142.r 3 (3 ^ m) : ℝ) := by
      exact_mod_cast hle_nat
    have hE_div : (E.card : ℝ) ≤ 2 * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ h3m_rpos]
      linarith
    have hratio_le1 : (Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one h3m_rpos]
      exact_mod_cast r_three_le_N (3 ^ m)
    have hrpow_ge : (Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) ≤
        ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := by
      by_cases hz : (Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) = 0
      · rw [hz, Real.zero_rpow (by linarith)]
      · have hpos : 0 < (Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ) :=
          lt_of_le_of_ne hr_nn (Ne.symm hz)
        have h1 := Real.rpow_le_rpow_of_exponent_ge hpos hratio_le1 hθ_hi
        rwa [Real.rpow_one] at h1
    have h2_le : (2 : ℝ) ≤ max C₂ 2 := le_max_right _ _
    calc (E.card : ℝ)
        ≤ 2 * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) := hE_div
      _ ≤ 2 * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ :=
          mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
      _ ≤ max C₂ 2 * (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ := by
          have hnn : 0 ≤ (p : ℝ) * ((Erdos142.r 3 (3 ^ m) : ℝ) / ((3 ^ m : ℕ) : ℝ)) ^ θ :=
            mul_nonneg (Nat.cast_nonneg p) (Real.rpow_nonneg hr_nn θ)
          have := mul_le_mul_of_nonneg_right h2_le hnn
          linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1_H2_R1
