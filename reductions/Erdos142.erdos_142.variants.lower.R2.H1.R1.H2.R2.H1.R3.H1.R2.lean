import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib

/-! Reduce the first-crossing density comparison to an extremizer incidence bound
and the published sparse-set extraction inequality. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2

open Erdos142 Finset Real

/-- A first-crossing extremizer with controlled ordered midpoint incidences. -/
def H1 : Prop :=
  ∃ threshold : ℕ, ∀ m n : ℕ, threshold ≤ m → 0 < n → 2 ^ m * r 3 n = n →
    (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ A.Nonempty ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ A.card = r 4 n ∧
      (max 2 ((((A ×ˢ A).filter (fun (u, v) =>
        ∃ w ∈ A, u + v = 2 * w)).card : ℝ) / A.card)) ≤
        (2 : ℝ) ^ ((m : ℝ) ^ 2 / 128)

/-- A consequence of Proposition 6.7 of Pohoata and Roche-Newton,
Four-term progression free sets with three-term progressions in all large subsets.
The logarithmic gain is discarded and the small incidence range is absorbed in c. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℕ), A.Nonempty → ∃ B ⊆ A,
    (B : Set ℕ).IsAPOfLengthFree 3 ∧
    c * (A.card : ℝ) /
      (2 : ℝ) ^ (2 * sqrt (2 * logb 2 (max 2 ((((A ×ˢ A).filter
        (fun (u, v) => ∃ w ∈ A, u + v = 2 * w)).card : ℝ) / A.card)))) ≤ B.card

lemma dyadic_power (m : ℕ) :
    ((1 : ℝ) / 2 ^ m) ^ (3 / 4 : ℝ) = ((2 : ℝ) ^ ((m : ℝ) * (3 / 4)))⁻¹ := by
  rw [one_div, ← Real.rpow_neg_eq_inv_rpow, Real.rpow_neg (by positivity)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

lemma incidence_power_bound {m : ℕ} {q : ℝ}
    (hq : 0 < q) (h : q ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 128)) :
    (2 : ℝ) ^ (2 * sqrt (2 * logb 2 q)) ≤ (2 : ℝ) ^ ((m : ℝ) / 4) := by
  have hl := (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hq).2 h
  have hs : sqrt (2 * logb 2 q) ≤ (m : ℝ) / 8 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by positivity, by nlinarith only [hl]⟩
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hs])

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  rintro ⟨threshold, incidence⟩ ⟨c, hc, extract⟩
  let C : ℝ := max ((2 : ℝ) ^ ((threshold : ℝ) * (3 / 4))) c⁻¹
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (2 : ℝ) ^ ((threshold : ℝ) * (3 / 4))) (le_max_left _ _)
  refine ⟨3 / 4, C, by norm_num, hC, ?_⟩
  intro m n hn he hprev
  by_cases hm : threshold ≤ m
  · obtain ⟨A, hA, hne, _, hcard, hinc⟩ := incidence m n hm hn he hprev
    obtain ⟨B, hBA, hfree, hB⟩ := extract A hne
    have hle := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
      (hBA.trans hA) hfree
    have hle' : (B.card : ℝ) ≤ r 3 n := by exact_mod_cast hle
    have hp := incidence_power_bound (by positivity) hinc
    have hmul : c * (r 4 n : ℝ) ≤ (r 3 n : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 4) := by
      rw [← hcard]
      calc
        _ ≤ _ := (div_le_iff₀ (by positivity)).1 (hB.trans hle')
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    have he' : (2 : ℝ) ^ m * (r 3 n : ℝ) = n := by exact_mod_cast he
    have hmix : (r 3 n : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 4) =
        n * ((2 : ℝ) ^ ((m : ℝ) * (3 / 4)))⁻¹ := by
      have hpowers : (2 : ℝ) ^ ((m : ℝ) / 4) * (2 : ℝ) ^ ((m : ℝ) * (3 / 4)) =
          (2 : ℝ) ^ m := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
        congr 1
        ring
      rw [← div_eq_mul_inv, eq_div_iff (by positivity : (2 : ℝ) ^ ((m : ℝ) * (3 / 4)) ≠ 0)]
      rw [mul_assoc, hpowers, mul_comm, he']
    rw [dyadic_power]
    calc
      (r 4 n : ℝ) = c⁻¹ * (c * (r 4 n : ℝ)) := by field_simp
      _ ≤ c⁻¹ * (n * ((2 : ℝ) ^ ((m : ℝ) * (3 / 4)))⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmul.trans_eq hmix
      _ ≤ C * n * ((2 : ℝ) ^ ((m : ℝ) * (3 / 4)))⁻¹ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hNnat : r 4 n ≤ n := by
      change Set.IsAPOfLengthFree.maxCard 4 n ≤ n
      unfold Set.IsAPOfLengthFree.maxCard
      apply csSup_le'
      rintro _ ⟨S, hS, _, rfl⟩
      exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 n)
    have hN : (r 4 n : ℝ) ≤ n := by exact_mod_cast hNnat
    have hm' : (m : ℝ) ≤ threshold := by exact_mod_cast (show m ≤ threshold by omega)
    have hpow : (2 : ℝ) ^ ((m : ℝ) * (3 / 4)) ≤ C :=
      (rpow_le_rpow_of_exponent_le (by norm_num)
        (show (m : ℝ) * (3 / 4) ≤ (threshold : ℝ) * (3 / 4) by linarith)).trans (le_max_left _ _)
    rw [dyadic_power, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ ≤ (n : ℝ) * C := mul_le_mul hN hpow (by positivity) (by positivity)
      _ = C * n := mul_comm _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2
