import OMAStatements.S_mo_94143
import Mathlib

private lemma OMA.prod_formula (k : ℕ) :
    (∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero =>
      norm_num
  | succ k ih =>
      have hrec : (∏ l ∈ Finset.Icc 1 (k + 1),
          (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) =
          (∏ l ∈ Finset.Icc 1 k,
          (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) *
          (1 - (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (1 : ℕ)) := by
        exact Finset.prod_Icc_succ_top (by omega) _
      rw [hrec, ih]
      have hfact : (k + 1) * ((k + 1) + 1) =
          k * (k + 1) + 2 * (k + 1) := by ring
      have hexp : (k + 1) * ((k + 1) + 1) / 2 =
          k * (k + 1) / 2 + (k + 1) := by
        rw [hfact]
        omega
      calc
        ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) *
            (1 - (1 - ((2 : ℝ)⁻¹) ^ (k + 1)) ^ (1 : ℕ)) =
            ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) *
              ((2 : ℝ)⁻¹) ^ (k + 1) := by ring
        _ = ((2 : ℝ)⁻¹) ^ ((k + 1) * ((k + 1) + 1) / 2) := by
            rw [← pow_add, hexp]

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  constructor
  · exact OMA.prod_formula
  · have hseries : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hbound : ∀ k : ℕ, k ≤ k * (k + 1) / 2 := by
      intro k
      cases k with
      | zero => norm_num
      | succ k =>
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
          have h : (k + 1) * 2 ≤ (k + 1) * ((k + 1) + 1) := by
            nlinarith
          simpa using h
    have hseries2 : Summable
        (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) := by
      apply Summable.of_nonneg_of_le
        (fun k => pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) _)
        (fun k => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hbound k)) hseries
    simpa only [OMA.prod_formula] using hseries2
