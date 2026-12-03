import OMAStatements.S_arxiv_2006_13083
import Mathlib
open Polynomial in
theorem hq2aux_2006_coeff (g : ℤ[X]) (n j : ℕ) :
    ((X * g + 1) ^ n).coeff j = ∑ i ∈ Finset.range (j + 1), (n.choose i : ℤ) * (g ^ i).coeff (j - i) := by
  rw [add_pow, finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, coeff_mul_natCast, coeff_X_pow_mul']
  have h1 : ∑ x ∈ Finset.range (n + 1), (if x ≤ j then (g ^ x).coeff (j - x) else 0) * (n.choose x : ℤ) =
      ∑ x ∈ Finset.range (n + j + 1), (if x ≤ j then (g ^ x).coeff (j - x) else 0) * (n.choose x : ℤ) := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro x _ hx
    simp only [Finset.mem_range, not_lt] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h2 : ∑ i ∈ Finset.range (j + 1), (n.choose i : ℤ) * (g ^ i).coeff (j - i) =
      ∑ x ∈ Finset.range (n + j + 1), (if x ≤ j then (g ^ x).coeff (j - x) else 0) * (n.choose x : ℤ) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : j + 1 ≤ n + j + 1))]
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [Finset.mem_range] at hx
      rw [if_pos (by omega)]; ring
    · intro x _ hx
      simp only [Finset.mem_range, not_lt] at hx
      rw [if_neg (by omega)]; simp
  rw [h1, h2]

open Polynomial OMA.S_arxiv_2006_13083 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  rcases lt_or_ge j 0 with hj | hj
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, not_le.2 hj]
  obtain ⟨jn, rfl⟩ : ∃ jn : ℕ, j = (jn : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
  have hic : ∀ n, integerCoeff (f ^ n) (jn : ℤ) = (f ^ n).coeff jn := by
    intro n; simp [integerCoeff]
  rcases hf with h0 | h1
  · obtain ⟨g, rfl⟩ := X_dvd_iff.2 h0
    refine ⟨0, jn + 1, fun n hn => ?_⟩
    rw [hic, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · have h0 : (f - 1).coeff 0 = 0 := by simp [h1]
    obtain ⟨g, hg⟩ := X_dvd_iff.2 h0
    have hfg : f = X * g + 1 := by rw [← hg]; ring
    refine ⟨∑ i ∈ Finset.range (jn + 1),
      Polynomial.C (((g ^ i).coeff (jn - i) : ℚ) / (i.factorial : ℚ)) * descPochhammer ℚ i, 0,
      fun n _ => ?_⟩
    rw [hic, hfg, hq2aux_2006_coeff, eval_finset_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (i.factorial : ℚ) ≠ 0 := by positivity
    field_simp
