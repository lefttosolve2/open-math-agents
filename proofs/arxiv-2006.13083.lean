import OMAStatements.S_arxiv_2006_13083

namespace OMA.X_arxiv_2006_13083
open Polynomial Finset

theorem term_coeff (g : ℤ[X]) (k n m : ℕ) :
    ((X * g) ^ k * (n.choose k : ℤ[X])).coeff m =
      if k ≤ m then (n.choose k : ℤ) * (g ^ k).coeff (m - k) else 0 := by
  rw [mul_pow, ← Polynomial.C_eq_natCast, mul_comm, ← mul_assoc, mul_comm (C _), mul_assoc,
    coeff_X_pow_mul', ]
  split_ifs
  · rw [coeff_C_mul]
  · rfl

theorem eval_poly (c : ℕ → ℚ) (m n : ℕ) :
    (∑ k ∈ range (m + 1), C (c k / (k.factorial : ℚ)) * descPochhammer ℚ k).eval (n : ℚ) =
      ∑ k ∈ range (m + 1), c k * (n.choose k : ℚ) := by
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end OMA.X_arxiv_2006_13083

open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  rcases lt_or_ge j 0 with hj | hj
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [OMA.S_arxiv_2006_13083.integerCoeff, not_le.mpr hj]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have hcoef : ∀ n : ℕ, OMA.S_arxiv_2006_13083.integerCoeff (f ^ n) (m : ℤ) = (f ^ n).coeff m := by
      intro n; simp [OMA.S_arxiv_2006_13083.integerCoeff]
    rcases hf with h0 | h1
    · obtain ⟨g, hg⟩ : X ∣ f := X_dvd_iff.mpr h0
      refine ⟨0, m + 1, fun n hn => ?_⟩
      rw [hcoef, hg, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
      simp
    · obtain ⟨g, hg⟩ : X ∣ f - 1 := X_dvd_iff.mpr (by simp [h1])
      have hf' : f = X * g + 1 := by rw [← hg]; ring
      refine ⟨∑ k ∈ range (m + 1), C ((((g ^ k).coeff (m - k) : ℤ) : ℚ) / (k.factorial : ℚ)) *
        descPochhammer ℚ k, m, fun n hn => ?_⟩
      rw [OMA.X_arxiv_2006_13083.eval_poly, hcoef, hf', add_pow, finsetSum_coeff]
      simp only [one_pow, mul_one, OMA.X_arxiv_2006_13083.term_coeff]
      rw [← sum_subset (s₁ := range (m + 1)) (s₂ := range (n + 1))]
      · push_cast
        apply sum_congr rfl
        intro k hk
        rw [if_pos (Nat.lt_succ_iff.mp (mem_range.mp hk))]
        push_cast; ring
      · intro k hk; simp at hk ⊢; omega
      · intro k _ hk
        simp at hk
        rw [if_neg (by omega)]
