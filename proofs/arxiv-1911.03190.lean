import OMAStatements.S_arxiv_1911_03190
import Mathlib

open OMA.S_arxiv_1911_03190 Real Finset

namespace OMA.P_arxiv_1911_03190

lemma step1 (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ (Icc 1 (N - 1) ×ˢ Icc 1 (N - 1)).filter (fun p => p.1 + p.2 = N),
        1 / ((p.1 : ℝ) * p.2) * sin (p.1 * π / N) * sin (p.2 * π / N)) =
      ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [sum_filter, sum_product]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' := mem_Icc.1 hk
  rw [sum_eq_single (N - k)]
  · rw [if_pos (by omega), Nat.cast_sub (by omega)]
    congr 2
    field_simp
  · intro j _ hj
    rw [if_neg (by omega)]
  · intro h
    exact absurd (mem_Icc.2 ⟨by omega, by omega⟩) h

lemma step2 (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 (N - 1), 1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
      2 / N * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  -- split 1/(k(N-k)) = (1/N)(1/k + 1/(N-k))
  have e1 : ∀ k ∈ Icc 1 (N - 1),
      1 / ((k : ℝ) * (N - k)) * sin (k * π / N) * sin (π - k * π / N) =
        1 / N * (1 / (k : ℝ) * sin (k * π / N) ^ 2) +
          1 / N * (1 / ((N : ℝ) - k) * sin (k * π / N) ^ 2) := by
    intro k hk
    have hk' := mem_Icc.1 hk
    have h1 : (k : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk'.1
                                linarith
    have h2 : (N : ℝ) - k ≠ 0 := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    rw [sin_pi_sub]
    field_simp
    ring
  rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, ← mul_sum]
  -- reflection k ↦ N - k
  have e2 : ∑ k ∈ Icc 1 (N - 1), 1 / ((N : ℝ) - k) * sin (k * π / N) ^ 2 =
      ∑ k ∈ Icc 1 (N - 1), 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
    refine sum_nbij' (fun k => N - k) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      have hk' := mem_Icc.1 hk
      rw [Nat.cast_sub (by omega), sub_mul, sub_div, mul_div_cancel_left₀ π hN', sin_pi_sub]
  rw [e2]
  -- add the k = N term, which vanishes
  have e3 : ∑ k ∈ Icc 1 N, 1 / (k : ℝ) * sin (k * π / N) ^ 2 =
      ∑ k ∈ Icc 1 (N - 1), 1 / (k : ℝ) * sin (k * π / N) ^ 2 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    rw [show ((M + 1 : ℕ) : ℝ) * π / (M + 1 : ℕ) = π by field_simp, sin_pi]
    ring
  rw [e3]
  ring

end OMA.P_arxiv_1911_03190

open OMA.P_arxiv_1911_03190 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03190.main := by
  intro N hN
  exact ⟨step1 N hN, step2 N hN⟩
