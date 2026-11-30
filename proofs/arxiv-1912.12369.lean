import OMAStatements.S_arxiv_1912_12369
import Mathlib

open OMA.S_arxiv_1912_12369 Finset Polynomial

namespace OMA.P_arxiv_1912_12369

lemma fact_prod (a m : ℕ) :
    (a + 1).factorial * ∏ j ∈ range m, (a + j + 2) = (a + 1 + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih, show a + 1 + (m + 1) = (a + 1 + m) + 1 by ring,
      Nat.factorial_succ]
    ring

lemma alt_sum (m : ℕ) :
    ∑ k ∈ range (m + 2), (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) *
      ∏ j ∈ range m, ((k : ℝ) + j + 2) = 0 := by
  set P : ℝ[X] := ∏ j ∈ range m, (X + C ((j : ℝ) + 2)) with hP
  have hdeg : P.natDegree < m + 1 := by
    have : P.natDegree ≤ m := by
      calc P.natDegree ≤ ∑ j ∈ range m, (X + C ((j : ℝ) + 2)).natDegree := natDegree_prod_le _ _
      _ = ∑ j ∈ range m, 1 := sum_congr rfl fun j _ => natDegree_X_add_C _
      _ = m := by simp
    omega
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, hP, eval_prod,
    eval_add, eval_X, eval_C] at h
  rw [← h]
  refine sum_congr rfl fun k hk => ?_
  push_cast
  ring_nf

end OMA.P_arxiv_1912_12369

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_12369.main := by
  intro l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  set T : ℕ → ℝ := fun k => (-1 : ℝ) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) *
      ∏ j ∈ range m, ((k : ℝ) + j + 2) with hT
  have key : ∀ u ∈ range (m + 1 + 1),
      (-1 : ℝ) ^ u * xi0 (m + 1) u / (1 + ((m + 1 : ℕ) : ℝ) - (u : ℝ)) =
        1 / ((m + 1).factorial : ℝ) * T (m + 1 + 1 - 1 - u) := by
    intro u hu
    have hu' : u ≤ m + 1 := by simp at hu; omega
    obtain ⟨a, ha⟩ : ∃ a, m + 1 = u + a := ⟨m + 1 - u, by omega⟩
    have e1 : m + 1 + 1 - 1 - u = a := by omega
    have e2 : m + 1 - a = u := by omega
    have e3 : 2 * (m + 1) - u = a + 1 + m := by omega
    rw [e1]
    simp only [hT, e2, xi0, e3]
    have hc : ((m + 1).choose a : ℝ) = ((m + 1).choose u : ℝ) := by
      rw [ha, Nat.choose_symm_add]
    have h1 : ((m + 1).choose u : ℝ) * (u.factorial : ℝ) * (a.factorial : ℝ) =
        ((m + 1).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial hu'
      rw [show m + 1 - u = a by omega] at this
      exact_mod_cast this
    have h2 : ((a + 1).factorial : ℝ) * ∏ j ∈ range m, ((a : ℝ) + j + 2) =
        ((a + 1 + m).factorial : ℝ) := by
      have := OMA.P_arxiv_1912_12369.fact_prod a m
      exact_mod_cast this
    have h3 : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h4 : (1 + ((m + 1 : ℕ) : ℝ) - (u : ℝ)) = (a : ℝ) + 1 := by
      have : ((m + 1 : ℕ) : ℝ) = (u : ℝ) + (a : ℝ) := by exact_mod_cast ha
      rw [this]; ring
    rw [hc, h4]
    push_cast
    rw [← h2, h3, ← h1]
    have hC : ((m + 1).choose u : ℝ) ≠ 0 := by
      have := Nat.choose_pos hu'; positivity
    have hu0 : (u.factorial : ℝ) ≠ 0 := by positivity
    have ha0 : (a.factorial : ℝ) ≠ 0 := by positivity
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl key, ← mul_sum, sum_range_reflect (fun k => T k) (m + 1 + 1)]
  rw [show (∑ k ∈ range (m + 1 + 1), T k) = 0 from OMA.P_arxiv_1912_12369.alt_sum m, mul_zero]
