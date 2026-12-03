import OMAStatements.S_mo_248252

namespace OMA.P_mo_248252
open OMA.S_mo_248252 Set Polynomial

theorem solution :
    ∀ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo 0 1 →
      (∃ (f g : ℝ → ℝ) (a b : ℕ → ℝ),
        a 0 ≠ 0 ∧ b 0 ≠ 0 ∧
        (∀ x ∈ Ioo (0 : ℝ) 1,
          HasSum (fun n => a n * x ^ (n : ℝ)) (f x) ∧
          HasSum (fun n => b n * x ^ ((n : ℝ) - 1)) (g x)) ∧
        (∀ x ∈ S, f x = g x)) := by
  intro S hS
  let P : Polynomial ℝ := ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    exact ne_of_gt (hS hs).1
  have hPS : ∀ s ∈ S, P.eval s = 0 := by
    intro s hs
    dsimp only [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hs (by simp)
  let a : ℕ → ℝ := fun n => P.coeff n
  refine ⟨fun x => P.eval x, fun x => P.eval x / x, a, a, hP0, hP0, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < x := hx.1
    have hfin_a : ∀ n ∉ Finset.range (P.natDegree + 1), a n * x ^ (n : ℝ) = 0 := by
      intro n hn
      have hgt : P.natDegree < n := by
        rw [Finset.mem_range] at hn; omega
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hfin_b : ∀ n ∉ Finset.range (P.natDegree + 1), a n * x ^ ((n : ℝ) - 1) = 0 := by
      intro n hn
      have hgt : P.natDegree < n := by
        rw [Finset.mem_range] at hn; omega
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    constructor
    · have hsum_eq : ∑ n ∈ Finset.range (P.natDegree + 1), a n * x ^ (n : ℝ) = P.eval x := by
        rw [Polynomial.eval_eq_sum_range]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.rpow_natCast]
      dsimp only
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero hfin_a
    · have hsum_eq : ∑ n ∈ Finset.range (P.natDegree + 1), a n * x ^ ((n : ℝ) - 1) = P.eval x / x := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.rpow_sub hx_pos, Real.rpow_natCast, Real.rpow_one, mul_div_assoc]
      dsimp only
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero hfin_b
  · intro s hs
    dsimp only
    rw [hPS s hs, zero_div]

end OMA.P_mo_248252

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := OMA.P_mo_248252.solution
