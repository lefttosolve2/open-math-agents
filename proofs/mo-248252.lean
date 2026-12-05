import OMAStatements.S_mo_248252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = ∏ s ∈ S, (Polynomial.X - Polynomial.C s) :=
    ⟨_, rfl⟩
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro s hs
    have h0 : 0 < s := (hS hs).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h
    linarith
  have hsum : ∀ x : ℝ, HasSum (fun n : ℕ => P.coeff n * x ^ n) (P.eval x) := by
    intro x
    rw [Polynomial.eval_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  refine ⟨fun x => P.eval x, fun x => P.eval x / x, fun n => P.coeff n, fun n => P.coeff n,
    hP0, hP0, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 < x := hx.1
    constructor
    · have h1 : (fun n : ℕ => P.coeff n * x ^ (n : ℝ)) = fun n : ℕ => P.coeff n * x ^ n := by
        funext n
        rw [Real.rpow_natCast]
      show HasSum (fun n : ℕ => P.coeff n * x ^ (n : ℝ)) (P.eval x)
      rw [h1]
      exact hsum x
    · have h2 : (fun n : ℕ => P.coeff n * x ^ ((n : ℝ) - 1))
          = fun n : ℕ => P.coeff n * x ^ n / x := by
        funext n
        rw [Real.rpow_sub_one hx0.ne', Real.rpow_natCast, mul_div_assoc]
      show HasSum (fun n : ℕ => P.coeff n * x ^ ((n : ℝ) - 1)) (P.eval x / x)
      rw [h2]
      exact (hsum x).div_const x
  · intro x hx
    have h0 : P.eval x = 0 := by
      rw [hP, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    show P.eval x = P.eval x / x
    rw [h0, zero_div]
