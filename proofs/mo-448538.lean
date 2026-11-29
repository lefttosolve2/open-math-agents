import OMAStatements.S_mo_448538

namespace OMA.S_mo_448538
open Polynomial Finset

private theorem bound_mid {p : Polynomial ℝ} {n : ℕ} (h0 : p.eval 0 = 0)
    (h : boundedBernstein p n) : p.eval (1/2) ≤ 1 - (1/2 : ℝ)^n := by
  obtain ⟨b,hb,hp⟩ := h
  have hzero : b 0 = 0 := by
    have h := congrArg (eval (0:ℝ)) hp
    simp only [eval_finsetSum, eval_mul, eval_C, bernsteinPolynomial.eval_at_0, mul_ite, mul_one, mul_zero] at h
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))] at h
    · simpa [h0, eq_comm] using h
    · intro k _ hk; simp [hk]
  have hn (k : ℕ) : 0 ≤ (bernsteinPolynomial ℝ n k).eval (1/2) := by
    simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_natCast]
    positivity
  have hS := sum_le_sum (s := range (n+1)) (fun k hk =>
      show b k * (bernsteinPolynomial ℝ n k).eval (1/2) ≤
        (if k=0 then 0 else 1) * (bernsteinPolynomial ℝ n k).eval (1/2) from by
        apply mul_le_mul_of_nonneg_right _ (hn k)
        by_cases hk0 : k = 0
        · simp [hk0, hzero]
        · simpa [hk0] using (hb k (Nat.le_of_lt_succ (mem_range.mp hk))).2)
  rw [hp, eval_finsetSum]
  simp only [eval_mul, eval_C]
  refine hS.trans_eq ?_
  have hsum := congrArg (eval (1/2:ℝ)) (bernsteinPolynomial.sum ℝ n)
  simp only [eval_finsetSum, eval_one] at hsum
  have hs : (∑ k ∈ range (n+1), (if k=0 then 0 else 1) *
      (bernsteinPolynomial ℝ n k).eval (1/2)) + (bernsteinPolynomial ℝ n 0).eval (1/2) = 1 := by
    calc
      _ = ∑ k ∈ range (n+1), (bernsteinPolynomial ℝ n k).eval (1/2) := by
        have hmem : 0 ∈ range (n+1) := mem_range.mpr (Nat.zero_lt_succ n)
        conv_lhs =>
          rw [← sum_erase_add _ _ hmem]
        conv_rhs =>
          rw [← sum_erase_add _ _ hmem]
        simp only [ite_true, zero_mul, add_zero, add_left_inj]
        exact sum_congr rfl fun k hk => by simp [(mem_erase.mp hk).1]
      _ = 1 := hsum
  have hv : (bernsteinPolynomial ℝ n 0).eval (1/2) = (1/2 : ℝ)^n := by
    norm_num [bernsteinPolynomial]
  linarith

end OMA.S_mo_448538

open OMA.S_mo_448538 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_448538.main := by
  intro N
  let t : ℝ := (1/2)^ (N+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let p : Polynomial ℝ := C (4*(1-t))*X^3 - C (8*(1-t))*X^2 + C (5-4*t)*X
  have heval (x : ℝ) : p.eval x = x * (1 + 4*(1-t)*(1-x)^2) := by
    simp [p]
    ring
  have hcomp (x : ℝ) : 1 - p.eval x = (1-x) * (t + (1-t)*(1-2*x)^2) := by
    rw [heval]
    ring
  refine ⟨p, ?_, by simp [heval], by simp [heval], ?_, ?_⟩
  · dsimp [p]
    compute_degree! <;> linarith
  · intro x hx
    obtain ⟨hx0,hx1⟩ := hx
    have htx : 0 < 1 - t := sub_pos.mpr ht1
    constructor
    · rw [heval]; positivity
    · apply sub_pos.mp
      rw [hcomp]
      exact mul_pos (sub_pos.mpr hx1) (add_pos_of_pos_of_nonneg ht (mul_nonneg htx.le (sq_nonneg _)))
  · intro n hle hn
    have hbound := bound_mid (p := p) (by simp [heval]) hn
    have hmid : 1 - p.eval (1/2) = t/2 := by rw [hcomp]; ring
    have hmono : (1/2:ℝ)^N ≤ (1/2:ℝ)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have ht' : t = (1/2:ℝ)^N / 2 := by dsimp [t]; rw [pow_succ]; ring
    linarith
