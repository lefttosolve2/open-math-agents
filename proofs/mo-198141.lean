import OMAStatements.S_mo_198141
import Mathlib

/-!
Polynomial part: `(X - 1) · block X m = X^m - 1`. If `W · block X s = (s/N) · block X N`, a primitive
`s`-th root of unity `ζ` is a root of `block X s`, hence of `block X N`, so `ζ^N = 1` and `s ∣ N`;
then `block (X^s) (N/s) · block X s = block X N` and `W` is found by cancelling `block X s ≠ 0`.
Exact fairness: weight `1/2` on `{0}` and on `{1, 2}`. No fair order: group `2` never occupies
slot `1` in any of the six orders, but must occupy it with frequency `1/6`.
-/

open OMA.S_mo_198141 Polynomial

private lemma block_mul (q : ℂ[X]) (m : ℕ) : block q m * (q - 1) = q ^ m - 1 := by
  unfold block; exact geom_sum_mul q m

private lemma block_X_ne (s : ℕ) (hs : 0 < s) : block (X : ℂ[X]) s ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 1) h
  simp [block, Polynomial.eval_finsetSum] at this
  omega

private lemma block_comp (s k : ℕ) :
    block ((X : ℂ[X]) ^ s) k * block X s = block X (s * k) := by
  unfold block
  rw [Finset.sum_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma part1 (s N : ℕ) (hs : 0 < s) (hsN : s ≤ N) (W : ℂ[X]) :
    W * block X s = C ((s : ℂ) / N) * block X N ↔
      s ∣ N ∧ W = C ((s : ℂ) / N) * block (X ^ s) (N / s) := by
  constructor
  · intro h
    have hN : 0 < N := lt_of_lt_of_le hs hsN
    have hdvd : s ∣ N := by
      rcases Nat.lt_or_ge 1 s with h1 | h1
      · have hζ := Complex.isPrimitiveRoot_exp s hs.ne'
        set ζ := Complex.exp (2 * Real.pi * Complex.I / s)
        have hne : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one h1)
        have e1 := congrArg (Polynomial.eval ζ) (block_mul X s)
        simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hζ.pow_eq_one, sub_self] at e1
        have hB : (block (X : ℂ[X]) s).eval ζ = 0 := by
          rcases mul_eq_zero.1 e1 with h' | h'
          · exact h'
          · exact absurd h' hne
        have e2 := congrArg (Polynomial.eval ζ) h
        simp only [eval_mul, hB, mul_zero, eval_C] at e2
        have hc : (s : ℂ) / N ≠ 0 := div_ne_zero (by exact_mod_cast hs.ne') (by exact_mod_cast hN.ne')
        have hBN : (block (X : ℂ[X]) N).eval ζ = 0 := by
          rcases mul_eq_zero.1 e2.symm with h' | h'
          · exact absurd h' hc
          · exact h'
        have e3 := congrArg (Polynomial.eval ζ) (block_mul X N)
        simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hBN, zero_mul] at e3
        exact hζ.dvd_of_pow_eq_one N (by linear_combination -e3)
      · have : s = 1 := by omega
        rw [this]; exact one_dvd N
    refine ⟨hdvd, ?_⟩
    obtain ⟨k, rfl⟩ := hdvd
    apply mul_right_cancel₀ (block_X_ne s hs)
    rw [h, mul_assoc, Nat.mul_div_cancel_left _ hs, block_comp]
  · rintro ⟨⟨k, rfl⟩, rfl⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs, block_comp]

private lemma part2 : exactFair := by
  refine ⟨fun S => (if S = {0} then 1/2 else 0) + (if S = {1, 2} then 1/2 else 0), ?_, ?_, ?_, ?_⟩
  · intro S; positivity
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; norm_num
  · intro S hS
    by_cases h0 : S = {0}
    · subst h0; simp [sizes]
    by_cases h1 : S = {1, 2}
    · subst h1; decide
    · simp [h0, h1] at hS
  · intro i
    have h01 : ({0} : Finset (Fin 3)) ≠ {1, 2} := by decide
    have : ∀ S : Finset (Fin 3), (if i ∈ S then ((if S = {0} then (1:ℝ)/2 else 0) +
        (if S = {1, 2} then 1/2 else 0)) else 0) =
        (if S = {0} then (if i ∈ ({0} : Finset (Fin 3)) then 1/2 else 0) else 0) +
        (if S = {1, 2} then (if i ∈ ({1, 2} : Finset (Fin 3)) then 1/2 else 0) else 0) := by
      intro S
      by_cases h0 : S = {0}
      · subst h0; simp [h01]
      by_cases h1 : S = {1, 2}
      · subst h1; simp [h01.symm]
      · simp [h0, h1]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    fin_cases i <;> norm_num <;> decide

private lemma part3 : ¬ fairOrder := by
  rintro ⟨w, _, _, h⟩
  have := h 2 1
  simp [starts, sizes, Fin.sum_univ_succ] at this

theorem OMA.solution : type_of% @OMA.S_mo_198141.main := by
  exact ⟨fun s N hs hsN W => part1 s N hs hsN W, part2, part3⟩
