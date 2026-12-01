import OMAStatements.S_mo_181449
import Mathlib

open Polynomial Finset

private def alt (n : ℕ) (g : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k * g (x + (k : ℂ))

private lemma alt_succ (n : ℕ) (g : ℂ → ℂ) (x : ℂ) :
    alt (n + 1) g x = alt n (fun y => g y - g (y + 1)) x := by
  let a : ℕ → ℂ := fun k => (n.choose (k + 1) : ℂ) * (-1) ^ (k + 1) * g (x + ((k + 1 : ℕ) : ℂ))
  let b : ℕ → ℂ := fun k => (n.choose k : ℂ) * (-1) ^ k * g (x + (k : ℂ) + 1)
  have ha : a n = 0 := by simp [a]
  have hs : (∑ k ∈ range (n + 1), a k) = (∑ k ∈ range n, a k) := by
    rw [sum_range_succ, ha, add_zero]
  have hb (k : ℕ) : ((n + 1).choose (k + 1) : ℂ) * (-1) ^ (k + 1) *
      g (x + ((k + 1 : ℕ) : ℂ)) = a k - b k := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
    simp only [a, b, Nat.cast_succ, add_assoc, pow_succ]
    ring
  unfold alt
  simp only [mul_sub, sum_sub_distrib]
  change (∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℂ) * (-1) ^ k * g (x + (k : ℂ))) =
    (∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k * g (x + (k : ℂ))) - ∑ k ∈ range (n + 1), b k
  conv_rhs => rw [sum_range_succ' _ n]
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, add_zero, hb, sum_sub_distrib, hs]
  change (∑ k ∈ range n, a k) - (∑ k ∈ range (n + 1), b k) + g x =
    (∑ k ∈ range n, a k) + g x - ∑ k ∈ range (n + 1), b k
  ring

private lemma diff_degree (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n + 1) :
    (p - p.comp (X + C 1)).natDegree ≤ n := by
  have hq : (X + C (1 : ℂ)).natDegree = 1 := natDegree_X_add_C _
  have hc : (p.comp (X + C 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, hq, mul_one]
  have hl : (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hq]; decide), leadingCoeff_X_add_C, one_pow, mul_one]
  rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero]
  intro m hm
  have hm' : n < m := by exact_mod_cast hm
  rw [coeff_sub]
  by_cases h : m = p.natDegree
  · rw [h, coeff_natDegree, ← hc, coeff_natDegree, hl]
    exact sub_self _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m),
        coeff_eq_zero_of_natDegree_lt (by omega : (p.comp (X + C 1)).natDegree < m), sub_zero]

private lemma alt_zero (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) (x : ℂ) :
    alt (d + 1) (fun y => p.eval y) x = 0 := by
  induction d generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hp, alt_succ]
    simp [alt]
  | succ d ih =>
    rw [alt_succ]
    simpa only [eval_sub, eval_comp, eval_add, eval_X, eval_C] using
      ih (p - p.comp (X + C 1)) (diff_degree d p hp)

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hd
  have h := alt_zero d f hd (-1)
  unfold alt at h
  rw [sum_range_succ'] at h
  have he : ∀ k : ℕ, (-1 : ℂ) + ((k : ℂ) + 1) = (k : ℂ) := fun k => by ring
  simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_zero, add_zero, pow_succ,
    Nat.cast_succ, zero_add, one_mul, he, mul_neg, neg_mul, sum_neg_distrib] at h
  have hf := sub_eq_zero.mp (show f.eval (-1) - (∑ k ∈ range (d + 1),
    ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)) = 0 by
      simpa only [sub_eq_add_neg, add_comm] using h)
  refine ⟨hf, ?_⟩
  intro M hM
  rw [hf]
  calc
    _ ≤ ∑ k ∈ range (d + 1), ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
      apply sum_le_sum
      intro k hk
      simp only [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (hM k (by have := mem_range.mp hk; omega)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← sum_mul]
      congr 1
      have hs := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sum_range_choose (d + 1))
      push_cast at hs
      rw [sum_range_succ'] at hs
      simp only [Nat.choose_zero_right, Nat.cast_one] at hs
      linarith
