import OMAStatements.S_mo_99379
import Mathlib

namespace OMA

open OMA.S_mo_99379 Polynomial

lemma rf_succ (x : ℂ) (n : ℕ) : risingFactorial x (n+1) = risingFactorial x n * (x + n) := by
  simp [risingFactorial, Fin.prod_univ_castSucc]

lemma rf_one (k : ℕ) : risingFactorial 1 k = k.factorial := by
  induction k with
  | zero => simp [risingFactorial]
  | succ k ih => rw [rf_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma rf_two (k : ℕ) : risingFactorial 2 k = (k+1).factorial := by
  induction k with
  | zero => simp [risingFactorial]
  | succ k ih => rw [rf_succ, ih, Nat.factorial_succ (k+1)]; push_cast; ring

lemma rf_neg_one (m : ℕ) : risingFactorial (-1) (m+2) = 0 := by
  induction m with
  | zero => simp [risingFactorial, Fin.prod_univ_two]
  | succ m ih => rw [show m+1+2 = (m+2)+1 by ring, rf_succ, ih]; simp

lemma g1 (k : ℕ) : gaussianCoeff 1 1 1 1 k = 1 := by
  unfold gaussianCoeff
  rw [rf_one]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  simp

lemma g2 (j : ℕ) : gaussianCoeff (-1) 1 2 1 j =
    if j = 0 then 1 else if j = 1 then -(2:ℂ)⁻¹ else 0 := by
  unfold gaussianCoeff
  rcases j with _ | _ | j
  · simp [risingFactorial]
  · simp [risingFactorial]
    norm_num
  · rw [rf_neg_one]; simp

lemma sumt (n : ℕ) : ∑ j ∈ Finset.range (n+1),
    (if j = 0 then (1:ℂ) else if j = 1 then -(2:ℂ)⁻¹ else 0) = if n = 0 then 1 else (2:ℂ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | n
    · norm_num
    · simp

lemma part1 (n : ℕ) : productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹ := by
  unfold productExampleCoeff
  simp only [g1, one_mul]
  have := Finset.sum_range_reflect
    (fun j => (if j = 0 then (1:ℂ) else if j = 1 then -(2:ℂ)⁻¹ else 0)) (n+1)
  simp only [Nat.add_sub_cancel] at this
  rw [← sumt n, ← this]
  apply Finset.sum_congr rfl
  intro k _
  rw [g2]

end OMA

open OMA.S_mo_99379 Polynomial OMA in
theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  refine ⟨part1, ?_⟩
  rintro ⟨p, q, a, b, w, h⟩
  set Num : ℕ → ℂ := fun n => (∏ i, risingFactorial (a i) n) * w ^ n with hNum
  set Den : ℕ → ℂ := fun n => (∏ j, risingFactorial (b j) n) * (n.factorial : ℂ) with hDen
  have hc : ∀ n, Num n / Den n = if n = 0 then 1 else (2:ℂ)⁻¹ := fun n => (h n).trans (part1 n)
  have hNs : ∀ n : ℕ, Num (n+1) = Num n * (w * ∏ i, (a i + n)) := by
    intro n; simp only [Num, rf_succ, Finset.prod_mul_distrib, pow_succ]; ring
  have hDs : ∀ n : ℕ, Den (n+1) = Den n * ((n+1) * ∏ j, (b j + n)) := by
    intro n; simp only [Den, rf_succ, Finset.prod_mul_distrib, Nat.factorial_succ]; push_cast; ring
  have key : ∀ n, 1 ≤ n → Den n ≠ 0 ∧ Num n = Den n * (2:ℂ)⁻¹ := by
    intro n hn
    have h1 := hc n
    rw [if_neg (by omega)] at h1
    have hD : Den n ≠ 0 := by
      intro h0; rw [h0, div_zero] at h1; norm_num at h1
    refine ⟨hD, ?_⟩
    rw [div_eq_iff hD] at h1
    rw [h1]; ring
  have hAB : ∀ n : ℕ, 1 ≤ n → w * ∏ i, (a i + n) = (n+1) * ∏ j, (b j + n) := by
    intro n hn
    obtain ⟨hD, hN⟩ := key n hn
    obtain ⟨hD1, hN1⟩ := key (n+1) (by omega)
    rw [hNs, hDs, hN] at hN1
    have h2 : (Den n * (2:ℂ)⁻¹) ≠ 0 := mul_ne_zero hD (by norm_num)
    apply mul_left_cancel₀ h2
    linear_combination hN1
  let P : ℂ[X] := C w * ∏ i, (X + C (a i)) - (X + 1) * ∏ j, (X + C (b j))
  have hP : ∀ n : ℕ, 1 ≤ n → P.eval (n:ℂ) = 0 := by
    intro n hn
    have := hAB n hn
    simp only [P, eval_sub, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_one]
    rw [sub_eq_zero]
    have e1 : ∀ x : ℂ, (n:ℂ) + x = x + n := fun x => add_comm _ _
    simp only [e1]
    rw [this]
    ring
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n+1 : ℕ) : ℂ))
    · intro x y hxy; simpa using hxy
    · intro n; simp only [Set.mem_ofPred_eq, IsRoot]; exact hP (n+1) (by omega)
  have e0 := congrArg (Polynomial.eval 0) hP0
  simp only [P, eval_sub, eval_mul, eval_C, eval_prod, eval_add, eval_X, eval_one, eval_zero,
    zero_add, one_mul, sub_eq_zero] at e0
  obtain ⟨hD1, hN1⟩ := key 1 le_rfl
  have hN0 : Num 0 = 1 := by simp [Num, risingFactorial]
  have hD0 : Den 0 = 1 := by simp [Den, risingFactorial]
  have a1 := hNs 0
  have b1 := hDs 0
  rw [hN0] at a1
  rw [hD0] at b1
  simp only [Nat.cast_zero, add_zero, one_mul, zero_add] at a1 b1
  rw [a1, b1, e0] at hN1
  rw [b1] at hD1
  have : (∏ j, b j) * (1 - (2:ℂ)⁻¹) = 0 := by linear_combination hN1
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hD1 h0
  · norm_num at h0
