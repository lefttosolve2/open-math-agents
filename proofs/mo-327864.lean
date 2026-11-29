import OMAStatements.S_mo_327864
import Mathlib

open OMA.S_mo_327864

/-!
Counterexample with `p = 5`, `n = 1` (so `p` does not divide `n`). Put `w = exp (2 pi i / 5)` and
take the 1 by 1 matrices `A i = w ^ (k i^2)`, a quadratic Gauss family, with `k = 1` or `k = 2`.
Each `A i` is a fifth root of unity. Completing the square, the Fourier sum
`sum_i w ^ (i j + k i^2)` equals `w ^ (e j) * G_k` with `G_1 = 1 + 2 w + 2 w^4`,
`G_2 = 1 + 2 w^2 + 2 w^3 = -G_1` (by `1 + w + w^2 + w^3 + w^4 = 0`), and `G_1 ^ 2 = 5`.
So one of `G_1`, `G_2` equals `sqrt 5`; for that `k` every Fourier entry is `w ^ (e j)`, again a
fifth root of unity. All premises hold, but `5` does not divide `1`.
-/

namespace OMA.S_mo_327864

def e1 (j : ℕ) : ℕ := j * j * 1 % 5

def e2 (j : ℕ) : ℕ := j * j * 3 % 5

lemma key1 (w : ℂ) (h5 : w ^ 5 = 1) (j : ℕ) (hj : j < 5) :
    ∑ i ∈ Finset.range 5, w ^ (i * j) * w ^ (1 * (i * i)) = w ^ (e1 j) * (1 + 2 * w + 2 * w ^ 4) := by
  interval_cases j <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, e1, Nat.reduceMul, Nat.reduceMod]
  · linear_combination ((1) * w ^ 1 + (1) * w ^ 4 + (1) * w ^ 6 + (1) * w ^ 11) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 1 + (1) * w ^ 2 + (1) * w ^ 5 + (1) * w ^ 7 + (1) * w ^ 10 + (1) * w ^ 15) * h5
  · linear_combination ((-1) * w ^ 0 + (-1) * w ^ 3 + (1) * w ^ 4 + (1) * w ^ 5 + (1) * w ^ 9 + (1) * w ^ 10 + (1) * w ^ 14 + (1) * w ^ 19) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 5 + (2) * w ^ 8 + (2) * w ^ 13 + (1) * w ^ 18 + (1) * w ^ 23) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 1 + (2) * w ^ 2 + (1) * w ^ 6 + (2) * w ^ 7 + (1) * w ^ 11 + (1) * w ^ 12 + (1) * w ^ 16 + (1) * w ^ 17 + (1) * w ^ 22 + (1) * w ^ 27) * h5

lemma key2 (w : ℂ) (h5 : w ^ 5 = 1) (j : ℕ) (hj : j < 5) :
    ∑ i ∈ Finset.range 5, w ^ (i * j) * w ^ (2 * (i * i)) = w ^ (e2 j) * (1 + 2 * w ^ 2 + 2 * w ^ 3) := by
  interval_cases j <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, e2, Nat.reduceMul, Nat.reduceMod]
  · linear_combination ((1) * w ^ 2 + (2) * w ^ 3 + (1) * w ^ 7 + (1) * w ^ 8 + (1) * w ^ 12 + (1) * w ^ 13 + (1) * w ^ 17 + (1) * w ^ 22 + (1) * w ^ 27) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 5 + (2) * w ^ 6 + (2) * w ^ 11 + (2) * w ^ 16 + (1) * w ^ 21 + (1) * w ^ 26 + (1) * w ^ 31) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 2 + (1) * w ^ 4 + (1) * w ^ 5 + (1) * w ^ 7 + (1) * w ^ 9 + (1) * w ^ 10 + (1) * w ^ 14 + (1) * w ^ 15 + (1) * w ^ 19 + (1) * w ^ 20 + (1) * w ^ 25 + (1) * w ^ 30 + (1) * w ^ 35) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 2 + (2) * w ^ 4 + (1) * w ^ 7 + (2) * w ^ 9 + (1) * w ^ 12 + (1) * w ^ 14 + (1) * w ^ 17 + (1) * w ^ 19 + (1) * w ^ 22 + (1) * w ^ 24 + (1) * w ^ 29 + (1) * w ^ 34 + (1) * w ^ 39) * h5
  · linear_combination ((-1) * w ^ 0 + (1) * w ^ 3 + (1) * w ^ 5 + (1) * w ^ 6 + (1) * w ^ 8 + (1) * w ^ 10 + (1) * w ^ 11 + (1) * w ^ 13 + (1) * w ^ 15 + (1) * w ^ 18 + (1) * w ^ 20 + (1) * w ^ 23 + (1) * w ^ 25 + (1) * w ^ 28 + (1) * w ^ 33 + (1) * w ^ 38 + (1) * w ^ 43) * h5

end OMA.S_mo_327864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327864.main) := by
  intro h
  have hprim : IsPrimitiveRoot (omega 5) 5 := by
    unfold omega
    exact_mod_cast Complex.isPrimitiveRoot_exp 5 (by norm_num)
  set w := omega 5 with hw
  have h5 : w ^ 5 = 1 := hprim.pow_eq_one
  have hsum : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
    have := hprim.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
    linear_combination this
  have hr : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hS2 : (1 + 2 * w + 2 * w ^ 4) ^ 2 = 5 := by
    linear_combination 4 * hsum + (8 + 4 * w ^ 3) * h5
  have hcases : (1 + 2 * w + 2 * w ^ 4) = ((Real.sqrt 5 : ℝ) : ℂ) ∨
      (1 + 2 * w ^ 2 + 2 * w ^ 3) = ((Real.sqrt 5 : ℝ) : ℂ) := by
    have hm : ((1 + 2 * w + 2 * w ^ 4) - ((Real.sqrt 5 : ℝ) : ℂ)) *
        ((1 + 2 * w + 2 * w ^ 4) + ((Real.sqrt 5 : ℝ) : ℂ)) = 0 := by
      linear_combination hS2 - hr
    rcases mul_eq_zero.1 hm with h1 | h1
    · left
      linear_combination h1
    · right
      linear_combination 2 * hsum - h1
  have hne : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have fin : ∀ k : ℕ, ∀ e : ℕ → ℕ, (∀ j < 5, ∑ i ∈ Finset.range 5,
      w ^ (i * j) * w ^ (k * (i * i)) = w ^ (e j) * ((Real.sqrt 5 : ℝ) : ℂ)) → False := by
    intro k e hk
    have hd := h 5 1 Nat.prime_five one_pos
      (fun i => (w ^ (k * (i.val * i.val))) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ?_ ?_
    · exact absurd (Nat.le_of_dvd one_pos hd) (by norm_num)
    · intro i
      rw [smul_pow, one_pow, ← pow_mul, mul_comm, pow_mul, h5, one_pow, one_smul]
    · intro j
      have hf : OMA.S_mo_327864.fourier 5 1
          (fun i => (w ^ (k * (i.val * i.val))) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) j =
          (w ^ (e j.val)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        unfold OMA.S_mo_327864.fourier
        rw [← hw]
        simp_rw [smul_smul, ← Finset.sum_smul, smul_smul]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun i => w ^ (i * j.val) * w ^ (k * (i * i))) 5,
          hk j.val j.isLt]
        push_cast
        field_simp
      rw [hf, smul_pow, one_pow, ← pow_mul, mul_comm, pow_mul, h5, one_pow, one_smul]
  rcases hcases with hc | hc
  · exact fin 1 e1 (fun j hj => by rw [key1 w h5 j hj, hc])
  · exact fin 2 e2 (fun j hj => by rw [key2 w h5 j hj, hc])
