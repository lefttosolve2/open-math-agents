import OMAStatements.S_mo_83054
import Mathlib

namespace OMA.P83054

open OMA.S_mo_83054

lemma lag0 (k : ℕ) (x : ℝ) : lag 0 k x = 1 := by simp [lag]

lemma lag1 (k : ℕ) (x : ℝ) : lag 1 k x = k + 1 - x := by
  simp [lag, Finset.sum_range_succ, Nat.choose_one_right, add_comm]
  ring

lemma h0 (t : ℝ) : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
  have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
  rwa [Real.exp_eq_exp_ℝ]

lemma h1 (t : ℝ) : HasSum (fun k : ℕ => (k : ℝ) * t ^ k / (k.factorial : ℝ)) (t * Real.exp t) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  have := (h0 t).mul_left t
  have e : (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ))
      = (fun i : ℕ => t * (t ^ i / (i.factorial : ℝ))) := by
    funext k
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact this

lemma h2 (t : ℝ) (ht : t ≠ 0) : HasSum (fun k : ℕ => t ^ k / ((k + 1).factorial : ℝ))
    ((Real.exp t - 1) / t) := by
  have := (hasSum_nat_add_iff' 1).2 (h0 t)
  simp only [Finset.sum_range_one, Nat.factorial_zero, pow_zero, Nat.cast_one, div_one] at this
  have := this.div_const t
  have e : (fun k : ℕ => t ^ k / (((k + 1).factorial : ℕ) : ℝ))
      = (fun i : ℕ => t ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ) / t) := by
    funext k
    rw [pow_succ]
    field_simp
  rw [e]
  exact this

end OMA.P83054

open OMA.S_mo_83054 OMA.P83054 in
theorem OMA.solution : type_of% @OMA.S_mo_83054.main := by
  intro x y t
  constructor
  · have e : (fun k : ℕ => (Nat.factorial 0 : ℝ) / (Nat.factorial (0 + k) : ℝ)
        * lag 0 k x * lag 0 k y * t ^ k) = (fun k : ℕ => t ^ k / (k.factorial : ℝ)) := by
      funext k
      simp [lag0]
      ring
    rw [e]
    exact h0 t
  · intro ht
    have := ((h1 t).add ((h0 t).mul_left (1 - x - y))).add ((h2 t ht).mul_left (x * y))
    have e : (fun k : ℕ => (Nat.factorial 1 : ℝ) / (Nat.factorial (1 + k) : ℝ)
        * lag 1 k x * lag 1 k y * t ^ k) =
        (fun k : ℕ => (k : ℝ) * t ^ k / (k.factorial : ℝ) + (1 - x - y) * (t ^ k / (k.factorial : ℝ))
          + x * y * (t ^ k / (((k + 1).factorial : ℕ) : ℝ))) := by
      funext k
      simp only [lag1]
      have hf : ((Nat.factorial (1 + k) : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [add_comm, Nat.factorial_succ]; push_cast; ring
      have hf2 : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hf, hf2]
      simp only [Nat.factorial_one, Nat.cast_one]
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have e2 : (1 + t - x - y) * Real.exp t + x * y * (Real.exp t - 1) / t
        = t * Real.exp t + (1 - x - y) * Real.exp t + x * y * ((Real.exp t - 1) / t) := by
      ring
    rw [e, e2]
    exact this
