import OMAStatements.S_mo_263999
import Mathlib

namespace OMA.P263999

open OMA.S_mo_263999

lemma pochh_two (k : ℕ) : pochh 2 k = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [pochh]
  | succ k ih =>
    unfold pochh at *
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

lemma pochh_succ (a : ℝ) (k : ℕ) : pochh a (k + 1) = pochh a k * (a + k) := by
  unfold pochh; rw [Finset.prod_range_succ]

lemma termform (m : ℕ) (k : ℕ) (hk : k ≤ m + 2) :
    pochh (-((m + 2 : ℕ) : ℝ)) k * pochh ((m + 2 : ℕ) : ℝ) k / (pochh 2 k * (k.factorial : ℝ))
      = (-1 : ℝ) ^ k * ((m + 2).choose k : ℝ) * ((m + 1 + k).choose m : ℝ) / ((m : ℝ) + 1) := by
  induction k with
  | zero => simp [pochh, show ((m:ℝ)+1) ≠ 0 by positivity]
  | succ k ih =>
    have ih := ih (by omega)
    have h1 := Nat.choose_succ_right_eq (m + 2) k
    have h2 := Nat.choose_mul_succ_eq (m + 1 + k) m
    have h1' : (((m + 2).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) =
        ((m + 2).choose k : ℝ) * ((m : ℝ) + 2 - k) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h1
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this ⊢
      linear_combination this
    have h2' : ((m + 1 + k).choose m : ℝ) * ((m : ℝ) + k + 2) =
        ((m + 1 + k + 1).choose m : ℝ) * ((k : ℝ) + 2) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h2
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this ⊢
      linear_combination this
    have hQ : pochh 2 k * (k.factorial : ℝ) ≠ 0 := by
      rw [pochh_two]; positivity
    have ih' := (div_eq_iff hQ).1 ih
    have e : m + 1 + (k + 1) = m + 1 + k + 1 := by ring
    rw [e, pochh_succ, pochh_succ, pochh_succ, Nat.factorial_succ]
    rw [div_eq_iff (by rw [pochh_two]; push_cast; positivity)]
    push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast at ih'
    have ih'' : pochh (-((m : ℝ) + 2)) k * pochh ((m : ℝ) + 2) k * ((m : ℝ) + 1) =
        (-1) ^ k * ((m + 2).choose k : ℝ) * ((m + 1 + k).choose m : ℝ) *
          (pochh 2 k * (k.factorial : ℝ)) := by
      rw [ih']; field_simp
    linear_combination ((-((m : ℝ) + 2) + k) * ((m : ℝ) + 2 + k)) * ih'' -
      (-1) ^ (k + 1) * (pochh 2 k * (k.factorial : ℝ)) *
        (((m + 1 + k + 1).choose m : ℝ) * ((k : ℝ) + 2) * h1' -
          ((m + 2).choose k : ℝ) * ((m : ℝ) + 2 - k) * h2')

lemma vand (m : ℕ) :
    ∑ k ∈ Finset.range (m + 3), (-1 : ℤ) ^ k * ((m + 2).choose k : ℤ) * ((m + 1 + k).choose m : ℤ)
      = 0 := by
  have h0 : (fwdDiff (1 : ℕ))^[m] (fun x : ℕ => (x.choose m : ℤ)) = fun _ => 1 := by
    have := fwdDiff_iter_choose 0 m
    simpa using this
  have h1 : (fwdDiff (1 : ℕ))^[m + 2] (fun x : ℕ => (x.choose m : ℤ)) (m + 1) = 0 := by
    rw [add_comm m 2, Function.iterate_add_apply, h0]
    simp
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have : ∀ k ∈ Finset.range (m + 2 + 1),
      ((-1 : ℤ) ^ (m + 2 - k) * ((m + 2).choose k : ℤ)) • (((m + 1 + k • 1).choose m : ℕ) : ℤ) =
      (-1 : ℤ) ^ (m + 2) * ((-1 : ℤ) ^ k * ((m + 2).choose k : ℤ) * ((m + 1 + k).choose m : ℤ)) := by
    intro k hk
    have hk' : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
    have : (-1 : ℤ) ^ (m + 2 - k) = (-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ k := by
      have h : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ (m + 2 - k) * (-1 : ℤ) ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [h, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    simp only [smul_eq_mul, mul_one]
    rw [this]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · simp at h
  · exact h

lemma F_zero (m : ℕ) : F (m + 2) 1 = 0 := by
  unfold F
  have : ∀ k ∈ Finset.range (m + 2 + 1),
      pochh (-((m + 2 : ℕ) : ℝ)) k * pochh ((m + 2 : ℕ) : ℝ) k /
        (pochh 2 k * (k.factorial : ℝ)) * (1 : ℝ) ^ k =
      (((-1 : ℤ) ^ k * ((m + 2).choose k : ℤ) * ((m + 1 + k).choose m : ℤ) : ℤ) : ℝ) /
        ((m : ℝ) + 1) := by
    intro k hk
    have hk' : k ≤ m + 2 := by simpa [Nat.lt_succ_iff] using hk
    rw [one_pow, mul_one, termform m k hk']
    push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_div, ← Int.cast_sum, vand m]
  simp

lemma F_one : F 1 1 = 1 / 2 := by
  unfold F
  simp [Finset.sum_range_succ, pochh]
  norm_num

end OMA.P263999

open OMA.S_mo_263999 in
theorem OMA.solution : type_of% @OMA.S_mo_263999.main := by
  rw [Real.log_one]
  have h := hasSum_single (f := fun m : ℕ => 1 / ((m : ℝ) + 1) * (F (m + 1) 1) ^ 2) 0 (by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp [OMA.P263999.F_zero n])
  convert h using 1
  simp [OMA.P263999.F_one]
  norm_num
