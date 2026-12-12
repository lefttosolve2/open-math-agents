import OMAStatements.S_mo_213076

open Polynomial Finset

private theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ range (2 * n), f j) = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ,
      sum_range_succ, sum_range_succ, ih, add_assoc]

private theorem even_binomial (k : ℕ) :
    (∑ i ∈ range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) =
      C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) := by
  let A : Polynomial ℂ := C Complex.I * X
  change _ = C (1 / 2 : ℂ) * ((1 + A) ^ k + (1 - A) ^ k)
  rw [sub_eq_add_neg, add_comm (1 : Polynomial ℂ) A, add_comm (1 : Polynomial ℂ) (-A),
    add_pow, add_pow]
  simp only [one_pow, mul_one, ← sum_add_distrib, ← add_mul]
  let f := fun j : ℕ => (A ^ j + (-A) ^ j) * (k.choose j : Polynomial ℂ)
  change _ = C (1 / 2 : ℂ) * ∑ j ∈ range (k + 1), f j
  have hsub : range (k + 1) ⊆ range (2 * (k + 1)) := by
    intro j hj
    simp only [mem_range] at *
    omega
  rw [sum_subset hsub (f := f) (by
    intro j _ hj
    have hjk : k < j := by simp only [mem_range, not_lt] at hj; omega
    simp [f, Nat.choose_eq_zero_of_lt hjk]), sum_pairs, mul_sum]
  apply sum_congr rfl
  intro i _
  have hneg : (-A) ^ (2 * i) = A ^ (2 * i) := by
    rw [pow_mul, pow_mul]
    congr 1
    ring
  have hodd : A ^ (2 * i + 1) + (-A) ^ (2 * i + 1) = 0 := by
    rw [pow_succ, pow_succ, hneg]
    ring
  have hhalf : C (1 / 2 : ℂ) * 2 = 1 := by
    rw [← map_ofNat (C : ℂ →+* Polynomial ℂ) 2, ← map_mul, ← map_one C]
    norm_num
  simp only [f, hneg, hodd, zero_mul, add_zero]
  symm
  calc
    _ = A ^ (2 * i) * (k.choose (2 * i) : Polynomial ℂ) := by
      rw [← two_mul, ← mul_assoc (C (1 / 2 : ℂ)), ← mul_assoc (C (1 / 2 : ℂ)) 2, hhalf, one_mul]
    _ = _ := by
      rw [show A ^ (2 * i) = C ((-1 : ℂ) ^ i) * X ^ (2 * i) by
        dsimp [A]
        rw [mul_pow, ← map_pow, pow_mul, Complex.I_sq]]
      simp only [map_mul, map_natCast]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n _
  have htail : (∑ r ∈ range (n - k + 1), C (((n - k).choose r : ℕ) : ℂ) * X ^ r) =
      (1 + X : Polynomial ℂ) ^ (n - k) := by
    rw [add_comm (1 : Polynomial ℂ) X, add_pow]
    apply sum_congr rfl
    intro r _
    simp [mul_comm]
  calc
    _ = (∑ i ∈ range (k + 1), C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) * X ^ (2 * i)) *
        (∑ r ∈ range (n - k + 1), C (((n - k).choose r : ℕ) : ℂ) * X ^ r) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [map_mul]
      ring
    _ = _ := by rw [even_binomial, htail]
