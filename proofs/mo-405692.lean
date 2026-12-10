import OMAStatements.S_mo_405692

open OMA.S_mo_405692
open Polynomial

namespace OMA.P_mo_405692

lemma pell_nat (x : ℕ) : ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1 := by
  induction x with
  | zero => exact ⟨1, 0, by decide, by decide⟩
  | succ x ih =>
    obtain ⟨y, z, hy, hp⟩ := ih
    refine ⟨3*y+4*z, 2*y+3*z, by omega, ?_⟩
    nlinarith only [hp]

lemma pell_constant {D : Type*} [CommRing D] [LinearOrder D] [IsStrictOrderedRing D]
    (y z : Polynomial D) (h : y ^ 2 = 2 * z ^ 2 + 1) : y.natDegree = 0 := by
  have hd : 2 * y.natDegree ≤ 2 * z.natDegree := by
    have hh := congrArg natDegree h
    rw [natDegree_pow] at hh
    have hb := natDegree_add_le (2 * z ^ 2) (1 : Polynomial D)
    have hc := natDegree_mul_le (p := (2 : Polynomial D)) (q := z ^ 2)
    rw [natDegree_ofNat, natDegree_pow, zero_add] at hc
    simp only [natDegree_one, Nat.max_zero] at hb
    omega
  have he := congrArg derivative h
  simp only [derivative_sq, derivative_add, derivative_mul, derivative_ofNat,
    derivative_one, zero_mul, zero_add, add_zero] at he
  have he' : y * y.derivative = 2 * z * z.derivative := by
    apply mul_left_cancel₀ (show (2 : Polynomial D) ≠ 0 by exact two_ne_zero)
    have he'' : C (2 : D) = (2 : Polynomial D) := C_ofNat 2
    rw [he''] at he
    linear_combination he
  have hf : y.derivative = 2*z*(y*z.derivative-z*y.derivative) := by
    linear_combination -y.derivative * h + y * he'
  by_contra hn
  have hn' : y.derivative ≠ 0 := derivative_ne_zero.mpr hn
  have hprod : (2 : Polynomial D)*z*(y*z.derivative-z*y.derivative) ≠ 0 := by
    rw [← hf]
    exact hn'
  have hzprod : (2 : Polynomial D) * z ≠ 0 := by
    intro hz
    simp [hz] at hprod
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at hzprod
  have hk : y*z.derivative-z*y.derivative ≠ 0 := by
    intro hk
    simp [hk] at hprod
  have hdeg := congrArg natDegree hf
  rw [natDegree_mul hzprod hk, natDegree_mul two_ne_zero hz, natDegree_ofNat,
    zero_add] at hdeg
  have hlt := natDegree_derivative_lt hn
  omega

end OMA.P_mo_405692

theorem OMA.solution : type_of% @OMA.S_mo_405692.main := by
  refine ⟨OMA.P_mo_405692.pell_nat, ?_⟩
  intro D _ _ _ R hR h0
  rintro ⟨u, hu, hupos, hall⟩
  let x : Polynomial D := X ^ (u.natDegree + 1)
  have hx : Admissible R x := by
    constructor
    · intro i
      simp only [x, coeff_X_pow]
      split <;> simp
    · simp [x, leadingCoeff_X_pow]
  obtain ⟨w, y, z, hw, hy, hz, hxu, hupper, hwy, hp⟩ := hall x hx
  have hydeg : y.natDegree = 0 := OMA.P_mo_405692.pell_constant y z hp
  have hwdeg : w.natDegree = 0 := by
    by_contra hn
    have hlt : y.natDegree < w.natDegree := by omega
    have hwpos : 0 ≤ w.leadingCoeff := hw.2
    unfold Below at hwy
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt)] at hwy
    exact (not_lt_of_ge (neg_nonpos.mpr hwpos)) hwy
  have hw1 : (w + 1).natDegree = 0 := by
    have h := natDegree_add_le w (1 : Polynomial D)
    simp [hwdeg] at h
    omega
  have hdeg : (u*(w+1)).natDegree < x.natDegree := by
    have h := natDegree_mul_le (p := u) (q := w+1)
    rw [hw1, add_zero] at h
    simp [x]
    omega
  unfold Below at hxu
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hdeg)] at hxu
  simp [x, leadingCoeff_X_pow] at hxu
  exact (not_lt_of_ge (zero_le_one : (0 : D) ≤ 1)) hxu
