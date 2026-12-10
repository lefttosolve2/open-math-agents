import OMAReductions.R_oeis_a099617_R1_H2_R1
import Mathlib.Data.Nat.Choose.Dvd

-- Source: https://oeis.org/A099617
-- The iterated product rule is from @Ho2ru's reduction.

open Polynomial Finset
open scoped BigOperators

namespace EulerZigzagPrime

variable {p : ℕ} [Fact p.Prime]

private noncomputable def quad : (ZMod p)[X] := C (2 : ZMod p)⁻¹ * (X ^ 2 + 1)

private noncomputable def tangent : AddMonoid.End ((ZMod p)[X]) where
  toFun f := quad * f.derivative
  map_zero' := by simp
  map_add' f g := by simp [derivative_add, mul_add]

private theorem end_mul (a b : AddMonoid.End ((ZMod p)[X])) (f : (ZMod p)[X]) :
    (a * b) f = a (b f) := rfl

private theorem tangent_mul (f g : (ZMod p)[X]) :
    tangent (f * g) = tangent f * g + f * tangent g := by
  change quad * (f * g).derivative = quad * f.derivative * g + f * (quad * g.derivative)
  rw [derivative_mul]
  ring

private theorem tangent_C (c : ZMod p) : tangent (C c) = 0 := by
  change quad * (C c).derivative = 0
  simp

private theorem tangent_X : tangent (X : (ZMod p)[X]) = quad := by
  change quad * (X : (ZMod p)[X]).derivative = quad
  simp

private theorem tangent_pow_C (n : ℕ) (hn : 0 < n) (c : ZMod p) :
    (tangent ^ n) (C c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (tangent ^ (k + 1)) (C c) = 0
  rw [pow_succ, end_mul, tangent_C, map_zero]

private theorem tangent_pow_one (n : ℕ) (hn : 0 < n) :
    ((tangent (p := p)) ^ n) 1 = 0 := by
  simpa only [map_one] using tangent_pow_C n hn (1 : ZMod p)

private theorem quad_derivative (h2 : (2 : ZMod p) ≠ 0) :
    (quad : (ZMod p)[X]).derivative = X := by
  unfold quad
  rw [derivative_C_mul, derivative_add, derivative_one, add_zero, derivative_X_sq,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]

private theorem quad_eval (h2 : (2 : ZMod p) ≠ 0) : (quad : (ZMod p)[X]).eval 1 = 1 := by
  simp only [quad, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, one_pow]
  rw [show (1 : ZMod p) + 1 = 2 by ring, inv_mul_cancel₀ h2]

private theorem tangent_pow_mul (f g : (ZMod p)[X]) :
    (tangent ^ p) (f * g) = (tangent ^ p) f * g + f * (tangent ^ p) g := by
  let hp : p.Prime := Fact.out
  let term (j : ℕ) := p.choose j • ((tangent ^ (p - j)) f * (tangent ^ j) g)
  have hsum := OMA.R_oeis_a099617_R1_H2_R1.A099617.iterate_leibniz
    (tangent (p := p)) tangent_mul p f g
  change (tangent ^ p) (f * g) = ∑ j ∈ range (p + 1), term j at hsum
  rw [hsum]
  have hsub : ({0, p} : Finset ℕ) ⊆ range (p + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp
  rw [← sum_subset hsub (f := term)]
  · simp [term, sum_pair hp.ne_zero.symm]
  · intro j hj hout
    have hjp : j < p := by
      have hle := mem_range.mp hj
      simp only [mem_insert, mem_singleton, not_or] at hout
      omega
    have hj0 : j ≠ 0 := fun h => hout (by simp [h])
    have hc : (p.choose j : (ZMod p)[X]) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p)[X] p _).mpr (hp.dvd_choose_self hj0 hjp)
    simp only [term, nsmul_eq_mul, hc, zero_mul]

private theorem quad_image (h2 : (2 : ZMod p) ≠ 0) :
    (tangent ^ p) (quad : (ZMod p)[X]) = X * (tangent ^ p) X := by
  let hp : p.Prime := Fact.out
  rw [quad, tangent_pow_mul, tangent_pow_C p hp.pos, zero_mul, zero_add, map_add,
    tangent_pow_one p hp.pos, add_zero, pow_two, tangent_pow_mul]
  have hc : C (2 : ZMod p)⁻¹ * (C (2 : ZMod p)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  have hsplit : ((tangent ^ p) X * X + X * (tangent ^ p) X : (ZMod p)[X]) =
      C (2 : ZMod p) * (X * (tangent ^ p) X) := by rw [C_ofNat]; ring
  rw [hsplit, ← mul_assoc, hc, one_mul]

private noncomputable def factor : ℕ → (ZMod p)[X]
  | 0 => 1
  | n + 1 => X * factor n + quad * (factor n).derivative

private theorem tangent_pow_X (h2 : (2 : ZMod p) ≠ 0) (n : ℕ) :
    (tangent ^ (n + 1)) (X : (ZMod p)[X]) = quad * factor n := by
  induction n with
  | zero => simp [factor, tangent_X]
  | succ n ih =>
    rw [pow_succ', end_mul, ih]
    change quad * (quad * factor n : (ZMod p)[X]).derivative = quad * factor (n + 1)
    rw [derivative_mul, quad_derivative h2, factor]

private theorem factor_mod (n : ℕ) : (quad : (ZMod p)[X]) ∣ factor n - X ^ n := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨X * q + (factor n).derivative, ?_⟩
    rw [factor, pow_succ']
    linear_combination X * hq

private theorem quad_natDegree (h2 : (2 : ZMod p) ≠ 0) :
    (quad : (ZMod p)[X]).natDegree = 2 := by
  unfold quad
  rw [mul_comm, natDegree_mul_C (inv_ne_zero h2)]
  simpa only [map_one] using (natDegree_X_pow_add_C (R := ZMod p) (n := 2) (r := 1))

private theorem factor_deg (h2 : (2 : ZMod p) ≠ 0) (n : ℕ) :
    (factor n : (ZMod p)[X]).natDegree ≤ n := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    rw [factor]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · by_cases hn : n = 0
      · subst n
        simp [factor]
      exact natDegree_mul_le.trans (by
        rw [quad_natDegree h2]
        have := natDegree_derivative_le (factor n : (ZMod p)[X])
        omega)

private theorem factor_ne (h2 : (2 : ZMod p) ≠ 0) (n : ℕ) :
    (factor n : (ZMod p)[X]) ≠ 0 := by
  intro hz
  have hd := factor_mod (p := p) n
  rw [hz, zero_sub, dvd_neg] at hd
  have hc : IsCoprime (quad : (ZMod p)[X]) X := by
    refine ⟨C (2 : ZMod p), -X, ?_⟩
    unfold quad
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2, map_one, one_mul]
    ring
  have hu := (hc.pow_right (n := n)).isUnit_of_dvd hd
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨c, _, hc⟩ := hu
  have hdg := quad_natDegree h2
  rw [← hc, natDegree_C] at hdg
  omega

private theorem factor_const {q : (ZMod p)[X]} (hdeg : q.natDegree < p)
    (hder : q.derivative = 0) : q = C (q.coeff 0) := by
  ext i
  rcases i with _ | i
  · simp
  have hz : q.coeff (i + 1) * ((i + 1 : ℕ) : ZMod p) = 0 := by
    simpa only [coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one] using
      congrArg (fun f : (ZMod p)[X] => f.coeff i) hder
  by_cases hi : i + 1 ≤ q.natDegree
  · have hn : ((i + 1 : ℕ) : ZMod p) ≠ 0 := fun hh => by
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hh
      have := Nat.le_of_dvd (by omega : 0 < i + 1) hd
      omega
    simp [(mul_eq_zero.mp hz).resolve_right hn]
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i + 1)]

-- The pth iterate obeys Leibniz and commutes with the original derivation.
-- Together these identities force the remaining factor to have zero derivative.
private theorem prime_iterate_eval_ne (h2 : (2 : ZMod p) ≠ 0) :
    ((tangent ^ p) (X : (ZMod p)[X])).eval 1 ≠ 0 := by
  let hp : p.Prime := Fact.out
  obtain ⟨n, hpn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  change p = n + 1 at hpn
  have hx : (tangent ^ p) (X : (ZMod p)[X]) = quad * factor n := by
    simpa only [← hpn] using tangent_pow_X h2 n
  have hcomm : tangent ((tangent ^ p) (X : (ZMod p)[X])) = X * (tangent ^ p) X := by
    calc
      _ = (tangent ^ p) (tangent X) := by
        rw [← end_mul, ← end_mul, ← pow_succ', pow_succ]
      _ = _ := by rw [tangent_X, quad_image h2]
  rw [hx] at hcomm ⊢
  change quad * (quad * factor n : (ZMod p)[X]).derivative = X * (quad * factor n) at hcomm
  rw [derivative_mul, quad_derivative h2] at hcomm
  have hz : (quad : (ZMod p)[X]) * (quad * (factor n).derivative) = 0 := by
    linear_combination hcomm
  have hqn : (quad : (ZMod p)[X]) ≠ 0 := by
    intro hh
    have hd := quad_natDegree h2
    rw [hh, natDegree_zero] at hd
    omega
  have hd : (factor n : (ZMod p)[X]).derivative = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hqn)).resolve_left hqn
  have hc := factor_const ((factor_deg h2 n).trans_lt (by omega)) hd
  have hf := factor_ne h2 n
  rw [hc] at hf
  rw [eval_mul, quad_eval h2, one_mul, hc, eval_C]
  exact fun hh => hf (by simp [hh])

private theorem eval_tangent_recurrence (h2 : (2 : ZMod p) ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    2 * ((tangent ^ (m + 1)) (X : (ZMod p)[X])).eval 1 =
      ∑ j ∈ range (m + 1), (m.choose j : ZMod p) *
        ((tangent ^ j) (X : (ZMod p)[X])).eval 1 *
        ((tangent ^ (m - j)) (X : (ZMod p)[X])).eval 1 := by
  have hnext : (tangent ^ (m + 1)) (X : (ZMod p)[X]) =
      C (2 : ZMod p)⁻¹ * (tangent ^ m) (X * X) := by
    rw [pow_succ, end_mul, tangent_X, quad, pow_two]
    have hc (f : (ZMod p)[X]) (c : ZMod p) :
        (tangent ^ m) (C c * f) = C c * (tangent ^ m) f := by
      clear hm
      induction m with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', end_mul, end_mul, ih, tangent_mul,
          tangent_C, zero_mul, zero_add]
    rw [hc, map_add, tangent_pow_one m hm, add_zero]
  have hsum := OMA.R_oeis_a099617_R1_H2_R1.A099617.iterate_leibniz
    (tangent (p := p)) tangent_mul m X X
  change (tangent ^ m) (X * X) = ∑ j ∈ range (m + 1), m.choose j •
    ((tangent ^ (m - j)) X * (tangent ^ j) X) at hsum
  rw [hnext, eval_mul, eval_C, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have he := congrArg (evalRingHom (1 : ZMod p)) hsum
  simp only [map_sum, map_mul, map_natCast, nsmul_eq_mul, coe_evalRingHom] at he
  rw [he]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem eval_eq (h2 : (2 : ZMod p) ≠ 0) (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) (n : ℕ) :
    (E n : ZMod p) = ((tangent ^ n) (X : (ZMod p)[X])).eval 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · simp [h0]
    by_cases hm0 : m = 0
    · subst m
      rw [h1, Nat.cast_one, pow_one, tangent_X, quad_eval h2]
    have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have he := congrArg (fun a : ℕ => (a : ZMod p)) (hrec m hm)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at he
    apply mul_left_cancel₀ h2
    rw [he, eval_tangent_recurrence h2 m hm]
    refine sum_congr rfl fun j hj => ?_
    have hjm := mem_range.mp hj
    rw [ih j hjm, ih (m - j) (by omega)]

end EulerZigzagPrime

open EulerZigzagPrime in
theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R1.H1 := by
  intro E h0 h1 hrec p hp hp5 hd
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  exact prime_iterate_eval_ne h2 ((eval_eq h2 E h0 h1 hrec p).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
