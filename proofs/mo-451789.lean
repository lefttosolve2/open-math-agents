import OMAStatements.S_mo_451789
import Mathlib

namespace OMA.X_mo_451789
open OMA.S_mo_451789

lemma ad_eq {R : Type} [Ring R] (x : R) :
    ad x = ⇑(LinearMap.mulLeft ℤ x - LinearMap.mulRight ℤ x) := by
  funext y; simp [ad]

lemma part1 (R : Type) [Ring R] (x y : R) (m : ℕ) :
    (ad x)^[m] y = ∑ i ∈ Finset.range (m + 1),
        (-1) ^ i * (m.choose i : R) * x ^ (m - i) * y * x ^ i := by
  have hc : Commute (-LinearMap.mulRight ℤ x) (LinearMap.mulLeft ℤ x) :=
    ((LinearMap.commute_mulLeft_right x x).symm).neg_left
  rw [ad_eq, ← Module.End.coe_pow, sub_eq_neg_add, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [neg_pow, LinearMap.pow_mulRight, LinearMap.pow_mulLeft]
  simp only [Module.End.mul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    Module.End.natCast_apply, nsmul_eq_mul]
  have hcm : x ^ (m - i) * ((m.choose i : R) * y) = (m.choose i : R) * x ^ (m - i) * y := by
    rw [← mul_assoc, (Nat.cast_commute _ _).symm.eq]
  rcases Nat.even_or_odd i with h | h
  · simp [h.neg_one_pow, hcm, mul_assoc]
  · simp [h.neg_one_pow, hcm, mul_assoc]

lemma part2 (R : Type) [Ring R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x y : R) :
    (ad x)^[p] y = ad (x ^ p) y := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have hmid : ∑ i ∈ Finset.range (p - 1),
      (-1 : R) ^ (i + 1) * (p.choose (i + 1) : R) * x ^ (p - (i + 1)) * y * x ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have h0 : (p.choose (i + 1) : R) = 0 := by
      rw [CharP.cast_eq_zero_iff R p]
      exact hp.out.dvd_choose_self (by omega) (by omega)
    simp [h0]
  have hr : Finset.range p = Finset.range (p - 1 + 1) := by rw [hp1]
  rw [part1, Finset.sum_range_succ, hr, Finset.sum_range_succ', hmid, neg_one_pow_char R p]
  simp [ad, sub_eq_add_neg]

lemma part3 (R : Type) [Ring R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R) (k : ℕ) :
    (ad x)^[p ^ k] y = ad (x ^ (p ^ k)) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hf : (ad x)^[p ^ k] = ad (x ^ p ^ k) := funext ih
    rw [pow_succ, Function.iterate_mul, hf, part2, ← pow_mul]

end OMA.X_mo_451789

theorem OMA.solution : type_of% @OMA.S_mo_451789.main :=
  ⟨OMA.X_mo_451789.part1, fun R _ p _ _ x y => OMA.X_mo_451789.part2 R p x y,
    fun R _ p _ _ x y k => OMA.X_mo_451789.part3 R p x y k⟩
