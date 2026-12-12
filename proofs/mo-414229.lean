import OMAStatements.S_mo_414229
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Ring.GeomSum

open OMA.S_mo_414229
open Polynomial

namespace OMA.P_mo_414229

lemma factor {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * diffQuot P x y := by
  simp only [eval_eq_sum, diffQuot, Polynomial.sum, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub, ← geom_sum₂_mul x y k]
  ac_rfl

lemma diagonal {R : Type*} [CommRing R] (P : Polynomial R) (y : R) :
    diffQuot P y y = P.derivative.eval y := by
  simp only [diffQuot, derivative_apply, eval_sum, eval_mul, eval_C, eval_pow, eval_X]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro k _
  change P.coeff k * (∑ i ∈ Finset.range k, y ^ i * y ^ (k - 1 - i)) =
    P.coeff k * (k : R) * y ^ (k - 1)
  rw [geom_sum₂_self]
  ring

lemma taylor_remainder {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * r := by
  obtain ⟨r, hr⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add a h
  refine ⟨r, ?_⟩
  rw [← hr]
  ring

lemma quadratic {R : Type*} [CommRing R] (P : Polynomial R) (a u m : R)
    (hp : m ∣ P.eval a) (hu : m ∣ 1 - P.derivative.eval a * u) :
    let a1 := newtonStep P a u
    let u1 := newtonInvStep P a1 u
    m ∣ (a1 - a) ∧ m ^ 2 ∣ P.eval a1 ∧ m ^ 2 ∣ (1 - P.derivative.eval a1 * u1) := by
  let a1 := newtonStep P a u
  let j := a1 - a
  change m ∣ j ∧ m ^ 2 ∣ P.eval a1 ∧
    m ^ 2 ∣ (1 - P.derivative.eval a1 * newtonInvStep P a1 u)
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hu
  have hj : j = -u * P.eval a := by dsimp [j, a1, newtonStep]; ring
  have hjm : j = m * (-u * c) := by rw [hj, hc]; ring
  refine ⟨⟨-u * c, hjm⟩, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := taylor_remainder P a j
    have ha : a + j = a1 := by dsimp [j]; ring
    rw [ha] at hr
    refine ⟨d * c + (-u * c) ^ 2 * r, ?_⟩
    calc
      P.eval a1 = (1 - P.derivative.eval a * u) * P.eval a + j ^ 2 * r := by
        rw [hr, hj]
        ring
      _ = _ := by rw [hd, hc, hjm]; ring
  · let q := diffQuot P.derivative a1 a
    have hq : P.derivative.eval a1 - P.derivative.eval a = j * q :=
      factor P.derivative a1 a
    have he : 1 - P.derivative.eval a1 * u = m * (d - (-u * c) * q * u) := by
      calc
        1 - P.derivative.eval a1 * u =
          (1 - P.derivative.eval a * u) -
            (P.derivative.eval a1 - P.derivative.eval a) * u := by ring
        _ = _ := by rw [hd, hq, hjm]; ring
    refine ⟨(d - (-u * c) * q * u) ^ 2, ?_⟩
    calc
      1 - P.derivative.eval a1 * newtonInvStep P a1 u =
          (1 - P.derivative.eval a1 * u) ^ 2 := by unfold newtonInvStep; ring
      _ = _ := by rw [he, mul_pow]

end OMA.P_mo_414229

open OMA.P_mo_414229

theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨taylor_remainder, quadratic⟩⟩
  · intro K _ htwo V vmap v y hy hv
    refine ⟨⟨(y, v), hv.symm⟩, ⟨(-y, v), ?_⟩, rfl, rfl, ?_⟩
    · change (-y) ^ 2 = vmap v
      rw [hv]
      ring
    · intro heq
      have hs : y = -y := congrArg (fun p => p.val.1) heq
      apply mul_ne_zero htwo hy
      calc
        2 * y = y - (-y) := by ring
        _ = 0 := sub_eq_zero.mpr hs
  · intro K _ P Q hQ he
    have hd := congrArg Polynomial.natDegree he
    rw [natDegree_X_mul (pow_ne_zero 2 hQ), natDegree_pow, natDegree_pow] at hd
    omega
  · intro R _ P x y
    exact ⟨factor P x y, diagonal P y⟩
  · intro R _ _ P x y hd
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero, factor, mul_eq_zero, sub_eq_zero]
    · rintro ⟨hxy, h⟩
      subst x
      exact hd ((diagonal P y).symm.trans h)
  · intro R _ P Q a b
    constructor
    · apply Prod.ext
      · simp [evalDual, dualAdd]
      · simp [evalDual, dualAdd, add_mul]
    · apply Prod.ext
      · simp [evalDual, dualMul]
      · simp [evalDual, dualMul]
        ring
  · intro K _ P a w hd
    refine ⟨w / P.derivative.eval a, ?_, ?_⟩
    · simp [evalDual, mul_div_cancel₀ _ hd]
    · intro b hb
      apply (eq_div_iff hd).2
      simpa [evalDual, mul_comm] using congrArg Prod.snd hb
