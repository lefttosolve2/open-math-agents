import OMAStatements.S_mo_490843
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_490843
noncomputable section

open Finset PowerSeries OMA.S_mo_490843
open scoped BigOperators Polynomial

private abbrev P := ℤ[X]
private abbrev Srs := PowerSeries P
private abbrev z : P := Polynomial.X
private abbrev Z : Srs := C z

private def tc : ℕ → ℕ → P
  | 0, _ => 1
  | n + 1, h => Polynomial.C (h + 1 : ℤ) * tc n h +
      z * ∑ i ∈ (range (n + 1)).attach, tc i.val h * tc (n - i.val) (h + 1)
termination_by n _ => n
decreasing_by
  · omega
  · exact mem_range.mp i.property
  · omega

private def tl (h : ℕ) : Srs := PowerSeries.mk (tc · h)

private lemma teq (h : ℕ) :
    tl h = 1 + X * (C (Polynomial.C (h + 1 : ℤ)) * tl h + Z * (tl h * tl (h + 1))) := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [tl, tc.eq_1]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, tl, coeff_mk]
    rw [tc.eq_2, Finset.sum_attach (range (n + 1)) (fun i => tc i h * tc (n - i) (h + 1))]

private def d (S : Srs) : Srs := PowerSeries.mk fun n => (coeff n S).derivative
private lemma dc (S : Srs) (n : ℕ) : coeff n (d S) = (coeff n S).derivative := coeff_mk _ _
private lemma da (S T : Srs) : d (S + T) = d S + d T := PowerSeries.ext fun _ => by simp [dc]
private lemma ds (S T : Srs) : d (S - T) = d S - d T := PowerSeries.ext fun _ => by simp [dc]
private lemma dC (p : P) : d (C p) = C p.derivative := PowerSeries.ext fun n => by by_cases h : n = 0 <;> simp [dc, coeff_C, h]
private lemma dX : d X = 0 := PowerSeries.ext fun n => by by_cases h : n = 1 <;> simp [dc, coeff_X, h]
private lemma d1 : d 1 = 0 := by rw [← map_one C, dC]; simp
private lemma dm (S T : Srs) : d (S * T) = d S * T + S * d T :=
  PowerSeries.ext fun _ => by simp only [dc, coeff_mul, map_add, Polynomial.derivative_sum, Polynomial.derivative_mul, sum_add_distrib]

private lemma dt (h : ℕ) : d (tl h) = X * (tl h)^2 * (tl (h + 1) + Z * d (tl (h + 1))) := by
  let K : Srs := 1 - X * (C (Polynomial.C (h + 1 : ℤ)) + Z * tl (h + 1))
  have hc : K * tl h = 1 := by have he := teq h; dsimp [K]; linear_combination he
  have hd : d K = -(X * (tl (h + 1) + Z * d (tl (h + 1)))) := by
    dsimp [K]; simp only [ds, d1, dm, dX, zero_mul, zero_add, da, dC, Polynomial.derivative_C, Polynomial.derivative_X, map_zero, map_one, one_mul, zero_sub]
  have hp : d (K * tl h) = 0 := hc ▸ d1
  rw [dm, hd] at hp; linear_combination tl h * hp - d (tl h) * hc

private lemma tsub (h : ℕ) : tl (h + 1) - tl h = X * tl h * tl (h + 1) * (1 + Z * (tl (h + 2) - tl (h + 1))) := by
  have h0 := teq h; have h1 := teq (h + 1)
  rw [Nat.cast_add, Nat.cast_one, map_add, map_one, map_add, map_one] at h1
  linear_combination tl h * h1 - tl (h + 1) * h0

private def er (h : ℕ) : Srs := d (tl h) - tl h * (tl (h + 1) - tl h)
private lemma eeq (h : ℕ) : er h = X * (Z * (tl h)^2 * er (h + 1)) := by unfold er; rw [dt, tsub h]; ring
private lemma ez (n h : ℕ) : coeff n (er h) = 0 := by
  induction n using Nat.strong_induction_on generalizing h with | h n ih =>
  cases n with
  | zero => rw [eeq]; simp
  | succ n =>
    rw [eeq, coeff_succ_X_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_eq_zero fun i _ => by rw [ih (n - i) (by omega) (h + 1), mul_zero]

private def SS : Srs := Z * tl 0
private lemma Seq : SS = Z + X * (Z * d SS + SS * SS) := by
  have h := teq 0; have he : er 0 = 0 := PowerSeries.ext (ez · 0)
  dsimp [er] at he; simp only [Nat.cast_zero, zero_add, map_one] at h he
  rw [SS, dm, dC, Polynomial.derivative_X, map_one, one_mul]; linear_combination Z * h - X * Z^2 * he

private def M (k : ℕ) : P →ₗ[ℤ] ℤ := Polynomial.lsum fun j => (j : ℤ)^k • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
private lemma Mm (k j : ℕ) (a : ℤ) : M k (Polynomial.monomial j a) = (j : ℤ)^k * a := by
  change (Polynomial.monomial j a).sum _ = _; rw [Polynomial.sum_monomial_index _ _ (by simp)]; rfl
private lemma Mz (k : ℕ) : M k z = 1 := by
  rw [show z = Polynomial.monomial 1 1 from Polynomial.monomial_one_one_eq_X.symm]; simp [Mm]

private lemma Mmul (k : ℕ) (p q : P) : M k (p * q) = ∑ j ∈ range (k + 1), (k.choose j : ℤ) * M j p * M (k - j) q := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hp' =>
    rw [add_mul, map_add, hp, hp', ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [map_add]; ring
  | monomial a x => induction q using Polynomial.induction_on' with
    | add _ _ hq hq' =>
      rw [mul_add, map_add, hq, hq', ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by rw [map_add]; ring
    | monomial b y =>
      simp only [Polynomial.monomial_mul_monomial, Mm, Nat.cast_add]; rw [add_pow, sum_mul]
      exact sum_congr rfl fun _ _ => by ring

private lemma Meu (k : ℕ) (p : P) : M k (z * p.derivative) = M (k + 1) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, Polynomial.derivative_add, mul_add, hp, hq]
  | monomial j a => cases j with
    | zero => rw [Polynomial.derivative_monomial, Mm]; simp
    | succ j =>
      rw [Polynomial.derivative_monomial_succ, show z = Polynomial.monomial 1 1 from Polynomial.monomial_one_one_eq_X.symm,
        Polynomial.monomial_mul_monomial, one_mul, Nat.add_comm 1 j]
      simp only [Mm, Nat.cast_succ, pow_succ]; ring

private lemma M0 (p : P) : M 0 p = Polynomial.eval 1 p := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp [Mm]

private lemma rmom (n k : ℕ) : (R n k : ℤ) = M k (coeff n SS) := by
  induction n using Nat.strong_induction_on generalizing k with | h n ih =>
  cases n with
  | zero =>
    have he := congrArg (coeff 0) Seq; simp at he; change constantCoeff SS = z at he
    rw [coeff_zero_eq_constantCoeff, he, Mz, R.eq_1, Nat.cast_one]
  | succ n =>
    have he := congrArg (coeff (n + 1)) Seq
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
    simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_add] at he
    rw [he, map_add, dc, Meu, map_sum, ← ih n (by omega), R.eq_2]; push_cast; congr 1
    rw [Finset.sum_attach (range (n + 1)) (fun i => ∑ j ∈ range (k + 1), (k.choose j : ℤ) * (R (n - i) j : ℤ) * (R i (k - j) : ℤ))]
    exact sum_congr rfl fun i hi => by
      rw [mul_comm (coeff i SS) (coeff (n - i) SS), Mmul]
      exact sum_congr rfl fun j _ => by rw [← ih i (mem_range.mp hi), ← ih (n - i) (by omega)]

private lemma spec (F : ℕ → PowerSeries ℤ) (hF : ∀ h : ℕ, F h = 1 + X * (C ((h + 1 : ℕ) : ℤ) * F h + F (h + 1) * F h)) (n h : ℕ) :
    Polynomial.eval 1 (coeff n (tl h)) = coeff n (F h) := by
  induction n using Nat.strong_induction_on generalizing h with | h n ih =>
  cases n with
  | zero =>
    have he := congrArg (coeff 0) (hF h)
    simp only [coeff_zero_eq_constantCoeff, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] at he
    simp [tl, tc.eq_1, coeff_zero_eq_constantCoeff, he]
  | succ n =>
    have he := congrArg (coeff (n + 1)) (hF h); have ht := congrArg (coeff (n + 1)) (teq h)
    rw [mul_comm (F (h + 1)) (F h)] at he
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ht
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add] at he ht
    rw [ht, he]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul, Polynomial.eval_finsetSum, ih n (by omega)]
    push_cast; congr 1; exact sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi), ih (n - i) (by omega)]

end
end OMA.P_mo_490843

theorem OMA.solution : type_of% @OMA.S_mo_490843.main := fun F hF _ =>
  open OMA.P_mo_490843 in by rw [rmom, M0, SS, PowerSeries.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_X, one_mul, spec F hF]
