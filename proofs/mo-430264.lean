import OMAStatements.S_mo_430264

/- Crux. For every p q : QPoly and k l : Int, the bracket of their weighted
   Laurent monomials has the coefficient specified in the statement:

   ∀ (p q : QPoly) (k l : Int),
     asPoly (spherePoissonTerm p q k l) * casPoly ^ negPower (k + l) =
       derivative (asPoly p * casPoly ^ negPower k) *
           (C (l : Rat) * (asPoly q * casPoly ^ negPower l)) -
         (C (k : Rat) * (asPoly p * casPoly ^ negPower k)) *
           derivative (asPoly q * casPoly ^ negPower l).

   Here asPoly interprets the rational coefficient list as a polynomial,
   casPoly = X - X ^ 2, and negPower k = (-k).toNat. -/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

open OMA.S_mo_430264
open Finset Polynomial

namespace OMA
noncomputable section

private def prune {A : Type} (test : A → Bool) : List A → List A
  | [] => []
  | a :: l => if (prune test l).isEmpty && test a then [] else a :: prune test l

private theorem prune_get {A : Type} (z : A) (test : A → Bool)
    (ht : ∀ a, test a = true ↔ a = z) (l : List A) (n : Nat) :
    ((prune test l)[n]?).getD z = (l[n]?).getD z := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [prune]
    split
    · rename_i h
      have ha := (ht a).1 ((Bool.and_eq_true_iff.mp h).2)
      have hl : prune test l = [] := by simpa using (Bool.and_eq_true_iff.mp h).1
      cases n with
      | zero => simpa using ha.symm
      | succ n => simpa [hl] using ih n
    · cases n with
      | zero => rfl
      | succ n => simpa only [List.getElem?_cons_succ] using ih n

private theorem prune_eq {A : Type} (z : A) (test : A → Bool)
    (ht : ∀ a, test a = true ↔ a = z) (l m : List A)
    (h : ∀ n : Nat, (l[n]?).getD z = (m[n]?).getD z) :
    prune test l = prune test m := by
  have hz (u : List A) (hu : ∀ n : Nat, (u[n]?).getD z = z) : prune test u = [] := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      have ha : a = z := hu 0
      rw [prune, ih (fun n => hu (n + 1)), (ht a).2 ha]
      rfl
  induction l generalizing m with
  | nil => exact (hz m fun n => (h n).symm).symm
  | cons a l ih =>
    cases m with
    | nil => exact hz _ h
    | cons b m =>
      have hab : a = b := h 0
      have hh : prune test l = prune test m := ih m fun n => h (n + 1)
      simp only [prune, hab, hh]

private theorem trim_rat (l : List Rat) : trimRat l = prune (· == 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [trimRat, prune, ih]

private theorem trim_poly (l : List QPoly) :
    trimPolyList l = prune (fun a : QPoly => a.coeffs.isEmpty) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [trimPolyList, prune, ih]

private theorem poly_empty (a : QPoly) : a.coeffs.isEmpty = true ↔ a = polyZero := by
  constructor
  · intro h
    cases a with
    | mk l hl =>
      have hh : l = [] := by simpa using h
      subst l
      rfl
  · rintro rfl
    rfl

private theorem poly_ext {p q : QPoly} (h : ∀ n, polyCoeff p n = polyCoeff q n) : p = q := by
  have hh := prune_eq 0 (· == 0) (fun a : Rat => beq_iff_eq) p.coeffs q.coeffs h
  rw [← trim_rat, ← trim_rat, p.trimmed, q.trimmed] at hh
  cases p with
  | mk l hl =>
    cases q with
    | mk m hm =>
      dsimp at hh
      subst m
      rfl

private theorem poly_of_coeff (d : Nat) (f : Nat → Rat) (n : Nat) :
    polyCoeff (polyOfFn d f) n = if n ≤ d then f n else 0 := by
  unfold polyCoeff polyOfFn
  dsimp only
  rw [trim_rat, prune_get 0 _ (fun a : Rat => beq_iff_eq)]
  rw [List.getElem?_map]
  split
  · rename_i hn
    rw [List.getElem?_range (by omega)]
    rfl
  · rename_i hn
    have hh : (List.range (d + 1))[n]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hh]
    rfl

private theorem coeff_vanish (p : QPoly) {n : Nat} (h : p.coeffs.length ≤ n) :
    polyCoeff p n = 0 := by
  rw [polyCoeff, List.getElem?_eq_none h]
  rfl

private def asPoly (p : QPoly) : Rat[X] :=
  ∑ i ∈ range p.coeffs.length, monomial i (polyCoeff p i)

private theorem asPoly_coeff (p : QPoly) (n : Nat) :
    (asPoly p).coeff n = polyCoeff p n := by
  classical
  simp only [asPoly, Polynomial.finset_sum_coeff, coeff_monomial]
  by_cases h : n < p.coeffs.length
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hn
      simp [hn]
    · simpa [h]
  · have hz : polyCoeff p n = 0 := coeff_vanish p (by omega)
    rw [hz]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    simp [show i ≠ n by omega]

private theorem asPoly_inj : Function.Injective asPoly := by
  intro p q h
  apply poly_ext
  intro n
  simpa only [asPoly_coeff] using congrArg (fun f : Rat[X] => f.coeff n) h

private theorem sum_rat (n : Nat) (f : Nat → Rat) :
    sumRat n f = ∑ i ∈ range (n + 1), f i := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih => rw [sumRat, ih, sum_range_succ (n := n + 1)]

private theorem asPoly_of (d : Nat) (f : Nat → Rat) (g : Rat[X])
    (h : ∀ n, (if n ≤ d then f n else 0) = g.coeff n) :
    asPoly (polyOfFn d f) = g := by
  ext n
  rw [asPoly_coeff, poly_of_coeff, h]

@[simp] private theorem asPoly_zero : asPoly polyZero = 0 := by
  simp [asPoly, polyZero]

@[simp] private theorem asPoly_one : asPoly polyOne = 1 := by
  apply asPoly_of
  intro n
  simp [coeff_one]

@[simp] private theorem asPoly_add (p q : QPoly) :
    asPoly (polyAdd p q) = asPoly p + asPoly q := by
  apply asPoly_of
  intro n
  rw [coeff_add, asPoly_coeff, asPoly_coeff]
  split
  · rfl
  · rename_i hn
    rw [coeff_vanish p (by omega), coeff_vanish q (by omega), zero_add]

@[simp] private theorem asPoly_neg (p : QPoly) :
    asPoly (polyNeg p) = -asPoly p := by
  apply asPoly_of
  intro n
  rw [coeff_neg, asPoly_coeff]
  split
  · rfl
  · rename_i hn
    rw [coeff_vanish p (by omega), neg_zero]

@[simp] private theorem asPoly_smul (r : Rat) (p : QPoly) :
    asPoly (polySmul r p) = C r * asPoly p := by
  apply asPoly_of
  intro n
  rw [coeff_C_mul, asPoly_coeff]
  split
  · rfl
  · rename_i hn
    rw [coeff_vanish p (by omega), mul_zero]

@[simp] private theorem asPoly_mul (p q : QPoly) :
    asPoly (polyMul p q) = asPoly p * asPoly q := by
  apply asPoly_of
  intro n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (asPoly p).coeff i * (asPoly q).coeff j)]
  simp only [asPoly_coeff, sum_rat]
  split
  · rfl
  · rename_i hn
    symm
    apply sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    by_cases hp : p.coeffs.length ≤ i
    · rw [coeff_vanish p hp, zero_mul]
    · rw [coeff_vanish q (by omega), mul_zero]

@[simp] private theorem asPoly_pow (p : QPoly) (n : Nat) :
    asPoly (polyPow p n) = asPoly p ^ n := by
  induction n with
  | zero => simp [polyPow]
  | succ n ih => simp [polyPow, ih, pow_succ']

@[simp] private theorem asPoly_deriv (p : QPoly) :
    asPoly (polyDeriv p) = derivative (asPoly p) := by
  apply asPoly_of
  intro n
  rw [coeff_derivative, asPoly_coeff]
  push_cast
  split
  · ring
  · rename_i hn
    rw [coeff_vanish p (by omega), zero_mul]

private def casPoly : Rat[X] := X - X ^ 2

@[simp] private theorem asPoly_cas : asPoly polyCas = casPoly := by
  apply asPoly_of
  intro n
  rw [casPoly, coeff_sub, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp

@[simp] private theorem asPoly_two : asPoly polyTwoUMinus1 = - derivative casPoly := by
  apply asPoly_of
  intro n
  simp only [casPoly, map_sub, derivative_X, derivative_X_pow, coeff_neg, coeff_sub,
    coeff_one, coeff_C_mul, coeff_X_pow]
  rcases n with _ | _ | n <;> norm_num

private theorem cas_nonzero : casPoly ≠ 0 := by
  intro h
  have hh := congrArg (fun p : Rat[X] => p.coeff 1) h
  norm_num [casPoly, coeff_sub, coeff_X, coeff_X_pow] at hh


private theorem get_range_default {A : Type} (z : A) (f : Nat → A) (B i : Nat) :
    (((List.range B).map f)[i]?).getD z = if i < B then f i else z := by
  rw [List.getElem?_map]
  split
  · rename_i h
    rw [List.getElem?_range h]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    rfl

private theorem sphere_ext {f g : SphereElem} (h : ∀ k, sphereCoeff f k = sphereCoeff g k) :
    f = g := by
  have hn := prune_eq polyZero (fun a : QPoly => a.coeffs.isEmpty) poly_empty f.neg g.neg
    (fun i => h (Int.negSucc i))
  have hp := prune_eq polyZero (fun a : QPoly => a.coeffs.isEmpty) poly_empty f.pos g.pos
    (fun i => h (Int.ofNat (i + 1)))
  rw [← trim_poly, ← trim_poly, f.neg_trimmed, g.neg_trimmed] at hn
  rw [← trim_poly, ← trim_poly, f.pos_trimmed, g.pos_trimmed] at hp
  have hz : f.zero = g.zero := h 0
  cases f
  cases g
  congr

private theorem sphere_of_coeff (B : Nat) (f : Int → QPoly) (k : Int) :
    sphereCoeff (sphereOfFn B f) k = if -(B : Int) ≤ k ∧ k ≤ B then f k else polyZero := by
  obtain (n | n) := k
  · cases n with
    | zero => simp [sphereCoeff, sphereOfFn]
    | succ n =>
      simp only [sphereCoeff, sphereOfFn]
      rw [trim_poly, prune_get _ _ poly_empty, get_range_default]
      have hh : n < B ↔ -(B : Int) ≤ ((n + 1 : Nat) : Int) ∧
          (((n + 1 : Nat) : Int) ≤ B) := by omega
      change (if n < B then f ((n + 1 : Nat) : Int) else polyZero) =
        if -(B : Int) ≤ ((n + 1 : Nat) : Int) ∧ (((n + 1 : Nat) : Int) ≤ B)
        then f ((n + 1 : Nat) : Int) else polyZero
      simpa only [← hh]
  · simp only [sphereCoeff, sphereOfFn]
    rw [trim_poly, prune_get _ _ poly_empty, get_range_default]
    have hh : n < B ↔ -(B : Int) ≤ Int.negSucc n ∧ Int.negSucc n ≤ B := by
      rw [Int.negSucc_eq]
      omega
    simpa only [← hh]

private theorem sphere_vanish (f : SphereElem) (k : Int)
    (h : ¬ (-(sphereBound f : Int) ≤ k ∧ k ≤ sphereBound f)) :
    sphereCoeff f k = polyZero := by
  obtain (n | n) := k
  · cases n with
    | zero =>
      change ¬ (-(sphereBound f : Int) ≤ 0 ∧ (0 : Int) ≤ sphereBound f) at h
      exfalso
      omega
    | succ n =>
      change (f.pos[n]?).getD polyZero = polyZero
      change ¬ (-(sphereBound f : Int) ≤ ((n + 1 : Nat) : Int) ∧
        (((n + 1 : Nat) : Int) ≤ sphereBound f)) at h
      rw [List.getElem?_eq_none (by unfold sphereBound at h; omega)]
      rfl
  · change (f.neg[n]?).getD polyZero = polyZero
    rw [Int.negSucc_eq] at h
    rw [List.getElem?_eq_none (by unfold sphereBound at h; omega)]
    rfl

private abbrev Laurent := AddMonoidAlgebra Rat[X] Int

private def negPower (k : Int) : Nat := (-k).toNat

private theorem abs_cast (k : Int) : (k.natAbs : Int) = if 0 ≤ k then k else -k := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    change ((n + 1 : Nat) : Int) = _
    rw [Int.negSucc_eq, if_neg (by omega)]
    push_cast
    ring

private theorem cas_split (k l : Int) :
    negPower k + negPower l = casExp k l + negPower (k + l) := by
  have a := abs_cast k
  have b := abs_cast l
  have c := abs_cast (k + l)
  unfold negPower casExp
  split at a <;> split at b <;> split at c <;> omega

private def weighted (f : SphereElem) (k : Int) : Rat[X] :=
  asPoly (sphereCoeff f k) * casPoly ^ negPower k

private def idx (B i : Nat) : Int := (i : Int) - (B : Int)

private def asLaurent (f : SphereElem) : Laurent :=
  ∑ i ∈ range (2 * sphereBound f + 1),
    AddMonoidAlgebra.single (idx (sphereBound f) i) (weighted f (idx (sphereBound f) i))

private def coeffAt (r : Int) : Laurent →+ Rat[X] where
  toFun p := p.coeff r
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem laurent_coe (B : Nat) (f : Int → Rat[X]) (r : Int) :
    (∑ i ∈ range (2 * B + 1), (AddMonoidAlgebra.single (idx B i) (f (idx B i)) : Laurent)).coeff r =
      if -(B : Int) ≤ r ∧ r ≤ B then f r else 0 := by
  classical
  change coeffAt r (∑ i ∈ range (2 * B + 1), _) = _
  rw [map_sum]
  change (∑ i ∈ range (2 * B + 1), (Finsupp.single (idx B i) (f (idx B i))) r) = _
  simp only [Finsupp.single_apply]
  split
  · rename_i h
    let j := (r + (B : Int)).toNat
    have hj : idx B j = r := by dsimp [idx, j]; omega
    have hj' : j < 2 * B + 1 := by dsimp [j]; omega
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i hi hn
      have hh : idx B i ≠ r := by unfold idx j at *; omega
      simp [hh]
    · simp [hj']
  · rename_i h
    apply Finset.sum_eq_zero
    intro i hi
    simp only [mem_range] at hi
    have hh : idx B i ≠ r := by unfold idx; omega
    simp [hh]

private theorem asLaurent_at (f : SphereElem) (k : Int) : (asLaurent f).coeff k = weighted f k := by
  rw [asLaurent, laurent_coe]
  split
  · rfl
  · rename_i h
    simp [weighted, sphere_vanish f k h]

private theorem single_mul_at (k r : Int) (p : Rat[X]) (g : Laurent) :
    (AddMonoidAlgebra.single k p * g).coeff r = p * g.coeff (r - k) := by
  classical
  rw [AddMonoidAlgebra.mul_apply, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · unfold Finsupp.sum
    rw [Finset.sum_eq_single (r - k)]
    · simp [show k + (r - k) = r by omega]
    · intro b hb h
      simp [show k + b ≠ r by omega]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  · unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i _
    simp [apply_ite]

private theorem laurent_conv (B : Nat) (f : Int → Rat[X]) (g : Laurent) (r : Int) :
    ((∑ i ∈ range (2 * B + 1), AddMonoidAlgebra.single (idx B i) (f (idx B i))) * g).coeff r =
      ∑ i ∈ range (2 * B + 1), f (idx B i) * g.coeff (r - idx B i) := by
  rw [Finset.sum_mul]
  change coeffAt r (∑ i ∈ range (2 * B + 1), _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => single_mul_at _ _ _ _)

private theorem weighted_vanish (f : SphereElem) (k : Int)
    (h : ¬ (-(sphereBound f : Int) ≤ k ∧ k ≤ sphereBound f)) : weighted f k = 0 := by
  simp [weighted, sphere_vanish f k h]

private theorem idx_bounds {B i : Nat} (hi : i ∈ range (2 * B + 1)) :
    -(B : Int) ≤ idx B i ∧ idx B i ≤ B := by
  simp only [mem_range] at hi
  unfold idx
  omega

private theorem coeff_outside_sum (f g : SphereElem) (r : Int)
    (h : ¬ (-((sphereBound f + sphereBound g : Nat) : Int) ≤ r ∧
        r ≤ ((sphereBound f + sphereBound g : Nat) : Int)))
    (i : Nat) (hi : i ∈ range (2 * sphereBound f + 1)) :
    weighted g (r - idx (sphereBound f) i) = 0 := by
  apply weighted_vanish
  have hh := idx_bounds hi
  omega

private theorem laurent_inj : Function.Injective asLaurent := by
  intro f g h
  apply sphere_ext
  intro k
  apply asPoly_inj
  have hh := congrArg (fun p : Laurent => p.coeff k) h
  simp only [asLaurent_at, weighted] at hh
  exact mul_right_cancel₀ (pow_ne_zero _ cas_nonzero) hh

private theorem sum_poly_range (B : Nat) (f : Int → QPoly) :
    asPoly (sumPolyRange B f) = ∑ i ∈ range (2 * B + 1), asPoly (f (idx B i)) := by
  unfold sumPolyRange
  generalize 2 * B = n
  induction n with
  | zero => simp [sumPolyRange.go, idx]
  | succ n ih =>
    rw [sumPolyRange.go, asPoly_add, ih, sum_range_succ (n := n + 1)]
    rfl

@[simp] private theorem laurent_add (f g : SphereElem) :
    asLaurent (sphereAdd f g) = asLaurent f + asLaurent g := by
  ext1 k
  change (asLaurent (sphereAdd f g)).coeff k = (asLaurent f).coeff k + (asLaurent g).coeff k
  simp only [asLaurent_at, weighted, sphereAdd, sphere_of_coeff]
  split
  · simp [add_mul]
  · rename_i h
    rw [sphere_vanish f k (by omega), sphere_vanish g k (by omega)]
    simp

@[simp] private theorem laurent_neg (f : SphereElem) :
    asLaurent (sphereNeg f) = -asLaurent f := by
  ext1 k
  change (asLaurent (sphereNeg f)).coeff k = -(asLaurent f).coeff k
  simp only [asLaurent_at, weighted, sphereNeg, sphere_of_coeff]
  split
  · simp
  · rename_i h
    simp [sphere_vanish f k h]

@[simp] private theorem laurent_smul (r : Rat) (f : SphereElem) :
    asLaurent (sphereSmul r f) = AddMonoidAlgebra.single 0 (C r) * asLaurent f := by
  ext1 k
  simp only [single_mul_at, sub_zero, asLaurent_at, weighted, sphereSmul, sphere_of_coeff]
  split
  · rw [asPoly_smul, mul_assoc]
  · rename_i h
    rw [sphere_vanish f k h]
    simp

@[simp] private theorem laurent_mul (f g : SphereElem) :
    asLaurent (sphereMul f g) = asLaurent f * asLaurent g := by
  ext1 r
  rw [asLaurent_at]
  unfold weighted
  rw [sphereMul, sphere_of_coeff]
  conv_rhs => rw [asLaurent, laurent_conv]
  simp only [asLaurent_at]
  split
  · rw [sum_poly_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [asPoly_mul, asPoly_pow, asPoly_cas, weighted]
    conv_rhs =>
      rw [mul_mul_mul_comm, ← pow_add, cas_split, pow_add, ← mul_assoc]
    rw [show idx (sphereBound f) i + (r - idx (sphereBound f) i) = r by omega]
  · rename_i h
    simp only [asPoly_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_outside_sum f g r h i hi, mul_zero]

@[simp] private theorem laurent_zero : asLaurent sphereZero = 0 := by
  ext1 k
  rw [asLaurent_at]
  change weighted sphereZero k = 0
  cases k with
  | ofNat n => cases n <;> change asPoly polyZero * _ = 0 <;> rw [asPoly_zero, zero_mul]
  | negSucc n => change asPoly polyZero * _ = 0; rw [asPoly_zero, zero_mul]

@[simp] private theorem laurent_one : asLaurent sphereOne = 1 := by
  ext1 k
  rw [asLaurent_at]
  change weighted sphereOne k = (Finsupp.single (0 : Int) (1 : Rat[X])) k
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change asPoly polyOne * casPoly ^ 0 = (Finsupp.single (0 : Int) (1 : Rat[X])) 0
      simp
    | succ n =>
      change asPoly polyZero * _ = (Finsupp.single (0 : Int) (1 : Rat[X])) ((n + 1 : Nat) : Int)
      rw [asPoly_zero, zero_mul, Finsupp.single_apply, if_neg (by omega)]
  | negSucc n =>
    change asPoly polyZero * _ = (Finsupp.single (0 : Int) (1 : Rat[X])) (Int.negSucc n)
    rw [asPoly_zero, zero_mul, Finsupp.single_apply, if_neg (by simp)]

private def scalarLaurent : Rat →+* Laurent where
  toFun r := AddMonoidAlgebra.single 0 (C r)
  map_zero' := by simp
  map_one' := by rw [map_one]; rfl
  map_add' r s := by rw [map_add, AddMonoidAlgebra.single_add]
  map_mul' r s := by rw [map_mul, AddMonoidAlgebra.single_mul_single, zero_add]

private theorem sphereAlg : IsQAlg sphereOps := by
  constructor <;> intros <;> apply laurent_inj <;>
    simp only [sphereOps, laurent_zero, laurent_one, laurent_add, laurent_mul, laurent_smul,
      laurent_neg]
  · exact add_assoc _ _ _
  · exact add_comm _ _
  · exact zero_add _
  · exact add_neg_cancel _
  · exact mul_assoc _ _ _
  · exact one_mul _
  · exact mul_one _
  · exact mul_add _ _ _
  · exact add_mul _ _ _
  · exact mul_add _ _ _
  · change scalarLaurent (_ + _) * _ = _
    rw [map_add, add_mul]
    rfl
  · change scalarLaurent (_ * _) * _ = _
    rw [map_mul, mul_assoc]
    rfl
  · change scalarLaurent 1 * _ = _
    rw [map_one, one_mul]
  · ring
  · ring


private def diagonal (F : Int → Rat[X] →+ Rat[X]) : Laurent →+ Laurent where
  toFun p := ⟨Finsupp.onFinset p.coeff.support (fun k => F k (p.coeff k)) (by
    intro k h
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact h (by rw [hz, map_zero]))⟩
  map_zero' := by
    ext1 k
    change F k 0 = 0
    exact map_zero _
  map_add' p q := by
    ext1 k
    change F k (p.coeff k + q.coeff k) = F k (p.coeff k) + F k (q.coeff k)
    exact map_add _ _ _

private theorem diagonal_at (F : Int → Rat[X] →+ Rat[X]) (p : Laurent) (k : Int) :
    (diagonal F p).coeff k = F k (p.coeff k) := rfl

private theorem diagonal_single (F : Int → Rat[X] →+ Rat[X]) (k : Int) (a : Rat[X]) :
    diagonal F (AddMonoidAlgebra.single k a) = AddMonoidAlgebra.single k (F k a) := by
  ext1 r
  rw [diagonal_at]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : k = r
  · subst r
    simp
  · simp [h]

private theorem laurent_induct (p : Laurent) {P : Laurent → Prop}
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ k a, P (AddMonoidAlgebra.single k a)) : P p := by
  rw [← AddMonoidAlgebra.sum_coeff_single p]
  unfold Finsupp.sum
  classical
  generalize p.coeff.support = s
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | insert k s h ih => rw [sum_insert h]; exact ha _ _ (hs _ _) ih

private theorem diagonal_leibniz (F : Int → Rat[X] →+ Rat[X])
    (hF : ∀ k l a b, F (k + l) (a * b) = F k a * b + a * F l b)
    (p q : Laurent) :
    diagonal F (p * q) = diagonal F p * q + p * diagonal F q := by
  induction p using laurent_induct with
  | hz => simp
  | ha a b ha hb => simp only [add_mul, map_add, ha, hb]; abel
  | hs k a =>
    induction q using laurent_induct with
    | hz => simp
    | ha b c hb hc => simp only [mul_add, map_add, hb, hc]; abel
    | hs l b =>
      simp only [AddMonoidAlgebra.single_mul_single, diagonal_single, hF,
        AddMonoidAlgebra.single_add]

private def polyEuler (k : Int) : Rat[X] →+ Rat[X] where
  toFun p := C (k : Rat) * p
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

private def du : Laurent →+ Laurent :=
  diagonal (fun _ => derivative.toAddMonoidHom)

private def dt : Laurent →+ Laurent := diagonal polyEuler

private theorem du_at (p : Laurent) (k : Int) :
    (du p).coeff k = derivative (p.coeff k) := rfl

private theorem dt_at (p : Laurent) (k : Int) :
    (dt p).coeff k = C (k : Rat) * p.coeff k := rfl

private theorem du_mul (p q : Laurent) : du (p * q) = du p * q + p * du q :=
  diagonal_leibniz _ (fun _ _ _ _ => derivative_mul) p q

private theorem dt_mul (p q : Laurent) : dt (p * q) = dt p * q + p * dt q := by
  apply diagonal_leibniz
  intro k l a b
  change C ((k + l : Int) : Rat) * (a * b) = C (k : Rat) * a * b + a * (C (l : Rat) * b)
  rw [Int.cast_add, map_add]
  ring

private theorem commute_derivs (p : Laurent) : du (dt p) = dt (du p) := by
  ext1 k
  rw [du_at, dt_at, dt_at, du_at, derivative_mul, derivative_C, zero_mul, zero_add]

private def bracket (p q : Laurent) : Laurent := du p * dt q - dt p * du q

private theorem diagonal_range (F : Int → Rat[X] →+ Rat[X]) (f : SphereElem) :
    diagonal F (asLaurent f) =
      ∑ i ∈ range (2 * sphereBound f + 1),
        AddMonoidAlgebra.single (idx (sphereBound f) i)
          (F (idx (sphereBound f) i) (weighted f (idx (sphereBound f) i))) := by
  simp only [asLaurent, map_sum, diagonal_single]

private theorem bracket_conv (f g : SphereElem) (r : Int) :
    (bracket (asLaurent f) (asLaurent g)).coeff r =
      ∑ i ∈ range (2 * sphereBound f + 1),
        let k := idx (sphereBound f) i
        let l := r - k
        derivative (weighted f k) * (C (l : Rat) * weighted g l) -
          (C (k : Rat) * weighted f k) * derivative (weighted g l) := by
  change (du (asLaurent f) * dt (asLaurent g)).coeff r -
    (dt (asLaurent f) * du (asLaurent g)).coeff r = _
  rw [show du (asLaurent f) = diagonal (fun _ => derivative.toAddMonoidHom) (asLaurent f) from rfl,
    show dt (asLaurent f) = diagonal polyEuler (asLaurent f) from rfl]
  rw [diagonal_range, diagonal_range,
    laurent_conv (sphereBound f) (fun k => derivative.toAddMonoidHom (weighted f k)) (dt (asLaurent g)) r,
    laurent_conv (sphereBound f) (fun k => polyEuler k (weighted f k)) (du (asLaurent g)) r,
    sum_sub_distrib]
  simp only [dt_at, du_at, asLaurent_at]
  rfl

private theorem sign_value (k l : Int) :
    poissonSign k l = (k : Rat) * (negPower l : Rat) - (l : Rat) * (negPower k : Rat) := by
  have hn (x : Int) (h : x < 0) : (negPower x : Rat) = -(x : Rat) := by
    have hh : ((negPower x : Nat) : Int) = -x := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hh
  have hp (x : Int) (h : 0 ≤ x) : negPower x = 0 := by unfold negPower; omega
  by_cases hk : k < 0 <;> by_cases hl : l < 0
  · simp [poissonSign, hn _ hk, hn _ hl, show ¬ k > 0 by omega, show ¬ l > 0 by omega]
    ring
  · rcases lt_or_eq_of_le (Int.le_of_not_gt hl) with h | h
    · simp [poissonSign, hn _ hk, hp _ (by omega : 0 ≤ l), hk, h, show ¬ k > 0 by omega]
      ring
    · subst l
      simp [poissonSign, negPower]
  · rcases lt_or_eq_of_le (Int.le_of_not_gt hk) with h | h
    · simp [poissonSign, hn _ hl, hp _ (by omega : 0 ≤ k), hl, h]
    · subst k
      simp [poissonSign, negPower]
  · simp [poissonSign, hl, hk, hp _ (by omega : 0 ≤ k), hp _ (by omega : 0 ≤ l)]

private theorem sign_when_zero (k l : Int) (h : casExp k l = 0) : poissonSign k l = 0 := by
  have hh := cas_split k l
  unfold negPower at hh
  unfold poissonSign
  split
  · rename_i hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    omega
  · split
    · rename_i hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      omega
    · rfl

private theorem pow_deriv_mul (a b : Nat) :
    derivative (casPoly ^ a) * casPoly ^ b =
      C (a : Rat) * derivative casPoly * casPoly ^ (a + b - 1) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [derivative_pow, show a + 1 - 1 = a by omega,
      show a + 1 + b - 1 = a + b by omega, pow_add]
    ring

private theorem weighted_poisson (p q : QPoly) (k l : Int) :
    asPoly (spherePoissonTerm p q k l) * casPoly ^ negPower (k + l) =
      derivative (asPoly p * casPoly ^ negPower k) *
          (C (l : Rat) * (asPoly q * casPoly ^ negPower l)) -
        (C (k : Rat) * (asPoly p * casPoly ^ negPower k)) *
          derivative (asPoly q * casPoly ^ negPower l) := by
  let a := negPower k
  let b := negPower l
  let m := casExp k l
  let c := negPower (k + l)
  let P := asPoly p
  let Q := asPoly q
  let K := C (k : Rat)
  let L := C (l : Rat)
  let S := C (poissonSign k l)
  change asPoly (spherePoissonTerm p q k l) * casPoly ^ c =
    derivative (P * casPoly ^ a) * (L * (Q * casPoly ^ b)) -
      (K * (P * casPoly ^ a)) * derivative (Q * casPoly ^ b)
  have hh : a + b = m + c := cas_split k l
  have hs : S = K * C (b : Rat) - L * C (a : Rat) := by
    dsimp only [S, K, L]
    rw [← map_mul, ← map_mul, ← map_sub, sign_value]
  have h₁ : derivative (P * casPoly ^ a) * (L * (Q * casPoly ^ b)) =
      L * (derivative P * Q) * casPoly ^ (a + b) +
        L * (P * Q) * (derivative (casPoly ^ a) * casPoly ^ b) := by
    rw [derivative_mul, pow_add]
    ring
  have h₂ : (K * (P * casPoly ^ a)) * derivative (Q * casPoly ^ b) =
      K * (P * derivative Q) * casPoly ^ (a + b) +
        K * (P * Q) * (derivative (casPoly ^ b) * casPoly ^ a) := by
    rw [derivative_mul, pow_add]
    ring
  rw [h₁, h₂, pow_deriv_mul, pow_deriv_mul, Nat.add_comm b a, hh]
  have hr : L * (derivative P * Q) * casPoly ^ (m + c) +
        L * (P * Q) * (C (a : Rat) * derivative casPoly * casPoly ^ (m + c - 1)) -
      (K * (P * derivative Q) * casPoly ^ (m + c) +
        K * (P * Q) * (C (b : Rat) * derivative casPoly * casPoly ^ (m + c - 1))) =
      (L * (derivative P * Q) - K * (P * derivative Q)) * casPoly ^ (m + c) -
        S * (P * Q) * (derivative casPoly * casPoly ^ (m + c - 1)) := by
    rw [hs]
    ring
  rw [hr]
  by_cases hm : m = 0
  · have hz : S = 0 := by simp [S, sign_when_zero k l hm]
    simp only [spherePoissonTerm, ← show m = casExp k l from rfl, if_pos hm,
      asPoly_add, asPoly_zero, add_zero, asPoly_mul, asPoly_smul, asPoly_neg,
      asPoly_deriv, asPoly_pow, asPoly_cas]
    change ((L * (derivative P * Q) + -(K * (P * derivative Q))) * casPoly ^ m) * casPoly ^ c = _
    rw [hm, hz]
    simp [sub_eq_add_neg]
  · simp only [spherePoissonTerm, ← show m = casExp k l from rfl, if_neg hm,
      asPoly_add, asPoly_mul, asPoly_smul, asPoly_neg, asPoly_deriv, asPoly_pow,
      asPoly_cas, asPoly_two]
    change ((L * (derivative P * Q) + -(K * (P * derivative Q))) * casPoly ^ m +
      S * (P * Q * (casPoly ^ (m - 1) * -derivative casPoly))) * casPoly ^ c = _
    rw [show m + c - 1 = (m - 1) + c by omega, pow_add (a := casPoly) m c,
      pow_add (a := casPoly) (m - 1) c]
    ring

@[simp] private theorem laurent_poisson (f g : SphereElem) :
    asLaurent (spherePoisson f g) = bracket (asLaurent f) (asLaurent g) := by
  ext1 r
  rw [asLaurent_at, bracket_conv]
  unfold weighted
  rw [spherePoisson, sphere_of_coeff]
  split
  · rw [sum_poly_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let k := idx (sphereBound f) i
    have h : k + (r - k) = r := by omega
    have hp := weighted_poisson (sphereCoeff f k) (sphereCoeff g (r - k)) k (r - k)
    rw [h] at hp
    exact hp
  · rename_i h
    simp only [asPoly_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    change derivative (weighted f (idx (sphereBound f) i)) *
        (C _ * weighted g (r - idx (sphereBound f) i)) -
        (C _ * weighted f (idx (sphereBound f) i)) *
          derivative (weighted g (r - idx (sphereBound f) i)) = 0
    simp [coeff_outside_sum f g r h i hi]

private def integrate : Rat[X] →+ Rat where
  toFun p := p.sum fun i a => a / ((i : Rat) + 1)
  map_zero' := by simp
  map_add' p q := by
    exact Polynomial.sum_add_index p q _ (fun _ => zero_div _) (fun _ _ _ => add_div _ _ _)

private theorem integrate_monomial (n : Nat) (a : Rat) :
    integrate (monomial n a) = a / ((n : Rat) + 1) := by
  change (monomial n a).sum (fun i b => b / ((i : Rat) + 1)) = _
  rw [Polynomial.sum_monomial_index a _ (zero_div _)]

private theorem integrate_smul (r : Rat) (p : Rat[X]) :
    integrate (C r * p) = r * integrate p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial n a => simp [C_mul_monomial, integrate_monomial, mul_div_assoc]

private theorem integrate_derivative (p : Rat[X]) :
    integrate (derivative p) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    abel
  | monomial n a =>
    cases n with
    | zero => simp [derivative_monomial, integrate_monomial]
    | succ n =>
      simp only [derivative_monomial, Nat.add_sub_cancel, integrate_monomial, Nat.cast_succ,
        eval_monomial, one_pow, mul_one, pow_succ, mul_zero, sub_zero]
      have hn : (n : Rat) + 1 ≠ 0 := by positivity
      field_simp

private theorem integrate_asPoly (p : QPoly) :
    integrate (asPoly p) = polyInt01 p := by
  rw [asPoly, map_sum, polyInt01, sum_rat]
  simp only [integrate_monomial, Int.cast_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one]
  rw [sum_range_succ (n := p.coeffs.length)]
  rw [coeff_vanish p le_rfl, zero_div, add_zero]

private def traceL : Laurent →+ Rat := integrate.comp (coeffAt 0)

private theorem trace_asLaurent (f : SphereElem) : traceL (asLaurent f) = sphereTrace0 f := by
  change integrate ((asLaurent f).coeff 0) = _
  rw [asLaurent_at]
  change integrate (asPoly f.zero * casPoly ^ 0) = polyInt01 f.zero
  rw [pow_zero, mul_one, integrate_asPoly]

private theorem trace_smul (r : Rat) (p : Laurent) :
    traceL (scalarLaurent r * p) = r * traceL p := by
  change integrate ((AddMonoidAlgebra.single 0 (C r) * p).coeff 0) =
    r * integrate (p.coeff 0)
  rw [single_mul_at, sub_zero, integrate_smul]

private theorem trace_dt (p : Laurent) : traceL (dt p) = 0 := by
  change integrate ((dt p).coeff 0) = 0
  rw [dt_at]
  simp

private theorem eval_weighted_neg (f : SphereElem) (k : Int) (hk : k < 0)
    (x : Rat) (hx : casPoly.eval x = 0) : (weighted f k).eval x = 0 := by
  have hn : negPower k ≠ 0 := by unfold negPower; omega
  simp [weighted, hx, zero_pow hn]

private theorem eval_weighted_dt (f g : SphereElem) (x : Rat) (hx : casPoly.eval x = 0) :
    ((asLaurent f * dt (asLaurent g)).coeff 0).eval x = 0 := by
  rw [asLaurent, laurent_conv, eval_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [dt_at, asLaurent_at, eval_mul, eval_mul]
  let k := idx (sphereBound f) i
  change (weighted f k).eval x * ((C ((0 - k : Int) : Rat)).eval x *
    (weighted g (0 - k)).eval x) = 0
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [eval_weighted_neg f k hk x hx, zero_mul]
  · simp [hk]
  · rw [eval_weighted_neg g (0 - k) (by omega) x hx, mul_zero, mul_zero]

private theorem trace_bracket (f g : SphereElem) :
    traceL (bracket (asLaurent f) (asLaurent g)) = 0 := by
  let p := asLaurent f
  let q := asLaurent g
  have h : bracket p q = du (p * dt q) - dt (p * du q) := by
    rw [bracket, du_mul, dt_mul, commute_derivs]
    ring
  change traceL (bracket p q) = 0
  rw [h, map_sub, trace_dt, sub_zero]
  change integrate ((du (p * dt q)).coeff 0) = 0
  rw [du_at, integrate_derivative]
  rw [eval_weighted_dt f g 1 (by simp [casPoly]), eval_weighted_dt f g 0 (by simp [casPoly]),
    sub_zero]

private theorem br_add_left (p q r : Laurent) :
    bracket (p + q) r = bracket p r + bracket q r := by
  simp only [bracket, map_add]
  ring

private theorem br_add_right (p q r : Laurent) :
    bracket p (q + r) = bracket p q + bracket p r := by
  simp only [bracket, map_add]
  ring

private theorem br_mul_left (p q r : Laurent) :
    bracket (p * q) r = p * bracket q r + q * bracket p r := by
  simp only [bracket, du_mul, dt_mul]
  ring

private theorem br_mul_right (p q r : Laurent) :
    bracket p (q * r) = q * bracket p r + r * bracket p q := by
  simp only [bracket, du_mul, dt_mul]
  ring

private theorem br_skew (p q : Laurent) : bracket p q = -bracket q p := by
  simp only [bracket]
  ring

private theorem br_scalar_left (r : Rat) (p : Laurent) : bracket (scalarLaurent r) p = 0 := by
  have hu : du (scalarLaurent r) = 0 := by
    change diagonal (fun _ => derivative.toAddMonoidHom) (AddMonoidAlgebra.single 0 (C r)) = 0
    rw [diagonal_single]
    change AddMonoidAlgebra.single 0 (derivative (C r)) = 0
    simp
  have ht : dt (scalarLaurent r) = 0 := by
    change diagonal polyEuler (AddMonoidAlgebra.single 0 (C r)) = 0
    rw [diagonal_single]
    change AddMonoidAlgebra.single 0 (C ((0 : Int) : Rat) * C r) = 0
    simp
  simp [bracket, hu, ht]

private theorem trace_sphere : IsHochschild0Cocycle sphereOps sphereTrace0 := by
  constructor
  · intro f g
    change sphereTrace0 (sphereAdd f g) = _
    simp only [← trace_asLaurent, laurent_add, map_add]
  constructor
  · intro r f
    change sphereTrace0 (sphereSmul r f) = _
    simp only [← trace_asLaurent, laurent_smul]
    exact trace_smul _ _
  · intro f g
    change sphereTrace0 (sphereMul f g) - sphereTrace0 (sphereMul g f) = 0
    simp only [← trace_asLaurent, laurent_mul, mul_comm (asLaurent f), sub_self]

private theorem tau_embed (f g h : SphereElem) :
    sphereCyclic2 f g h = traceL (asLaurent f * bracket (asLaurent g) (asLaurent h)) := by
  rw [sphereCyclic2, ← trace_asLaurent, laurent_mul, laurent_poisson]

private theorem cyclic_sphere : IsCyclic2Cocycle sphereOps sphereCyclic2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    simp only [sphereOps, tau_embed, laurent_add, add_mul, map_add]
  · intro r a b c
    simp only [sphereOps, tau_embed, laurent_smul, mul_assoc]
    exact trace_smul _ _
  · intro a b c d
    simp only [sphereOps, tau_embed, laurent_add, br_add_left, mul_add, map_add]
  · intro r a b c
    simp only [sphereOps, tau_embed, laurent_smul]
    change traceL (asLaurent a * bracket (scalarLaurent r * asLaurent b) (asLaurent c)) = _
    rw [br_mul_left, br_scalar_left, mul_zero, add_zero, mul_left_comm, trace_smul]
  · intro a b c d
    simp only [sphereOps, tau_embed, laurent_add, br_add_right, mul_add, map_add]
  · intro r a b c
    simp only [sphereOps, tau_embed, laurent_smul]
    change traceL (asLaurent a * bracket (asLaurent b) (scalarLaurent r * asLaurent c)) = _
    have hz : bracket (asLaurent b) (scalarLaurent r) = 0 := by
      rw [br_skew, br_scalar_left, neg_zero]
    rw [br_mul_right, hz, mul_zero, add_zero, mul_left_comm, trace_smul]
  · intro f g h
    have hz := trace_bracket g (sphereMul h f)
    rw [laurent_mul, br_mul_right, br_skew (asLaurent g) (asLaurent f)] at hz
    simp only [tau_embed]
    have hbr : asLaurent h * -bracket (asLaurent f) (asLaurent g) +
        asLaurent f * bracket (asLaurent g) (asLaurent h) =
        asLaurent f * bracket (asLaurent g) (asLaurent h) -
          asLaurent h * bracket (asLaurent f) (asLaurent g) := by ring
    rwa [hbr, map_sub, sub_eq_zero] at hz
  · intro f g h j
    simp only [hochschildB2, sphereOps, tau_embed, laurent_mul, ← map_sub, ← map_add]
    rw [br_mul_left, br_mul_right]
    convert traceL.map_zero using 1
    congr 1
    ring

private theorem norm_sphere : IsNormalized2Cocycle sphereOps sphereCyclic2 := by
  intro f g
  simpa only [sphereOps, tau_embed, laurent_one, one_mul] using trace_bracket f g

private theorem equivIdem {α : Type} (o : QAlgOps α) (H : IsQAlg o)
    (t : α → α → α → Rat) (T : IsCyclic2Cocycle o t)
    (a b : α) (ha : o.mul (o.mul a b) a = a) (hb : o.mul (o.mul b a) b = b) :
    t (o.mul a b) (o.mul a b) (o.mul a b) =
    t (o.mul b a) (o.mul b a) (o.mul b a) := by
  rcases T with ⟨_, _, _, _, _, _, cyc, coc⟩
  have hbe : o.mul b (o.mul a b) = b := (H.mul_assoc b a b).symm.trans hb
  have haf : o.mul a (o.mul b a) = a := (H.mul_assoc a b a).symm.trans ha
  have he : o.mul (o.mul a b) (o.mul a b) = o.mul a b := by
    rw [← H.mul_assoc, ha]
  have hf : o.mul (o.mul b a) (o.mul b a) = o.mul b a := by
    rw [← H.mul_assoc, hb]
  have h₁ := coc a b (o.mul a b) (o.mul a b)
  have h₂ := coc b a (o.mul b a) (o.mul b a)
  have h₃ := coc a b a b
  simp only [hochschildB2, ha, hb, hbe, haf, he, hf] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, cyc (o.mul a b) a b, cyc b (o.mul a b) a,
    cyc a (o.mul b a) b, cyc (o.mul b a) b a]

private theorem derivIdem {α : Type} (o : QAlgOps α) (H : IsQAlg o)
    (t : α → α → α → Rat) (T : IsCyclic2Cocycle o t)
    (e x : α) (he : IsIdempotent o e)
    (hx : o.add (o.mul e x) (o.mul x e) = x) :
    t x e e = 0 ∧ t x e e + t e x e + t e e x = 0 := by
  rcases T with ⟨A, S, A', S', A'', S'', cyc, coc⟩
  change o.mul e e = e at he
  have hcancel (a b : α) (h : o.add a b = a) : b = o.zero := by
    have hh := congrArg (o.add (o.neg a)) h
    rwa [← H.add_assoc, H.add_comm (o.neg a) a, H.add_neg, H.zero_add] at hh
  have hz : o.mul (o.mul e x) e = o.zero := by
    apply hcancel (o.mul e x)
    have h := congrArg (o.mul e) hx
    rwa [H.left_distrib, ← H.mul_assoc e e x, he, ← H.mul_assoc e x e] at h
  have tz (a b : α) : t a o.zero b = 0 := by
    have h := A' a o.zero o.zero b
    rw [H.zero_add] at h
    linarith
  have h1 := coc e (o.mul e x) e e
  have h2 := coc x e e e
  simp only [hochschildB2, ← H.mul_assoc e e x, he, hz, tz] at h1 h2
  have h3 := A (o.mul e x) (o.mul x e) e e
  rw [hx] at h3
  have h4 := cyc x e e
  have h5 := cyc e x e
  constructor <;> linarith

private theorem conjIdem {α : Type} (o : QAlgOps α) (H : IsQAlg o)
    (t : α → α → α → Rat) (T : IsCyclic2Cocycle o t)
    (e u v : α) (he : IsIdempotent o e)
    (hu : o.mul u v = o.one) (hv : o.mul v u = o.one) :
    t (o.mul (o.mul u e) v) (o.mul (o.mul u e) v) (o.mul (o.mul u e) v) = t e e e := by
  change o.mul e e = e at he
  have hp : o.mul v (o.mul u e) = e := by rw [← H.mul_assoc, hv, H.one_mul]
  have hab : o.mul (o.mul u e) (o.mul e v) = o.mul (o.mul u e) v := by
    rw [← H.mul_assoc, H.mul_assoc u e e, he]
  have hba : o.mul (o.mul e v) (o.mul u e) = e := by
    rw [H.mul_assoc, hp, he]
  have hh := equivIdem o H t T (o.mul u e) (o.mul e v)
    (by rw [hab, H.mul_assoc, hp, H.mul_assoc, he])
    (by rw [hba, ← H.mul_assoc, he])
  rwa [hab, hba] at hh

private theorem normalizedIdem {α : Type} (o : QAlgOps α) (H : IsQAlg o)
    (t : α → α → α → Rat) (T : IsCyclic2Cocycle o t) (N : IsNormalized2Cocycle o t) :
    t o.zero o.zero o.zero = 0 ∧ t o.one o.one o.one = 0 ∧
    (∀ e, IsIdempotent o e →
      t (o.add o.one (o.neg e)) (o.add o.one (o.neg e)) (o.add o.one (o.neg e)) = -t e e e) ∧
    (∀ e, IsIdempotent o e → t e e e ≠ 0 → e ≠ o.zero ∧ e ≠ o.one) := by
  rcases T with ⟨A, S, B, T, C, U, cyc, coc⟩
  have z (a b : α) : t o.zero a b = 0 := by
    have h := A o.zero o.zero a b
    rw [H.zero_add] at h
    linarith
  have n1 (a b c : α) : t (o.neg a) b c = -t a b c := by
    have h := A a (o.neg a) b c
    rw [H.add_neg, z] at h
    linarith
  have n2 (a b c : α) : t a (o.neg b) c = -t a b c := by
    rw [cyc a (o.neg b) c, cyc c a (o.neg b), n1, ← cyc c a b, ← cyc a b c]
  have n3 (a b c : α) : t a b (o.neg c) = -t a b c := by
    rw [cyc a b (o.neg c), n1, ← cyc a b c]
  have N2 (a b : α) : t a o.one b = 0 := by rw [cyc a o.one b, cyc b a o.one, N]
  have N3 (a b : α) : t a b o.one = 0 := by rw [cyc a b o.one, N]
  refine ⟨z _ _, N _ _, ?_, ?_⟩
  · intro e _
    simp only [A, B, C, n1, n2, n3, zero_add, add_zero, neg_neg, N2, N3]
    simp [N]
    exact N e e
  · intro e _ h
    exact ⟨fun he => h (he ▸ z _ _), fun he => h (he ▸ N _ _)⟩

private theorem group_rotate (G : Grp) (a b : G.Carrier) :
    G.mul a b = G.one ↔ G.mul b a = G.one := by
  have aux (x y : G.Carrier) (h : G.mul x y = G.one) : y = G.inv x := by
    have hh := congrArg (G.mul (G.inv x)) h
    rwa [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at hh
  constructor
  · intro h
    rw [aux a b h, G.mul_left_inv]
  · intro h
    rw [aux b a h, G.mul_left_inv]

private theorem group_coc (G : Grp) (d : DecidableEq G.Carrier)
    (c : G.Carrier → G.Carrier → Rat) (H : IsNormalizedGroup2Cocycle G c) :
    (∀ a b e, groupCyclic2Cocycle G d c a b e = groupCyclic2Cocycle G d c e a b) ∧
    (∀ a b e f,
      groupCyclic2Cocycle G d c (G.mul a b) e f -
      groupCyclic2Cocycle G d c a (G.mul b e) f +
      groupCyclic2Cocycle G d c a b (G.mul e f) -
      groupCyclic2Cocycle G d c (G.mul f a) b e = 0) ∧
    (∀ a b, groupCyclic2Cocycle G d c G.one a b = 0) := by
  obtain ⟨hc, hi⟩ := H
  have hzero (x y : G.Carrier) (h : G.mul x y = G.one) : c x y = 0 := by
    have hh := congrArg (G.mul (G.inv x)) h
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at hh
    rw [hh, hi]
  constructor
  · intro a b e
    have hr : G.mul (G.mul a b) e = G.one ↔ G.mul (G.mul e a) b = G.one := by
      rw [G.mul_assoc e a b]
      exact group_rotate G _ _
    unfold groupCyclic2Cocycle
    by_cases h : G.mul (G.mul a b) e = G.one
    · have h' : G.mul a (G.mul b e) = G.one := (G.mul_assoc a b e).symm.trans h
      rw [if_pos h, if_pos (hr.mp h)]
      have hh := hc a b e
      rw [hzero _ _ h, hzero _ _ h'] at hh
      linarith
    · rw [if_neg h, if_neg (hr.not.mp h)]
  constructor
  · intro a b e f
    have hr : G.mul (G.mul (G.mul a b) e) f = G.one ↔
        G.mul (G.mul (G.mul f a) b) e = G.one := by
      rw [G.mul_assoc f a b, G.mul_assoc f (G.mul a b) e]
      exact group_rotate G _ _
    unfold groupCyclic2Cocycle
    by_cases h : G.mul (G.mul (G.mul a b) e) f = G.one
    · have h₂ := ((G.mul_assoc a b e).symm ▸ h :
          G.mul (G.mul a (G.mul b e)) f = G.one)
      have h₃ := (G.mul_assoc (G.mul a b) e f).symm.trans h
      rw [if_pos h, if_pos h₂, if_pos h₃, if_pos (hr.mp h)]
      linarith [hc b e f]
    · have h₂ : G.mul (G.mul a (G.mul b e)) f ≠ G.one := by
        simpa only [← G.mul_assoc a b e] using h
      have h₃ : G.mul (G.mul a b) (G.mul e f) ≠ G.one := by
        simpa only [← G.mul_assoc (G.mul a b) e f] using h
      simp [h, h₂, h₃, hr.not.mp h]
  · intro a b
    unfold groupCyclic2Cocycle
    rw [G.one_mul]
    split
    · exact hzero _ _ ‹_›
    · rfl

private theorem zp (g : Int × Int) (n : Nat) :
    grpPow z2Grp g n = ((n : Int) * g.1, (n : Int) * g.2) := by
  induction n with
  | zero => simp [grpPow, z2Grp]
  | succ n ih =>
    have hh : grpPow z2Grp g (n + 1) = z2Grp.mul g (grpPow z2Grp g n) := rfl
    rw [hh, ih]
    change (g.1 + (n : Int) * g.1, g.2 + (n : Int) * g.2) = _
    apply Prod.ext <;> dsimp only <;> push_cast <;> ring

private theorem zfree : IsTorsionFree z2Grp := by
  intro g n hn h
  have h' := (zp g n).symm.trans h
  change ((n : Int) * g.1, (n : Int) * g.2) = (0, 0) at h'
  clear h
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  have hn' : (n : Int) ≠ 0 := by exact_mod_cast hn
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hn') ((mul_eq_zero.mp h2).resolve_left hn')

private theorem zcoc : IsNormalizedGroup2Cocycle z2Grp z2AreaCocycle := by
  constructor <;> intros <;> simp only [z2AreaCocycle, z2Grp, Int.cast_sub, Int.cast_mul,
    Int.cast_add, Int.cast_neg] <;> ring


private theorem add_cancel_zero {α : Type} {o : QAlgOps α} (H : IsQAlg o)
    {a b : α} (h : o.add a b = a) : b = o.zero := by
  have hh := congrArg (o.add (o.neg a)) h
  rwa [← H.add_assoc, H.add_comm (o.neg a) a, H.add_neg, H.zero_add] at hh

private theorem alg_mul_zero {α : Type} {o : QAlgOps α} (H : IsQAlg o) (a : α) :
    o.mul a o.zero = o.zero := by
  apply add_cancel_zero H
  simpa only [H.zero_add] using (H.left_distrib a o.zero o.zero).symm

private theorem alg_zero_mul {α : Type} {o : QAlgOps α} (H : IsQAlg o) (a : α) :
    o.mul o.zero a = o.zero := by
  apply add_cancel_zero H
  simpa only [H.zero_add] using (H.right_distrib o.zero o.zero a).symm

private theorem matrixAlg {α : Type} {o : QAlgOps α} (H : IsQAlg o) :
    IsQAlg (mat2Ops o) := by
  letI : Std.Associative o.add := ⟨H.add_assoc⟩
  letI : Std.Commutative o.add := ⟨H.add_comm⟩
  have az (a : α) : o.add a o.zero = a := (H.add_comm _ _).trans (H.zero_add _)
  constructor <;> intros <;> simp only [mat2Ops, H.add_assoc, H.add_comm, H.zero_add,
    H.add_neg, H.mul_assoc, H.one_mul, H.mul_one, H.left_distrib, H.right_distrib,
    H.smul_add, H.add_smul, H.mul_smul, H.one_smul, H.smul_mul_left, H.smul_mul_right,
    alg_mul_zero H, alg_zero_mul H, az] <;> first | rfl | congr 1 <;> ac_rfl

private theorem matrixTrace {α : Type} {o : QAlgOps α} {t : α → Rat}
    (T : IsHochschild0Cocycle o t) : IsHochschild0Cocycle (mat2Ops o) (mat2Trace0 t) := by
  rcases T with ⟨A, S, C⟩
  refine ⟨?_, ?_, ?_⟩
  · intros
    simp only [mat2Ops, mat2Trace0, A]
    abel
  · intros
    simp only [mat2Ops, mat2Trace0, S, mul_add]
  · intro x y
    apply sub_eq_zero.mpr
    have h (a b : α) := sub_eq_zero.mp (C a b)
    simp only [mat2Ops, mat2Trace0, A]
    rw [h x.a00 y.a00, h x.a01 y.a10, h x.a10 y.a01, h x.a11 y.a11]
    abel

private theorem matrixCyclic {α : Type} {o : QAlgOps α} {t : α → α → α → Rat}
    (T : IsCyclic2Cocycle o t) : IsCyclic2Cocycle (mat2Ops o) (mat2Cyclic2 t) := by
  rcases T with ⟨A, S, B, U, C, V, cyc, coc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (solve
    | intros
      simp only [mat2Cyclic2, sumBool, mat2Entry, mat2Ops, A, S, B, U, C, V, mul_add] <;> abel)
  · intro x y z
    simp only [mat2Cyclic2, sumBool, mat2Entry]
    rw [cyc x.a00 y.a00 z.a00, cyc x.a00 y.a01 z.a10, cyc x.a01 y.a10 z.a00,
      cyc x.a01 y.a11 z.a10, cyc x.a10 y.a00 z.a01, cyc x.a10 y.a01 z.a11,
      cyc x.a11 y.a10 z.a01, cyc x.a11 y.a11 z.a11]
    abel
  · intro w x y z
    simp only [hochschildB2, mat2Cyclic2, sumBool, mat2Entry, mat2Ops, A, B, C]
    have h (i j k l : Bool) := coc (mat2Entry w i j) (mat2Entry x j k)
      (mat2Entry y k l) (mat2Entry z l i)
    simp only [hochschildB2] at h
    have h0000 := h false false false false
    have h0001 := h false false false true
    have h0010 := h false false true false
    have h0011 := h false false true true
    have h0100 := h false true false false
    have h0101 := h false true false true
    have h0110 := h false true true false
    have h0111 := h false true true true
    have h1000 := h true false false false
    have h1001 := h true false false true
    have h1010 := h true false true false
    have h1011 := h true false true true
    have h1100 := h true true false false
    have h1101 := h true true false true
    have h1110 := h true true true false
    have h1111 := h true true true true
    simp only [mat2Entry] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111
    simp only [mat2Entry] at h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
    linear_combination (norm := abel) h0000 + h0001 + h0010 + h0011 + h0100 + h0101 + h0110 +
      h0111 + h1000 + h1001 + h1010 + h1011 + h1100 + h1101 + h1110 + h1111

private theorem matrixNorm {α : Type} {o : QAlgOps α} (H : IsQAlg o)
    {t : α → α → α → Rat} (T : IsCyclic2Cocycle o t) (N : IsNormalized2Cocycle o t) :
    IsNormalized2Cocycle (mat2Ops o) (mat2Cyclic2 t) := by
  have z (a b : α) : t o.zero a b = 0 := by
    have h := T.1 o.zero o.zero a b
    rw [H.zero_add] at h
    linarith
  have n (a b : α) : t o.one a b = 0 := N a b
  intro x y
  simp [mat2Cyclic2, sumBool, mat2Entry, mat2Ops, z, n]


deriving instance DecidableEq for QPoly, SphereElem, Mat2

private theorem bottComp : IsIdempotent (mat2Ops sphereOps) bottIdem := by
  change (mat2Ops sphereOps).mul bottIdem bottIdem = bottIdem
  decide +kernel

private theorem trivComp : IsIdempotent (mat2Ops sphereOps) trivIdem := by
  change (mat2Ops sphereOps).mul trivIdem trivIdem = trivIdem
  decide +kernel

private theorem bottTrace : mat2Trace0 sphereTrace0 bottIdem = 1 := by decide +kernel
private theorem trivTrace : mat2Trace0 sphereTrace0 trivIdem = 1 := by decide +kernel
private theorem bottCyc : mat2Cyclic2 sphereCyclic2 bottIdem bottIdem bottIdem = 1 := by decide +kernel
private theorem trivCyc : mat2Cyclic2 sphereCyclic2 trivIdem trivIdem trivIdem = 0 := by decide +kernel

private theorem bottNZ : bottIdem ≠ (mat2Ops sphereOps).zero := by
  intro h
  have hh := congrArg (fun p : Mat2 SphereElem => polyCoeff p.a00.zero 1) h
  revert hh
  decide

private theorem bottNO : bottIdem ≠ (mat2Ops sphereOps).one := by
  intro h
  have hh := congrArg (fun p : Mat2 SphereElem => polyCoeff p.a00.zero 1) h
  revert hh
  decide


end
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_430264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro α o h t T e x he hx
      exact derivIdem o h t T e x he hx
    · intro α o h t T a b ha hb
      exact equivIdem o h t T a b ha hb
    · intro α o h t T e u v he hu hv
      exact conjIdem o h t T e u v he hu hv
    · intro α o h t T N
      exact normalizedIdem o h t T N
  · exact ⟨group_coc, zfree, zcoc, by decide +kernel⟩
  · intro α o H
    exact ⟨matrixAlg H, fun _ => matrixTrace, fun _ => matrixCyclic, fun _ => matrixNorm H⟩
  · refine ⟨sphereAlg, trace_sphere, cyclic_sphere, norm_sphere, bottComp, trivComp,
      bottTrace, trivTrace, bottCyc, trivCyc, bottNZ, bottNO, ?_⟩
    rintro ⟨a, b, ha, hb, hab, hba⟩
    have h := equivIdem (mat2Ops sphereOps) (matrixAlg sphereAlg) (mat2Cyclic2 sphereCyclic2)
      (matrixCyclic cyclic_sphere) a b ha hb
    rw [hab, hba, bottCyc, trivCyc] at h
    exact one_ne_zero h
