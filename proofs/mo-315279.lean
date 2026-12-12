import OMAStatements.S_mo_315279

namespace OMA.P_mo_315279

open OMA.S_mo_315279

private lemma prod_zpow_const {R : Type} [CommRing R] {n : Nat}
    (s : Finset (Fin n)) (a : Rˣ) (b : Fin n -> Int) :
    Finset.prod s (fun i => a ^ (b i)) = a ^ (Finset.sum s b) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

private lemma negOneUnit_sq (R : Type) [CommRing R] :
    (negOneUnit R) ^ (2 : Nat) = 1 := by
  apply Units.ext
  change ((-1 : R) ^ (2 : Nat)) = 1
  simp [sq]

private lemma negOneUnit_zpow_sq (R : Type) [CommRing R] (k : Int) :
    ((negOneUnit R) ^ k) ^ (2 : Nat) = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, negOneUnit_sq, one_zpow]

private lemma residuePairing_mul_left {R : Type} [CommRing R] {n : Nat}
    (z1 z2 : Fin n -> Rˣ) (b : Fin n -> Int) :
    residuePairing (fun i => z1 i * z2 i) b = residuePairing z1 b * residuePairing z2 b := by
  unfold residuePairing
  simp_rw [mul_zpow]
  exact Finset.prod_mul_distrib

private lemma residuePairing_add_right {R : Type} [CommRing R] {n : Nat}
    (z : Fin n -> Rˣ) (b1 b2 : Fin n -> Int) :
    residuePairing z (fun i => b1 i + b2 i) = residuePairing z b1 * residuePairing z b2 := by
  unfold residuePairing
  simp_rw [zpow_add]
  exact Finset.prod_mul_distrib

private lemma residuePairing_scale_left {R : Type} [CommRing R] {n : Nat}
    (alpha : Rˣ) (z : Fin n -> Rˣ) (b : Fin n -> Int)
    (hb : Finset.sum Finset.univ b = 0) :
    residuePairing (fun i => alpha * z i) b = residuePairing z b := by
  rw [residuePairing_mul_left]
  unfold residuePairing
  rw [prod_zpow_const, hb, zpow_zero, one_mul]

private lemma tameSymbol_rescale {R : Type} [CommRing R] {n : Nat}
    (lam : Fin n -> Rˣ) (f u : CuspidalData R n) (i : Fin n) :
    tameSymbol (rescaleUniformizers lam f) (rescaleUniformizers lam u) i = tameSymbol f u i := by
  unfold tameSymbol rescaleUniformizers
  dsimp only
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  have hexp : (-u.ord i) * f.ord i + (-f.ord i) * (-u.ord i) = 0 := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm (u.ord i) (f.ord i)]
    exact Int.add_left_neg (f.ord i * u.ord i)
  have hcancel :
      (lam i) ^ ((-u.ord i) * f.ord i) * (lam i) ^ ((-f.ord i) * (-u.ord i)) = 1 := by
    rw [← zpow_add, hexp, zpow_zero]
  calc
    (negOneUnit R) ^ (f.ord i * u.ord i) *
        ((u.coeff i) ^ f.ord i * (lam i) ^ ((-u.ord i) * f.ord i)) *
        ((f.coeff i) ^ (-u.ord i) * (lam i) ^ ((-f.ord i) * (-u.ord i)))
      = ((negOneUnit R) ^ (f.ord i * u.ord i) * (u.coeff i) ^ f.ord i * (f.coeff i) ^ (-u.ord i)) *
        ((lam i) ^ ((-u.ord i) * f.ord i) * (lam i) ^ ((-f.ord i) * (-u.ord i))) := by ac_rfl
    _ = ((negOneUnit R) ^ (f.ord i * u.ord i) * (u.coeff i) ^ f.ord i * (f.coeff i) ^ (-u.ord i)) * 1 := by
        rw [hcancel]
    _ = (negOneUnit R) ^ (f.ord i * u.ord i) * (u.coeff i) ^ f.ord i * (f.coeff i) ^ (-u.ord i) := by
        rw [mul_one]

private lemma weilProduct_scale {R : Type} [CommRing R] {n : Nat}
    (alpha beta : Rˣ) (f u : CuspidalData R n) :
    weilProduct (scaleUnit alpha f) (scaleUnit beta u) = weilProduct f u := by
  unfold weilProduct tameSymbol scaleUnit
  dsimp only
  simp_rw [mul_zpow]
  have h1 :
      Finset.prod Finset.univ (fun i : Fin n =>
        (negOneUnit R) ^ (f.ord i * u.ord i) * (beta ^ f.ord i * (u.coeff i) ^ f.ord i) *
          (alpha ^ (-u.ord i) * (f.coeff i) ^ (-u.ord i))) =
      (Finset.prod Finset.univ (fun i : Fin n =>
        (negOneUnit R) ^ (f.ord i * u.ord i) * (u.coeff i) ^ f.ord i * (f.coeff i) ^ (-u.ord i))) *
      (Finset.prod Finset.univ (fun i : Fin n => beta ^ f.ord i)) *
      (Finset.prod Finset.univ (fun i : Fin n => alpha ^ (-u.ord i))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ac_rfl
  rw [h1, prod_zpow_const, f.sum_ord_zero, zpow_zero, mul_one]
  rw [prod_zpow_const]
  have hneg : Finset.sum Finset.univ (fun i : Fin n => -u.ord i) = 0 := by
    rw [Finset.sum_neg_distrib, u.sum_ord_zero, neg_zero]
  rw [hneg, zpow_zero, mul_one]

private lemma torusRep_pairing_eq {R : Type} [CommRing R] {n : Nat}
    (f u : CuspidalData R n) :
    residuePairing (torusRep f) u.ord =
      Finset.prod Finset.univ (fun i => (f.coeff i) ^ (-u.ord i)) := by
  unfold residuePairing torusRep
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact inv_zpow' (f.coeff i) (u.ord i)

private lemma weilProduct_relation {R : Type} [CommRing R] {n : Nat}
    (m : Int) (mVec : Fin n -> Int) (f u : CuspidalData R n)
    (hord : ∀ i : Fin n, f.ord i = m * mVec i)
    (hweil : weilProduct f u = 1) :
    (residuePairing (torusRep f) u.ord)⁻¹ =
      reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u ∧
    ((residuePairing (torusRep f) u.ord)⁻¹) ^ (2 : Nat) =
      (modularUnitProduct m mVec u) ^ (2 : Nat) := by
  have hprod :
      reciprocitySign R (fun i => m * mVec i) u.ord *
        modularUnitProduct m mVec u *
        residuePairing (torusRep f) u.ord = 1 := by
    rw [← hweil]
    unfold weilProduct tameSymbol reciprocitySign modularUnitProduct
    rw [torusRep_pairing_eq, ← prod_zpow_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hord i]
  have hinv :
      (residuePairing (torusRep f) u.ord)⁻¹ =
        reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u :=
    (eq_inv_of_mul_eq_one_left hprod).symm
  refine ⟨hinv, ?_⟩
  rw [hinv, mul_pow]
  unfold reciprocitySign
  rw [negOneUnit_zpow_sq, one_mul]

private lemma rescale_covariance {R : Type} [CommRing R] {n : Nat}
    (m : Int) (mVec : Fin n -> Int) (lam : Fin n -> Rˣ) (f u : CuspidalData R n)
    (hord : ∀ i : Fin n, f.ord i = m * mVec i) :
    (residuePairing (torusRep (rescaleUniformizers lam f)) (rescaleUniformizers lam u).ord)⁻¹ =
      (residuePairing (torusRep f) u.ord)⁻¹ *
        Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) ∧
    modularUnitProduct m mVec (rescaleUniformizers lam u) =
      modularUnitProduct m mVec u *
        Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) := by
  constructor
  · have hstep :
        residuePairing (torusRep (rescaleUniformizers lam f)) (rescaleUniformizers lam u).ord =
          residuePairing (torusRep f) u.ord *
            Finset.prod Finset.univ (fun i => (lam i) ^ (m * mVec i * u.ord i)) := by
      unfold residuePairing torusRep rescaleUniformizers
      dsimp only
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [mul_inv, mul_zpow, zpow_neg, inv_inv, ← zpow_mul, hord i]
    rw [hstep, mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact (zpow_neg (lam i) (m * mVec i * u.ord i)).symm
  · unfold modularUnitProduct rescaleUniformizers
    dsimp only
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [mul_zpow, ← zpow_mul]
    congr 2
    rw [Int.neg_mul, Int.mul_comm (u.ord i) (m * mVec i)]

private lemma scale_invariance_both {R : Type} [CommRing R] {n : Nat}
    (m : Int) (mVec : Fin n -> Int) (alpha beta : Rˣ) (f u : CuspidalData R n)
    (hm : Finset.sum Finset.univ mVec = 0) :
    residuePairing (torusRep (scaleUnit alpha f)) u.ord = residuePairing (torusRep f) u.ord ∧
    modularUnitProduct m mVec (scaleUnit beta u) = modularUnitProduct m mVec u := by
  constructor
  · have hrep : torusRep (scaleUnit alpha f) = fun i => alpha⁻¹ * torusRep f i := by
      funext i
      unfold torusRep scaleUnit
      dsimp only
      rw [mul_inv, mul_comm]
    rw [hrep]
    exact residuePairing_scale_left alpha⁻¹ (torusRep f) u.ord u.sum_ord_zero
  · unfold modularUnitProduct scaleUnit
    dsimp only
    simp_rw [mul_zpow]
    rw [Finset.prod_mul_distrib, prod_zpow_const]
    have hsum : Finset.sum Finset.univ (fun i => m * mVec i) = 0 := by
      rw [← Finset.mul_sum, hm, mul_zero]
    rw [hsum, zpow_zero, one_mul]

private theorem main_proof :
    (∀ (R : Type) [CommRing R] (n : Nat) (z1 z2 : Fin n -> Rˣ) (b1 b2 : Fin n -> Int),
      residuePairing (fun i => z1 i * z2 i) b1 = residuePairing z1 b1 * residuePairing z2 b1 ∧
      residuePairing z1 (fun i => b1 i + b2 i) = residuePairing z1 b1 * residuePairing z1 b2) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (alpha : Rˣ) (z : Fin n -> Rˣ) (b : Fin n -> Int),
      Finset.sum Finset.univ b = 0 ->
      residuePairing (fun i => alpha * z i) b = residuePairing z b) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (lam : Fin n -> Rˣ) (f u : CuspidalData R n) (i : Fin n),
      tameSymbol (rescaleUniformizers lam f) (rescaleUniformizers lam u) i = tameSymbol f u i) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (alpha beta : Rˣ) (f u : CuspidalData R n),
      weilProduct (scaleUnit alpha f) (scaleUnit beta u) = weilProduct f u) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (f u : CuspidalData R n),
      (∀ i : Fin n, f.ord i = m * mVec i) ->
      weilProduct f u = 1 ->
      (residuePairing (torusRep f) u.ord)⁻¹ =
        reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u ∧
      ((residuePairing (torusRep f) u.ord)⁻¹) ^ (2 : Nat) =
        (modularUnitProduct m mVec u) ^ (2 : Nat)) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (lam : Fin n -> Rˣ) (f u : CuspidalData R n),
      (∀ i : Fin n, f.ord i = m * mVec i) ->
      (residuePairing (torusRep (rescaleUniformizers lam f)) (rescaleUniformizers lam u).ord)⁻¹ =
        (residuePairing (torusRep f) u.ord)⁻¹ *
          Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) ∧
      modularUnitProduct m mVec (rescaleUniformizers lam u) =
        modularUnitProduct m mVec u *
          Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i)))) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (alpha beta : Rˣ) (f u : CuspidalData R n),
      Finset.sum Finset.univ mVec = 0 ->
      residuePairing (torusRep (scaleUnit alpha f)) u.ord = residuePairing (torusRep f) u.ord ∧
      modularUnitProduct m mVec (scaleUnit beta u) = modularUnitProduct m mVec u) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (f u1 u2 : CuspidalData R n),
      residuePairing (torusRep f) (mulCuspidal u1 u2).ord =
        residuePairing (torusRep f) u1.ord * residuePairing (torusRep f) u2.ord) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n z1 z2 b1 b2
    exact ⟨residuePairing_mul_left z1 z2 b1, residuePairing_add_right z1 b1 b2⟩
  · intro R _ n alpha z b hb
    exact residuePairing_scale_left alpha z b hb
  · intro R _ n lam f u i
    exact tameSymbol_rescale lam f u i
  · intro R _ n alpha beta f u
    exact weilProduct_scale alpha beta f u
  · intro R _ n m mVec f u hord hweil
    exact weilProduct_relation m mVec f u hord hweil
  · intro R _ n m mVec lam f u hord
    exact rescale_covariance m mVec lam f u hord
  · intro R _ n m mVec alpha beta f u hm
    exact scale_invariance_both m mVec alpha beta f u hm
  · intro R _ n f u1 u2
    exact residuePairing_add_right (torusRep f) u1.ord u2.ord

end OMA.P_mo_315279

theorem OMA.solution : type_of% @OMA.S_mo_315279.main :=
  OMA.P_mo_315279.main_proof
