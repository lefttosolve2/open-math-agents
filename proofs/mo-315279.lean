import OMAStatements.S_mo_315279
import Mathlib

/-!
All statements are identities in the commutative group of units.  Each product is
rewritten factor by factor (`mul_zpow`, `zpow_neg`, `zpow_mul`), split with
`Finset.prod_mul_distrib`, and the products of a constant base are collapsed with
`∏ a ^ b i = a ^ ∑ b i`, where the exponent sums vanish by hypothesis.
-/

open OMA.S_mo_315279 in
theorem OMA.solution : type_of% @OMA.S_mo_315279.main := by
  have hconst : ∀ (G : Type) [CommGroup G] (n : ℕ) (a : G) (b : Fin n → ℤ),
      ∏ i, a ^ b i = a ^ ∑ i, b i := by
    intro G _ n a b
    have h : ∀ s : Finset (Fin n), ∏ i ∈ s, a ^ b i = a ^ ∑ i ∈ s, b i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
    exact h Finset.univ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n z1 z2 b1 b2
    constructor
    · simp only [residuePairing, mul_zpow, Finset.prod_mul_distrib]
    · simp only [residuePairing, zpow_add, Finset.prod_mul_distrib]
  · intro R _ n alpha z b hb
    simp only [residuePairing, mul_zpow, Finset.prod_mul_distrib]
    rw [hconst Rˣ n alpha b, hb, zpow_zero, one_mul]
  · intro R _ n lam f u i
    have comm3 : ∀ N c L1 d L2 : Rˣ, L1 * L2 = 1 → N * (c * L1) * (d * L2) = N * c * d := by
      intro N c L1 d L2 h
      calc N * (c * L1) * (d * L2) = N * c * d * (L1 * L2) := by ac_rfl
        _ = N * c * d := by rw [h, mul_one]
    show negOneUnit R ^ (f.ord i * u.ord i) * (u.coeff i * lam i ^ (-u.ord i)) ^ (f.ord i) *
        (f.coeff i * lam i ^ (-f.ord i)) ^ (-u.ord i) =
      negOneUnit R ^ (f.ord i * u.ord i) * u.coeff i ^ f.ord i * f.coeff i ^ (-u.ord i)
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
    refine comm3 _ _ _ _ _ ?_
    rw [← zpow_add]
    have h : -u.ord i * f.ord i + -f.ord i * -u.ord i = 0 := by ring
    rw [h, zpow_zero]
  · intro R _ n alpha beta f u
    have comm4 : ∀ N B c A d : Rˣ, N * (B * c) * (A * d) = N * c * d * (B * A) := by
      intro N B c A d
      ac_rfl
    have h1 : ∀ i, tameSymbol (scaleUnit alpha f) (scaleUnit beta u) i =
        tameSymbol f u i * (beta ^ f.ord i * alpha ^ (-u.ord i)) := by
      intro i
      show negOneUnit R ^ (f.ord i * u.ord i) * (beta * u.coeff i) ^ (f.ord i) *
          (alpha * f.coeff i) ^ (-u.ord i) =
        negOneUnit R ^ (f.ord i * u.ord i) * u.coeff i ^ f.ord i * f.coeff i ^ (-u.ord i) *
          (beta ^ f.ord i * alpha ^ (-u.ord i))
      rw [mul_zpow, mul_zpow]
      exact comm4 _ _ _ _ _
    have e : weilProduct (scaleUnit alpha f) (scaleUnit beta u) =
        ∏ i, (tameSymbol f u i * (beta ^ f.ord i * alpha ^ (-u.ord i))) :=
      Finset.prod_congr rfl (fun i _ => h1 i)
    rw [e, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hconst Rˣ n beta f.ord,
      hconst Rˣ n alpha (fun i => -u.ord i), f.sum_ord_zero, Finset.sum_neg_distrib,
      u.sum_ord_zero, zpow_zero, neg_zero, zpow_zero, mul_one, mul_one]
    rfl
  · intro R _ n m mVec f u hf hW
    have pt : ∀ i, tameSymbol f u i =
        negOneUnit R ^ (m * mVec i * u.ord i) * u.coeff i ^ (m * mVec i) *
          (f.coeff i)⁻¹ ^ u.ord i := by
      intro i
      show negOneUnit R ^ (f.ord i * u.ord i) * u.coeff i ^ f.ord i * f.coeff i ^ (-u.ord i) =
        negOneUnit R ^ (m * mVec i * u.ord i) * u.coeff i ^ (m * mVec i) *
          (f.coeff i)⁻¹ ^ u.ord i
      rw [hf i, zpow_neg, inv_zpow]
    have e : weilProduct f u =
        ∏ i, (negOneUnit R ^ (m * mVec i * u.ord i) * u.coeff i ^ (m * mVec i) *
          (f.coeff i)⁻¹ ^ u.ord i) :=
      Finset.prod_congr rfl (fun i _ => pt i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      hconst Rˣ n (negOneUnit R) (fun i => m * mVec i * u.ord i)] at e
    have e' : weilProduct f u = reciprocitySign R (fun i => m * mVec i) u.ord *
        modularUnitProduct m mVec u * residuePairing (torusRep f) u.ord := e
    have first : (residuePairing (torusRep f) u.ord)⁻¹ =
        reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u :=
      inv_eq_of_mul_eq_one_left (e'.symm.trans hW)
    refine ⟨first, ?_⟩
    have hN : negOneUnit R ^ (2 : ℕ) = 1 := by
      ext
      simp [negOneUnit]
    have hS2 : reciprocitySign R (fun i => m * mVec i) u.ord ^ (2 : ℕ) = 1 := by
      unfold reciprocitySign
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, hN, one_zpow]
    rw [first, mul_pow, hS2, one_mul]
  · intro R _ n m mVec lam f u hf
    constructor
    · have pt : ∀ i, ((f.coeff i * lam i ^ (-f.ord i))⁻¹) ^ (u.ord i) =
          (f.coeff i)⁻¹ ^ (u.ord i) * lam i ^ (m * mVec i * u.ord i) := by
        intro i
        rw [hf i, mul_inv, mul_zpow, ← zpow_neg, neg_neg, ← zpow_mul]
      have e1 : residuePairing (torusRep (rescaleUniformizers lam f))
          (rescaleUniformizers lam u).ord =
          ∏ i, ((f.coeff i)⁻¹ ^ (u.ord i) * lam i ^ (m * mVec i * u.ord i)) :=
        Finset.prod_congr rfl (fun i _ => pt i)
      rw [e1, Finset.prod_mul_distrib, mul_inv]
      exact congrArg₂ (· * ·) rfl ((Finset.prod_inv_distrib _).symm.trans
        (Finset.prod_congr rfl (fun i _ => (zpow_neg _ _).symm)))
    · have pt : ∀ i, (u.coeff i * lam i ^ (-u.ord i)) ^ (m * mVec i) =
          u.coeff i ^ (m * mVec i) * lam i ^ (-(m * mVec i * u.ord i)) := by
        intro i
        rw [mul_zpow, ← zpow_mul,
          show -u.ord i * (m * mVec i) = -(m * mVec i * u.ord i) by ring]
      have e2 : modularUnitProduct m mVec (rescaleUniformizers lam u) =
          ∏ i, (u.coeff i ^ (m * mVec i) * lam i ^ (-(m * mVec i * u.ord i))) :=
        Finset.prod_congr rfl (fun i _ => pt i)
      rw [e2, Finset.prod_mul_distrib]
      rfl
  · intro R _ n m mVec alpha beta f u hm
    constructor
    · have pt : ∀ i, ((alpha * f.coeff i)⁻¹) ^ (u.ord i) =
          (f.coeff i)⁻¹ ^ (u.ord i) * alpha⁻¹ ^ (u.ord i) := by
        intro i
        rw [mul_inv, mul_zpow, mul_comm]
      have e1 : residuePairing (torusRep (scaleUnit alpha f)) u.ord =
          ∏ i, ((f.coeff i)⁻¹ ^ (u.ord i) * alpha⁻¹ ^ (u.ord i)) :=
        Finset.prod_congr rfl (fun i _ => pt i)
      rw [e1, Finset.prod_mul_distrib, hconst Rˣ n alpha⁻¹ u.ord, u.sum_ord_zero, zpow_zero,
        mul_one]
      rfl
    · have pt : ∀ i, (beta * u.coeff i) ^ (m * mVec i) =
          u.coeff i ^ (m * mVec i) * beta ^ (m * mVec i) := by
        intro i
        rw [mul_zpow, mul_comm]
      have e2 : modularUnitProduct m mVec (scaleUnit beta u) =
          ∏ i, (u.coeff i ^ (m * mVec i) * beta ^ (m * mVec i)) :=
        Finset.prod_congr rfl (fun i _ => pt i)
      rw [e2, Finset.prod_mul_distrib, hconst Rˣ n beta (fun i => m * mVec i),
        ← Finset.mul_sum, hm, mul_zero, zpow_zero, mul_one]
      rfl
  · intro R _ n f u1 u2
    simp only [residuePairing, mulCuspidal, zpow_add, Finset.prod_mul_distrib]
