import OMAStatements.S_arxiv_2611_23687
import Mathlib

/-!
The bracket gives `L m * c X = (c X - m) * L m`; by induction on the list, the reversed monomial
`P` satisfies `P * c X = (c X - n) * P`. By induction on polynomials, `P * c p = c (taylor (-n) p) * P`
for every polynomial `p`. For a rational function `f = num / denom`, the same relation for the
denominator yields the one for its inverse (the images of nonzero elements are invertible), and the
shift is computed by `RatFunc.liftAlgHom_apply`.
-/

open scoped OMA.S_arxiv_2611_23687 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts _ _ hweight f
  have hL : ∀ m : ℕ, Lneg m * coeff RatFunc.X =
      (coeff RatFunc.X - algebraMap OMA.S_arxiv_2611_23687.CentralField A (m : _)) * Lneg m :=
    fun m => by rw [sub_mul, ← bracket m]; abel
  have hlist : ∀ l : List ℕ, (l.map Lneg).prod * coeff RatFunc.X =
      (coeff RatFunc.X - algebraMap OMA.S_arxiv_2611_23687.CentralField A (l.sum : _)) *
        (l.map Lneg).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc, ih, ← mul_assoc (Lneg a),
        mul_sub, hL a, ← Algebra.commutes, Nat.cast_add, map_add, ← sub_mul, sub_sub, mul_assoc]
  have hPX0 := hlist parts.reverse
  rw [List.sum_reverse, hweight] at hPX0
  generalize (parts.reverse.map Lneg).prod = Pr at hPX0 ⊢
  have hX : Pr * coeff (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
      OMA.S_arxiv_2611_23687.Coeff Polynomial.X) =
      coeff (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
        OMA.S_arxiv_2611_23687.Coeff
        (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) Polynomial.X)) * Pr := by
    rw [Polynomial.taylor_X, map_add, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply OMA.S_arxiv_2611_23687.CentralField
        (Polynomial OMA.S_arxiv_2611_23687.CentralField) OMA.S_arxiv_2611_23687.Coeff,
      map_add, AlgHom.commutes, hPX0, map_neg, ← sub_eq_add_neg]
  have hmulX : ∀ q : Polynomial OMA.S_arxiv_2611_23687.CentralField,
      Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff q) =
        coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q)) * Pr →
      Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff (q * Polynomial.X)) =
        coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField))
            (q * Polynomial.X))) * Pr := by
    intro q hq
    rw [Polynomial.taylor_mul,
      map_mul (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
        OMA.S_arxiv_2611_23687.Coeff),
      map_mul (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
        OMA.S_arxiv_2611_23687.Coeff), map_mul coeff, map_mul coeff]
    calc Pr * (coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff q) *
          coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff Polynomial.X))
        = Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff q) *
          coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff Polynomial.X) := (mul_assoc _ _ _).symm
      _ = coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
            (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q)) *
          (Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff Polynomial.X)) := by
        rw [hq, mul_assoc]
      _ = _ := by rw [hX, mul_assoc]
  have hpoly : ∀ p : Polynomial OMA.S_arxiv_2611_23687.CentralField,
      Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff p) =
        coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) p)) * Pr := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.taylor_C, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply OMA.S_arxiv_2611_23687.CentralField
          (Polynomial OMA.S_arxiv_2611_23687.CentralField) OMA.S_arxiv_2611_23687.Coeff,
        AlgHom.commutes]
      exact (Algebra.commutes _ _).symm
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc]
      exact hmulX _ ih
  have hfin : ∀ p q : Polynomial OMA.S_arxiv_2611_23687.CentralField, q ≠ 0 →
      Pr * (coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff p) *
        coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹)) =
      coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) p)) *
        coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q))⁻¹) * Pr := by
    intro p q hq
    have hb : algebraMap _ OMA.S_arxiv_2611_23687.Coeff q ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective OMA.S_arxiv_2611_23687.CentralField)).2 hq
    have hb' : algebraMap _ OMA.S_arxiv_2611_23687.Coeff
        (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective OMA.S_arxiv_2611_23687.CentralField)).2
        (fun h => hq (Polynomial.taylor_injective _ (h.trans (map_zero _).symm)))
    have hinv : Pr * coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹) =
        coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff
          (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q))⁻¹) * Pr := by
      calc Pr * coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹)
          = coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff
              (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q))⁻¹) *
            coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
              (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q)) * Pr *
            coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹) := by
            rw [← map_mul coeff, show (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
              (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q))⁻¹ *
              algebraMap _ OMA.S_arxiv_2611_23687.Coeff
              (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q) = 1 from
              inv_mul_cancel₀ hb', map_one, one_mul]
        _ = coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff
              (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) q))⁻¹) *
            (Pr * coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)) *
            coeff ((algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹) := by
            rw [hpoly q, mul_assoc (coeff _) (coeff _) Pr]
        _ = _ := by
            rw [mul_assoc, mul_assoc, ← map_mul coeff,
              show algebraMap _ OMA.S_arxiv_2611_23687.Coeff q *
                (algebraMap _ OMA.S_arxiv_2611_23687.Coeff q)⁻¹ = 1 from mul_inv_cancel₀ hb,
              map_one, mul_one]
    rw [← mul_assoc, hpoly p,
      mul_assoc (coeff (algebraMap _ OMA.S_arxiv_2611_23687.Coeff
        (Polynomial.taylor (-(n : OMA.S_arxiv_2611_23687.CentralField)) p))) Pr, hinv,
      ← mul_assoc]
  rw [OMA.S_arxiv_2611_23687.shiftCoeff, RatFunc.liftAlgHom_apply, div_eq_mul_inv, map_mul]
  conv_lhs => rw [← RatFunc.num_div_denom f, div_eq_mul_inv, map_mul]
  exact hfin f.num f.denom (RatFunc.denom_ne_zero f)
