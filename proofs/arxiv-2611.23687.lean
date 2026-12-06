import OMAStatements.S_arxiv_2611_23687
import Mathlib

/-!
# Shifting Virasoro rational coefficients through a partition monomial (arXiv:2611.23687)

Establishes `Lneg m * coeff f = coeff (shiftCoeff (-m) f) * Lneg m` on `RatFunc (RatFunc ℂ)`
by closing under `CentralField`-scalars, `RatFunc.X` (from `bracket`), sums, products, and
nonzero inverses (`RatFunc.num_div_denom`), then proves `shiftCoeff r₁ ∘ shiftCoeff r₂ =
shiftCoeff (r₁ + r₂)` and inducts on `parts`.
-/

open scoped OMA.S_arxiv_2611_23687

private lemma shiftCoeff_algebraMap (r : OMA.S_arxiv_2611_23687.CentralField)
    (P : Polynomial OMA.S_arxiv_2611_23687.CentralField) :
    OMA.S_arxiv_2611_23687.shiftCoeff r
        (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
          OMA.S_arxiv_2611_23687.Coeff P) =
      algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
        OMA.S_arxiv_2611_23687.Coeff (Polynomial.taylor r P) := by
  let x : OMA.S_arxiv_2611_23687.Coeff :=
    algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField) OMA.S_arxiv_2611_23687.Coeff P
  have hx : x.num = P * x.denom := by
    apply RatFunc.algebraMap_injective OMA.S_arxiv_2611_23687.CentralField
    rw [map_mul, eq_comm, ← eq_div_iff]
    · exact (RatFunc.num_div_denom x).symm
    · simpa using (RatFunc.algebraMap_injective _).ne (RatFunc.denom_ne_zero x)
  have hden0 : algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
      OMA.S_arxiv_2611_23687.Coeff (Polynomial.taylor r x.denom) ≠ 0 := by
    have ht : Polynomial.taylor r x.denom ≠ 0 := by
      simpa using (Polynomial.taylor_injective r).ne (RatFunc.denom_ne_zero x)
    simpa using (RatFunc.algebraMap_injective _).ne ht
  dsimp [OMA.S_arxiv_2611_23687.shiftCoeff]
  change (RatFunc.liftAlgHom _ _) x = _
  rw [RatFunc.liftAlgHom_apply]
  simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.taylorAlgHom_apply,
    IsScalarTower.coe_toAlgHom']
  have htx : Polynomial.taylorAlgHom r x.num =
      Polynomial.taylorAlgHom r P * Polynomial.taylorAlgHom r x.denom := by
    rw [hx, map_mul]
  simp only [Polynomial.taylorAlgHom_apply] at htx
  rw [htx, map_mul, mul_div_cancel_right₀ _ hden0]

private lemma shiftCoeff_X (r : OMA.S_arxiv_2611_23687.CentralField) :
    OMA.S_arxiv_2611_23687.shiftCoeff r RatFunc.X =
      RatFunc.X + algebraMap OMA.S_arxiv_2611_23687.CentralField OMA.S_arxiv_2611_23687.Coeff r := by
  rw [← RatFunc.algebraMap_X, shiftCoeff_algebraMap, Polynomial.taylor_X, map_add,
    RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private lemma ratFunc_induct {P : OMA.S_arxiv_2611_23687.Coeff → Prop}
    (hC : ∀ c : OMA.S_arxiv_2611_23687.CentralField,
      P (algebraMap OMA.S_arxiv_2611_23687.CentralField OMA.S_arxiv_2611_23687.Coeff c))
    (hX : P RatFunc.X)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b))
    (hinv : ∀ u : OMA.S_arxiv_2611_23687.Coeff, u ≠ 0 → P u → P u⁻¹)
    (f : OMA.S_arxiv_2611_23687.Coeff) : P f := by
  have hpoly : ∀ Q : Polynomial OMA.S_arxiv_2611_23687.CentralField,
      P (algebraMap (Polynomial OMA.S_arxiv_2611_23687.CentralField)
        OMA.S_arxiv_2611_23687.Coeff Q) := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact hC a
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | monomial n a hn =>
      rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      exact hmul _ _ hn hX
  rw [← RatFunc.num_div_denom f, div_eq_mul_inv]
  refine hmul _ _ (hpoly f.num) (hinv _ ?_ (hpoly f.denom))
  simpa using (RatFunc.algebraMap_injective _).ne (RatFunc.denom_ne_zero f)

private lemma shiftCoeff_comp (r₁ r₂ : OMA.S_arxiv_2611_23687.CentralField)
    (f : OMA.S_arxiv_2611_23687.Coeff) :
    OMA.S_arxiv_2611_23687.shiftCoeff r₁ (OMA.S_arxiv_2611_23687.shiftCoeff r₂ f) =
      OMA.S_arxiv_2611_23687.shiftCoeff (r₁ + r₂) f := by
  refine ratFunc_induct (P := fun g =>
    OMA.S_arxiv_2611_23687.shiftCoeff r₁ (OMA.S_arxiv_2611_23687.shiftCoeff r₂ g) =
      OMA.S_arxiv_2611_23687.shiftCoeff (r₁ + r₂) g) ?_ ?_ ?_ ?_ ?_ f
  · intro c; simp only [AlgHom.commutes]
  · simp only [shiftCoeff_X, map_add, AlgHom.commutes, add_assoc]
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro a b ha hb; simp only [map_mul, ha, hb]
  · intro u _ hu; simp only [map_inv₀, hu]

private lemma shiftCoeff_zero (f : OMA.S_arxiv_2611_23687.Coeff) :
    OMA.S_arxiv_2611_23687.shiftCoeff 0 f = f := by
  refine ratFunc_induct (P := fun g => OMA.S_arxiv_2611_23687.shiftCoeff 0 g = g)
    ?_ ?_ ?_ ?_ ?_ f
  · intro c; exact (OMA.S_arxiv_2611_23687.shiftCoeff 0).commutes c
  · simp [shiftCoeff_X]
  · intro a b ha hb; simp only [map_add, ha, hb]
  · intro a b ha hb; simp only [map_mul, ha, hb]
  · intro u _ hu; simp only [map_inv₀, hu]

private lemma single_commute {A : Type*} [Ring A] [Nontrivial A]
    [Algebra OMA.S_arxiv_2611_23687.CentralField A]
    (coeff : OMA.S_arxiv_2611_23687.Coeff →ₐ[OMA.S_arxiv_2611_23687.CentralField] A)
    (Lneg : ℕ → A)
    (bracket : ∀ m : ℕ, coeff RatFunc.X * Lneg m - Lneg m * coeff RatFunc.X =
      algebraMap OMA.S_arxiv_2611_23687.CentralField A (m : OMA.S_arxiv_2611_23687.CentralField) *
        Lneg m)
    (m : ℕ) (f : OMA.S_arxiv_2611_23687.Coeff) :
    Lneg m * coeff f =
      coeff (OMA.S_arxiv_2611_23687.shiftCoeff (-(m : OMA.S_arxiv_2611_23687.CentralField)) f) *
        Lneg m := by
  let r : OMA.S_arxiv_2611_23687.CentralField := -(m : OMA.S_arxiv_2611_23687.CentralField)
  refine ratFunc_induct (P := fun g => Lneg m * coeff g =
      coeff (OMA.S_arxiv_2611_23687.shiftCoeff r g) * Lneg m) ?_ ?_ ?_ ?_ ?_ f
  · intro c
    rw [(OMA.S_arxiv_2611_23687.shiftCoeff r).commutes c, coeff.commutes c]
    exact (Algebra.commutes c (Lneg m)).symm
  · rw [shiftCoeff_X, map_add, AlgHom.commutes]
    have hbr := bracket m
    have h1 : coeff RatFunc.X * Lneg m =
        algebraMap OMA.S_arxiv_2611_23687.CentralField A (m : OMA.S_arxiv_2611_23687.CentralField) *
          Lneg m + Lneg m * coeff RatFunc.X := sub_eq_iff_eq_add.mp hbr
    have h2 : Lneg m * coeff RatFunc.X = coeff RatFunc.X * Lneg m -
        algebraMap OMA.S_arxiv_2611_23687.CentralField A (m : OMA.S_arxiv_2611_23687.CentralField) *
          Lneg m := (eq_sub_of_add_eq' h1.symm)
    rw [h2, show r = -(m : OMA.S_arxiv_2611_23687.CentralField) from rfl, map_neg, add_mul,
      neg_mul, sub_eq_add_neg]
  · intro a b ha hb
    rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
  · intro a b ha hb
    calc Lneg m * coeff (a * b)
        = (Lneg m * coeff a) * coeff b := by rw [map_mul, mul_assoc]
      _ = (coeff (OMA.S_arxiv_2611_23687.shiftCoeff r a) * Lneg m) * coeff b := by rw [ha]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r a) * (Lneg m * coeff b) := by rw [mul_assoc]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r a) *
            (coeff (OMA.S_arxiv_2611_23687.shiftCoeff r b) * Lneg m) := by rw [hb]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r (a * b)) * Lneg m := by
            rw [← mul_assoc, ← map_mul, ← map_mul]
  · intro u hu huS
    have hc1 : coeff u * coeff u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
    have hc2 : coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u⁻¹) *
        coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hu, map_one, map_one]
    calc Lneg m * coeff u⁻¹
        = (coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u⁻¹) *
            coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u)) * (Lneg m * coeff u⁻¹) := by
          rw [hc2, one_mul]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u⁻¹) *
            ((coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u) * Lneg m) * coeff u⁻¹) := by
          simp only [mul_assoc]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u⁻¹) *
            ((Lneg m * coeff u) * coeff u⁻¹) := by rw [huS]
      _ = coeff (OMA.S_arxiv_2611_23687.shiftCoeff r u⁻¹) * Lneg m := by
          rw [mul_assoc (Lneg m), hc1, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts hpos hsorted hweight f
  subst hweight
  clear hpos hsorted
  induction parts generalizing f with
  | nil => simp [shiftCoeff_zero]
  | cons m ms ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, List.sum_cons, Nat.cast_add]
    rw [mul_assoc, single_commute coeff Lneg bracket m f, ← mul_assoc, ih]
    rw [shiftCoeff_comp, neg_add, add_comm (-(ms.sum : OMA.S_arxiv_2611_23687.CentralField)),
      mul_assoc]
