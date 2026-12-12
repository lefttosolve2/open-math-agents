import OMAStatements.S_mo_344143
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Disproof of MathOverflow 344143

This file constructs two non-isomorphic regular Noetherian affine schemes `X = Spec A` and `Y =
  Spec B`
(smooth affine punctured elliptic curves over the rational function field `F_3(t)` defined by
`y^2 = x^3 - x^2 - t` and `y^2 = x^3 - x^2 - t^3`) whose pre-additive categories of
quasi-coherent left Grothendieck `D`-modules `DMod X` and `DMod Y` are additively equivalent.
Relative Frobenius embeds `B` into `A` as a free module of rank `3` sandwiched between `A` and
`A^3`, yielding a ring isomorphism `DiffOp A ≃+* M_3(DiffOp B)`, hence a Morita equivalence
between `ModuleCat (DiffOp A)` and `ModuleCat (DiffOp B)`, which lifts via affine `D`-affinity
to an additive equivalence `DMod X ≌ DMod Y`. Meanwhile, unit-group and valuation analysis shows
that `X ≅ Y` would force `t` to be a cube in `F_3(t)`, a contradiction.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace OMA.S_mo_344143

namespace Sol344143

universe u

/-! ### Section 1: Base field `k = ULift (F_3(t))` -/

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private abbrev PolyF3 : Type := Polynomial (ZMod 3)
private abbrev BaseK0 : Type := FractionRing PolyF3
private abbrev BaseK : Type u := ULift.{u} BaseK0

private noncomputable def upK : BaseK0 ≃+* BaseK.{u} where
  toFun a := ⟨a⟩
  invFun a := a.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance instCharPPolyF3 : CharP PolyF3 3 := Polynomial.charP
private instance instCharPBaseK0 : CharP BaseK0 3 :=
  ⟨fun n => by
    rw [← map_natCast (algebraMap PolyF3 BaseK0),
      map_eq_zero_iff _ (IsFractionRing.injective PolyF3 BaseK0)]
    exact CharP.cast_eq_zero_iff PolyF3 3 n⟩

private instance instCharPBaseK : CharP BaseK.{u} 3 :=
  ⟨fun n => by
    rw [show (n : BaseK.{u}) = upK.{u} (n : BaseK0) from rfl,
      map_eq_zero_iff upK.{u} upK.{u}.injective]
    exact CharP.cast_eq_zero_iff BaseK0 3 n⟩

private lemma three_eq_zero_R {R : Type*} [AddGroupWithOne R] [CharP R 3] : (3 : R) = 0 :=
  CharP.cast_eq_zero R 3

private lemma two_ne_zero_R {R : Type*} [NonAssocRing R] [Nontrivial R] [CharP R 3] :
    (2 : R) ≠ 0 := by
  intro h
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have h1 : (1 : R) = 0 := by
    have : (3 : R) - (2 : R) = 1 := by rw [show (3 : R) = (2 : R) + 1 by norm_num,
      add_sub_cancel_left]
    rw [← this, h3, h, sub_zero]
  exact one_ne_zero h1

private lemma add_pow_three_R {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 : R) * (a ^ 2 * b + a * b ^ 2) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h3, zero_mul, add_zero]

private lemma sub_pow_three_R {R : Type*} [CommRing R] [CharP R 3] (a b : R) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  calc (a - b) ^ 3 = a ^ 3 - b ^ 3 + (3 : R) * (a * b ^ 2 - a ^ 2 * b) := by ring
    _ = a ^ 3 - b ^ 3 := by rw [h3, zero_mul, add_zero]

private lemma neg_pow_three_R {R : Type*} [CommRing R] [CharP R 3] (a : R) :
    (-a) ^ 3 = -(a ^ 3) := by
  have := sub_pow_three_R (0 : R) a
  simpa using this

private lemma zmod3_cube (a : ZMod 3) : a ^ 3 = a := by
  fin_cases a <;> rfl

private noncomputable def t0 : BaseK0 := algebraMap PolyF3 BaseK0 Polynomial.X
private noncomputable def tK : BaseK.{u} := upK.{u} t0

private lemma tK_ne_zero : tK.{u} ≠ 0 := by
  intro h
  have h0 : t0 = 0 := upK.{u}.injective h
  exact Polynomial.X_ne_zero
    ((map_eq_zero_iff _ (IsFractionRing.injective PolyF3 BaseK0)).mp h0)

private lemma not_isSquare_neg_tK_pow {d : ℕ} (hd : d % 2 = 1) (s : BaseK.{u}) :
    s ^ 2 ≠ -(tK.{u} ^ d) := by
  intro hs
  have hs0 : s.down ^ 2 = -(t0 ^ d) := by
    apply upK.{u}.injective
    exact hs
  obtain ⟨⟨f, g⟩, hfg'⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) s.down
  have hg0 : (g : PolyF3) ≠ 0 := nonZeroDivisors.ne_zero g.2
  have hfg : algebraMap PolyF3 BaseK0 f = s.down * algebraMap PolyF3 BaseK0 (g : PolyF3) :=
    hfg'.symm
  have heq0 : algebraMap PolyF3 BaseK0 (f ^ 2) =
      algebraMap PolyF3 BaseK0 (-(Polynomial.X ^ d * (g : PolyF3) ^ 2)) := by
    simp only [map_pow, map_neg, map_mul, hfg, mul_pow, hs0, t0]
    ring
  have heq : f ^ 2 = -(Polynomial.X ^ d * (g : PolyF3) ^ 2) :=
    IsFractionRing.injective PolyF3 BaseK0 heq0
  have hrhs : -(Polynomial.X ^ d * (g : PolyF3) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero d Polynomial.X_ne_zero) (pow_ne_zero 2 hg0))
  have hf0 : f ≠ 0 := fun h => hrhs (by rw [← heq, h, zero_pow (by omega)])
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow,
    Polynomial.natDegree_mul (pow_ne_zero d Polynomial.X_ne_zero) (pow_ne_zero 2 hg0),
    Polynomial.natDegree_X_pow, Polynomial.natDegree_pow] at hdeg
  omega

private lemma not_isCube_tK (s : BaseK.{u}) : s ^ 3 ≠ tK.{u} := by
  intro hs
  have hs0 : s.down ^ 3 = t0 := upK.{u}.injective hs
  obtain ⟨⟨f, g⟩, hfg'⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) s.down
  have hg0 : (g : PolyF3) ≠ 0 := nonZeroDivisors.ne_zero g.2
  have hfg : algebraMap PolyF3 BaseK0 f = s.down * algebraMap PolyF3 BaseK0 (g : PolyF3) :=
    hfg'.symm
  have heq : f ^ 3 = Polynomial.X * (g : PolyF3) ^ 3 :=
    IsFractionRing.injective PolyF3 BaseK0 (by
      simp only [map_pow, map_mul, hfg, mul_pow, hs0, t0])
  have hrhs : Polynomial.X * (g : PolyF3) ^ 3 ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 hg0)
  have hf0 : f ≠ 0 := fun h => hrhs (by rw [← heq, h, zero_pow (by omega)])
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hg0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private lemma polyF3_cube_decomp (p : PolyF3) :
    ∃ p0 p1 p2 : PolyF3,
      p = p0 ^ 3 + p1 ^ 3 * Polynomial.X + p2 ^ 3 * Polynomial.X ^ 2 := by
  refine Polynomial.induction_on' p ?_ ?_
  · rintro q r ⟨q0, q1, q2, hq⟩ ⟨r0, r1, r2, hr⟩
    refine ⟨q0 + r0, q1 + r1, q2 + r2, ?_⟩
    simp only [add_pow_three_R, hq, hr]
    ring
  · intro n a
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have hmono : Polynomial.monomial n a =
        (Polynomial.monomial (n / 3) a) ^ 3 * Polynomial.X ^ (n % 3) := by
      rw [Polynomial.monomial_pow, zmod3_cube, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
        show n / 3 * 3 + n % 3 = n by omega]
    rcases hmod with h | h | h
    · refine ⟨Polynomial.monomial (n / 3) a, 0, 0, ?_⟩
      rw [hmono, h]; simp
    · refine ⟨0, Polynomial.monomial (n / 3) a, 0, ?_⟩
      rw [hmono, h]; simp
    · refine ⟨0, 0, Polynomial.monomial (n / 3) a, ?_⟩
      rw [hmono, h]; simp

private lemma polyF3_cube_coeff (p : PolyF3) (m : ℕ) : (p ^ 3).coeff (3 * m) = p.coeff m := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr
    rw [add_pow_three_R, Polynomial.coeff_add, Polynomial.coeff_add, hq, hr]
  · intro n a
    rw [Polynomial.monomial_pow, zmod3_cube, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = m
    · subst h; simp [mul_comm]
    · have h3 : n * 3 ≠ 3 * m := by omega
      simp [h, h3]

private lemma polyF3_cube_coeff_off (p : PolyF3) {k : ℕ} (hk : k % 3 ≠ 0) :
    (p ^ 3).coeff k = 0 := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr
    rw [add_pow_three_R, Polynomial.coeff_add, hq, hr, add_zero]
  · intro n a
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    have : n * 3 ≠ k := by omega
    simp [this]

private lemma polyF3_cube_unique {p0 p1 p2 : PolyF3}
    (h : p0 ^ 3 + p1 ^ 3 * Polynomial.X + p2 ^ 3 * Polynomial.X ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  refine ⟨Polynomial.ext fun m => ?_, Polynomial.ext fun m => ?_, Polynomial.ext fun m => ?_⟩
  · have hc := congrArg (fun q : PolyF3 => q.coeff (3 * m)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X_pow'] at hc
    rw [show p1 ^ 3 * Polynomial.X = p1 ^ 3 * Polynomial.X ^ 1 by ring,
      Polynomial.coeff_mul_X_pow'] at hc
    rw [polyF3_cube_coeff] at hc
    cases m with
    | zero => simpa using hc
    | succ m' =>
      have h1 : 3 * (m' + 1) - 1 = 3 * m' + 2 := by omega
      have h2 : 3 * (m' + 1) - 2 = 3 * m' + 1 := by omega
      simp only [show 1 ≤ 3 * (m' + 1) by omega, show 2 ≤ 3 * (m' + 1) by omega, ↓reduceIte,
        h1, h2] at hc
      rw [polyF3_cube_coeff_off p1 (by omega), polyF3_cube_coeff_off p2 (by omega)] at hc
      simpa using hc

  · have hc := congrArg (fun q : PolyF3 => q.coeff (3 * m + 1)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X] at hc
    rw [polyF3_cube_coeff_off p0 (by omega), polyF3_cube_coeff p1, zero_add,
      Polynomial.coeff_mul_X_pow'] at hc
    cases m with
    | zero => simpa using hc
    | succ m' =>
      simp only [show 2 ≤ 3 * (m' + 1) + 1 by omega, ↓reduceIte,
        show 3 * (m' + 1) + 1 - 2 = 3 * m' + 2 by omega] at hc
      rw [polyF3_cube_coeff_off p2 (by omega)] at hc
      simpa using hc
  · have hc := congrArg (fun q : PolyF3 => q.coeff (3 * m + 2)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_X_pow', show 2 ≤ 3 * m + 2 by omega, ↓reduceIte,
      show 3 * m + 2 - 2 = 3 * m by omega] at hc
    rw [polyF3_cube_coeff_off p0 (by omega),
      polyF3_cube_coeff_off p1 (show (3 * m + 1) % 3 ≠ 0 by omega),
      polyF3_cube_coeff p2] at hc
    simpa using hc

private lemma baseK_cube_decomp (a : BaseK.{u}) :
    ∃ a0 a1 a2 : BaseK.{u}, a = a0 ^ 3 + a1 ^ 3 * tK.{u} + a2 ^ 3 * tK.{u} ^ 2 := by
  obtain ⟨⟨f, g⟩, hfg_a⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) a.down
  have hg : IsLocalization.mk' BaseK0 f g = a.down :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr hfg_a.symm)
  obtain ⟨p0, p1, p2, hp⟩ := polyF3_cube_decomp (f * (g : PolyF3) ^ 2)
  let mkK : PolyF3 → BaseK.{u} := fun q => upK.{u} (IsLocalization.mk' BaseK0 q g)
  refine ⟨mkK p0, mkK p1, mkK p2, ?_⟩
  apply ULift.down_injective
  have hg0 : algebraMap PolyF3 BaseK0 (g : PolyF3) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective PolyF3 BaseK0)).mpr (nonZeroDivisors.ne_zero g.2)
  have hmk : ∀ q : PolyF3, (mkK q).down =
      algebraMap PolyF3 BaseK0 q / algebraMap PolyF3 BaseK0 (g : PolyF3) := fun q => by
    dsimp [mkK, upK]
    rw [IsLocalization.mk'_eq_mul_mk'_one, div_eq_mul_inv]
    congr 1
    exact eq_inv_of_mul_eq_one_left (by
      rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_self])
  change a.down = (mkK p0).down ^ 3 + (mkK p1).down ^ 3 * t0 + (mkK p2).down ^ 3 * t0 ^ 2
  rw [← hg, show IsLocalization.mk' BaseK0 f g = (mkK f).down from rfl]
  simp only [hmk, div_pow, t0]
  have hp' := congrArg (algebraMap PolyF3 BaseK0) hp
  simp only [map_mul, map_add, map_pow] at hp'
  field_simp
  linear_combination hp'

private lemma baseK_cube_unique {a0 a1 a2 : BaseK.{u}}
    (h : a0 ^ 3 + a1 ^ 3 * tK.{u} + a2 ^ 3 * tK.{u} ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  obtain ⟨⟨f0, g0⟩, hfg_0⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) a0.down
  have hg0 : IsLocalization.mk' BaseK0 f0 g0 = a0.down :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr hfg_0.symm)
  obtain ⟨⟨f1, g1⟩, hfg_1⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) a1.down
  have hg1 : IsLocalization.mk' BaseK0 f1 g1 = a1.down :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr hfg_1.symm)
  obtain ⟨⟨f2, g2⟩, hfg_2⟩ := IsLocalization.surj (nonZeroDivisors PolyF3) a2.down
  have hg2 : IsLocalization.mk' BaseK0 f2 g2 = a2.down :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr hfg_2.symm)
  have hsp : ∀ (x : BaseK.{u}) (f : PolyF3) (g : nonZeroDivisors PolyF3),
      IsLocalization.mk' BaseK0 f g = x.down →
      algebraMap PolyF3 BaseK0 f = x.down * algebraMap PolyF3 BaseK0 (g : PolyF3) :=
    fun _ _ _ hx => by rw [← hx, mul_comm, IsLocalization.mk'_spec']
  have hs0 := hsp a0 f0 g0 hg0
  have hs1 := hsp a1 f1 g1 hg1
  have hs2 := hsp a2 f2 g2 hg2
  have h0 : a0.down ^ 3 + a1.down ^ 3 * t0 + a2.down ^ 3 * t0 ^ 2 = 0 := upK.{u}.injective h
  let q0 : PolyF3 := f0 * (g1 : PolyF3) * (g2 : PolyF3)
  let q1 : PolyF3 := f1 * (g0 : PolyF3) * (g2 : PolyF3)
  let q2 : PolyF3 := f2 * (g0 : PolyF3) * (g1 : PolyF3)
  have hq : q0 ^ 3 + q1 ^ 3 * Polynomial.X + q2 ^ 3 * Polynomial.X ^ 2 = 0 := by
    apply IsFractionRing.injective PolyF3 BaseK0
    simp only [map_add, map_mul, map_pow, map_zero, q0, q1, q2, hs0, hs1, hs2]
    have : t0 = algebraMap PolyF3 BaseK0 Polynomial.X := rfl
    rw [← this]
    linear_combination
      (algebraMap PolyF3 BaseK0 (g0 : PolyF3) * algebraMap PolyF3 BaseK0 (g1 : PolyF3) *
        algebraMap PolyF3 BaseK0 (g2 : PolyF3)) ^ 3 * h0
  obtain ⟨hq0, hq1, hq2⟩ := polyF3_cube_unique hq
  have gn0 : (g0 : PolyF3) ≠ 0 := nonZeroDivisors.ne_zero g0.2
  have gn1 : (g1 : PolyF3) ≠ 0 := nonZeroDivisors.ne_zero g1.2
  have gn2 : (g2 : PolyF3) ≠ 0 := nonZeroDivisors.ne_zero g2.2
  have hf0 : f0 = 0 := by
    rcases mul_eq_zero.mp hq0 with h' | h'
    · exact (mul_eq_zero.mp h').resolve_right gn1
    · exact absurd h' gn2
  have hf1 : f1 = 0 := by
    rcases mul_eq_zero.mp hq1 with h' | h'
    · exact (mul_eq_zero.mp h').resolve_right gn0
    · exact absurd h' gn2
  have hf2 : f2 = 0 := by
    rcases mul_eq_zero.mp hq2 with h' | h'
    · exact (mul_eq_zero.mp h').resolve_right gn0
    · exact absurd h' gn1
  refine ⟨ULift.ext _ _ ?_, ULift.ext _ _ ?_, ULift.ext _ _ ?_⟩
  · change a0.down = 0; rw [← hg0, hf0, IsLocalization.mk'_zero]
  · change a1.down = 0; rw [← hg1, hf1, IsLocalization.mk'_zero]
  · change a2.down = 0; rw [← hg2, hf2, IsLocalization.mk'_zero]

/-! ### Section 2: Laurent polynomials `k[x, x^{-1}]` and degrees -/

private abbrev Laur : Type u := LaurentPolynomial BaseK.{u}

private lemma laur_C_injective : Function.Injective (LaurentPolynomial.C (R := BaseK.{u})) :=
  fun a b h => by simpa using congrArg (fun p : Laur.{u} => p.coeff 0) h

private lemma C_mul_T_ne_zero {a : BaseK.{u}} (ha : a ≠ 0) (m : ℤ) :
    LaurentPolynomial.C a * LaurentPolynomial.T m ≠ 0 := fun h => ha (by
  have := congrArg (fun p : Laur.{u} => p.coeff m) h
  simpa [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] using this)

private lemma coeff_CT (a : BaseK.{u}) (m n : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff n = if m = n then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private instance instCharPLaur : CharP Laur.{u} 3 :=
  ⟨fun n => by
    rw [show (n : Laur.{u}) =
      LaurentPolynomial.C (n : BaseK.{u}) from (map_natCast LaurentPolynomial.C n).symm,
      map_eq_zero_iff _ laur_C_injective]
    exact CharP.cast_eq_zero_iff BaseK.{u} 3 n⟩

private noncomputable def degTop (p : Laur.{u}) : ℤ :=
  if h : p =
    0 then 0 else p.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (mt
      AddMonoidAlgebra.coeff_eq_zero.mp h))

private noncomputable def ordBot (p : Laur.{u}) : ℤ :=
  if h : p =
    0 then 0 else p.coeff.support.min' (Finsupp.support_nonempty_iff.mpr (mt
      AddMonoidAlgebra.coeff_eq_zero.mp h))

private lemma coeff_degTop_ne_zero {p : Laur.{u}} (hp : p ≠ 0) : p.coeff (degTop p) ≠ 0 := by
  have hm : degTop p ∈ p.coeff.support := by
    simp only [degTop, hp, ↓reduceDIte]
    exact Finset.max'_mem _ _
  exact Finsupp.mem_support_iff.mp hm

private lemma coeff_ordBot_ne_zero {p : Laur.{u}} (hp : p ≠ 0) : p.coeff (ordBot p) ≠ 0 := by
  have hm : ordBot p ∈ p.coeff.support := by
    simp only [ordBot, hp, ↓reduceDIte]
    exact Finset.min'_mem _ _
  exact Finsupp.mem_support_iff.mp hm

private lemma coeff_eq_zero_of_gt_degTop {p : Laur.{u}} {n : ℤ} (hp : p ≠ 0) (hn : degTop p < n) :
    p.coeff n = 0 := by
  by_contra h
  have hm : n ∈ p.coeff.support := Finsupp.mem_support_iff.mpr h
  have hle : n ≤ degTop p := by
    simp only [degTop, hp, ↓reduceDIte]
    exact Finset.le_max' _ n hm
  omega

private lemma coeff_eq_zero_of_lt_ordBot {p : Laur.{u}} {n : ℤ} (hp : p ≠ 0) (hn : n < ordBot p) :
    p.coeff n = 0 := by
  by_contra h
  have hm : n ∈ p.coeff.support := Finsupp.mem_support_iff.mpr h
  have hle : ordBot p ≤ n := by
    simp only [ordBot, hp, ↓reduceDIte]
    exact Finset.min'_le _ n hm
  omega

private lemma le_degTop_of_coeff_ne_zero {p : Laur.{u}} {n : ℤ} (h : p.coeff n ≠ 0) : n ≤ degTop p
  := by
  have hp : p ≠ 0 := fun h0 => h (by simp [h0])
  by_contra hlt
  exact h (coeff_eq_zero_of_gt_degTop hp (by omega))

private lemma ordBot_le_of_coeff_ne_zero {p : Laur.{u}} {n : ℤ} (h : p.coeff n ≠ 0) : ordBot p ≤ n
  := by
  have hp : p ≠ 0 := fun h0 => h (by simp [h0])
  by_contra hlt
  exact h (coeff_eq_zero_of_lt_ordBot hp (by omega))

private lemma ordBot_le_degTop {p : Laur.{u}} (hp : p ≠ 0) : ordBot p ≤ degTop p :=
  le_degTop_of_coeff_ne_zero (coeff_ordBot_ne_zero hp)

private lemma eq_C_mul_T_of_ordBot_eq_degTop {p : Laur.{u}} (hp : p ≠ 0)
    (heq : ordBot p = degTop p) :
    ∃ (a : BaseK.{u}) (m : ℤ), a ≠ 0 ∧ p = LaurentPolynomial.C a * LaurentPolynomial.T m := by
  refine ⟨p.coeff (degTop p), degTop p, coeff_degTop_ne_zero hp, ?_⟩
  apply LaurentPolynomial.ext; intro n
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hn : degTop p = n
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact coeff_eq_zero_of_gt_degTop hp hlt
    · exact coeff_eq_zero_of_lt_ordBot hp (by omega)

private lemma coeff_mul_laur (p q : Laur.{u}) (k : ℤ) :
    (p * q).coeff k = ∑ a ∈ p.coeff.support, ∑ b ∈ q.coeff.support,
      if a + b = k then p.coeff a * q.coeff b else 0 := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  exact Finset.sum_congr rfl fun a _ => rfl

private lemma laur_mul_coeff_top {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (degTop p + degTop q) = p.coeff (degTop p) * q.coeff (degTop q) := by
  rw [coeff_mul_laur, Finset.sum_eq_single (degTop p)]
  · rw [Finset.sum_eq_single (degTop q)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr (coeff_degTop_ne_zero hq)) h
  · intro a ha hne
    have hlt : a < degTop p := lt_of_le_of_ne
      (le_degTop_of_coeff_ne_zero (Finsupp.mem_support_iff.mp ha)) hne
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbl := le_degTop_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : a + b ≠ degTop p + degTop q := by omega
    simp [this]
  · intro h; exact absurd (Finsupp.mem_support_iff.mpr (coeff_degTop_ne_zero hp)) h

private lemma laur_mul_coeff_bot {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).coeff (ordBot p + ordBot q) = p.coeff (ordBot p) * q.coeff (ordBot q) := by
  rw [coeff_mul_laur, Finset.sum_eq_single (ordBot p)]
  · rw [Finset.sum_eq_single (ordBot q)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr (coeff_ordBot_ne_zero hq)) h
  · intro a ha hne
    have hgt : ordBot p < a := lt_of_le_of_ne
      (ordBot_le_of_coeff_ne_zero (Finsupp.mem_support_iff.mp ha)) hne.symm
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbl := ordBot_le_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : a + b ≠ ordBot p + ordBot q := by omega
    simp [this]
  · intro h; exact absurd (Finsupp.mem_support_iff.mpr (coeff_ordBot_ne_zero hp)) h

private instance instIsDomainLaur : IsDomain Laur.{u} :=
  NoZeroDivisors.to_isDomain _

private lemma degTop_mul {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0) :
    degTop (p * q) = degTop p + degTop q := by
  apply le_antisymm
  · have hmem := coeff_degTop_ne_zero (mul_ne_zero hp hq)
    rw [coeff_mul_laur] at hmem
    by_contra hlt
    apply hmem
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' := le_degTop_of_coeff_ne_zero (Finsupp.mem_support_iff.mp ha)
    have hb' := le_degTop_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : a + b ≠ degTop (p * q) := by omega
    simp [this]
  · refine le_degTop_of_coeff_ne_zero ?_
    rw [laur_mul_coeff_top hp hq]
    exact mul_ne_zero (coeff_degTop_ne_zero hp) (coeff_degTop_ne_zero hq)

private lemma ordBot_mul {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordBot (p * q) = ordBot p + ordBot q := by
  apply le_antisymm
  · refine ordBot_le_of_coeff_ne_zero ?_
    rw [laur_mul_coeff_bot hp hq]
    exact mul_ne_zero (coeff_ordBot_ne_zero hp) (coeff_ordBot_ne_zero hq)
  · have hmem := coeff_ordBot_ne_zero (mul_ne_zero hp hq)
    rw [coeff_mul_laur] at hmem
    by_contra hlt
    apply hmem
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' := ordBot_le_of_coeff_ne_zero (Finsupp.mem_support_iff.mp ha)
    have hb' := ordBot_le_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : a + b ≠ ordBot (p * q) := by omega
    simp [this]

private lemma degTop_C_mul_T {a : BaseK.{u}} (ha : a ≠ 0) (m : ℤ) :
    degTop (LaurentPolynomial.C a * LaurentPolynomial.T m) = m := by
  have hp : LaurentPolynomial.C a * LaurentPolynomial.T m ≠ 0 := C_mul_T_ne_zero ha m
  apply le_antisymm
  · have hc := coeff_degTop_ne_zero hp
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hc
    by_cases h : m = degTop (LaurentPolynomial.C a * LaurentPolynomial.T m)
    · omega
    · simp [h] at hc
  · apply le_degTop_of_coeff_ne_zero
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [ha]

private lemma ordBot_C_mul_T {a : BaseK.{u}} (ha : a ≠ 0) (m : ℤ) :
    ordBot (LaurentPolynomial.C a * LaurentPolynomial.T m) = m := by
  have hp : LaurentPolynomial.C a * LaurentPolynomial.T m ≠ 0 := C_mul_T_ne_zero ha m
  apply le_antisymm
  · apply ordBot_le_of_coeff_ne_zero
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [ha]
  · have hc := coeff_ordBot_ne_zero hp
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hc
    by_cases h : m = ordBot (LaurentPolynomial.C a * LaurentPolynomial.T m)
    · omega
    · simp [h] at hc

private lemma degTop_add_of_lt {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0)
    (hlt : degTop p < degTop q) : p + q ≠ 0 ∧ degTop (p + q) = degTop q := by
  have hc : (p + q).coeff (degTop q) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_eq_zero_of_gt_degTop hp hlt, zero_add]
    exact coeff_degTop_ne_zero hq
  have hpq : p + q ≠ 0 := fun h => hc (by simp [h])
  refine ⟨hpq, le_antisymm ?_ (le_degTop_of_coeff_ne_zero hc)⟩
  by_contra hgt
  have hc' := coeff_degTop_ne_zero hpq
  rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_eq_zero_of_gt_degTop hp (by omega),
    coeff_eq_zero_of_gt_degTop hq (by omega), add_zero] at hc'
  exact hc' rfl

private lemma degTop_add_of_ne {p q : Laur.{u}} (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : degTop p ≠ degTop q) : p + q ≠ 0 ∧ degTop (p + q) = max (degTop p) (degTop q) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := degTop_add_of_lt hp hq hlt
    exact ⟨h1, by rw [h2, max_eq_right (le_of_lt hlt)]⟩
  · obtain ⟨h1, h2⟩ := degTop_add_of_lt hq hp hgt
    rw [add_comm] at h1 h2
    exact ⟨h1, by rw [h2, max_eq_left (le_of_lt hgt)]⟩

private lemma laur_isLocalization :
    IsLocalization.Away (Polynomial.X : Polynomial BaseK.{u}) Laur.{u} :=
  inferInstance

private instance instIsPIDLaur : IsPrincipalIdealRing Laur.{u} := by
  refine ⟨fun I => ?_⟩
  let J : Ideal (Polynomial BaseK.{u}) := I.comap (algebraMap (Polynomial BaseK.{u}) Laur.{u})
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  refine ⟨algebraMap (Polynomial BaseK.{u}) Laur.{u} g, ?_⟩
  ext f
  simp only [Ideal.mem_span_singleton]
  constructor
  · intro hf
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, hpf⟩ :=
      IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial BaseK.{u})) f
    dsimp only at hpf
    have hpJ : p ∈ J := by
      change algebraMap (Polynomial BaseK.{u}) Laur.{u} p ∈ I
      rw [← hpf]; exact I.mul_mem_right _ hf
    rw [hg, Ideal.mem_span_singleton] at hpJ
    obtain ⟨q, rfl⟩ := hpJ
    refine ⟨algebraMap _ _ q * LaurentPolynomial.T (-n : ℤ), ?_⟩
    have hxn : algebraMap (Polynomial BaseK.{u}) Laur.{u} (Polynomial.X ^ n) =
        LaurentPolynomial.T (n : ℤ) := by
      have hX : algebraMap (Polynomial BaseK.{u}) Laur.{u} Polynomial.X = LaurentPolynomial.T 1 :=
        show Polynomial.toLaurent (Polynomial.X : Polynomial BaseK.{u}) = _ from
          Polynomial.toLaurent_X
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one]
    have hinv : (LaurentPolynomial.T (n : ℤ) : Laur.{u}) * LaurentPolynomial.T (-n : ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    calc f = f * 1 := (mul_one f).symm
      _ = f * (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-n : ℤ)) := by rw [hinv]
      _ = (f * algebraMap _ _ (Polynomial.X ^ n)) * LaurentPolynomial.T (-n : ℤ) := by
          rw [hxn, mul_assoc]
      _ = algebraMap _ _ (g * q) * LaurentPolynomial.T (-n : ℤ) := by rw [hpf]
      _ = algebraMap _ _ g * (algebraMap _ _ q * LaurentPolynomial.T (-n : ℤ)) := by
          rw [map_mul, mul_assoc]
  · rintro ⟨q, rfl⟩
    have hgJ : g ∈ J := by rw [hg]; exact Ideal.mem_span_singleton_self g
    exact I.mul_mem_right q hgJ

/-! ### Section 3: Smooth affine elliptic curve rings `CurveRing c` -/

private noncomputable def rhsLaur (c : BaseK.{u}) : Laur.{u} :=
  LaurentPolynomial.T 3 - LaurentPolynomial.T 2 - LaurentPolynomial.C c

private lemma rhsLaur_ne_zero_and_deg (c : BaseK.{u}) :
    rhsLaur c ≠ 0 ∧ degTop (rhsLaur c) = 3 := by
  have h3 : (LaurentPolynomial.T 3 : Laur.{u}) ≠ 0 ∧
      degTop (LaurentPolynomial.T 3 : Laur.{u}) = 3 := by
    have := degTop_C_mul_T (one_ne_zero : (1 : BaseK.{u}) ≠ 0) 3
    simp only [map_one, one_mul] at this
    exact ⟨by intro h; have := congrArg (fun p : Laur.{u} => p.coeff 3) h; simp at this, this⟩
  have h2 : (-LaurentPolynomial.T 2 : Laur.{u}) ≠ 0 ∧
      degTop (-LaurentPolynomial.T 2 : Laur.{u}) = 2 := by
    have heq : (-LaurentPolynomial.T 2 : Laur.{u}) =
        LaurentPolynomial.C (-1) * LaurentPolynomial.T 2 := by rw [map_neg, map_one]; ring
    rw [heq]
    exact ⟨C_mul_T_ne_zero (neg_ne_zero.mpr one_ne_zero) 2,
      degTop_C_mul_T (neg_ne_zero.mpr one_ne_zero) 2⟩
  obtain ⟨h32, hd32⟩ := degTop_add_of_lt h2.1 h3.1 (by omega)
  rw [add_comm, ← sub_eq_add_neg] at h32 hd32
  rw [h3.2] at hd32
  by_cases hc : c = 0
  · subst hc; simpa [rhsLaur] using And.intro h32 hd32
  · have h0 : (-LaurentPolynomial.C c : Laur.{u}) ≠ 0 ∧
        degTop (-LaurentPolynomial.C c : Laur.{u}) = 0 := by
      have heq : (-LaurentPolynomial.C c : Laur.{u}) =
          LaurentPolynomial.C (-c) * LaurentPolynomial.T 0 := by rw [LaurentPolynomial.T_zero,
            mul_one, map_neg]
      rw [heq]
      exact ⟨C_mul_T_ne_zero (neg_ne_zero.mpr hc) 0,
        degTop_C_mul_T (neg_ne_zero.mpr hc) 0⟩
    obtain ⟨hall, hdall⟩ := degTop_add_of_lt h0.1 h32 (by omega)
    rw [add_comm, ← sub_eq_add_neg] at hall hdall
    exact ⟨hall, hdall.trans hd32⟩

private lemma rhsLaur_ordBot {c : BaseK.{u}} (hc : c ≠ 0) : ordBot (rhsLaur c) = 0 := by
  have hr : rhsLaur c ≠ 0 := (rhsLaur_ne_zero_and_deg c).1
  have hc0 : (rhsLaur c).coeff 0 = -c := by simp [rhsLaur]
  apply le_antisymm
  · exact ordBot_le_of_coeff_ne_zero (by rw [hc0]; exact neg_ne_zero.mpr hc)
  · by_contra hlt
    have hne := coeff_ordBot_ne_zero hr
    have hk : ordBot (rhsLaur c) < 0 := by omega
    have hval : (rhsLaur c).coeff (ordBot (rhsLaur c)) = 0 := by
      have h1 : (3 : ℤ) ≠ ordBot (rhsLaur c) := by omega
      have h2 : (2 : ℤ) ≠ ordBot (rhsLaur c) := by omega
      have h3 : ordBot (rhsLaur c) ≠ 0 := by omega
      generalize hk0 : ordBot (rhsLaur c) = k0 at h1 h2 h3 ⊢
      simp only [rhsLaur, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        LaurentPolynomial.T_apply, LaurentPolynomial.C_apply]
      rw [if_neg h1, if_neg h2, if_neg h3, sub_zero, sub_zero]
    exact hne hval

private lemma poly_rhs_squarefree {c : BaseK.{u}} (hc : c ≠ 0) :
    Squarefree (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C c) := by
  let P : Polynomial BaseK.{u} := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C c
  rintro g ⟨q, hq⟩
  by_cases hgu : IsUnit g
  · exact hgu
  · exfalso
    have hdP : Polynomial.derivative P = Polynomial.X := by
      have h3 : (Polynomial.C ((3 : ℕ) : BaseK.{u})) = 0 := by
        rw [show ((3 : ℕ) : BaseK.{u}) = 0 from CharP.cast_eq_zero _ 3, map_zero]
      have h2 : -(Polynomial.C ((2 : ℕ) : BaseK.{u})) = 1 := by
        rw [← map_neg, show -((2 : ℕ) : BaseK.{u}) = 1 by
          have : ((3 : ℕ) : BaseK.{u}) = 0 := CharP.cast_eq_zero _ 3
          calc -((2 : ℕ) : BaseK.{u}) = ((3 : ℕ) : BaseK.{u}) - ((2 : ℕ) : BaseK.{u}) := by
                rw [this, zero_sub]
            _ = 1 := by norm_num, map_one]
      simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_C, sub_zero, h3, zero_mul, zero_sub]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← neg_mul, h2, one_mul]
    have hgd : g ∣ Polynomial.X := by
      have h1 : Polynomial.derivative (g * (g * q)) = Polynomial.X := by
        rw [← mul_assoc, ← hq]; exact hdP
      rw [Polynomial.derivative_mul] at h1
      have h2 : g ∣ Polynomial.derivative g * (g * q) :=
        ⟨Polynomial.derivative g * q, by ring⟩
      have h3 : g ∣ g * Polynomial.derivative (g * q) :=
        ⟨Polynomial.derivative (g * q), rfl⟩
      rw [← h1]; exact dvd_add h2 h3
    obtain ⟨u, hu⟩ : Associated Polynomial.X g :=
      (Polynomial.irreducible_X.dvd_iff.mp hgd).resolve_left hgu
    have h0g : Polynomial.eval 0 g = 0 := by
      rw [← hu, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    have h0P : Polynomial.eval 0 P = 0 := by
      change Polynomial.eval 0 (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C c) = 0
      rw [hq, Polynomial.eval_mul, Polynomial.eval_mul, h0g, zero_mul, zero_mul]
    have h0P' : Polynomial.eval 0 P = -c := by simp [P]
    exact hc (neg_eq_zero.mp (h0P'.symm.trans h0P))

private lemma poly_factor_X_pow {g : Polynomial BaseK.{u}} (hg : g ≠ 0) :
    ∃ (k : ℕ) (r : Polynomial BaseK.{u}), g = Polynomial.X ^ k * r ∧ ¬ (Polynomial.X ∣ r) := by
  let k := g.natTrailingDegree
  obtain ⟨r, hr⟩ : Polynomial.X ^ k ∣ g :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  refine ⟨k, r, hr, ?_⟩
  rintro ⟨s, rfl⟩
  have h1 : Polynomial.X ^ (k + 1) ∣ g := ⟨s, by rw [hr, pow_succ, mul_assoc]⟩
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hg
    ((Polynomial.X_pow_dvd_iff.mp h1) k (by omega))

private lemma rhsLaur_squarefree {c : BaseK.{u}} (hc : c ≠ 0) : Squarefree (rhsLaur c) := by
  let P : Polynomial BaseK.{u} := Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C c
  let φ : Polynomial BaseK.{u} →+* Laur.{u} := algebraMap (Polynomial BaseK.{u}) Laur.{u}
  have hφX : φ Polynomial.X = LaurentPolynomial.T 1 := Polynomial.toLaurent_X
  have hpoly : rhsLaur c = φ P := by
    have hφC : φ (Polynomial.C c) = LaurentPolynomial.C c := Polynomial.toLaurent_C c
    simp only [P, map_sub, map_pow, hφX, hφC, LaurentPolynomial.T_pow, mul_one]; rfl
  have hφ_inj : Function.Injective φ :=
    IsLocalization.injective Laur.{u}
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  have hx_unit : IsUnit (φ Polynomial.X) :=
    isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1), by
      rw [hφX, ← LaurentPolynomial.T_add]; simp⟩
  rintro u ⟨v, hv⟩
  obtain ⟨⟨ug, ⟨_, m, rfl⟩⟩, hug⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial BaseK.{u})) u
  obtain ⟨⟨vg, ⟨_, n, rfl⟩⟩, hvg⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial BaseK.{u})) v
  dsimp only at hug hvg
  have heq : P * Polynomial.X ^ (2 * m + n) = ug * ug * vg := hφ_inj (by
    rw [map_mul, map_mul, map_mul, ← hug, ← hvg, ← hpoly, hv, pow_add, mul_comm 2 m, pow_mul,
      map_mul, map_pow]
    change u * u * v * (φ (Polynomial.X ^ m) ^ 2 * φ (Polynomial.X ^ n)) =
      (u * φ (Polynomial.X ^ m)) * (u * φ (Polynomial.X ^ m)) * (v * φ (Polynomial.X ^ n))
    ring)
  have hug0 : ug ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at heq
    have hP0 : P = 0 := (mul_eq_zero.mp heq).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
    exact (rhsLaur_ne_zero_and_deg c).1 (by rw [hpoly, hP0, map_zero])
  obtain ⟨k, r, hkr, hrx⟩ := poly_factor_X_pow hug0
  have hrP : r * r ∣ P := by
    have hcop : IsCoprime r (Polynomial.X ^ (2 * m + n)) :=
      (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hrx).symm.pow_right
    exact (hcop.mul_left hcop).dvd_of_dvd_mul_right
      ⟨Polynomial.X ^ (2 * k) * vg, by rw [heq, hkr]; ring⟩
  have hru : IsUnit r := poly_rhs_squarefree hc r hrP
  have hugu : IsUnit (φ ug) := by
    rw [hkr, map_mul, map_pow]; exact (hx_unit.pow k).mul (hru.map φ)
  change u * φ (Polynomial.X ^ m) = φ ug at hug
  rw [← hug] at hugu
  exact isUnit_of_mul_isUnit_left hugu

private structure CurveRing (c : BaseK.{u}) where
  fst : Laur.{u}
  snd : Laur.{u}

private lemma CurveRing.ext {c : BaseK.{u}} {a b : CurveRing.{u} c}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private noncomputable def crMul {c : BaseK.{u}} (a b : CurveRing.{u} c) : CurveRing.{u} c :=
  ⟨a.fst * b.fst + a.snd * b.snd * rhsLaur c, a.fst * b.snd + a.snd * b.fst⟩

private lemma crMul_assoc {c : BaseK.{u}} (a b d : CurveRing.{u} c) :
    crMul (crMul a b) d = crMul a (crMul b d) :=
  CurveRing.ext (by dsimp [crMul]; ring) (by dsimp [crMul]; ring)

private lemma crMul_comm {c : BaseK.{u}} (a b : CurveRing.{u} c) : crMul a b = crMul b a :=
  CurveRing.ext (by dsimp [crMul]; ring) (by dsimp [crMul]; ring)

private lemma crMul_left_distrib {c : BaseK.{u}} (a b d : CurveRing.{u} c) :
    crMul a ⟨b.fst + d.fst, b.snd + d.snd⟩ =
      ⟨(crMul a b).fst + (crMul a d).fst, (crMul a b).snd + (crMul a d).snd⟩ :=
  CurveRing.ext (by dsimp [crMul]; ring) (by dsimp [crMul]; ring)

private lemma crMul_right_distrib {c : BaseK.{u}} (a b d : CurveRing.{u} c) :
    crMul ⟨a.fst + b.fst, a.snd + b.snd⟩ d =
      ⟨(crMul a d).fst + (crMul b d).fst, (crMul a d).snd + (crMul b d).snd⟩ :=
  CurveRing.ext (by dsimp [crMul]; ring) (by dsimp [crMul]; ring)

private noncomputable instance instCommRingCurveRing (c : BaseK.{u}) :
    CommRing (CurveRing.{u} c) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  add_assoc _ _ _ := CurveRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add _ := CurveRing.ext (zero_add _) (zero_add _)
  add_zero _ := CurveRing.ext (add_zero _) (add_zero _)
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero _ := CurveRing.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := CurveRing.ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  sub_eq_add_neg _ _ := CurveRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul_zero' _ := CurveRing.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a :=
    CurveRing.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a :=
    CurveRing.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  neg_add_cancel _ := CurveRing.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CurveRing.ext (add_comm _ _) (add_comm _ _)
  mul := crMul
  left_distrib := crMul_left_distrib
  right_distrib := crMul_right_distrib
  zero_mul _ := CurveRing.ext (by change 0 * _ + 0 * _ * _ = 0; ring)
    (by change 0 * _ + 0 * _ = 0; ring)
  mul_zero _ := CurveRing.ext (by change _ * 0 + _ * 0 * _ = 0; ring)
    (by change _ * 0 + _ * 0 = 0; ring)
  mul_assoc := crMul_assoc
  one := ⟨1, 0⟩
  one_mul _ := CurveRing.ext (by change 1 * _ + 0 * _ * _ = _; ring)
    (by change 1 * _ + 0 * _ = _; ring)
  mul_one _ := CurveRing.ext (by change _ * 1 + _ * 0 * _ = _; ring)
    (by change _ * 0 + _ * 1 = _; ring)
  natCast n := ⟨(n : Laur.{u}), 0⟩
  natCast_zero := CurveRing.ext Nat.cast_zero rfl
  natCast_succ n := CurveRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast n := ⟨(n : Laur.{u}), 0⟩
  intCast_ofNat n := CurveRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := CurveRing.ext (Int.cast_negSucc n) neg_zero.symm
  mul_comm := crMul_comm

private lemma cr_mul_fst {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a * b).fst = a.fst * b.fst + a.snd * b.snd * rhsLaur c := rfl
private lemma cr_mul_snd {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a * b).snd = a.fst * b.snd + a.snd * b.fst := rfl
private lemma cr_add_fst {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a + b).fst = a.fst + b.fst := rfl
private lemma cr_add_snd {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a + b).snd = a.snd + b.snd := rfl
private lemma cr_sub_fst {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a - b).fst = a.fst - b.fst := rfl
private lemma cr_sub_snd {c : BaseK.{u}} (a b : CurveRing.{u} c) :
    (a - b).snd = a.snd - b.snd := rfl

private noncomputable def ofLaur (c : BaseK.{u}) : Laur.{u} →+* CurveRing.{u} c where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := CurveRing.ext (by change p * q = p * q + 0 * 0 * _; ring)
    (by change (0 : Laur.{u}) = p * 0 + 0 * q; ring)
  map_zero' := rfl
  map_add' p q := CurveRing.ext rfl (add_zero 0).symm

private noncomputable def ofK (c : BaseK.{u}) : BaseK.{u} →+* CurveRing.{u} c :=
  (ofLaur c).comp LaurentPolynomial.C

private noncomputable def xCR (c : BaseK.{u}) : CurveRing.{u} c :=
  ofLaur c (LaurentPolynomial.T 1)

private noncomputable def xInvCR (c : BaseK.{u}) : CurveRing.{u} c :=
  ofLaur c (LaurentPolynomial.T (-1))

private noncomputable def yCR (c : BaseK.{u}) : CurveRing.{u} c := ⟨0, 1⟩

private lemma yCR_sq (c : BaseK.{u}) :
    (yCR c) ^ 2 = (xCR c) ^ 3 - (xCR c) ^ 2 - ofK c c := by
  have hx : ∀ n : ℕ, (xCR c) ^ n = ofLaur c (LaurentPolynomial.T (n : ℤ)) := fun n => by
    rw [xCR, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rw [sq, hx 3, hx 2]
  refine CurveRing.ext ?_ ?_
  · simp only [cr_mul_fst, cr_sub_fst]; change 0 * 0 + 1 * 1 * rhsLaur c = rhsLaur c; ring
  · simp only [cr_mul_snd, cr_sub_snd]; change (0 : Laur.{u}) * 1 + 1 * 0 = 0 - 0 - 0; ring

private lemma xCR_mul_xInvCR (c : BaseK.{u}) : xCR c * xInvCR c = 1 := by
  rw [xCR, xInvCR, ← map_mul, ← LaurentPolynomial.T_add]; simp

private lemma cr_decomp {c : BaseK.{u}} (z : CurveRing.{u} c) :
    z = ofLaur c z.fst + ofLaur c z.snd * yCR c :=
  CurveRing.ext (by change z.fst = z.fst + (z.snd * 0 + 0 * 1 * rhsLaur c); ring)
    (by change z.snd = 0 + (z.snd * 1 + 0 * 0); ring)

private noncomputable def crConj {c : BaseK.{u}} : CurveRing.{u} c →+* CurveRing.{u} c where
  toFun z := ⟨z.fst, -z.snd⟩
  map_one' := CurveRing.ext rfl (neg_zero : -(0 : Laur.{u}) = 0)
  map_mul' a b := CurveRing.ext
    (by simp only [cr_mul_fst]; ring)
    (by simp only [cr_mul_snd]; ring)
  map_zero' := CurveRing.ext rfl (neg_zero : -(0 : Laur.{u}) = 0)
  map_add' a b := CurveRing.ext rfl (neg_add a.snd b.snd)

private instance instCharPCurveRing (c : BaseK.{u}) : CharP (CurveRing.{u} c) 3 :=
  ⟨fun n => by
    rw [show (n : CurveRing.{u} c) = ofLaur c (n : Laur.{u}) from rfl]
    constructor
    · intro h; exact (CharP.cast_eq_zero_iff Laur.{u} 3 n).mp (congrArg CurveRing.fst h)
    · intro h; rw [(CharP.cast_eq_zero_iff Laur.{u} 3 n).mpr h, map_zero]⟩

private noncomputable def crDeg (c : BaseK.{u}) (z : CurveRing.{u} c) : ℤ :=
  if z.fst = 0 then
    if z.snd = 0 then 0 else 3 + 2 * degTop z.snd
  else
    if z.snd = 0 then 2 * degTop z.fst else max (2 * degTop z.fst) (3 + 2 * degTop z.snd)

private lemma cr_norm_ne_zero_and_deg {c : BaseK.{u}} {z : CurveRing.{u} c} (hz : z ≠ 0) :
    z.fst ^ 2 - z.snd ^ 2 * rhsLaur c ≠ 0 ∧
      degTop (z.fst ^ 2 - z.snd ^ 2 * rhsLaur c) = crDeg c z := by
  obtain ⟨hr0, hrd⟩ := rhsLaur_ne_zero_and_deg c
  by_cases h1 : z.fst = 0
  · have h2 : z.snd ≠ 0 := fun h2 => hz (CurveRing.ext h1 h2)
    have hterm : -(z.snd ^ 2 * rhsLaur c) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2) hr0)
    have hdn : degTop (-(z.snd ^ 2 * rhsLaur c)) = degTop (z.snd ^ 2 * rhsLaur c) := by
      have : -(z.snd ^ 2 * rhsLaur c) =
          (LaurentPolynomial.C (-1) * LaurentPolynomial.T 0) * (z.snd ^ 2 * rhsLaur c) :=
            by rw [LaurentPolynomial.T_zero, mul_one, map_neg, map_one]; ring
      rw [this,
        degTop_mul (C_mul_T_ne_zero (neg_ne_zero.mpr one_ne_zero) 0) (mul_ne_zero (pow_ne_zero 2 h2)
          hr0),
        degTop_C_mul_T (neg_ne_zero.mpr one_ne_zero) 0, zero_add]
    simp only [crDeg, h1, h2, ↓reduceIte, sq, zero_mul, zero_sub]
    refine ⟨by simpa [sq] using hterm, ?_⟩
    rw [← sq, hdn, degTop_mul (pow_ne_zero 2 h2) hr0, sq, degTop_mul h2 h2, hrd]
    omega
  · by_cases h2 : z.snd = 0
    · simp only [crDeg, h1, h2, ↓reduceIte, sq, zero_mul, sub_zero]
      exact ⟨mul_ne_zero h1 h1, by rw [degTop_mul h1 h1]; omega⟩
    · have ha : z.fst ^ 2 ≠ 0 := pow_ne_zero 2 h1
      have hda : degTop (z.fst ^ 2) = 2 * degTop z.fst := by rw [sq, degTop_mul h1 h1]; omega
      have hb0 : z.snd ^ 2 * rhsLaur c ≠ 0 := mul_ne_zero (pow_ne_zero 2 h2) hr0
      have hb : -(z.snd ^ 2 * rhsLaur c) ≠ 0 := neg_ne_zero.mpr hb0
      have hdb : degTop (-(z.snd ^ 2 * rhsLaur c)) = 3 + 2 * degTop z.snd := by
        have : -(z.snd ^ 2 * rhsLaur c) =
            (LaurentPolynomial.C (-1) * LaurentPolynomial.T 0) * (z.snd ^ 2 * rhsLaur c) :=
              by rw [LaurentPolynomial.T_zero, mul_one, map_neg, map_one]; ring
        rw [this, degTop_mul (C_mul_T_ne_zero (neg_ne_zero.mpr one_ne_zero) 0) hb0,
          degTop_C_mul_T (neg_ne_zero.mpr one_ne_zero) 0,
          zero_add, degTop_mul (pow_ne_zero 2 h2) hr0, sq, degTop_mul h2 h2, hrd]
        omega
      obtain ⟨hs, hds⟩ := degTop_add_of_ne ha hb (by omega)
      rw [← sub_eq_add_neg] at hs hds
      simp only [crDeg, h1, h2, ↓reduceIte]
      refine ⟨hs, ?_⟩
      rw [hds, hda, hdb]

private instance instNontrivialCurveRing (c : BaseK.{u}) : Nontrivial (CurveRing.{u} c) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg CurveRing.fst h)⟩⟩

private instance instNoZeroDivisorsCurveRing (c : BaseK.{u}) :
    NoZeroDivisors (CurveRing.{u} c) :=
  ⟨fun {a b} hab => by
    by_contra h
    rw [not_or] at h
    obtain ⟨ha, hb⟩ := h
    have hn : (a * crConj a) * (b * crConj b) = 0 := by
      rw [show (a * crConj a) * (b * crConj b) = (a * b) * (crConj a * crConj b) by ring,
        hab, zero_mul]
    have hnorm : ∀ z : CurveRing.{u} c,
        z * crConj z = ofLaur c (z.fst ^ 2 - z.snd ^ 2 * rhsLaur c) :=
      fun z => CurveRing.ext
        (by
          change z.fst * z.fst + z.snd * (-z.snd) * rhsLaur c = z.fst ^ 2 - z.snd ^ 2 * rhsLaur c
          ring)
        (by change z.fst * (-z.snd) + z.snd * z.fst = 0; ring)
    rw [hnorm a, hnorm b, ← map_mul] at hn
    exact mul_ne_zero (cr_norm_ne_zero_and_deg ha).1 (cr_norm_ne_zero_and_deg hb).1
      (congrArg CurveRing.fst hn)⟩

private instance instIsDomainCurveRing (c : BaseK.{u}) : IsDomain (CurveRing.{u} c) :=
  NoZeroDivisors.to_isDomain _

private lemma crDeg_mul {c : BaseK.{u}} {a b : CurveRing.{u} c} (ha : a ≠ 0) (hb : b ≠ 0) :
    crDeg c (a * b) = crDeg c a + crDeg c b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hid : (a * b).fst ^ 2 - (a * b).snd ^ 2 * rhsLaur c =
      (a.fst ^ 2 - a.snd ^ 2 * rhsLaur c) * (b.fst ^ 2 - b.snd ^ 2 * rhsLaur c) := by
    change (a.fst * b.fst + a.snd * b.snd * rhsLaur c) ^ 2 -
        (a.fst * b.snd + a.snd * b.fst) ^ 2 * rhsLaur c = _
    ring
  have hd := (cr_norm_ne_zero_and_deg hab).2
  rw [hid, degTop_mul (cr_norm_ne_zero_and_deg ha).1 (cr_norm_ne_zero_and_deg hb).1,
    (cr_norm_ne_zero_and_deg ha).2, (cr_norm_ne_zero_and_deg hb).2] at hd
  omega

private noncomputable def crOrd (c : BaseK.{u}) (z : CurveRing.{u} c) : ℤ :=
  if z.fst = 0 then
    if z.snd = 0 then 0 else ordBot z.snd
  else
    if z.snd = 0 then ordBot z.fst else min (ordBot z.fst) (ordBot z.snd)

private lemma coeff_eq_zero_of_lt_crOrd {c : BaseK.{u}} {z : CurveRing.{u} c} (hz : z ≠ 0)
    {n : ℤ} (hn : n < crOrd c z) : z.fst.coeff n = 0 ∧ z.snd.coeff n = 0 := by
  by_cases h1 : z.fst = 0
  · have h2 : z.snd ≠ 0 := fun h2 => hz (CurveRing.ext h1 h2)
    simp only [crOrd, h1, h2, ↓reduceIte] at hn
    exact ⟨by simp [h1], coeff_eq_zero_of_lt_ordBot h2 hn⟩
  · by_cases h2 : z.snd = 0
    · simp only [crOrd, h1, h2, ↓reduceIte] at hn
      exact ⟨coeff_eq_zero_of_lt_ordBot h1 hn, by simp [h2]⟩
    · simp only [crOrd, h1, h2, ↓reduceIte, lt_min_iff] at hn
      exact ⟨coeff_eq_zero_of_lt_ordBot h1 hn.1, coeff_eq_zero_of_lt_ordBot h2 hn.2⟩

private lemma coeff_crOrd_ne_zero {c : BaseK.{u}} {z : CurveRing.{u} c} (hz : z ≠ 0) :
    z.fst.coeff (crOrd c z) ≠ 0 ∨ z.snd.coeff (crOrd c z) ≠ 0 := by
  by_cases h1 : z.fst = 0
  · have h2 : z.snd ≠ 0 := fun h2 => hz (CurveRing.ext h1 h2)
    simp only [crOrd, h1, h2, ↓reduceIte]
    exact Or.inr (coeff_ordBot_ne_zero h2)
  · by_cases h2 : z.snd = 0
    · simp only [crOrd, h1, h2, ↓reduceIte]
      exact Or.inl (coeff_ordBot_ne_zero h1)
    · simp only [crOrd, h1, h2, ↓reduceIte]
      rcases min_cases (ordBot z.fst) (ordBot z.snd) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact Or.inl (coeff_ordBot_ne_zero h1)
      · rw [hm]; exact Or.inr (coeff_ordBot_ne_zero h2)

private lemma crOrd_le_of_coeff {c : BaseK.{u}} {z : CurveRing.{u} c} {n : ℤ}
    (h : z.fst.coeff n ≠ 0 ∨ z.snd.coeff n ≠ 0) : crOrd c z ≤ n := by
  have hz : z ≠ 0 := fun h0 => by
    rw [h0] at h; exact h.elim (fun e => e Finsupp.zero_apply) (fun e => e Finsupp.zero_apply)
  by_contra hlt
  have ⟨e1, e2⟩ := coeff_eq_zero_of_lt_crOrd hz (show n < crOrd c z by omega)
  exact h.elim (fun h1 => h1 e1) (fun h2 => h2 e2)

private lemma laur_mul_coeff_of_bound {p q : Laur.{u}} {mp mq : ℤ}
    (hp : ∀ i < mp, p.coeff i = 0) (hq : ∀ j < mq, q.coeff j = 0) :
    (∀ k < mp + mq, (p * q).coeff k = 0) ∧ (p * q).coeff (mp + mq) = p.coeff mp * q.coeff mq := by
  constructor
  · intro k hk
    rw [coeff_mul_laur]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have ha' : mp ≤ a := by by_contra h; exact Finsupp.mem_support_iff.mp ha (hp a (by omega))
    have hb' : mq ≤ b := by by_contra h; exact Finsupp.mem_support_iff.mp hb (hq b (by omega))
    have : a + b ≠ k := by omega
    simp [this]
  · rw [coeff_mul_laur]
    by_cases hpm : p.coeff mp = 0
    · rw [hpm, zero_mul]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have hne : a ≠ mp := fun e => Finsupp.mem_support_iff.mp ha (e ▸ hpm)
      have ha' : mp < a := by by_contra h; exact Finsupp.mem_support_iff.mp ha (hp a (by omega))
      have hb' : mq ≤ b := by by_contra h; exact Finsupp.mem_support_iff.mp hb (hq b (by omega))
      have : a + b ≠ mp + mq := by omega
      simp [this]
    · rw [Finset.sum_eq_single mp]
      · by_cases hqm : q.coeff mq = 0
        · rw [hqm, mul_zero]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b ≠ mq := fun e => Finsupp.mem_support_iff.mp hb (e ▸ hqm)
          simp [hne]
        · rw [Finset.sum_eq_single mq]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finsupp.mem_support_iff.mpr hqm) h
      · intro a ha hne
        have ha' : mp < a := by by_contra h; exact Finsupp.mem_support_iff.mp ha (hp a (by omega))
        refine Finset.sum_eq_zero fun b hb => ?_
        have hb' : mq ≤ b := by by_contra h; exact Finsupp.mem_support_iff.mp hb (hq b (by omega))
        have : a + b ≠ mp + mq := by omega
        simp [this]
      · intro h; exact absurd (Finsupp.mem_support_iff.mpr hpm) h

private lemma crOrd_mul {c : BaseK.{u}} (hc : c ≠ 0) (hnsq : ∀ s : BaseK.{u}, s ^ 2 ≠ -c)
    {a b : CurveRing.{u} c} (ha : a ≠ 0) (hb : b ≠ 0) :
    crOrd c (a * b) = crOrd c a + crOrd c b := by
  let ma := crOrd c a
  let mb := crOrd c b
  have ha1 : ∀ i < ma, a.fst.coeff i = 0 := fun i hi => (coeff_eq_zero_of_lt_crOrd ha hi).1
  have ha2 : ∀ i < ma, a.snd.coeff i = 0 := fun i hi => (coeff_eq_zero_of_lt_crOrd ha hi).2
  have hb1 : ∀ i < mb, b.fst.coeff i = 0 := fun i hi => (coeff_eq_zero_of_lt_crOrd hb hi).1
  have hb2 : ∀ i < mb, b.snd.coeff i = 0 := fun i hi => (coeff_eq_zero_of_lt_crOrd hb hi).2
  have hr : ∀ i < (0 : ℤ), (rhsLaur c).coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_lt_ordBot (rhsLaur_ne_zero_and_deg c).1 (by rwa [rhsLaur_ordBot hc])
  have hr0 : (rhsLaur c).coeff 0 = -c := by
    simp [rhsLaur]
  have h11 := laur_mul_coeff_of_bound ha1 hb1
  have h22 := laur_mul_coeff_of_bound ha2 hb2
  have h22r := laur_mul_coeff_of_bound h22.1 hr
  rw [add_zero, h22.2, hr0] at h22r
  have h12 := laur_mul_coeff_of_bound ha1 hb2
  have h21 := laur_mul_coeff_of_bound ha2 hb1
  have hlead : (a * b).fst.coeff (ma + mb) ≠ 0 ∨ (a * b).snd.coeff (ma + mb) ≠ 0 := by
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have e1 : a.fst.coeff ma * b.fst.coeff mb - c * (a.snd.coeff ma * b.snd.coeff mb) = 0 := by
      have : (a * b).fst.coeff (ma + mb) = (a.fst * b.fst).coeff (ma + mb) +
          (a.snd * b.snd * rhsLaur c).coeff (ma + mb) := rfl
      rw [hboth.1, h11.2, h22r.2] at this
      linear_combination -this
    have e2 : a.fst.coeff ma * b.snd.coeff mb + a.snd.coeff ma * b.fst.coeff mb = 0 := by
      have : (a * b).snd.coeff (ma + mb) = (a.fst * b.snd).coeff (ma + mb) +
          (a.snd * b.fst).coeff (ma + mb) := rfl
      rw [hboth.2, h12.2, h21.2] at this
      exact this.symm
    by_cases hsa : a.snd.coeff ma = 0
    · have hfa : a.fst.coeff ma ≠ 0 := (coeff_crOrd_ne_zero ha).resolve_right (not_not.mpr hsa)
      simp only [hsa, zero_mul, mul_zero, sub_zero, add_zero] at e1 e2
      exact (coeff_crOrd_ne_zero hb).elim
        (fun h => h ((mul_eq_zero.mp e1).resolve_left hfa))
        (fun h => h ((mul_eq_zero.mp e2).resolve_left hfa))
    · by_cases hsb : b.snd.coeff mb = 0
      · have hfb : b.fst.coeff mb ≠ 0 := (coeff_crOrd_ne_zero hb).resolve_right (not_not.mpr hsb)
        simp only [hsb, mul_zero, sub_zero, zero_add] at e1 e2
        exact hsa ((mul_eq_zero.mp e2).resolve_right hfb)
      · refine hnsq (a.fst.coeff ma / a.snd.coeff ma) ?_
        have hrel : b.fst.coeff mb / b.snd.coeff mb = -(a.fst.coeff ma / a.snd.coeff ma) := by
          field_simp at e2 ⊢; linear_combination e2
        have hprod : (a.fst.coeff ma / a.snd.coeff ma) * (b.fst.coeff mb / b.snd.coeff mb) = c := by
          field_simp; linear_combination e1
        rw [hrel] at hprod
        linear_combination -hprod
  apply le_antisymm (crOrd_le_of_coeff hlead)
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  by_contra hlt
  have hk : crOrd c (a * b) < ma + mb := by omega
  have z1 : (a * b).fst.coeff (crOrd c (a * b)) = 0 := by
    change (a.fst * b.fst).coeff _ + (a.snd * b.snd * rhsLaur c).coeff _ = 0
    rw [h11.1 _ hk, h22r.1 _ hk, add_zero]
  have z2 : (a * b).snd.coeff (crOrd c (a * b)) = 0 := by
    change (a.fst * b.snd).coeff _ + (a.snd * b.fst).coeff _ = 0
    rw [h12.1 _ hk, h21.1 _ hk, add_zero]
  exact (coeff_crOrd_ne_zero hab).elim (fun h => h z1) (fun h => h z2)

private lemma two_crOrd_le_crDeg {c : BaseK.{u}} {z : CurveRing.{u} c} (hz : z ≠ 0) :
    2 * crOrd c z ≤ crDeg c z := by
  by_cases h1 : z.fst = 0
  · have h2 : z.snd ≠ 0 := fun h2 => hz (CurveRing.ext h1 h2)
    simp only [crOrd, crDeg, h1, h2, ↓reduceIte]
    have := ordBot_le_degTop h2; omega
  · by_cases h2 : z.snd = 0
    · simp only [crOrd, crDeg, h1, h2, ↓reduceIte]
      have := ordBot_le_degTop h1; omega
    · simp only [crOrd, crDeg, h1, h2, ↓reduceIte]
      have := ordBot_le_degTop h1
      have := ordBot_le_degTop h2
      omega

private lemma cr_isUnit_iff {c : BaseK.{u}} (hc : c ≠ 0) (hnsq : ∀ s : BaseK.{u}, s ^ 2 ≠ -c)
    (z : CurveRing.{u} c) :
    IsUnit z ↔ ∃ (a : BaseK.{u}) (m : ℤ), a ≠ 0 ∧
      z = ofLaur c (LaurentPolynomial.C a * LaurentPolynomial.T m) := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : CurveRing.{u} c) ≠ 0 := u.ne_zero
    have hvi : (↑u⁻¹ : CurveRing.{u} c) ≠ 0 := u⁻¹.ne_zero
    have hmul : (u : CurveRing.{u} c) * ↑u⁻¹ = 1 := u.mul_inv
    have hd1 : crDeg c 1 = 0 := by
      have h1 : degTop (1 : Laur.{u}) = 0 :=
        by simpa using degTop_C_mul_T (one_ne_zero : (1 : BaseK.{u}) ≠ 0) 0
      simp [crDeg, show (1 : CurveRing.{u} c).fst = 1 from rfl,
        show (1 : CurveRing.{u} c).snd = 0 from rfl, h1]
    have ho1 : crOrd c 1 = 0 := by
      have h1 : degTop (1 : Laur.{u}) = 0 :=
        by simpa using degTop_C_mul_T (one_ne_zero : (1 : BaseK.{u}) ≠ 0) 0
      have ho : ordBot (1 : Laur.{u}) = 0 :=
        by simpa using ordBot_C_mul_T (one_ne_zero : (1 : BaseK.{u}) ≠ 0) 0
      simp [crOrd, show (1 : CurveRing.{u} c).fst = 1 from rfl,
        show (1 : CurveRing.{u} c).snd = 0 from rfl, ho]
    have hsum_d : crDeg c u + crDeg c ↑u⁻¹ = 0 := by rw [← crDeg_mul hu hvi, hmul, hd1]
    have hsum_o : crOrd c u + crOrd c ↑u⁻¹ = 0 := by rw [← crOrd_mul hc hnsq hu hvi, hmul, ho1]
    have hle1 := two_crOrd_le_crDeg (c := c) hu
    have hle2 := two_crOrd_le_crDeg (c := c) hvi
    have heq : 2 * crOrd c u = crDeg c u := by omega
    have hsnd : (u : CurveRing.{u} c).snd = 0 := by
      by_contra h2
      by_cases h1 : (u : CurveRing.{u} c).fst = 0
      · simp only [crOrd, crDeg, h1, h2, ↓reduceIte] at heq
        have := ordBot_le_degTop h2; omega
      · simp only [crOrd, crDeg, h1, h2, ↓reduceIte] at heq
        have := ordBot_le_degTop h2; omega
    have hfst : (u : CurveRing.{u} c).fst ≠ 0 := fun h1 => hu (CurveRing.ext h1 hsnd)
    simp only [crOrd, crDeg, hfst, hsnd, ↓reduceIte] at heq
    obtain ⟨a, m, ha, hfm⟩ := eq_C_mul_T_of_ordBot_eq_degTop hfst (by omega)
    exact ⟨a, m, ha, CurveRing.ext hfm hsnd⟩
  · rintro ⟨a, m, ha, rfl⟩
    refine isUnit_iff_exists_inv.mpr
      ⟨ofLaur c (LaurentPolynomial.C a⁻¹ * LaurentPolynomial.T (-m)), ?_⟩
    rw [← map_mul, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul,
      ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]

private lemma cr_mem_ofK_iff {c : BaseK.{u}} (hc : c ≠ 0) (hnsq : ∀ s : BaseK.{u}, s ^ 2 ≠ -c)
    (z : CurveRing.{u} c) :
    (∃ a : BaseK.{u}, ofK c a = z) ↔ z = 0 ∨ z = -1 ∨ (IsUnit z ∧ IsUnit (z + 1)) := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha0 : a = 0
    · exact Or.inl (by rw [ha0, map_zero])
    · by_cases ha1 : a = -1
      · exact Or.inr (Or.inl (by rw [ha1, map_neg, map_one]))
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · exact (cr_isUnit_iff hc hnsq _).mpr ⟨a, 0, ha0, by simp [ofK]⟩
        · have hap : a + 1 ≠ 0 := fun h => ha1 (eq_neg_of_add_eq_zero_left h)
          exact (cr_isUnit_iff hc hnsq _).mpr
            ⟨a + 1, 0, hap, by rw [← map_one (ofK c), ← map_add]; simp [ofK]⟩
  · rintro (rfl | rfl | ⟨hu, hu1⟩)
    · exact ⟨0, map_zero _⟩
    · exact ⟨-1, by rw [map_neg, map_one]⟩
    · obtain ⟨a, m, ha, rfl⟩ := (cr_isUnit_iff hc hnsq _).mp hu
      obtain ⟨b, n, hb, hbn⟩ := (cr_isUnit_iff hc hnsq _).mp hu1
      have heq : LaurentPolynomial.C a * LaurentPolynomial.T m + 1 =
          LaurentPolynomial.C b * LaurentPolynomial.T n := congrArg CurveRing.fst hbn
      have hm0 : m = 0 := by
        by_contra hm
        have hc0 : (LaurentPolynomial.C b * LaurentPolynomial.T n).coeff 0 = 1 := by
          rw [← heq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_CT,
            show (1 : Laur.{u}).coeff 0 = 1 by simp]
          simp [hm]
        have hcm : (LaurentPolynomial.C b * LaurentPolynomial.T n).coeff m = a := by
          rw [← heq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_CT,
            show (1 : Laur.{u}).coeff m = 0 by
              change (AddMonoidAlgebra.single 0 (1 : BaseK.{u})).coeff m = 0
              rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hm)]]
          simp
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply] at hc0 hcm
        have hn0 : n = 0 := by by_contra h; simp [h] at hc0
        have hnm : n = m := by by_contra h; simp [h] at hcm; exact ha hcm.symm
        exact hm (hnm.symm.trans hn0)
      subst hm0
      exact ⟨a, by simp [ofK]⟩

private abbrev RingA : Type u := CurveRing.{u} tK.{u}
private abbrev RingB : Type u := CurveRing.{u} (tK.{u} ^ 3)

private lemma not_nonempty_ringEquiv_BA : ¬ Nonempty (RingB.{u} ≃+* RingA.{u}) := by
  rintro ⟨ψ⟩
  have htA : tK.{u} ≠ 0 := tK_ne_zero
  have htB : tK.{u} ^ 3 ≠ 0 := pow_ne_zero 3 htA
  have hsqA : ∀ s : BaseK.{u}, s ^ 2 ≠ -tK.{u} := by
    intro s; simpa using not_isSquare_neg_tK_pow (d := 1) rfl s
  have hsqB : ∀ s : BaseK.{u}, s ^ 2 ≠ -(tK.{u} ^ 3) :=
    not_isSquare_neg_tK_pow (d := 3) rfl
  have hmapK : ∀ b : BaseK.{u}, ∃ a : BaseK.{u}, ofK tK.{u} a = ψ (ofK (tK.{u} ^ 3) b) := by
    intro b
    rw [cr_mem_ofK_iff htA hsqA]
    rcases (cr_mem_ofK_iff htB hsqB _).mp ⟨b, rfl⟩ with h | h | ⟨h1, h2⟩
    · exact Or.inl (by rw [h, map_zero])
    · exact Or.inr (Or.inl (by rw [h, map_neg, map_one]))
    · exact Or.inr (Or.inr ⟨h1.map ψ, by rw [← map_one ψ, ← map_add]; exact h2.map ψ⟩)
  obtain ⟨s, hs⟩ := hmapK tK.{u}
  have hs3 : ψ (ofK (tK.{u} ^ 3) (tK.{u} ^ 3)) = ofK tK.{u} (s ^ 3) := by
    rw [map_pow, map_pow, ← hs, map_pow]
  have huB : IsUnit (xCR (tK.{u} ^ 3)) :=
    (cr_isUnit_iff htB hsqB _).mpr ⟨1, 1, one_ne_zero, by simp [xCR]⟩
  have hxA : IsUnit (xCR tK.{u}) :=
    (cr_isUnit_iff htA hsqA _).mpr ⟨1, 1, one_ne_zero, by simp [xCR]⟩
  obtain ⟨lam, m, hlam, hψu⟩ := (cr_isUnit_iff htA hsqA _).mp (huB.map ψ)
  obtain ⟨mu, n, hmu, hψix⟩ := (cr_isUnit_iff htB hsqB _).mp (hxA.map ψ.symm)
  obtain ⟨mu', hmu'⟩ := hmapK mu
  have hmn : m * n = 1 := by
    have hpow : ∀ (c : BaseK.{u}) (u0 : CurveRing.{u} c) (hu0 : IsUnit u0) (k : ℤ),
        True := fun _ _ _ _ => trivial
    have hTn : ψ (ofLaur (tK.{u} ^ 3) (LaurentPolynomial.T n)) =
        ofLaur tK.{u} (LaurentPolynomial.C (lam ^ n) * LaurentPolynomial.T (m * n)) := by
      let u1 : (RingB.{u})ˣ :=
        ⟨xCR (tK.{u} ^ 3), xInvCR (tK.{u} ^ 3), xCR_mul_xInvCR _,
          by rw [mul_comm]; exact xCR_mul_xInvCR _⟩
      let u2 : (RingA.{u})ˣ :=
        ⟨ofLaur tK.{u} (LaurentPolynomial.C lam * LaurentPolynomial.T m),
          ofLaur tK.{u} (LaurentPolynomial.C lam⁻¹ * LaurentPolynomial.T (-m)),
          by rw [← map_mul, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul,
              ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one],
          by rw [← map_mul, mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hlam, map_one, one_mul,
              ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]⟩
      have hu12 : Units.map ψ.toRingHom.toMonoidHom u1 = u2 := Units.ext hψu
      have hzp := congrArg (fun w : (RingA.{u})ˣ => ((w ^ n : (RingA.{u})ˣ) : RingA.{u})) hu12
      rw [← map_zpow (Units.map ψ.toRingHom.toMonoidHom)] at hzp
      have hl : ((u1 ^ n : (RingB.{u})ˣ) : RingB.{u}) =
          ofLaur (tK.{u} ^ 3) (LaurentPolynomial.T n) := by
        cases n with
        | ofNat k =>
          change (xCR (tK.{u} ^ 3)) ^ k = _
          rw [xCR, ← map_pow, LaurentPolynomial.T_pow, mul_one]; rfl
        | negSucc k =>
          change (xInvCR (tK.{u} ^ 3)) ^ (k + 1) = _
          rw [xInvCR, ← map_pow, LaurentPolynomial.T_pow]
          congr 2; omega
      have hr : ((u2 ^ n : (RingA.{u})ˣ) : RingA.{u}) =
          ofLaur tK.{u} (LaurentPolynomial.C (lam ^ n) * LaurentPolynomial.T (m * n)) := by
        have hstep : ∀ k : ℕ, (LaurentPolynomial.C lam * LaurentPolynomial.T m) ^ k =
            LaurentPolynomial.C (lam ^ k) * LaurentPolynomial.T (m * k) := fun k => by
          rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_comm (k : ℤ) m]
        have hstepi : ∀ k : ℕ, (LaurentPolynomial.C lam⁻¹ * LaurentPolynomial.T (-m)) ^ k =
            LaurentPolynomial.C ((lam⁻¹) ^ k) * LaurentPolynomial.T ((-m) * k) := fun k => by
          rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_comm (k : ℤ) (-m)]
        cases n with
        | ofNat k =>
          change (ofLaur tK.{u} _) ^ k = _
          rw [← map_pow, hstep k]; rfl
        | negSucc k =>
          change (ofLaur tK.{u} _) ^ (k + 1) = _
          rw [← map_pow, hstepi (k + 1), zpow_negSucc, inv_pow]
          have : (-m) * ((k + 1 : ℕ) : ℤ) = m * Int.negSucc k := by
            change (-m) * ((k : ℤ) + 1) = m * -((k : ℤ) + 1); ring
          rw [this]
      change ψ ((u1 ^ n : (RingB.{u})ˣ) : RingB.{u}) = ((u2 ^ n : (RingA.{u})ˣ) : RingA.{u}) at hzp
      rw [hl, hr] at hzp; exact hzp
    have hximg : xCR tK.{u} = ψ (ψ.symm (xCR tK.{u})) := (ψ.apply_symm_apply _).symm
    rw [hψix, map_mul, show ofLaur (tK.{u} ^ 3) (LaurentPolynomial.C mu) =
        ofK (tK.{u} ^ 3) mu from rfl, map_mul, ← hmu', hTn] at hximg
    have hfx : LaurentPolynomial.T 1 =
        LaurentPolynomial.C (mu' * lam ^ n) * LaurentPolynomial.T (m * n) := by
      rw [show ofK tK.{u} mu' = ofLaur tK.{u} (LaurentPolynomial.C mu') from rfl,
        ← map_mul, ← mul_assoc, ← map_mul] at hximg
      exact congrArg CurveRing.fst hximg
    have hc1 := congrArg (fun p : Laur.{u} => p.coeff 1) hfx
    rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply] at hc1
    by_contra hne
    simp [hne] at hc1
  have hm_cases : m = 1 ∨ m = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hmn
  let w : RingA.{u} := ψ (yCR (tK.{u} ^ 3))
  have hw2 : w ^ 2 = (ψ (xCR (tK.{u} ^ 3))) ^ 3 - (ψ (xCR (tK.{u} ^ 3))) ^ 2 -
      ofK tK.{u} (s ^ 3) := by
    dsimp [w]
    rw [← map_pow, yCR_sq, map_sub, map_sub, map_pow, map_pow, hs3]
  have hupow : ∀ k : ℕ, (ψ (xCR (tK.{u} ^ 3))) ^ k =
      ofLaur tK.{u} (LaurentPolynomial.C (lam ^ k) * LaurentPolynomial.T (m * k)) := fun k => by
    rw [hψu, ← map_pow, mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_comm (k : ℤ) m]
  rw [hupow 3, hupow 2] at hw2
  let rhs : Laur.{u} := LaurentPolynomial.C (lam ^ 3) * LaurentPolynomial.T (m * 3) -
      LaurentPolynomial.C (lam ^ 2) * LaurentPolynomial.T (m * 2) -
      LaurentPolynomial.C (s ^ 3)
  have hw2_eq : w ^ 2 = ofLaur tK.{u} rhs := by
    rw [hw2, show ofK tK.{u} (s ^ 3) = ofLaur tK.{u} (LaurentPolynomial.C (s ^ 3)) from rfl,
      ← map_sub, ← map_sub]; rfl
  rcases hm_cases with rfl | rfl
  · -- Case m = 1
    have hcm3 : rhs.coeff 3 = lam ^ 3 := by
      simp only [rhs, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_CT, LaurentPolynomial.C_apply]; norm_num
    have hcm2 : rhs.coeff 2 = -(lam ^ 2) := by
      simp only [rhs, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_CT, LaurentPolynomial.C_apply]; norm_num
    have hcm0 : rhs.coeff 0 = -(s ^ 3) := by
      simp only [rhs, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_CT, LaurentPolynomial.C_apply]; norm_num
    have hrhs0 : rhs ≠ 0 := fun h => pow_ne_zero 3 hlam (by rw [← hcm3, h]; simp)
    have hs0 : s ≠ 0 := fun h => htA (by
      have := ψ.injective (show ψ (ofK (tK.{u} ^ 3) tK.{u}) = ψ 0 by
        rw [← hs, h, map_zero, map_zero])
      exact laur_C_injective (by
        rw [map_zero] at ⊢; exact (congrArg CurveRing.fst this : LaurentPolynomial.C tK.{u} = 0)))
    have hw0 : w ≠ 0 := fun h => hrhs0 (by
      rw [h, zero_pow (by omega)] at hw2_eq; exact (congrArg CurveRing.fst hw2_eq).symm)
    have hdrhs : degTop rhs = 3 := by
      apply le_antisymm
      · by_contra hgt
        have hc := coeff_degTop_ne_zero hrhs0
        have h1 : (3 : ℤ) ≠ degTop rhs := by omega
        have h2 : (2 : ℤ) ≠ degTop rhs := by omega
        have h3 : degTop rhs ≠ 0 := by omega
        have h0 : rhs.coeff (degTop rhs) = 0 := by
          generalize degTop rhs = k0 at h1 h2 h3 ⊢
          simp only [rhs, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
            LaurentPolynomial.C_apply, one_mul, if_neg h1, if_neg h2, if_neg h3, sub_zero]
        exact hc h0
      · exact le_degTop_of_coeff_ne_zero (by rw [hcm3]; exact pow_ne_zero 3 hlam)
    have horhs : ordBot rhs = 0 := by
      apply le_antisymm
      · exact ordBot_le_of_coeff_ne_zero (by rw [hcm0]; exact neg_ne_zero.mpr (pow_ne_zero 3 hs0))
      · by_contra hlt
        have hc := coeff_ordBot_ne_zero hrhs0
        have h1 : (3 : ℤ) ≠ ordBot rhs := by omega
        have h2 : (2 : ℤ) ≠ ordBot rhs := by omega
        have h3 : ordBot rhs ≠ 0 := by omega
        have h0 : rhs.coeff (ordBot rhs) = 0 := by
          generalize ordBot rhs = k0 at h1 h2 h3 ⊢
          simp only [rhs, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
            LaurentPolynomial.C_apply, one_mul, if_neg h1, if_neg h2, if_neg h3, sub_zero]
        exact hc h0
    have hwd : crDeg tK.{u} w = 3 := by
      have h1 : crDeg tK.{u} (w ^ 2) = 2 * crDeg tK.{u} w := by rw [sq, crDeg_mul hw0 hw0]; omega
      have h2 : crDeg tK.{u} (ofLaur tK.{u} rhs) = 6 := by
        change crDeg tK.{u} ⟨rhs, 0⟩ = 6; simp [crDeg, hrhs0, hdrhs]
      rw [hw2_eq, h2] at h1; omega
    have hwo : crOrd tK.{u} w = 0 := by
      have h1 : crOrd tK.{u} (w ^ 2) = 2 * crOrd tK.{u} w := by
        rw [sq, crOrd_mul htA hsqA hw0 hw0]; omega
      have h2 : crOrd tK.{u} (ofLaur tK.{u} rhs) = 0 := by
        simp [crOrd, ofLaur, hrhs0, horhs]
      rw [hw2_eq, h2] at h1; omega
    have hwsnd_eq : (w ^ 2).snd = (2 : Laur.{u}) * w.fst * w.snd := by
      rw [sq]; change w.fst * w.snd + w.snd * w.fst = (2 : Laur.{u}) * w.fst * w.snd; ring
    have hwsnd0 : (2 : Laur.{u}) * w.fst * w.snd = 0 := by
      rw [← hwsnd_eq, hw2_eq]; rfl
    have hwsnd_ne : w.snd ≠ 0 := by
      intro h2
      have h1 : w.fst ≠ 0 := fun h1 => hw0 (CurveRing.ext h1 h2)
      simp only [crDeg, h1, h2, ↓reduceIte] at hwd; omega
    have hwfst0 : w.fst = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hwsnd0).resolve_right hwsnd_ne) with h2 | h1
      · exact absurd h2 two_ne_zero_R
      · exact h1
    simp only [crDeg, crOrd, hwfst0, hwsnd_ne, ↓reduceIte] at hwd hwo
    obtain ⟨q0, mq, hq0, hqeq⟩ := eq_C_mul_T_of_ordBot_eq_degTop hwsnd_ne (by omega)
    have hmq : mq = 0 := by
      have := ordBot_C_mul_T hq0 mq; rw [← hqeq, hwo] at this; exact this.symm
    subst hmq
    have hwfst_eq : LaurentPolynomial.C (q0 ^ 2) * rhsLaur tK.{u} = rhs := by
      have := congrArg CurveRing.fst hw2_eq
      rw [sq] at this
      change w.fst * w.fst + w.snd * w.snd * rhsLaur tK.{u} = rhs at this
      rw [hwfst0, hqeq] at this
      simpa [LaurentPolynomial.T_zero, sq, ← map_mul, mul_assoc] using this
    have eq3 : q0 ^ 2 = lam ^ 3 := by
      have := congrArg (fun p : Laur.{u} => p.coeff 3) hwfst_eq
      rw [hcm3] at this
      rw [rhsLaur, mul_sub, mul_sub, ← map_mul] at this
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
          LaurentPolynomial.C_apply] at this; norm_num at this; exact this
    have eq2 : q0 ^ 2 = lam ^ 2 := by
      have := congrArg (fun p : Laur.{u} => p.coeff 2) hwfst_eq
      rw [hcm2] at this
      rw [rhsLaur, mul_sub, mul_sub, ← map_mul] at this
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
        LaurentPolynomial.C_apply] at this; norm_num at this; exact this
    have eq0 : q0 ^ 2 * tK.{u} = s ^ 3 := by
      have := congrArg (fun p : Laur.{u} => p.coeff 0) hwfst_eq
      rw [hcm0] at this
      rw [rhsLaur, mul_sub, mul_sub, ← map_mul] at this
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
        LaurentPolynomial.C_apply] at this; norm_num at this; exact this
    have hlam1 : lam = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 hlam) (by linear_combination eq2 - eq3)
    have hq01 : q0 ^ 2 = 1 := by rw [eq2, hlam1, one_pow]
    rw [hq01, one_mul] at eq0
    exact not_isCube_tK s eq0.symm
  · -- Case m = -1
    have hcm3 : rhs.coeff (-3) = lam ^ 3 := by
      simp only [rhs, one_mul, neg_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        coeff_CT, LaurentPolynomial.C_apply]; norm_num
    have hrhs0 : rhs ≠ 0 := fun h => pow_ne_zero 3 hlam (by rw [← hcm3, h]; simp)
    have hw0 : w ≠ 0 := fun h => hrhs0 (by
      rw [h, zero_pow (by omega)] at hw2_eq; exact (congrArg CurveRing.fst hw2_eq).symm)
    have horhs : ordBot rhs = -3 := by
      apply le_antisymm
      · exact ordBot_le_of_coeff_ne_zero (by rw [hcm3]; exact pow_ne_zero 3 hlam)
      · by_contra hlt
        have hc := coeff_ordBot_ne_zero hrhs0
        have h1 : (-3 : ℤ) ≠ ordBot rhs := by omega
        have h2 : (-2 : ℤ) ≠ ordBot rhs := by omega
        have h3 : ordBot rhs ≠ 0 := by omega
        have h0 : rhs.coeff (ordBot rhs) = 0 := by
          generalize ordBot rhs = k0 at h1 h2 h3 ⊢
          simp only [rhs, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_CT,
            LaurentPolynomial.C_apply, neg_mul, one_mul, if_neg h1, if_neg h2, if_neg h3, sub_zero]
        exact hc h0
    have h1 : crOrd tK.{u} (w ^ 2) = 2 * crOrd tK.{u} w := by
      rw [sq, crOrd_mul htA hsqA hw0 hw0]; omega
    have h2 : crOrd tK.{u} (ofLaur tK.{u} rhs) = -3 := by
      simp [crOrd, ofLaur, hrhs0, horhs]
    rw [hw2_eq, h2] at h1
    omega

/-! ### Section 4: Dedekind domain and regularity of `Spec (CurveRing c)` -/

private noncomputable instance instAlgebraLaurCR (c : BaseK.{u}) :
    Algebra Laur.{u} (CurveRing.{u} c) :=
  (ofLaur c).toAlgebra

private lemma cr_algebraMap_eq (c : BaseK.{u}) (p : Laur.{u}) :
    algebraMap Laur.{u} (CurveRing.{u} c) p = ofLaur c p := rfl

private lemma cr_smul_eq (c : BaseK.{u}) (p : Laur.{u}) (z : CurveRing.{u} c) :
    p • z = ⟨p * z.fst, p * z.snd⟩ :=
  CurveRing.ext (by change p * z.fst + 0 * z.snd * rhsLaur c = _; ring)
    (by change p * z.snd + 0 * z.fst = _; ring)

private lemma cr_isIntegral (c : BaseK.{u}) : Algebra.IsIntegral Laur.{u} (CurveRing.{u} c) := by
  refine ⟨fun z => ?_⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.fst) * Polynomial.X +
      Polynomial.C (z.fst ^ 2 - z.snd ^ 2 * rhsLaur c), ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 ?_ ?_
    · compute_degree!
    · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, cr_algebraMap_eq]
    refine CurveRing.ext ?_ ?_
    · rw [sq]; simp only [cr_add_fst, cr_sub_fst, cr_mul_fst]; dsimp [ofLaur]
      change _ = (0 : Laur.{u}); ring
    · rw [sq]; simp only [cr_add_snd, cr_sub_snd, cr_mul_snd]; dsimp [ofLaur]
      change _ = (0 : Laur.{u}); ring

private instance instModuleFiniteLaurCR (c : BaseK.{u}) :
    Module.Finite Laur.{u} (CurveRing.{u} c) := by
  refine Module.Finite.of_surjective
    ({ toFun := fun pq : Laur.{u} × Laur.{u} => ⟨pq.1, pq.2⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun r pq => (cr_smul_eq c r ⟨pq.1, pq.2⟩).symm } :
      Laur.{u} × Laur.{u} →ₗ[Laur.{u}] CurveRing.{u} c)
    (fun z => ⟨(z.fst, z.snd), rfl⟩)

private instance instIsNoetherianCurveRing (c : BaseK.{u}) :
    IsNoetherianRing (CurveRing.{u} c) :=
  isNoetherian_of_tower Laur.{u} (inferInstance : IsNoetherian Laur.{u} (CurveRing.{u} c))

private lemma cr_laur_dvd_of_isIntegral {c : BaseK.{u}} {K : Type u} [Field K]
    [Algebra (CurveRing.{u} c) K] [IsFractionRing (CurveRing.{u} c) K]
    (KL : Type u) [Field KL] [Algebra Laur.{u} KL] [IsFractionRing Laur.{u} KL]
    {num den : Laur.{u}} (hden : den ≠ 0)
    (hden' : ofLaur c den ∈ nonZeroDivisors (CurveRing.{u} c))
    (hint : IsIntegral (CurveRing.{u} c)
      (IsLocalization.mk' K (ofLaur c num) ⟨ofLaur c den, hden'⟩)) :
    den ∣ num := by
  obtain ⟨P, hPm, hPe⟩ := hint
  let n := P.natDegree
  have hclear : (∑ i ∈ Finset.range (n + 1),
      P.coeff i * ofLaur c (num ^ i * den ^ (n - i))) = 0 := by
    apply IsFractionRing.injective (CurveRing.{u} c) K
    rw [map_zero, map_sum]
    have hmul : Polynomial.eval₂ (algebraMap (CurveRing.{u} c) K)
        (IsLocalization.mk' K (ofLaur c num) ⟨ofLaur c den, hden'⟩) P *
        (algebraMap (CurveRing.{u} c) K (ofLaur c den)) ^ n = 0 := by rw [hPe, zero_mul]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul] at hmul
    refine (Finset.sum_congr rfl fun i hi => ?_).trans hmul
    have hni : n = i + (n - i) := by have := Finset.mem_range.mp hi; omega
    have hmk : (IsLocalization.mk' K (ofLaur c num) ⟨ofLaur c den, hden'⟩) ^ i *
        (algebraMap (CurveRing.{u} c) K (ofLaur c den)) ^ n =
        algebraMap (CurveRing.{u} c) K (ofLaur c (num ^ i * den ^ (n - i))) := by
      conv_lhs => rw [hni]
      rw [pow_add, ← mul_assoc, ← mul_pow, IsLocalization.mk'_spec,
        map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
    rw [map_mul, ← hmk, mul_assoc]
  have hfst : num ^ n + ∑ i ∈ Finset.range n, (P.coeff i).fst * (num ^ i * den ^ (n - i)) = 0 := by
    have hc0 := congrArg CurveRing.fst hclear
    have hmap : ∀ (t : Finset ℕ) (f : ℕ → CurveRing.{u} c),
        (∑ i ∈ t, f i).fst = ∑ i ∈ t, (f i).fst := fun t f =>
      Finset.induction_on t rfl fun a t' hat ih => by
        rw [Finset.sum_insert hat, cr_add_fst, ih, Finset.sum_insert hat]
    have hterm : ∀ i, (P.coeff i * ofLaur c (num ^ i * den ^ (n - i))).fst =
        (P.coeff i).fst * (num ^ i * den ^ (n - i)) := fun i => by
      change (P.coeff i).fst * (num ^ i * den ^ (n - i)) +
        (P.coeff i).snd * 0 * rhsLaur c = (P.coeff i).fst * (num ^ i * den ^ (n - i))
      rw [mul_zero, zero_mul, add_zero]
    rw [hmap, Finset.sum_range_succ, hterm, show P.coeff n = 1 from hPm.leadingCoeff,
      show (1 : CurveRing.{u} c).fst = 1 from rfl, one_mul, Nat.sub_self, pow_zero, mul_one] at hc0
    change (∑ i ∈ Finset.range n, _) + num ^ n = (0 : Laur.{u}) at hc0
    rw [add_comm] at hc0
    convert hc0 using 2
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  let Q : Polynomial Laur.{u} := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C ((P.coeff i).fst) * Polynomial.X ^ i
  have hQm : Q.Monic := by
    by_cases hn0 : n = 0
    · have hQ1 : Q = 1 := by simp [Q, hn0]
      rw [hQ1]; exact Polynomial.monic_one
    · exact Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi =>
          (Polynomial.degree_C_mul_X_pow_le i _).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))))
  have hdenL : den ∈ nonZeroDivisors Laur.{u} := mem_nonZeroDivisors_of_ne_zero hden
  have hintL : IsIntegral Laur.{u} (IsLocalization.mk' KL num ⟨den, hdenL⟩) := by
    refine ⟨Q, hQm, ?_⟩
    apply ((IsLocalization.map_units KL (⟨den, hdenL⟩ : nonZeroDivisors Laur.{u})).pow
      n).mul_left_injective
    dsimp only; rw [zero_mul]
    simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, add_mul, Finset.sum_mul]
    have htop : (IsLocalization.mk' KL num ⟨den, hdenL⟩) ^ n *
        (algebraMap Laur.{u} KL den) ^ n = algebraMap Laur.{u} KL (num ^ n) := by
      rw [← mul_pow, IsLocalization.mk'_spec, map_pow]
    have hrest : (∑ i ∈ Finset.range n, algebraMap Laur.{u} KL (P.coeff i).fst *
        (IsLocalization.mk' KL num ⟨den, hdenL⟩) ^ i * (algebraMap Laur.{u} KL den) ^ n) =
        algebraMap Laur.{u} KL
          (∑ i ∈ Finset.range n, (P.coeff i).fst * (num ^ i * den ^ (n - i))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hni : n = i + (n - i) := by have := Finset.mem_range.mp hi; omega
      conv_lhs => rw [hni]
      rw [pow_add, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow, IsLocalization.mk'_spec,
        map_mul, map_mul, map_pow, map_pow]
    rw [htop, hrest, ← map_add, hfst, map_zero]
  obtain ⟨q, hq⟩ := (isIntegrallyClosed_iff KL).mp inferInstance hintL
  refine ⟨q, IsFractionRing.injective Laur.{u} KL ?_⟩
  rw [map_mul, hq, mul_comm, IsLocalization.mk'_spec]

private lemma laur_dvd_of_sq_dvd_mul_squarefree {d b r : Laur.{u}} (hd0 : d ≠ 0)
    (hr : Squarefree r) (hdvd : d ^ 2 ∣ b ^ 2 * r) : d ∣ b := by
  by_cases hb0 : b = 0
  · rw [hb0]; exact dvd_zero d
  · obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span ({d, b} : Set Laur.{u}))
    have hg1 : g ∣ d := Ideal.mem_span_singleton.mp
      (by change d ∈ (Laur.{u} ∙ g); rw [← hg]; exact Ideal.subset_span (by simp))
    have hg2 : g ∣ b := Ideal.mem_span_singleton.mp
      (by change b ∈ (Laur.{u} ∙ g); rw [← hg]; exact Ideal.subset_span (by simp))
    obtain ⟨d', hd'⟩ := hg1
    obtain ⟨s', hs'⟩ := hg2
    have hg0 : g ≠ 0 := fun h => hd0 (by rw [hd', h, zero_mul])
    have hrel : IsRelPrime d' s' := fun u hu1 hu2 => by
      have hsub : Ideal.span ({d, b} : Set Laur.{u}) ≤ Ideal.span ({g * u} : Set Laur.{u}) := by
        rw [Ideal.span_le]; intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · obtain ⟨k, rfl⟩ := hu1; exact Ideal.mem_span_singleton.mpr ⟨k, by rw [hd']; ring⟩
        · rw [Set.mem_singleton_iff.mp hy']
          obtain ⟨k, rfl⟩ := hu2; exact Ideal.mem_span_singleton.mpr ⟨k, by rw [hs']; ring⟩
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hsub (by rw [hg]; exact Ideal.subset_span rfl))
      exact isUnit_iff_exists_inv.mpr ⟨v, mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hv, mul_one])⟩
    have hcop : IsCoprime d' s' := by
      obtain ⟨h, hh⟩ := IsPrincipalIdealRing.principal (Ideal.span ({d', s'} : Set Laur.{u}))
      have hh1 : h ∣ d' := Ideal.mem_span_singleton.mp
        (by change d' ∈ (Laur.{u} ∙ h); rw [← hh]; exact Ideal.subset_span (by simp))
      have hh2 : h ∣ s' := Ideal.mem_span_singleton.mp
        (by change s' ∈ (Laur.{u} ∙ h); rw [← hh]; exact Ideal.subset_span (by simp))
      have h1m : (1 : Laur.{u}) ∈ Ideal.span ({d', s'} : Set Laur.{u}) := by
        rw [hh, Ideal.mem_span_singleton]; exact (hrel hh1 hh2).dvd
      obtain ⟨u1, u2, hu12⟩ := Ideal.mem_span_pair.mp h1m
      exact ⟨u1, u2, hu12⟩
    have hd'2 : d' * d' ∣ s' ^ 2 * r := by
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hg0) ?_⟩
      calc g ^ 2 * (s' ^ 2 * r) = b ^ 2 * r := by rw [hs']; ring
        _ = d ^ 2 * k := hk
        _ = g ^ 2 * (d' * d' * k) := by rw [hd']; ring
    obtain ⟨u, rfl⟩ := hr d' (((hcop.mul_left hcop).pow_right).dvd_of_dvd_mul_left hd'2)
    exact ⟨s' * ↑u⁻¹, by rw [hd', hs', mul_assoc, mul_comm (u : Laur.{u}), mul_assoc,
      u.inv_mul, mul_one]⟩

private lemma isIntegrallyClosed_curveRing_aux {c : BaseK.{u}} (hc : c ≠ 0)
    (K : Type u) [Field K] [Algebra (CurveRing.{u} c) K] [IsFractionRing (CurveRing.{u} c) K]
    (KL : Type u) [Field KL] [Algebra Laur.{u} KL] [IsFractionRing Laur.{u} KL]
    (α : K) (hα : IsIntegral (CurveRing.{u} c) α) :
    ∃ y : CurveRing.{u} c, algebraMap (CurveRing.{u} c) K y = α := by
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors (CurveRing.{u} c)) α
  have hα_mk : α = IsLocalization.mk' K z s :=
    (IsLocalization.mk'_eq_iff_eq_mul.mpr hzs.symm).symm
  subst hα_mk
  have hs0 : (s : CurveRing.{u} c) ≠ 0 := nonZeroDivisors.ne_zero s.2
  let d : Laur.{u} := (s : CurveRing.{u} c).fst ^ 2 - (s : CurveRing.{u} c).snd ^ 2 * rhsLaur c
  have hd0 : d ≠ 0 := (cr_norm_ne_zero_and_deg hs0).1
  have hsd : (s : CurveRing.{u} c) * crConj (s : CurveRing.{u} c) = ofLaur c d :=
    CurveRing.ext
      (by change (s : CurveRing.{u} c).fst * (s : CurveRing.{u} c).fst +
            (s : CurveRing.{u} c).snd * -(s : CurveRing.{u} c).snd * rhsLaur c = d; dsimp [d]; ring)
      (by change (s : CurveRing.{u} c).fst * -(s : CurveRing.{u} c).snd +
            (s : CurveRing.{u} c).snd * (s : CurveRing.{u} c).fst = (0 : Laur.{u}); ring)
  let w : CurveRing.{u} c := z * crConj (s : CurveRing.{u} c)
  let md : nonZeroDivisors (CurveRing.{u} c) :=
    ⟨ofLaur c d, mem_nonZeroDivisors_of_ne_zero fun h => hd0 (congrArg CurveRing.fst h)⟩
  have hα_eq : IsLocalization.mk' K z s = IsLocalization.mk' K w md := by
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap (CurveRing.{u} c) K)
      (show ofLaur c d * z = (s : CurveRing.{u} c) * w by dsimp only [w]; rw [← hsd]; ring)
  rw [hα_eq] at hα ⊢
  have hα_conj : IsIntegral (CurveRing.{u} c) (IsLocalization.mk' K (crConj w) md) := by
    obtain ⟨P, hPm, hPe⟩ := hα
    refine ⟨P.map crConj, hPm.map crConj, ?_⟩
    let n := P.natDegree
    have hstep : ∀ (Q : Polynomial (CurveRing.{u} c)) (m : ℕ), Q.natDegree ≤ m →
        ∀ u : CurveRing.{u} c,
          Polynomial.eval₂ (algebraMap (CurveRing.{u} c) K) (IsLocalization.mk' K u md) Q *
            (algebraMap (CurveRing.{u} c) K (md : CurveRing.{u} c)) ^ m =
          algebraMap (CurveRing.{u} c) K
            (∑ i ∈ Finset.range (m + 1), Q.coeff i * u ^ i * (ofLaur c d) ^ (m - i)) := by
      intro Q m hQm u
      rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hQm), Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hmi : m = i + (m - i) := by have := Finset.mem_range.mp hi; omega
      conv_lhs => rw [hmi]
      rw [pow_add, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow, IsLocalization.mk'_spec,
        map_mul, map_mul, map_pow, map_pow, ← mul_assoc]
    have hcl : (∑ i ∈ Finset.range (n + 1), P.coeff i * w ^ i * (ofLaur c d) ^ (n - i)) = 0 :=
      IsFractionRing.injective (CurveRing.{u} c) K (by
        rw [map_zero, ← hstep P n le_rfl w, hPe, zero_mul])
    have hcd : crConj (ofLaur c d) = ofLaur c d :=
      CurveRing.ext rfl (neg_zero : -(0 : Laur.{u}) = 0)
    apply ((IsLocalization.map_units K md).pow n).mul_left_injective
    dsimp only
    rw [zero_mul, hstep (P.map crConj) n Polynomial.natDegree_map_le (crConj w)]
    have hcj := congrArg (crConj (c := c)) hcl
    simp only [map_zero, map_sum, map_mul, map_pow, hcd, Polynomial.coeff_map] at hcj ⊢
    rw [← map_zero (algebraMap (CurveRing.{u} c) K), ← hcj, map_sum]
    simp only [map_mul, map_pow]
  have htr_eq : IsLocalization.mk' K (ofLaur c (2 * w.fst)) md =
      IsLocalization.mk' K w md + IsLocalization.mk' K (crConj w) md := by
    apply (IsLocalization.map_units K md).mul_left_injective
    dsimp only
    rw [add_mul, IsLocalization.mk'_spec, IsLocalization.mk'_spec, IsLocalization.mk'_spec,
      ← map_add]
    exact congrArg (algebraMap (CurveRing.{u} c) K)
      (CurveRing.ext (by change 2 * w.fst = w.fst + w.fst; ring)
        (by change (0 : Laur.{u}) = w.snd + -w.snd; ring))
  have hd2s : ofLaur c (d ^ 2) ∈ nonZeroDivisors (CurveRing.{u} c) :=
    mem_nonZeroDivisors_of_ne_zero fun h => pow_ne_zero 2 hd0 (congrArg CurveRing.fst h)
  let md2 : nonZeroDivisors (CurveRing.{u} c) := ⟨ofLaur c (d ^ 2), hd2s⟩
  have hnm_eq : IsLocalization.mk' K (ofLaur c (w.fst ^ 2 - w.snd ^ 2 * rhsLaur c)) md2 =
      IsLocalization.mk' K w md * IsLocalization.mk' K (crConj w) md := by
    apply (IsLocalization.map_units K md2).mul_left_injective
    dsimp only
    have hmd2 : algebraMap (CurveRing.{u} c) K (md2 : CurveRing.{u} c) =
        algebraMap (CurveRing.{u} c) K (md : CurveRing.{u} c) *
          algebraMap (CurveRing.{u} c) K (md : CurveRing.{u} c) := by
      change algebraMap _ _ (ofLaur c (d ^ 2)) = _; rw [sq, map_mul, map_mul]
    rw [IsLocalization.mk'_spec, hmd2,
      show IsLocalization.mk' K w md * IsLocalization.mk' K (crConj w) md *
          (algebraMap _ _ (md : CurveRing.{u} c) * algebraMap _ _ (md : CurveRing.{u} c)) =
        (IsLocalization.mk' K w md * algebraMap _ _ (md : CurveRing.{u} c)) *
          (IsLocalization.mk' K (crConj w) md * algebraMap _ _ (md : CurveRing.{u} c)) by ring,
      IsLocalization.mk'_spec, IsLocalization.mk'_spec, ← map_mul]
    exact congrArg (algebraMap (CurveRing.{u} c) K)
      (CurveRing.ext (by change w.fst ^ 2 - w.snd ^ 2 * rhsLaur c =
          w.fst * w.fst + w.snd * -w.snd * rhsLaur c; ring)
        (by change (0 : Laur.{u}) = w.fst * -w.snd + w.snd * w.fst; ring))
  obtain ⟨r1, hr1⟩ := cr_laur_dvd_of_isIntegral KL hd0 md.2 (htr_eq ▸ hα.add hα_conj)
  obtain ⟨r2, hr2⟩ := cr_laur_dvd_of_isIntegral KL (pow_ne_zero 2 hd0) hd2s
    (hnm_eq ▸ hα.mul hα_conj)
  have hwf : w.fst = d * (-r1) := by
    have h2inv : (-1 : Laur.{u}) * 2 = 1 := by
      have h3 : ((3 : ℕ) : Laur.{u}) = 0 := CharP.cast_eq_zero Laur.{u} 3
      calc (-1 : Laur.{u}) * 2 = 1 - ((3 : ℕ) : Laur.{u}) := by norm_num
        _ = 1 := by rw [h3, sub_zero]
    calc w.fst = ((-1 : Laur.{u}) * 2) * w.fst := by rw [h2inv, one_mul]
      _ = (-1 : Laur.{u}) * (d * r1) := by rw [mul_assoc, hr1]
      _ = d * (-r1) := by ring
  have hd2_snd : d ^ 2 ∣ w.snd ^ 2 * rhsLaur c := by
    have hw2 : w.fst ^ 2 = d ^ 2 * (-r1) ^ 2 := by rw [hwf]; ring
    exact ⟨(-r1) ^ 2 - r2, by linear_combination hw2 - hr2⟩
  obtain ⟨q2, hq2⟩ := laur_dvd_of_sq_dvd_mul_squarefree hd0 (rhsLaur_squarefree hc) hd2_snd
  refine ⟨⟨-r1, q2⟩, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  exact congrArg (algebraMap (CurveRing.{u} c) K) (CurveRing.ext
    (by rw [hwf]; change d * (-r1) = (-r1) * d + q2 * 0 * rhsLaur c; ring)
    (by rw [hq2]; change d * q2 = (-r1) * 0 + q2 * d; ring))

private lemma isIntegrallyClosed_curveRing {c : BaseK.{u}} (hc : c ≠ 0) :
    IsIntegrallyClosed (CurveRing.{u} c) :=
  (isIntegrallyClosed_iff (FractionRing (CurveRing.{u} c))).mpr
    fun hα => isIntegrallyClosed_curveRing_aux hc
      (FractionRing (CurveRing.{u} c)) (FractionRing Laur.{u}) _ hα

private lemma isDedekindDomain_curveRing {c : BaseK.{u}} (hc : c ≠ 0) :
    IsDedekindDomain (CurveRing.{u} c) := by
  have _ : IsIntegrallyClosed (CurveRing.{u} c) := isIntegrallyClosed_curveRing hc
  have _ : Algebra.IsIntegral Laur.{u} (CurveRing.{u} c) := cr_isIntegral c
  have _ : Ring.DimensionLEOne (CurveRing.{u} c) :=
    Ring.DimensionLEOne.of_isIntegral Laur.{u} (CurveRing.{u} c)
  have _ : IsDedekindRing (CurveRing.{u} c) := {}
  exact inferInstance

private lemma isRegularRing_curveRing {c : BaseK.{u}} (hc : c ≠ 0) :
    IsRegularRing (CurveRing.{u} c) := by
  have _ : IsDedekindDomain (CurveRing.{u} c) := isDedekindDomain_curveRing hc
  exact inferInstance

/-! ### Section 5: Differential operators and Frobenius-linear endomorphisms in char 3 -/

private def adLeft {R : Type u} [CommRing R] (P : R →+ R) (a : R) : R →+ R where
  toFun b := P (a * b) - a * P b
  map_zero' := by simp
  map_add' b c := by simp only [mul_add, map_add]; ring

private lemma isDiffOpOfOrder_succ_iff {R : Type u} [CommRing R] (n : ℕ) (P : R →+ R) :
    IsDiffOpOfOrder (n + 1) P ↔ ∀ a : R, IsDiffOpOfOrder n (adLeft P a) := by
  constructor
  · intro h a
    obtain ⟨Q, hQ, hQn⟩ := h a
    have heq : Q = adLeft P a := AddMonoidHom.ext hQ
    rwa [← heq]
  · intro h a
    exact ⟨adLeft P a, fun _ => rfl, h a⟩

private lemma isDiffOpOfOrder_zero :
    ∀ {R : Type u} [CommRing R] (n : ℕ), IsDiffOpOfOrder n (0 : R →+ R)
  | _, _, 0 => fun _ _ => by simp
  | _, _, n + 1 => (isDiffOpOfOrder_succ_iff n 0).mpr fun a => by
      have : adLeft (0 : _ →+ _) a = 0 := AddMonoidHom.ext fun _ => by simp [adLeft]
      rw [this]; exact isDiffOpOfOrder_zero n

private lemma isDiffOpOfOrder_mono {R : Type u} [CommRing R] :
    ∀ {m n : ℕ}, m ≤ n → ∀ {P : R →+ R}, IsDiffOpOfOrder m P → IsDiffOpOfOrder n P
  | 0, 0, _, _, hP => hP
  | 0, n + 1, _, P, hP => (isDiffOpOfOrder_succ_iff n P).mpr fun a => by
      have : adLeft P a = 0 := AddMonoidHom.ext fun b => by simp [adLeft, hP a b]
      rw [this]; exact isDiffOpOfOrder_zero n
  | _ + 1, 0, h, _, _ => absurd h (by omega)
  | m + 1, n + 1, _, P, hP => (isDiffOpOfOrder_succ_iff n P).mpr fun a =>
      isDiffOpOfOrder_mono (by omega) ((isDiffOpOfOrder_succ_iff m P).mp hP a)

private def mulLeftHom {R : Type u} [CommRing R] (r : R) : R →+ R where
  toFun b := r * b
  map_zero' := mul_zero r
  map_add' := mul_add r

private lemma isDiffOpOfOrder_mulLeft {R : Type u} [CommRing R] (r : R) :
    IsDiffOpOfOrder 0 (mulLeftHom r) :=
  fun a b => by dsimp [mulLeftHom]; ring

private lemma isDiffOpOfOrder_add {R : Type u} [CommRing R] :
    ∀ (n : ℕ) {P Q : R →+ R},
      IsDiffOpOfOrder n P → IsDiffOpOfOrder n Q → IsDiffOpOfOrder n (P + Q)
  | 0, P, Q, hP, hQ => fun a b => by
      simp only [AddMonoidHom.add_apply, hP a b, hQ a b]; ring
  | n + 1, P, Q, hP, hQ => (isDiffOpOfOrder_succ_iff n (P + Q)).mpr fun a => by
      have : adLeft (P + Q) a = adLeft P a + adLeft Q a := AddMonoidHom.ext fun b => by
        simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]; ring
      rw [this]
      exact isDiffOpOfOrder_add n
        ((isDiffOpOfOrder_succ_iff n P).mp hP a)
        ((isDiffOpOfOrder_succ_iff n Q).mp hQ a)

private lemma isDiffOpOfOrder_neg {R : Type u} [CommRing R] :
    ∀ (n : ℕ) {P : R →+ R}, IsDiffOpOfOrder n P → IsDiffOpOfOrder n (-P)
  | 0, P, hP => fun a b => by simp [hP a b]
  | n + 1, P, hP => (isDiffOpOfOrder_succ_iff n (-P)).mpr fun a => by
      have : adLeft (-P) a = -adLeft P a := AddMonoidHom.ext fun b => by
        simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.neg_apply]; ring
      rw [this]; exact isDiffOpOfOrder_neg n ((isDiffOpOfOrder_succ_iff n P).mp hP a)

private lemma isDiffOpOfOrder_comp_aux {R : Type u} [CommRing R] :
    ∀ (s m n : ℕ), m + n = s → ∀ {P Q : R →+ R},
      IsDiffOpOfOrder m P → IsDiffOpOfOrder n Q → IsDiffOpOfOrder s (P.comp Q)
  | 0, m, n, _, P, Q, hP, hQ => by
      have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm; subst hn
      intro a b; simp [hQ a b, hP a (Q b)]
  | s + 1, m, n, hs, P, Q, hP, hQ =>
      (isDiffOpOfOrder_succ_iff s (P.comp Q)).mpr fun a => by
        have hbr : adLeft (P.comp Q) a = P.comp (adLeft Q a) + (adLeft P a).comp Q :=
          AddMonoidHom.ext fun b => by
            simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
              AddMonoidHom.add_apply, map_sub]; ring
        rw [hbr]
        have h1 : IsDiffOpOfOrder s (P.comp (adLeft Q a)) := by
          cases n with
          | zero =>
            have : adLeft Q a = 0 := AddMonoidHom.ext fun b => by simp [adLeft, hQ a b]
            rw [this, AddMonoidHom.comp_zero]; exact isDiffOpOfOrder_zero s
          | succ n' =>
            exact isDiffOpOfOrder_comp_aux s m n' (by omega) hP
              ((isDiffOpOfOrder_succ_iff n' Q).mp hQ a)
        have h2 : IsDiffOpOfOrder s ((adLeft P a).comp Q) := by
          cases m with
          | zero =>
            have : adLeft P a = 0 := AddMonoidHom.ext fun b => by simp [adLeft, hP a b]
            rw [this, AddMonoidHom.zero_comp]; exact isDiffOpOfOrder_zero s
          | succ m' =>
            exact isDiffOpOfOrder_comp_aux s m' n (by omega)
              ((isDiffOpOfOrder_succ_iff m' P).mp hP a) hQ
        exact isDiffOpOfOrder_add s h1 h2

private lemma isDiffOpOfOrder_comp {R : Type u} [CommRing R] {m n : ℕ} {P Q : R →+ R}
    (hP : IsDiffOpOfOrder m P) (hQ : IsDiffOpOfOrder n Q) :
    IsDiffOpOfOrder (m + n) (P.comp Q) :=
  isDiffOpOfOrder_comp_aux (m + n) m n rfl hP hQ

private def DiffOpSubring (R : Type u) [CommRing R] : Subring (Module.End ℤ R) where
  carrier := { P : Module.End ℤ R | ∃ n : ℕ, IsDiffOpOfOrder n P.toAddMonoidHom }
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, isDiffOpOfOrder_comp hm hn⟩
  one_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨max m n, isDiffOpOfOrder_add _
      (isDiffOpOfOrder_mono (le_max_left m n) hm)
      (isDiffOpOfOrder_mono (le_max_right m n) hn)⟩
  zero_mem' := ⟨0, isDiffOpOfOrder_zero 0⟩
  neg_mem' := fun ⟨n, hn⟩ => ⟨n, isDiffOpOfOrder_neg n hn⟩

private abbrev DiffOp (R : Type u) [CommRing R] : Type u := DiffOpSubring R

private def diffOpOfRing {R : Type u} [CommRing R] : R →+* DiffOp R where
  toFun r := ⟨(mulLeftHom r).toIntLinearMap, ⟨0, isDiffOpOfOrder_mulLeft r⟩⟩
  map_one' := Subtype.ext (LinearMap.ext fun b => one_mul b)
  map_mul' a b := Subtype.ext (LinearMap.ext fun c => mul_assoc a b c)
  map_zero' := Subtype.ext (LinearMap.ext fun b => zero_mul b)
  map_add' a b := Subtype.ext (LinearMap.ext fun c => add_mul a b c)

private def iterAd {R : Type u} [CommRing R] (a : R) : ℕ → (R →+ R) → (R →+ R)
  | 0, P => P
  | k + 1, P => iterAd a k (adLeft P a)

private lemma iterAd_add {R : Type u} [CommRing R] (a : R) :
    ∀ (j k : ℕ) (P : R →+ R), iterAd a (j + k) P = iterAd a j (iterAd a k P)
  | j, 0, P => by simp [iterAd]
  | j, k + 1, P => by rw [Nat.add_succ, iterAd, iterAd, iterAd_add a j k (adLeft P a)]

private lemma iterAd_eq_zero_of_isDiffOp {R : Type u} [CommRing R] (a : R) :
    ∀ (n : ℕ) {P : R →+ R}, IsDiffOpOfOrder n P → iterAd a (n + 1) P = 0
  | 0, P, hP => AddMonoidHom.ext fun b => by simp [iterAd, adLeft, hP a b]
  | n + 1, P, hP => iterAd_eq_zero_of_isDiffOp a n ((isDiffOpOfOrder_succ_iff n P).mp hP a)

private lemma iterAd_three_pow {R : Type u} [CommRing R] [CharP R 3] (a : R) :
    ∀ (r : ℕ) (P : R →+ R), iterAd a (3 ^ r) P = adLeft P (a ^ (3 ^ r))
  | 0, P => by simp [iterAd]
  | r + 1, P => by
      have hsplit : 3 ^ (r + 1) = 3 ^ r + (3 ^ r + 3 ^ r) := by rw [pow_succ]; omega
      rw [hsplit, iterAd_add, iterAd_add, iterAd_three_pow a r, iterAd_three_pow a r,
        iterAd_three_pow a r]
      let c : R := a ^ (3 ^ r)
      have hc3 : a ^ (3 ^ r + (3 ^ r + 3 ^ r)) = c ^ 3 := by
        dsimp [c]; rw [← hsplit, pow_succ, pow_mul]
      rw [hc3]
      ext b
      have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
      simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hcb : ∀ x : R, a ^ (3 ^ r) * x = c * x := fun _ => rfl
      simp only [hcb]
      have e1 : P (c * (c * (c * b))) = P (c ^ 3 * b) := congrArg P (by ring)
      have e2 : P (c * (c * b)) = P (c ^ 2 * b) := congrArg P (by ring)
      rw [e1, e2]
      calc P (c ^ 3 * b) - c * P (c ^ 2 * b) - c * (P (c ^ 2 * b) - c * P (c * b)) -
            c * (P (c ^ 2 * b) - c * P (c * b) - c * (P (c * b) - c * P b))
          = P (c ^ 3 * b) - c ^ 3 * P b + (3 : R) * (c ^ 2 * P (c * b) - c * P (c ^ 2 * b)) :=
            by ring
        _ = P (c ^ 3 * b) - c ^ 3 * P b := by rw [h3, zero_mul, add_zero]

private def IsFrobLinear {R : Type u} [CommRing R] (r : ℕ) (P : R →+ R) : Prop :=
  ∀ a b : R, P (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P b

private lemma isFrobLinear_of_isDiffOp {R : Type u} [CommRing R] [CharP R 3] {n r : ℕ}
    (hnr : n < 3 ^ r) {P : R →+ R} (hP : IsDiffOpOfOrder n P) : IsFrobLinear r P := by
  intro a b
  have hP' : IsDiffOpOfOrder (3 ^ r - 1) P := isDiffOpOfOrder_mono (by omega) hP
  have hz : iterAd a (3 ^ r) P = 0 := by
    have : 3 ^ r - 1 + 1 = 3 ^ r := by omega
    rw [← this]; exact iterAd_eq_zero_of_isDiffOp a (3 ^ r - 1) hP'
  rw [iterAd_three_pow] at hz
  have := congrArg (fun f : R →+ R => f b) hz
  exact sub_eq_zero.mp this

private lemma isFrobLinear_mono {R : Type u} [CommRing R] {r s : ℕ} (hrs : r ≤ s) {P : R →+ R}
    (hP : IsFrobLinear r P) : IsFrobLinear s P := by
  intro a b
  have hpow : a ^ (3 ^ s) = (a ^ (3 ^ (s - r))) ^ (3 ^ r) := by
    rw [← pow_mul, ← pow_add, show s - r + r = s by omega]
  rw [hpow]; exact hP _ b

private lemma frob_add {R : Type u} [CommRing R] [CharP R 3] :
    ∀ (r : ℕ) (a b : R), (a + b) ^ (3 ^ r) = a ^ (3 ^ r) + b ^ (3 ^ r)
  | 0, a, b => by simp
  | r + 1, a, b => by
      have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
      rw [pow_succ, pow_mul, frob_add r a b]
      set x := a ^ (3 ^ r)
      set y := b ^ (3 ^ r)
      calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + (3 : R) * (x ^ 2 * y + x * y ^ 2) := by ring
        _ = a ^ (3 ^ r * 3) + b ^ (3 ^ r * 3) := by
          rw [h3, zero_mul, add_zero]; simp [x, y, pow_mul]

private lemma frob_sum {R : Type u} [CommRing R] [CharP R 3] {ι : Type*} (s : Finset ι)
    (f : ι → R) (r : ℕ) : (∑ i ∈ s, f i) ^ (3 ^ r) = ∑ i ∈ s, (f i) ^ (3 ^ r) := by
  let hom : R →+* R :=
    { toFun := fun x => x ^ (3 ^ r)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow (Nat.ne_of_gt (Nat.pow_pos (a := 3) (by omega)))
      map_add' := frob_add r }
  exact map_sum hom f s

private lemma frob_neg {R : Type u} [CommRing R] [CharP R 3] (r : ℕ) (a : R) :
    (-a) ^ (3 ^ r) = -(a ^ (3 ^ r)) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← frob_add r, neg_add_cancel, zero_pow (Nat.ne_of_gt (Nat.pow_pos (a := 3) (by omega)))])

private lemma frob_injective {R : Type u} [CommRing R] [CharP R 3] [IsReduced R] (r : ℕ) :
    Function.Injective (fun a : R => a ^ (3 ^ r)) := by
  intro a b hab
  have h0 : (a - b) ^ (3 ^ r) = 0 := by
    dsimp at hab; rw [sub_eq_add_neg, frob_add r, frob_neg r, hab, add_neg_cancel]
  exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨3 ^ r, h0⟩)

/-- A global 3-basis `(u, w)` of a characteristic-3 commutative ring `R`. -/
private def HasThreeBasis (R : Type u) [CommRing R] (u w : R) : Prop :=
  ∀ a : R, ∃! c : Fin 3 → Fin 3 → R,
    a = ∑ i : Fin 3, ∑ j : Fin 3, (c i j) ^ 3 * u ^ i.1 * w ^ j.1

private lemma hasThreeBasis_iter {R : Type u} [CommRing R] [CharP R 3] [IsReduced R] {u w : R}
    (hB : HasThreeBasis R u w) :
    ∀ (r : ℕ) (a : R), ∃! c : Fin (3 ^ r) → Fin (3 ^ r) → R,
      a = ∑ i : Fin (3 ^ r), ∑ j : Fin (3 ^ r), (c i j) ^ (3 ^ r) * u ^ i.1 * w ^ j.1
  | 0, a => by
      refine ⟨fun _ _ => a, ?_, ?_⟩
      · simp
      · intro c hc; funext i j
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
        rw [hi, hj]
        simpa using hc.symm
  | r + 1, a => by
      have ih := hasThreeBasis_iter hB r
      obtain ⟨c0, hc0, hc0u⟩ := hB a
      let d : Fin 3 → Fin 3 → Fin (3 ^ r) → Fin (3 ^ r) → R :=
        fun i0 j0 => Classical.choose (ih (c0 i0 j0))
      have hd : ∀ i0 j0, c0 i0 j0 = ∑ i1 : Fin (3 ^ r), ∑ j1 : Fin (3 ^ r),
          (d i0 j0 i1 j1) ^ (3 ^ r) * u ^ i1.1 * w ^ j1.1 :=
        fun i0 j0 => (Classical.choose_spec (ih (c0 i0 j0))).1
      let c : Fin (3 ^ (r + 1)) → Fin (3 ^ (r + 1)) → R := fun I J =>
        d ⟨I.1 % 3, by omega⟩ ⟨J.1 % 3, by omega⟩
          ⟨I.1 / 3, Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using I.2)⟩
          ⟨J.1 / 3, Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using J.2)⟩
      let eqFin : Fin 3 × Fin (3 ^ r) ≃ Fin (3 ^ (r + 1)) :=
        { toFun := fun p => ⟨p.1.1 + 3 * p.2.1, by
            have h1 := p.1.2; have h2 := p.2.2; calc p.1.1 + 3 * p.2.1 < 3 + 3 * p.2.1 := by omega
              _ = 3 * (p.2.1 + 1) := by ring
              _ ≤ 3 * 3 ^ r := Nat.mul_le_mul_left 3 h2
              _ = 3 ^ (r + 1) := by rw [pow_succ, mul_comm]⟩
          invFun := fun I => (⟨I.1 % 3, by omega⟩,
            ⟨I.1 / 3, Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using I.2)⟩)
          left_inv := fun ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ => by
            ext <;> dsimp <;> omega
          right_inv := fun ⟨k, hk⟩ => by ext; dsimp; omega }
      have hreord : ∀ f : Fin (3 ^ (r + 1)) → Fin (3 ^ (r + 1)) → R,
          (∑ I : Fin (3 ^ (r + 1)), ∑ J : Fin (3 ^ (r + 1)),
            (f I J) ^ (3 ^ (r + 1)) * u ^ I.1 * w ^ J.1) =
          ∑ i0 : Fin 3, ∑ j0 : Fin 3,
            (∑ i1 : Fin (3 ^ r), ∑ j1 : Fin (3 ^ r),
              (f (eqFin (i0, i1)) (eqFin (j0, j1))) ^ (3 ^ r) * u ^ i1.1 * w ^ j1.1) ^ 3 *
            u ^ i0.1 * w ^ j0.1 := by
        intro f
        rw [← Equiv.sum_comp eqFin]
        simp_rw [← Equiv.sum_comp eqFin, Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun i0 _ => Finset.sum_comm]
        have hsum3 : ∀ (g : Fin (3 ^ r) → R), (∑ x : Fin (3 ^ r), g x) ^ 3 = ∑ x : Fin (3 ^ r),
          (g x) ^ 3 := fun g => by have := frob_sum Finset.univ g 1; simpa only [pow_one] using this
        simp only [hsum3, mul_pow]
        refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun j0 _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun j1 _ => ?_
        simp only [eqFin, Equiv.coe_fn_mk, ← pow_mul, ← pow_succ,
          show i0.1 + 3 * i1.1 = i1.1 * 3 + i0.1 by omega,
          show j0.1 + 3 * j1.1 = j1.1 * 3 + j0.1 by omega, pow_add]
        ring
      have hceval : ∀ i0 i1 j0 j1, c (eqFin (i0, i1)) (eqFin (j0, j1)) = d i0 j0 i1 j1 := by
        intro i0 i1 j0 j1
        have h1 : (i0.1 + 3 * i1.1) % 3 = i0.1 := by have := i0.2; omega
        have h2 : (j0.1 + 3 * j1.1) % 3 = j0.1 := by have := j0.2; omega
        have h3 : (i0.1 + 3 * i1.1) / 3 = i1.1 := by have := i0.2; omega
        have h4 : (j0.1 + 3 * j1.1) / 3 = j1.1 := by have := j0.2; omega
        have f1 : (⟨(eqFin (i0, i1)).1 % 3, by omega⟩ : Fin 3) = i0 := Fin.ext h1
        have f2 : (⟨(eqFin (j0, j1)).1 % 3, by omega⟩ : Fin 3) = j0 := Fin.ext h2
        have f3 : (⟨(eqFin (i0, i1)).1 / 3, Nat.div_lt_of_lt_mul
          (by simpa [pow_succ, mul_comm] using (eqFin (i0, i1)).2)⟩ : Fin (3 ^ r)) = i1 :=
          Fin.ext h3
        have f4 : (⟨(eqFin (j0, j1)).1 / 3, Nat.div_lt_of_lt_mul
          (by simpa [pow_succ, mul_comm] using (eqFin (j0, j1)).2)⟩ : Fin (3 ^ r)) = j1 :=
          Fin.ext h4
        dsimp only [c]; rw [f1, f2, f3, f4]
      refine ⟨c, ?_, ?_⟩
      · dsimp only; rw [hreord c]; simp_rw [hceval, ← hd]; exact hc0
      · intro c' hc'
        rw [hreord c'] at hc'
        have heq0 := hc0u _ hc'
        funext I J
        obtain ⟨⟨i0, i1⟩, rfl⟩ := eqFin.surjective I
        obtain ⟨⟨j0, j1⟩, rfl⟩ := eqFin.surjective J
        rw [hceval]
        have heq1 : (fun a1 b1 => c' (eqFin (i0, a1)) (eqFin (j0, b1))) = d i0 j0 :=
          (Classical.choose_spec (ih (c0 i0 j0))).2 _ (congrFun (congrFun heq0 i0) j0).symm
        exact congrFun (congrFun heq1 i1) j1

private lemma hasThreeBasis_localization {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] :
    HasThreeBasis S (algebraMap R S u) (algebraMap R S w) := by
  intro s
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M s
  obtain ⟨c, hc, _⟩ := hB (r * (m : R) ^ 2)
  let cs : Fin 3 → Fin 3 → S := fun i j => IsLocalization.mk' S (c i j) m
  have hmu : IsUnit (algebraMap R S (m : R)) := IsLocalization.map_units S m
  have hmk_spec : ∀ x : R, IsLocalization.mk' S x m * algebraMap R S (m : R) = algebraMap R S x :=
    fun x => IsLocalization.mk'_spec' S x m |> fun h => by rw [mul_comm, h]
  refine ⟨cs, ?_, ?_⟩
  · apply (hmu.pow 3).mul_left_injective
    calc s * (algebraMap R S (m : R)) ^ 3
        = (s * algebraMap R S (m : R)) * (algebraMap R S (m : R)) ^ 2 := by ring
      _ = algebraMap R S (r * (m : R) ^ 2) := by rw [hrm, map_mul, map_pow]
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            algebraMap R S (c i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 := by
          rw [hc]; simp [map_sum, map_mul, map_pow]
      _ = (∑ i : Fin 3, ∑ j : Fin 3,
            (cs i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1) *
            algebraMap R S (m : R) ^ 3 := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have : (cs i j) ^ 3 * algebraMap R S (m : R) ^ 3 = algebraMap R S (c i j) ^ 3 := by
            rw [← mul_pow, hmk_spec]
          calc algebraMap R S (c i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 =
            (cs i j ^ 3 * algebraMap R S (m : R) ^ 3) * algebraMap R S u ^ i.1 *
              algebraMap R S w ^ j.1 := by rw [this]
            _ = cs i j ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 *
              algebraMap R S (m : R) ^ 3 := by ring
  · intro c' hc'
    have hdiff : ∑ i : Fin 3, ∑ j : Fin 3,
        (c' i j - cs i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 = 0 := by
      have hsub : ∀ x y : S, (x - y) ^ 3 = x ^ 3 - y ^ 3 := fun x y => by
        have h3 : (3 : S) = 0 := by
          rw [show (3 : S) = ((3 : ℕ) : S) by norm_num, ← map_natCast (algebraMap R S) 3,
            CharP.cast_eq_zero R 3, map_zero]
        calc (x - y) ^ 3 = x ^ 3 - y ^ 3 + (3 : S) * (x * y ^ 2 - x ^ 2 * y) := by ring
          _ = x ^ 3 - y ^ 3 := by rw [h3, zero_mul, add_zero]
      simp_rw [hsub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hc'.symm.trans (by
        apply (hmu.pow 3).mul_left_injective
        calc s * algebraMap R S (m : R) ^ 3
            = (s * algebraMap R S (m : R)) * algebraMap R S (m : R) ^ 2 := by ring
          _ = algebraMap R S (r * (m : R) ^ 2) := by rw [hrm, map_mul, map_pow]
          _ = (∑ i : Fin 3, ∑ j : Fin 3,
                (cs i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1) *
                algebraMap R S (m : R) ^ 3 := by
              rw [hc]; simp only [map_sum, map_mul, map_pow, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have : (cs i j) ^ 3 * algebraMap R S (m : R) ^ 3 = algebraMap R S (c i j) ^ 3 := by
                rw [← mul_pow, hmk_spec]
              calc algebraMap R S (c i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 =
                (cs i j ^ 3 * algebraMap R S (m : R) ^ 3) * algebraMap R S u ^ i.1 *
                  algebraMap R S w ^ j.1 := by rw [this]
            _ = cs i j ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1 *
              algebraMap R S (m : R) ^ 3 := by ring))
    let num : Fin 3 → Fin 3 → R := fun i j =>
      (Classical.choose (IsLocalization.surj M (c' i j - cs i j))).1
    let den : Fin 3 → Fin 3 → M := fun i j =>
      (Classical.choose (IsLocalization.surj M (c' i j - cs i j))).2
    have hnd : ∀ i j, (c' i j - cs i j) * algebraMap R S (den i j : R) =
        algebraMap R S (num i j) :=
      fun i j => Classical.choose_spec (IsLocalization.surj M (c' i j - cs i j))
    let D : M := ∏ i : Fin 3, ∏ j : Fin 3, den i j
    let q : Fin 3 → Fin 3 → M := fun i j =>
      (∏ i' : Fin 3, if i' = i then 1 else ∏ j' : Fin 3, den i' j') *
      (∏ j' : Fin 3, if j' = j then 1 else den i j')
    have hDq : ∀ i j, den i j * q i j = D := fun i j => (by
      dsimp only [D, q]
      have hrow : den i j * ∏ j' : Fin 3, (if j' = j then 1 else den i j') =
          ∏ j' : Fin 3, den i j' := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j' => den i j') (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun j' => if j' = j then 1 else den i j')
            (Finset.mem_univ j), if_pos rfl, one_mul]
        exact congrArg (den i j * ·)
          (Finset.prod_congr rfl fun j' hj' => if_neg (Finset.ne_of_mem_erase hj'))
      have hcol : (∏ j' : Fin 3, den i j') *
          ∏ i' : Fin 3, (if i' = i then 1 else ∏ j' : Fin 3, den i' j') = D := by
        dsimp only [D]
        rw [← Finset.mul_prod_erase Finset.univ (fun i' => ∏ j', den i' j') (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun i' => if i' = i then 1 else ∏ j', den i' j') (Finset.mem_univ i),
          if_pos rfl, one_mul]
        exact congrArg (_ * ·)
          (Finset.prod_congr rfl fun i' hi' => if_neg (Finset.ne_of_mem_erase hi'))
      rw [mul_comm (∏ i', _), ← mul_assoc, hrow, hcol])
    let e : Fin 3 → Fin 3 → R := fun i j => num i j * (q i j : R)
    have he : ∀ i j, (c' i j - cs i j) * algebraMap R S (D : R) = algebraMap R S (e i j) := by
      intro i j
      rw [← hDq i j, MulMemClass.coe_mul, map_mul, ← mul_assoc, hnd i j, ← map_mul]
    have hsumR : algebraMap R S
        (∑ i : Fin 3, ∑ j : Fin 3, (e i j) ^ 3 * u ^ i.1 * w ^ j.1) = 0 := by
      simp only [map_sum, map_mul, map_pow, ← he, mul_pow]
      calc ∑ i : Fin 3, ∑ j : Fin 3,
            (c' i j - cs i j) ^ 3 * algebraMap R S (D : R) ^ 3 *
              algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1
          = (∑ i : Fin 3, ∑ j : Fin 3,
              (c' i j - cs i j) ^ 3 * algebraMap R S u ^ i.1 * algebraMap R S w ^ j.1) *
            algebraMap R S (D : R) ^ 3 := by
              simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hdiff, zero_mul]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp hsumR
    have ht3 : (0 : R) = ∑ i : Fin 3, ∑ j : Fin 3,
        ((t : R) * e i j) ^ 3 * u ^ i.1 * w ^ j.1 := by
      symm
      calc ∑ i : Fin 3, ∑ j : Fin 3, ((t : R) * e i j) ^ 3 * u ^ i.1 * w ^ j.1
          = (t : R) ^ 3 * ∑ i : Fin 3, ∑ j : Fin 3, (e i j) ^ 3 * u ^ i.1 * w ^ j.1 := by
              simp_rw [Finset.mul_sum, mul_pow]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = (t : R) ^ 2 * ((t : R) * ∑ i, ∑ j, (e i j) ^ 3 * u ^ i.1 * w ^ j.1) := by ring
        _ = 0 := by rw [ht, mul_zero]
    have h0eq : (fun i j => (t : R) * e i j) = (fun _ _ => (0 : R)) :=
      (hB 0).unique ht3 (by simp)
    funext i j
    apply sub_eq_zero.mp
    apply (IsLocalization.map_units S D).mul_left_injective
    dsimp only; rw [zero_mul, he i j]
    exact (IsLocalization.map_eq_zero_iff M S _).mpr ⟨t, congrFun (congrFun h0eq i) j⟩

private noncomputable def frobCoord {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (a : R) : Fin (3 ^ r) → Fin (3 ^ r) → R :=
  Classical.choose (hasThreeBasis_iter hB r a)

private lemma frobCoord_spec {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (a : R) :
    a = ∑ i : Fin (3 ^ r), ∑ j : Fin (3 ^ r),
      (frobCoord hB r a i j) ^ (3 ^ r) * u ^ i.1 * w ^ j.1 :=
  (Classical.choose_spec (hasThreeBasis_iter hB r a)).1

private lemma frobCoord_unique {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (a : R) (c : Fin (3 ^ r) → Fin (3 ^ r) → R)
    (hc : a = ∑ i : Fin (3 ^ r), ∑ j : Fin (3 ^ r), (c i j) ^ (3 ^ r) * u ^ i.1 * w ^ j.1) :
    c = frobCoord hB r a :=
  (Classical.choose_spec (hasThreeBasis_iter hB r a)).2 c hc

private noncomputable def mkFrobLin {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (val : Fin (3 ^ r) → Fin (3 ^ r) → R) :
    R →+ R where
  toFun a := ∑ i : Fin (3 ^ r), ∑ j : Fin (3 ^ r), (frobCoord hB r a i j) ^ (3 ^ r) * val i j
  map_zero' := by
    have h0 : frobCoord hB r 0 = fun _ _ => 0 := (frobCoord_unique hB r 0 _ (by simp)).symm
    simp [h0, zero_pow (Nat.ne_of_gt (Nat.pow_pos (a := 3) (by omega)))]
  map_add' a b := by
    have hab : frobCoord hB r (a + b) = fun i j => frobCoord hB r a i j + frobCoord hB r b i j :=
      (frobCoord_unique hB r (a + b) _ (by
        simp_rw [frob_add r, add_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (frobCoord_spec hB r a) (frobCoord_spec hB r b))).symm
    simp_rw [hab, frob_add r, add_mul, Finset.sum_add_distrib]

private lemma mkFrobLin_frobLinear {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (val : Fin (3 ^ r) → Fin (3 ^ r) → R) :
    IsFrobLinear r (mkFrobLin hB r val) := by
  intro x a
  have hx : frobCoord hB r (x ^ (3 ^ r) * a) = fun i j => x * frobCoord hB r a i j :=
    (frobCoord_unique hB r _ _ (by
      conv_lhs => rw [frobCoord_spec hB r a]
      simp_rw [Finset.mul_sum, mul_pow, mul_assoc])).symm
  dsimp [mkFrobLin]; simp_rw [hx, mul_pow, Finset.mul_sum, mul_assoc]

private lemma mkFrobLin_basis {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) (val : Fin (3 ^ r) → Fin (3 ^ r) → R)
    (i j : Fin (3 ^ r)) : mkFrobLin hB r val (u ^ i.1 * w ^ j.1) = val i j := by
  have hb : frobCoord hB r (u ^ i.1 * w ^ j.1) =
      fun i' j' => if i' = i ∧ j' = j then 1 else 0 :=
    (frobCoord_unique hB r _ _ (by
      have hp : 3 ^ r ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (a := 3) (by omega))
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj', zero_pow hp]
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi', zero_pow hp]
      · intro h; exact absurd (Finset.mem_univ i) h)).symm
  have hp : 3 ^ r ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (a := 3) (by omega))
  change ∑ i', ∑ j', (frobCoord hB r (u ^ i.1 * w ^ j.1) i' j') ^ (3 ^ r) * val i' j' = val i j
  rw [hb, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj', zero_pow hp]
  · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [hi', zero_pow hp]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma frobLinear_ext {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) {P Q : R →+ R}
    (hP : IsFrobLinear r P) (hQ : IsFrobLinear r Q)
    (h : ∀ i j : Fin (3 ^ r), P (u ^ i.1 * w ^ j.1) = Q (u ^ i.1 * w ^ j.1)) : P = Q := by
  ext a
  conv_lhs => rw [frobCoord_spec hB r a]
  conv_rhs => rw [frobCoord_spec hB r a]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc, hP, hQ,
      h]

private noncomputable def divPowOp {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r k l : ℕ) : R →+ R :=
  mkFrobLin hB r fun i j =>
    ((Nat.choose i.1 k : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) * u ^ (i.1 - k) * w ^ (j.1 - l)

private lemma choose_three_pow_pred {r k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 3 ^ r) {R : Type u}
    [CommRing R] [CharP R 3] :
    -(((Nat.choose (3 ^ r - 1) k : ℕ) : R)) = ((Nat.choose (3 ^ r - 1) (k - 1) : ℕ) : R) := by
  have hdvd : 3 ∣ Nat.choose (3 ^ r) k :=
    Nat.Prime.dvd_choose_pow Nat.prime_three (by omega) (ne_of_lt hk2)
  have hsum : Nat.choose (3 ^ r - 1) (k - 1) + Nat.choose (3 ^ r - 1) k = Nat.choose (3 ^ r) k := by
    cases h3 : 3 ^ r with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k' => simpa using (Nat.choose_succ_succ m k').symm
  obtain ⟨q, hq⟩ := hdvd
  have hcast : ((Nat.choose (3 ^ r - 1) (k - 1) : ℕ) : R) +
      ((Nat.choose (3 ^ r - 1) k : ℕ) : R) = 0 := by
    rw [← Nat.cast_add, hsum, hq, Nat.cast_mul, CharP.cast_eq_zero R 3, zero_mul]
  linear_combination -hcast

private lemma adLeft_divPowOp_u {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r k l : ℕ) (hk : k < 3 ^ r) :
    adLeft (divPowOp hB r k l) u = if k = 0 then 0 else divPowOp hB r (k - 1) l := by
  have hfl : IsFrobLinear r (adLeft (divPowOp hB r k l) u) := fun a b => by
    have hD : IsFrobLinear r (divPowOp hB r k l) := mkFrobLin_frobLinear hB r _
    simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [show u * (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * (u * b) by ring, hD, hD]; ring
  have hfl2 : IsFrobLinear r (if k = 0 then (0 : R →+ R) else divPowOp hB r (k - 1) l) := by
    split_ifs
    · intro _ _; simp
    · exact mkFrobLin_frobLinear hB r _
  refine frobLinear_ext hB r hfl hfl2 fun i j => ?_
  simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [show u * (u ^ i.1 * w ^ j.1) = u ^ (i.1 + 1) * w ^ j.1 by ring]
  by_cases hi : i.1 + 1 < 3 ^ r
  · let i' : Fin (3 ^ r) := ⟨i.1 + 1, hi⟩
    have hfirst : divPowOp hB r k l (u ^ (i.1 + 1) * w ^ j.1) =
        ((Nat.choose (i.1 + 1) k : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
          u ^ (i.1 + 1 - k) * w ^ (j.1 - l) := mkFrobLin_basis hB r _ i' j
    have hsec : divPowOp hB r k l (u ^ i.1 * w ^ j.1) =
        ((Nat.choose i.1 k : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
          u ^ (i.1 - k) * w ^ (j.1 - l) := mkFrobLin_basis hB r _ i j
    rw [hfirst, hsec]
    cases k with
    | zero =>
      simp only [↓reduceIte, AddMonoidHom.zero_apply, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, pow_succ]
      ring
    | succ k' =>
      have hrhs : (if k' + 1 = 0 then (0 : R →+ R) else divPowOp hB r (k' + 1 - 1) l)
          (u ^ i.1 * w ^ j.1) =
          ((Nat.choose i.1 k' : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
            u ^ (i.1 - k') * w ^ (j.1 - l) := by
        simp [divPowOp, mkFrobLin_basis]
      rw [hrhs, Nat.choose_succ_succ i.1 k', Nat.cast_add,
        show i.1 + 1 - (k' + 1) = i.1 - k' by omega]
      by_cases hik' : k' + 1 ≤ i.1
      · have hup : u * u ^ (i.1 - (k' + 1)) = u ^ (i.1 - k') := by
          rw [mul_comm, ← pow_succ, show i.1 - (k' + 1) + 1 = i.1 - k' by omega]
        calc (((Nat.choose i.1 k' : ℕ) : R) + ((Nat.choose i.1 (k' + 1) : ℕ) : R)) *
              ((Nat.choose j.1 l : ℕ) : R) * u ^ (i.1 - k') * w ^ (j.1 - l) -
            u * (((Nat.choose i.1 (k' + 1) : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
              u ^ (i.1 - (k' + 1)) * w ^ (j.1 - l))
            = (((Nat.choose i.1 k' : ℕ) : R) + ((Nat.choose i.1 (k' + 1) : ℕ) : R)) *
              ((Nat.choose j.1 l : ℕ) : R) * u ^ (i.1 - k') * w ^ (j.1 - l) -
            ((Nat.choose i.1 (k' + 1) : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
              (u * u ^ (i.1 - (k' + 1))) * w ^ (j.1 - l) := by ring
          _ = _ := by rw [hup]; ring
      · rw [Nat.choose_eq_zero_of_lt (show i.1 < k' + 1 by omega), Nat.cast_zero]
        ring
  · have hi_eq : i.1 = 3 ^ r - 1 := by have := i.2; omega
    have hi1 : i.1 + 1 = 3 ^ r := by omega
    let i0 : Fin (3 ^ r) := ⟨0, Nat.pow_pos (a := 3) (by omega)⟩
    have hfirst : divPowOp hB r k l (u ^ (3 ^ r) * w ^ j.1) =
        u ^ (3 ^ r) * divPowOp hB r k l (u ^ i0.1 * w ^ j.1) := by
      have hf : IsFrobLinear r (divPowOp hB r k l) := mkFrobLin_frobLinear hB r _
      simpa [i0] using hf u (w ^ j.1)
    have h0v : divPowOp hB r k l (u ^ i0.1 * w ^ j.1) =
        ((Nat.choose 0 k : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
          u ^ (0 - k) * w ^ (j.1 - l) := mkFrobLin_basis hB r _ i0 j
    have hsec : divPowOp hB r k l (u ^ i.1 * w ^ j.1) =
        ((Nat.choose i.1 k : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
          u ^ (i.1 - k) * w ^ (j.1 - l) := mkFrobLin_basis hB r _ i j
    rw [hi1, hfirst, h0v, hsec]
    cases k with
    | zero =>
      simp only [↓reduceIte, AddMonoidHom.zero_apply, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, pow_zero]
      rw [show u * (1 * ((Nat.choose j.1 l : ℕ) : R) * u ^ i.1 * w ^ (j.1 - l)) =
        u ^ (i.1 + 1) * (1 * ((Nat.choose j.1 l : ℕ) : R) * 1 * w ^ (j.1 - l)) by
          rw [pow_succ]; ring, hi1, sub_self]
    | succ k' =>
      have hrhs : (if k' + 1 = 0 then (0 : R →+ R) else divPowOp hB r (k' + 1 - 1) l)
          (u ^ i.1 * w ^ j.1) =
          ((Nat.choose i.1 k' : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
            u ^ (i.1 - k') * w ^ (j.1 - l) := by
        simp [divPowOp, mkFrobLin_basis]
      rw [hrhs, Nat.choose_zero_succ, Nat.cast_zero, hi_eq]
      have hch := choose_three_pow_pred (r := r) (k := k' + 1) (by omega) hk (R := R)
      simp only [Nat.add_sub_cancel] at hch
      have hup : u * u ^ (3 ^ r - 1 - (k' + 1)) = u ^ (3 ^ r - 1 - k') := by
        rw [mul_comm, ← pow_succ, show 3 ^ r - 1 - (k' + 1) + 1 = 3 ^ r - 1 - k' by omega]
      calc u ^ (3 ^ r) * (0 * ((Nat.choose j.1 l : ℕ) : R) * u ^ (0 - (k' + 1)) * w ^ (j.1 - l)) -
            u * (((Nat.choose (3 ^ r - 1) (k' + 1) : ℕ) : R) * ((Nat.choose j.1 l : ℕ) : R) *
              u ^ (3 ^ r - 1 - (k' + 1)) * w ^ (j.1 - l))
          = (-(((Nat.choose (3 ^ r - 1) (k' + 1) : ℕ) : R))) * ((Nat.choose j.1 l : ℕ) : R) *
              (u * u ^ (3 ^ r - 1 - (k' + 1))) * w ^ (j.1 - l) := by ring
        _ = _ := by rw [hch, hup]

private lemma hasThreeBasis_swap {R : Type u} [CommRing R] {u w : R} (hB : HasThreeBasis R u w) :
    HasThreeBasis R w u := by
  intro a
  obtain ⟨c, hc, hcu⟩ := hB a
  refine ⟨fun i j => c j i, ?_, ?_⟩
  · dsimp only; rw [Finset.sum_comm]
    refine hc.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  · intro c' hc'
    have h' : (fun i j => c' j i) = c := hcu _ (by
      rw [hc', Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    funext i j; exact congrFun (congrFun h' j) i

private lemma divPowOp_swap {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r k l : ℕ) :
    divPowOp (hasThreeBasis_swap hB) r l k = divPowOp hB r k l := by
  refine frobLinear_ext hB r (mkFrobLin_frobLinear _ r _) (mkFrobLin_frobLinear _ r _) fun i j => ?_
  rw [mul_comm (u ^ i.1) (w ^ j.1), divPowOp, mkFrobLin_basis, mul_comm (w ^ j.1) (u ^ i.1),
    divPowOp, mkFrobLin_basis]
  ring

private lemma adLeft_divPowOp_w {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r k l : ℕ) (hl : l < 3 ^ r) :
    adLeft (divPowOp hB r k l) w = if l = 0 then 0 else divPowOp hB r k (l - 1) := by
  rw [← divPowOp_swap hB r k l, adLeft_divPowOp_u (hasThreeBasis_swap hB) r l k hl]
  split_ifs with h
  · rfl
  · exact divPowOp_swap hB r k (l - 1)

private lemma adLeft_mul {R : Type u} [CommRing R] (P : R →+ R) (a b : R) :
    adLeft P (a * b) = (mulLeftHom a).comp (adLeft P b) + (adLeft P a).comp (mulLeftHom b) :=
  AddMonoidHom.ext fun c => by
    simp only [adLeft, mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply]; ring

private lemma isDiffOpOfOrder_divPowOp {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) :
    ∀ (s k l : ℕ), k + l = s → k < 3 ^ r → l < 3 ^ r →
      IsDiffOpOfOrder s (divPowOp hB r k l) := by
  intro s; induction s with
  | zero =>
      intro k l hs _ _
      have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      subst hk; subst hl
      have hid : divPowOp hB r 0 0 = AddMonoidHom.id R :=
        frobLinear_ext hB r (mkFrobLin_frobLinear hB r _) (fun _ _ => rfl) fun i j => by
          simp [divPowOp, mkFrobLin_basis]
      rw [hid]; intro _ _; rfl
  | succ s ihs =>
    intro k l hs hk hl
    exact (isDiffOpOfOrder_succ_iff s _).mpr fun a => by
        have hmul_closed : ∀ x y : R,
            IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) x) →
            IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) y) →
            IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) (x * y)) := fun x y hx hy => by
          rw [adLeft_mul]
          refine isDiffOpOfOrder_add s ?_ ?_
          · have h1 := isDiffOpOfOrder_comp (isDiffOpOfOrder_mulLeft x) hy
            rw [zero_add] at h1; exact h1
          · have h1 := isDiffOpOfOrder_comp hx (isDiffOpOfOrder_mulLeft y)
            rw [add_zero] at h1; exact h1
        have hpow_closed : ∀ (x : R), IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) x) →
            ∀ m : ℕ, IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) (x ^ m)) := by
          intro x hx m
          induction m with
          | zero =>
            have : adLeft (divPowOp hB r k l) 1 = 0 := AddMonoidHom.ext fun b => by simp [adLeft]
            rw [pow_zero, this]; exact isDiffOpOfOrder_zero s
          | succ m' ih => rw [pow_succ]; exact hmul_closed _ _ ih hx
        have hu : IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) u) := by
          rw [adLeft_divPowOp_u hB r k l hk]
          split_ifs with h0
          · exact isDiffOpOfOrder_zero s
          · exact ihs (k - 1) l (by omega) (by omega) hl
        have hw : IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) w) := by
          rw [adLeft_divPowOp_w hB r k l hl]
          split_ifs with h0
          · exact isDiffOpOfOrder_zero s
          · exact ihs k (l - 1) (by omega) hk (by omega)
        have hadd_closed : ∀ {ι : Type} (t : Finset ι) (f : ι → R),
            (∀ x ∈ t, IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) (f x))) →
            IsDiffOpOfOrder s (adLeft (divPowOp hB r k l) (∑ x ∈ t, f x)) := by
          intro ι t f hf
          classical
          induction t using Finset.induction_on with
          | empty =>
            have : adLeft (divPowOp hB r k l) 0 = 0 := AddMonoidHom.ext fun b => by simp [adLeft]
            rw [Finset.sum_empty, this]; exact isDiffOpOfOrder_zero s
          | insert x t' hxt ih =>
            rw [Finset.sum_insert hxt]
            have : adLeft (divPowOp hB r k l) (f x + ∑ y ∈ t', f y) =
                adLeft (divPowOp hB r k l) (f x) + adLeft (divPowOp hB r k l) (∑ y ∈ t', f y) :=
              AddMonoidHom.ext fun b => by
                simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_mul, map_add,
                  AddMonoidHom.add_apply]; ring
            rw [this]
            exact isDiffOpOfOrder_add s (hf x (Finset.mem_insert_self x t'))
              (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
        rw [frobCoord_spec hB r a]
        refine hadd_closed _ _ fun i _ => hadd_closed _ _ fun j _ => ?_
        refine hmul_closed _ _ (hmul_closed _ _ ?_ (hpow_closed u hu i.1)) (hpow_closed w hw j.1)
        have hzero : adLeft (divPowOp hB r k l) ((frobCoord hB r a i j) ^ (3 ^ r)) = 0 :=
          AddMonoidHom.ext fun b =>
            sub_eq_zero.mpr (mkFrobLin_frobLinear hB r _ (frobCoord hB r a i j) b)
        rw [hzero]; exact isDiffOpOfOrder_zero s

private lemma isDiffOp_of_isFrobLinear {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (r : ℕ) {P : R →+ R} (hP : IsFrobLinear r P) :
    IsDiffOpOfOrder (2 * 3 ^ r) P := by
  -- Eliminate values P (u^i * w^j) in increasing order of i + j using divPowOp
  suffices hstep : ∀ d : ℕ, ∀ Q : R →+ R, IsFrobLinear r Q →
      (∀ i j : Fin (3 ^ r), i.1 + j.1 < 2 * 3 ^ r - d → Q (u ^ i.1 * w ^ j.1) = 0) →
      IsDiffOpOfOrder (2 * 3 ^ r) Q by
    exact hstep (2 * 3 ^ r) P hP fun i j hij => absurd hij (by omega)
  intro d
  induction d with
  | zero =>
    intro Q hQ hvan
    have hQ0 : Q = 0 := frobLinear_ext hB r hQ (fun _ _ => by simp) fun i j =>
      hvan i j (by have := i.2; have := j.2; omega)
    rw [hQ0]; exact isDiffOpOfOrder_zero _
  | succ d' ih =>
    intro Q hQ hvan
    let s := 2 * 3 ^ r - (d' + 1)
    let corr : R →+ R := ∑ i : Fin (3 ^ r), ∑ j : Fin (3 ^ r),
      if i.1 + j.1 = s then (mulLeftHom (Q (u ^ i.1 * w ^ j.1))).comp (divPowOp hB r i.1 j.1)
      else 0
    have hcorr_fl : IsFrobLinear r corr := fun a b => by
      simp only [corr, AddMonoidHom.finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · have hf : IsFrobLinear r (divPowOp hB r i.1 j.1) := mkFrobLin_frobLinear hB r _
        simp only [AddMonoidHom.comp_apply, mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf a b]
        ring
      · simp
    have hcorr_diff : IsDiffOpOfOrder (2 * 3 ^ r) corr := by
      have hsum : ∀ {ι : Type} (t : Finset ι) (F : ι → R →+ R),
          (∀ x ∈ t, IsDiffOpOfOrder (2 * 3 ^ r) (F x)) →
          IsDiffOpOfOrder (2 * 3 ^ r) (∑ x ∈ t, F x) := by
        intro ι t F hF; classical
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; exact isDiffOpOfOrder_zero _
        | insert x t' hxt iht =>
          rw [Finset.sum_insert hxt]
          exact isDiffOpOfOrder_add _ (hF x (Finset.mem_insert_self x t'))
            (iht fun y hy => hF y (Finset.mem_insert_of_mem hy))
      dsimp only [corr]; refine hsum _ _ fun i _ => hsum _ _ fun j _ => ?_
      split_ifs
      · refine isDiffOpOfOrder_mono (m := 0 + (i.1 + j.1)) (by have := i.2; have := j.2; omega) ?_
        exact isDiffOpOfOrder_comp (m := 0) (n := i.1 + j.1) (isDiffOpOfOrder_mulLeft _)
          (isDiffOpOfOrder_divPowOp hB r (i.1 + j.1) i.1 j.1 rfl i.2 j.2)
      · exact isDiffOpOfOrder_zero _
    have hrem : IsDiffOpOfOrder (2 * 3 ^ r) (Q - corr) := by
      refine ih (Q - corr) (fun a b => by
        simp only [AddMonoidHom.sub_apply, hQ a b, hcorr_fl a b]; ring) fun i0 j0 hij0 => ?_
      have hle : i0.1 + j0.1 ≤ s := by dsimp [s]; omega
      simp only [AddMonoidHom.sub_apply]
      rcases lt_or_eq_of_le hle with hlt | heq
      · rw [hvan i0 j0 hlt, zero_sub, neg_eq_zero]
        simp only [corr, AddMonoidHom.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hs
        · simp only [AddMonoidHom.comp_apply, mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            divPowOp, mkFrobLin_basis]
          have : i0.1 < i.1 ∨ j0.1 < j.1 := by omega
          rcases this with h1 | h2
          · simp [Nat.choose_eq_zero_of_lt h1]
          · simp [Nat.choose_eq_zero_of_lt h2]
        · rfl
      · apply sub_eq_zero.mpr
        simp only [corr, AddMonoidHom.finsetSum_apply]
        rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
        · simp [heq, divPowOp, mkFrobLin_basis, mulLeftHom]
        · intro j _ hj
          split_ifs with hs
          · have : i0.1 = i0.1 ∧ j0.1 = j.1 := ⟨rfl, by omega⟩
            exact absurd (Fin.ext this.2) hj.symm
          · rfl
        · intro h; exact absurd (Finset.mem_univ j0) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hs
          · simp only [AddMonoidHom.comp_apply, mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
              divPowOp, mkFrobLin_basis]
            have hne : i0.1 ≠ i.1 := fun e => hi (Fin.ext e).symm
            rcases lt_or_gt_of_ne hne with h1 | h2
            · simp [Nat.choose_eq_zero_of_lt h1]
            · simp [Nat.choose_eq_zero_of_lt (show j0.1 < j.1 by omega)]
          · rfl
        · intro h; exact absurd (Finset.mem_univ i0) h
    have hsumQ : Q = (Q - corr) + corr := AddMonoidHom.ext fun b => by simp
    rw [hsumQ]; exact isDiffOpOfOrder_add _ hrem hcorr_diff

private lemma isDiffOp_iff_isFrobLinear {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P : R →+ R) :
    (∃ n : ℕ, IsDiffOpOfOrder n P) ↔ ∃ r : ℕ, IsFrobLinear r P := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, isFrobLinear_of_isDiffOp ?_ hn⟩
    have : n + 1 ≤ 3 ^ (n + 1) := le_of_lt (Nat.lt_pow_self (a := 3) (by omega))
    omega
  · rintro ⟨r, hr⟩
    exact ⟨2 * 3 ^ r, isDiffOp_of_isFrobLinear hB r hr⟩

/-! ### Section 6: Morita equivalence `ModuleCat (Matrix (Fin 3) (Fin 3) D) ≌ ModuleCat D` -/

private def eMat (D : Type u) [Ring D] (i j : Fin 3) (d : D) : Matrix (Fin 3) (Fin 3) D :=
  Matrix.single i j d

private lemma eMat_mul {D : Type u} [Ring D] (i j k l : Fin 3) (a b : D) :
    eMat D i j a * eMat D k l b = if j = k then eMat D i l (a * b) else 0 := by
  ext r c
  simp only [eMat, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  by_cases h : j = k
  · subst h; rw [Finset.sum_eq_single j]
    · by_cases hr : i = r <;> by_cases hc : l = c <;> simp [hr, hc]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  · simp only [h, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : j = x
    · subst hx; have hkx : k ≠ j := Ne.symm h; simp [hkx]
    · simp [hx]

private lemma eMat_sum_diag (D : Type u) [Ring D] :
    ∑ i : Fin 3, eMat D i i 1 = (1 : Matrix (Fin 3) (Fin 3) D) := by
  ext a b
  simp only [Matrix.sum_apply, eMat, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma eMat_mul_matrix {D : Type u} [Ring D] (i : Fin 3) (A : Matrix (Fin 3) (Fin 3) D) :
    eMat D 0 i 1 * A = ∑ j : Fin 3, eMat D 0 j (A i j) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, eMat, Matrix.single, Matrix.of_apply]
  by_cases ha : a = 0
  · subst ha
    rw [Finset.sum_eq_single i, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ b) h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp [Ne.symm ha]

private structure CornerCarrier {D : Type u} [Ring D]
    (M : ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D)) where
  val : M
  prop : eMat D 0 0 1 • val = val

private lemma CornerCarrier.ext {D : Type u} [Ring D]
    {M : ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D)} {x y : CornerCarrier M} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

private instance instAddCommGroupCorner {D : Type u} [Ring D]
    (M : ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D)) : AddCommGroup (CornerCarrier M) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  add_assoc a b c := CornerCarrier.ext (add_assoc a.val b.val c.val)
  zero := ⟨0, smul_zero _⟩
  zero_add a := CornerCarrier.ext (zero_add a.val)
  add_zero a := CornerCarrier.ext (add_zero a.val)
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  nsmul_zero a := CornerCarrier.ext (zero_nsmul a.val)
  nsmul_succ n a := CornerCarrier.ext (succ_nsmul a.val n)
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.prop, y.prop]⟩
  sub_eq_add_neg a b := CornerCarrier.ext (sub_eq_add_neg a.val b.val)
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul_zero' a := CornerCarrier.ext (zero_zsmul a.val)
  zsmul_succ' n a := CornerCarrier.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := CornerCarrier.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := CornerCarrier.ext (neg_add_cancel a.val)
  add_comm a b := CornerCarrier.ext (add_comm a.val b.val)

private instance instModuleCorner {D : Type u} [Ring D]
    (M : ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D)) : Module D (CornerCarrier M) where
  smul d x := ⟨eMat D 0 0 d • x.val, by rw [← mul_smul, eMat_mul]; simp⟩
  one_smul x := CornerCarrier.ext x.prop
  mul_smul a b x := CornerCarrier.ext (by
    change eMat D 0 0 (a * b) • x.val = eMat D 0 0 a • (eMat D 0 0 b • x.val)
    rw [← mul_smul, eMat_mul]; simp)
  smul_zero _ := CornerCarrier.ext (smul_zero _)
  smul_add _ x y := CornerCarrier.ext (smul_add _ x.val y.val)
  add_smul a b x := CornerCarrier.ext (by
    change eMat D 0 0 (a + b) • x.val = eMat D 0 0 a • x.val + eMat D 0 0 b • x.val
    rw [← add_smul]; congr 1; simp [eMat, Matrix.single_add])
  zero_smul x := CornerCarrier.ext (by
    change eMat D 0 0 0 • x.val = 0
    rw [show eMat D 0 0 (0 : D) = 0 by simp [eMat], zero_smul])

private structure Vec3Carrier {D : Type u} [Ring D] (N : ModuleCat.{u} D) where
  vec : Fin 3 → N

private lemma Vec3Carrier.ext {D : Type u} [Ring D] {N : ModuleCat.{u} D}
    {v w : Vec3Carrier N} (h : ∀ i, v.vec i = w.vec i) : v = w := by
  cases v; cases w; exact congrArg Vec3Carrier.mk (funext h)

private instance instAddCommGroupVec3 {D : Type u} [Ring D] (N : ModuleCat.{u} D) :
    AddCommGroup (Vec3Carrier N) where
  add v w := ⟨v.vec + w.vec⟩
  add_assoc _ _ _ := Vec3Carrier.ext fun _ => add_assoc _ _ _
  zero := ⟨0⟩
  zero_add _ := Vec3Carrier.ext fun _ => zero_add _
  add_zero _ := Vec3Carrier.ext fun _ => add_zero _
  nsmul n v := ⟨n • v.vec⟩
  nsmul_zero _ := Vec3Carrier.ext fun _ => zero_nsmul _
  nsmul_succ n v := Vec3Carrier.ext fun i => succ_nsmul (v.vec i) n
  neg v := ⟨-v.vec⟩
  sub v w := ⟨v.vec - w.vec⟩
  sub_eq_add_neg _ _ := Vec3Carrier.ext fun _ => sub_eq_add_neg _ _
  zsmul n v := ⟨n • v.vec⟩
  zsmul_zero' _ := Vec3Carrier.ext fun _ => zero_zsmul _
  zsmul_succ' n v := Vec3Carrier.ext fun i => SubNegMonoid.zsmul_succ' n (v.vec i)
  zsmul_neg' n v := Vec3Carrier.ext fun i => SubNegMonoid.zsmul_neg' n (v.vec i)
  neg_add_cancel _ := Vec3Carrier.ext fun _ => neg_add_cancel _
  add_comm _ _ := Vec3Carrier.ext fun _ => add_comm _ _

private instance instModuleVec3 {D : Type u} [Ring D] (N : ModuleCat.{u} D) :
    Module (Matrix (Fin 3) (Fin 3) D) (Vec3Carrier N) where
  smul A v := ⟨fun i => ∑ j : Fin 3, A i j • v.vec j⟩
  one_smul v := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) D) i j • v.vec j) = v.vec i
    simp [Matrix.one_apply]
  mul_smul A B v := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, (A * B) i j • v.vec j) =
      ∑ k : Fin 3, A i k • ∑ j : Fin 3, B k j • v.vec j
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  smul_zero A := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, A i j • (0 : N)) = 0; simp
  smul_add A v w := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, A i j • (v.vec j + w.vec j)) =
      (∑ j : Fin 3, A i j • v.vec j) + (∑ j : Fin 3, A i j • w.vec j)
    simp [smul_add, Finset.sum_add_distrib]
  add_smul A B v := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, (A i j + B i j) • v.vec j) =
      (∑ j : Fin 3, A i j • v.vec j) + (∑ j : Fin 3, B i j • v.vec j)
    simp [add_smul, Finset.sum_add_distrib]
  zero_smul v := Vec3Carrier.ext fun i => by
    change (∑ j : Fin 3, (0 : D) • v.vec j) = 0; simp

private def moritaFunctor (D : Type u) [Ring D] :
    ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D) ⥤ ModuleCat.{u} D where
  obj M := ModuleCat.of D (CornerCarrier M)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f x.val, by rw [← map_smul f.hom, x.prop]⟩
      map_add' := fun x y => CornerCarrier.ext (map_add f.hom x.val y.val)
      map_smul' := fun d x => CornerCarrier.ext (map_smul f.hom (eMat D 0 0 d) x.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

private instance instAdditiveMoritaFunctor (D : Type u) [Ring D] :
    (moritaFunctor D).Additive where
  map_add := rfl

private def moritaInverse (D : Type u) [Ring D] :
    ModuleCat.{u} D ⥤ ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D) where
  obj N := ModuleCat.of (Matrix (Fin 3) (Fin 3) D) (Vec3Carrier N)
  map g := ModuleCat.ofHom
    { toFun := fun v => ⟨fun i => g (v.vec i)⟩
      map_add' := fun v w => Vec3Carrier.ext fun i => map_add g.hom (v.vec i) (w.vec i)
      map_smul' := fun A v => Vec3Carrier.ext fun i => by
        change g (∑ j : Fin 3, A i j • v.vec j) = ∑ j : Fin 3, A i j • g (v.vec j)
        simp [map_sum, map_smul g.hom] }
  map_id _ := rfl
  map_comp _ _ := rfl

private def moritaMatrixEquiv (D : Type u) [Ring D] :
    ModuleCat.{u} (Matrix (Fin 3) (Fin 3) D) ≌ ModuleCat.{u} D where
  functor := moritaFunctor D
  inverse := moritaInverse D
  unitIso := NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso
      { toFun := fun m => ⟨fun i => ⟨eMat D 0 i 1 • m, by
          rw [← mul_smul, eMat_mul]; simp⟩⟩
        map_add' := fun m₁ m₂ => Vec3Carrier.ext fun i => CornerCarrier.ext (smul_add _ m₁ m₂)
        map_smul' := fun A m => Vec3Carrier.ext fun i => CornerCarrier.ext (by
          change eMat D 0 i 1 • (A • m) =
            (∑ j : Fin 3, (A i j • (⟨eMat D 0 j 1 • m, _⟩ : CornerCarrier M))).val
          have hval : ∀ (s : Finset (Fin 3)) (g : Fin 3 → CornerCarrier M),
              (∑ j ∈ s, g j).val = ∑ j ∈ s, (g j).val := fun s g =>
            let valHom : CornerCarrier M →+ M :=
              { toFun := CornerCarrier.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
            map_sum valHom g s
          rw [hval]
          change eMat D 0 i 1 • (A • m) = ∑ j : Fin 3, eMat D 0 0 (A i j) • (eMat D 0 j 1 • m)
          simp only [← mul_smul, eMat_mul, ↓reduceIte, mul_one]
          rw [← Finset.sum_smul, ← eMat_mul_matrix])
        invFun := fun v => ∑ i : Fin 3, eMat D i 0 1 • (v.vec i).val
        left_inv := fun m => by
          simp only [← mul_smul, eMat_mul, ↓reduceIte, mul_one]
          rw [← Finset.sum_smul, eMat_sum_diag, one_smul]
        right_inv := fun v => Vec3Carrier.ext fun i => CornerCarrier.ext (by
          dsimp
          rw [Finset.smul_sum]
          simp only [← mul_smul, eMat_mul]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, mul_one]; exact (v.vec i).prop
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ i) h) })
    (fun f => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
      exact Vec3Carrier.ext fun i => CornerCarrier.ext (map_smul f.hom (eMat D 0 i 1) m).symm)
  counitIso := NatIso.ofComponents
    (fun N => LinearEquiv.toModuleIso
      { toFun := fun x => x.val.vec 0
        map_add' := fun _ _ => rfl
        map_smul' := fun d x => by
          change (∑ j : Fin 3, eMat D 0 0 d 0 j • x.val.vec j) = d • x.val.vec 0
          rw [Finset.sum_eq_single 0]
          · simp [eMat]
          · intro j _ hj; simp [eMat, Matrix.single, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ 0) h
        invFun := fun n => ⟨⟨fun i => if i = 0 then n else 0⟩, Vec3Carrier.ext fun i => by
          change (∑ j : Fin 3, eMat D 0 0 1 i j • (if j = 0 then n else 0)) =
            if i = 0 then n else 0
          rw [Finset.sum_eq_single 0]
          · by_cases hi : i = 0 <;> simp [hi, eq_comm, eMat, Matrix.single]
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ 0) h⟩
        left_inv := fun x => CornerCarrier.ext (Vec3Carrier.ext fun i => by
          have hx := congrArg (fun v => v.vec i) x.prop
          change (∑ j : Fin 3, eMat D 0 0 1 i j • x.val.vec j) = x.val.vec i at hx
          rw [← hx, Finset.sum_eq_single 0]
          · by_cases hi : i = 0 <;> simp [hi, eq_comm, eMat, Matrix.single]
          · intro j _ hj; simp [eMat, Matrix.single, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ 0) h)
        right_inv := fun n => by simp })
    (fun _ => rfl)
  functor_unitIso_comp M := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact CornerCarrier.ext x.prop

/-! ### Section 7: Affine D-module equivalence `DMod (Spec R) ≌ ModuleCat (DiffOp R)` -/

private lemma isDiffOpOfOrder_subring_pi {ι : Type u} {L : ι → Type u} [∀ i, CommRing (L i)]
    {A : Type u} [CommRing A] (ev : A →+* ∀ i, L i) (hev : Function.Injective ev) :
    ∀ (n : ℕ) (Q : ∀ i, L i →+ L i) (QA : A →+ A),
      (∀ (a : A) (i : ι), ev (QA a) i = Q i (ev a i)) →
      (∀ i, IsDiffOpOfOrder n (Q i)) → IsDiffOpOfOrder n QA
  | 0, Q, QA, hcomp, hQ => fun a b => hev (funext fun i => by
      simp only [map_mul, Pi.mul_apply, hcomp]
      exact hQ i (ev a i) (ev b i))
  | n + 1, Q, QA, hcomp, hQ => (isDiffOpOfOrder_succ_iff n QA).mpr fun a =>
      isDiffOpOfOrder_subring_pi ev hev n (fun i => adLeft (Q i) (ev a i)) (adLeft QA a)
        (fun b i => by
          simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, map_mul,
            Pi.sub_apply, Pi.mul_apply, hcomp])
        (fun i => (isDiffOpOfOrder_succ_iff n (Q i)).mp (hQ i) (ev a i))

private lemma locDiffOp_wellDef {R : Type u} [CommRing R] [CharP R 3] {P : R →+ R} {r : ℕ}
    (hP : IsFrobLinear r P) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] {a₁ a₂ : R} {m₁ m₂ : M} {s : S}
    (h1 : s * algebraMap R S (m₁ : R) = algebraMap R S a₁)
    (h2 : s * algebraMap R S (m₂ : R) = algebraMap R S a₂) :
    IsLocalization.mk' S (P (a₁ * (m₁ : R) ^ (3 ^ r - 1))) (m₁ ^ (3 ^ r)) =
      IsLocalization.mk' S (P (a₂ * (m₂ : R) ^ (3 ^ r - 1))) (m₂ ^ (3 ^ r)) := by
  have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
  have heqS : algebraMap R S (a₁ * (m₂ : R) - a₂ * (m₁ : R)) = 0 := by
    rw [map_sub, map_mul, map_mul, ← h1, ← h2]; ring
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp heqS
  have hta : (t : R) * a₁ * (m₂ : R) = (t : R) * a₂ * (m₁ : R) := by
    linear_combination ht
  have hbig : ((t : R) * (m₂ : R)) ^ (3 ^ r) * (a₁ * (m₁ : R) ^ (3 ^ r - 1)) =
      ((t : R) * (m₁ : R)) ^ (3 ^ r) * (a₂ * (m₂ : R) ^ (3 ^ r - 1)) := by
    have hsplit : ∀ x : R, x ^ (3 ^ r) = x ^ (3 ^ r - 1) * x := fun x => by
      rw [← pow_succ, show 3 ^ r - 1 + 1 = 3 ^ r by omega]
    rw [mul_pow, mul_pow, hsplit (t : R), hsplit (m₂ : R), hsplit (m₁ : R)]
    calc ((t : R) ^ (3 ^ r - 1) * (t : R)) * ((m₂ : R) ^ (3 ^ r - 1) * (m₂ : R)) *
            (a₁ * (m₁ : R) ^ (3 ^ r - 1))
        = (t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1) *
            ((t : R) * a₁ * (m₂ : R)) := by ring
      _ = (t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1) *
            ((t : R) * a₂ * (m₁ : R)) := by rw [hta]
      _ = _ := by ring
  have hPbig := congrArg P hbig
  rw [hP, hP, mul_pow, mul_pow] at hPbig
  rw [IsLocalization.mk'_eq_iff_eq]
  apply (IsLocalization.map_units S (t ^ (3 ^ r))).mul_right_injective
  dsimp only
  simp only [SubmonoidClass.coe_pow, ← map_mul]
  congr 1; linear_combination hPbig

private noncomputable def locFrobHom {R : Type u} [CommRing R] [CharP R 3] (P : R →+ R) (r : ℕ)
    (hP : IsFrobLinear r P) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] : S →+ S where
  toFun s :=
    let am := Classical.choose (IsLocalization.surj M s)
    IsLocalization.mk' S (P (am.1 * (am.2 : R) ^ (3 ^ r - 1))) (am.2 ^ (3 ^ r))
  map_zero' := by
    have h := locDiffOp_wellDef hP M S
      (Classical.choose_spec (IsLocalization.surj M (0 : S)))
      (show (0 : S) * algebraMap R S ((1 : M) : R) = algebraMap R S 0 by simp)
    dsimp only; rw [h]; simp
  map_add' s₁ s₂ := by
    let am₁ := Classical.choose (IsLocalization.surj M s₁)
    let am₂ := Classical.choose (IsLocalization.surj M s₂)
    have h₁ : s₁ * algebraMap R S (am₁.2 : R) = algebraMap R S am₁.1 :=
      Classical.choose_spec (IsLocalization.surj M s₁)
    have h₂ : s₂ * algebraMap R S (am₂.2 : R) = algebraMap R S am₂.1 :=
      Classical.choose_spec (IsLocalization.surj M s₂)
    let m : M := am₁.2 * am₂.2
    have h₁' : s₁ * algebraMap R S (m : R) = algebraMap R S (am₁.1 * (am₂.2 : R)) := by
      dsimp [m]; rw [map_mul, ← mul_assoc, h₁, map_mul]
    have h₂' : s₂ * algebraMap R S (m : R) = algebraMap R S (am₂.1 * (am₁.2 : R)) := by
      dsimp [m]; rw [map_mul, mul_comm (algebraMap R S (am₁.2 : R)), ← mul_assoc, h₂, map_mul]
    have h₁₂ : (s₁ + s₂) * algebraMap R S (m : R) =
        algebraMap R S (am₁.1 * (am₂.2 : R) + am₂.1 * (am₁.2 : R)) := by
      rw [add_mul, h₁', h₂', map_add]
    change IsLocalization.mk' S _ _ = _
    rw [locDiffOp_wellDef hP M S (Classical.choose_spec (IsLocalization.surj M (s₁ + s₂))) h₁₂,
      locDiffOp_wellDef hP M S h₁ h₁', locDiffOp_wellDef hP M S h₂ h₂',
      add_mul, map_add, ← IsLocalization.mk'_add]
    have hsame : ∀ x y : R, (m ^ (3 ^ r) : M) = m ^ (3 ^ r) →
        IsLocalization.mk' S x (m ^ (3 ^ r)) + IsLocalization.mk' S y (m ^ (3 ^ r)) =
        IsLocalization.mk' S (x + y) (m ^ (3 ^ r)) := fun x y _ => by
      apply (IsLocalization.map_units S (m ^ (3 ^ r))).mul_left_injective
      dsimp only
      rw [add_mul, IsLocalization.mk'_spec, IsLocalization.mk'_spec, IsLocalization.mk'_spec,
        map_add]
    rw [IsLocalization.mk'_add, hsame _ _ rfl]

private lemma locFrobHom_mk {R : Type u} [CommRing R] [CharP R 3] (P : R →+ R) (r : ℕ)
    (hP : IsFrobLinear r P) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] {s : S} {a : R} {m : M}
    (h : s * algebraMap R S (m : R) = algebraMap R S a) :
    locFrobHom P r hP M S s =
      IsLocalization.mk' S (P (a * (m : R) ^ (3 ^ r - 1))) (m ^ (3 ^ r)) :=
  locDiffOp_wellDef hP M S (Classical.choose_spec (IsLocalization.surj M s)) h

private lemma locFrobHom_spec {R : Type u} [CommRing R] [CharP R 3] (P : R →+ R) (r : ℕ)
    (hP : IsFrobLinear r P) (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] {s : S} {a : R} {m : M}
    (h : s * algebraMap R S (m : R) = algebraMap R S a) :
    locFrobHom P r hP M S s * algebraMap R S ((m : R) ^ (3 ^ r)) =
      algebraMap R S (P (a * (m : R) ^ (3 ^ r - 1))) := by
  rw [locFrobHom_mk P r hP M S h]
  rw [← SubmonoidClass.coe_pow]
  exact IsLocalization.mk'_spec S (P (a * (m : R) ^ (3 ^ r - 1))) (m ^ (3 ^ r))

private lemma locFrobHom_irrel {R : Type u} [CommRing R] [CharP R 3] (P : R →+ R) {r₁ r₂ : ℕ}
    (h1 : IsFrobLinear r₁ P) (h2 : IsFrobLinear r₂ P) (M : Submonoid R) (S : Type u)
    [CommRing S] [Algebra R S] [IsLocalization M S] (s : S) :
    locFrobHom P r₁ h1 M S s = locFrobHom P r₂ h2 M S s := by
  suffices hle : ∀ {a b : ℕ} (ha : IsFrobLinear a P) (hb : IsFrobLinear b P), a ≤ b →
      locFrobHom P a ha M S s = locFrobHom P b hb M S s by
    exact (hle h1 (isFrobLinear_mono (le_max_left r₁ r₂) h1) (le_max_left r₁ r₂)).trans
      (hle h2 (isFrobLinear_mono (le_max_right r₁ r₂) h2) (le_max_right r₁ r₂)).symm
  intro a b ha hb hab
  obtain ⟨⟨x, m⟩, hxm⟩ := IsLocalization.surj M s
  rw [locFrobHom_mk P a ha M S hxm, locFrobHom_mk P b hb M S hxm, IsLocalization.mk'_eq_iff_eq]
  simp only [SubmonoidClass.coe_pow]
  have hexp : x * (m : R) ^ (3 ^ b - 1) =
      ((m : R) ^ (3 ^ (b - a) - 1)) ^ (3 ^ a) * (x * (m : R) ^ (3 ^ a - 1)) := by
    have hpa : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
    have hpd : 1 ≤ 3 ^ (b - a) := Nat.one_le_pow (b - a) 3 (by omega)
    have hmul : 3 ^ a * 3 ^ (b - a) = 3 ^ b := by rw [← pow_add, show a + (b - a) = b by omega]
    rw [← pow_mul, mul_left_comm, ← pow_add]
    congr 2
    rw [← hmul]
    have hpb : 1 ≤ 3 ^ a * 3 ^ (b - a) := Nat.mul_le_mul hpa hpd
    zify [hpa, hpd, hpb]; ring
  rw [hexp, ha]
  congr 1
  rw [← mul_assoc, ← pow_mul, ← pow_add]
  have hpa : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
  have hpd : 1 ≤ 3 ^ (b - a) := Nat.one_le_pow (b - a) 3 (by omega)
  have hmul : 3 ^ a * 3 ^ (b - a) = 3 ^ b := by rw [← pow_add, show a + (b - a) = b by omega]
  have he : 3 ^ a + (3 ^ (b - a) - 1) * 3 ^ a = 3 ^ b := by
    rw [← hmul]; zify [hpd]; ring
  rw [he, mul_comm]

private lemma diffOp_frobLinear_default {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R) :
    IsFrobLinear (Classical.choose P.2 + 1) P.1.toAddMonoidHom :=
  isFrobLinear_of_isDiffOp
    (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a := 3) (by omega)))
    (Classical.choose_spec P.2)

private noncomputable def locDiffOp {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R)
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] : S →+ S :=
  locFrobHom P.1.toAddMonoidHom (Classical.choose P.2 + 1) (diffOp_frobLinear_default P) M S

private lemma locDiffOp_eq {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R) {r : ℕ}
    (hP : IsFrobLinear r P.1.toAddMonoidHom) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] (s : S) :
    locDiffOp P M S s = locFrobHom P.1.toAddMonoidHom r hP M S s :=
  locFrobHom_irrel P.1.toAddMonoidHom (diffOp_frobLinear_default P) hP M S s

private lemma locDiffOp_algebraMap {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R)
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (a : R) :
    locDiffOp P M S (algebraMap R S a) = algebraMap R S (P.1 a) := by
  obtain ⟨n, hn⟩ := P.2
  have hP : IsFrobLinear (n + 1) P.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a :=
      3) (by omega))) hn
  rw [locDiffOp_eq P hP M S]
  have h := locFrobHom_spec P.1.toAddMonoidHom (n + 1) hP M S
    (s := algebraMap R S a) (a := a) (m := 1) (by simp)
  simpa using h

private lemma locDiffOp_frobLinear {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R) {r : ℕ}
    (hP : IsFrobLinear r P.1.toAddMonoidHom) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : IsFrobLinear r (locDiffOp P M S) := by
  intro x s
  obtain ⟨⟨ax, mx⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨as, ms⟩, hs⟩ := IsLocalization.surj M s
  have hxs : x ^ (3 ^ r) * s * algebraMap R S (((mx ^ (3 ^ r) * ms : M) : R)) =
      algebraMap R S (ax ^ (3 ^ r) * as) := by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    calc x ^ (3 ^ r) * s * (algebraMap R S (mx : R) ^ (3 ^ r) * algebraMap R S (ms : R))
        = (x * algebraMap R S (mx : R)) ^ (3 ^ r) * (s * algebraMap R S (ms : R)) := by ring
      _ = algebraMap R S ax ^ (3 ^ r) * algebraMap R S as := by rw [hx, hs]
  rw [locDiffOp_eq P hP M S, locDiffOp_eq P hP M S,
    locFrobHom_mk _ r hP M S hxs, locFrobHom_mk _ r hP M S hs]
  apply (IsLocalization.map_units S ((mx ^ (3 ^ r) * ms) ^ (3 ^ r))).mul_left_injective
  dsimp only
  rw [IsLocalization.mk'_spec]
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_pow, ← pow_mul, map_mul, map_pow]
  have h1 : P.1.toAddMonoidHom (ax ^ (3 ^ r) * as *
      ((mx : R) ^ (3 ^ r * (3 ^ r - 1)) * (ms : R) ^ (3 ^ r - 1))) =
      (ax * (mx : R) ^ (3 ^ r - 1)) ^ (3 ^ r) * P.1 (as * (ms : R) ^ (3 ^ r - 1)) := by
    have e := hP (ax * (mx : R) ^ (3 ^ r - 1)) (as * (ms : R) ^ (3 ^ r - 1))
    refine (congrArg P.1.toAddMonoidHom ?_).trans e
    rw [mul_pow, ← pow_mul, mul_comm (3 ^ r - 1) (3 ^ r), pow_mul]; ring
  rw [h1, map_mul, map_pow]
  have h2 : x ^ (3 ^ r) * algebraMap R S (mx : R) ^ (3 ^ r * 3 ^ r) =
      (algebraMap R S ax * algebraMap R S (mx : R) ^ (3 ^ r - 1)) ^ (3 ^ r) := by
    have hsp : 3 ^ r * 3 ^ r = 3 ^ r + (3 ^ r - 1) * 3 ^ r := by
      have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
      zify [hp]; ring
    rw [hsp, pow_add, ← mul_assoc, ← mul_pow, hx, mul_pow, ← pow_mul]
  have h3 : IsLocalization.mk' S (P.1 (as * (ms : R) ^ (3 ^ r - 1))) (ms ^ (3 ^ r)) *
      algebraMap R S (ms : R) ^ (3 ^ r) = algebraMap R S (P.1 (as * (ms : R) ^ (3 ^ r - 1))) := by
    have := IsLocalization.mk'_spec S (P.1 (as * (ms : R) ^ (3 ^ r - 1))) (ms ^ (3 ^ r))
    rwa [SubmonoidClass.coe_pow, map_pow] at this
  calc algebraMap R S (ax * (mx : R) ^ (3 ^ r - 1)) ^ (3 ^ r) *
          algebraMap R S (P.1 (as * (ms : R) ^ (3 ^ r - 1)))
      = (x ^ (3 ^ r) * algebraMap R S (mx : R) ^ (3 ^ r * 3 ^ r)) *
          (IsLocalization.mk' S (P.1 (as * (ms : R) ^ (3 ^ r - 1))) (ms ^ (3 ^ r)) *
            algebraMap R S (ms : R) ^ (3 ^ r)) := by
          simp only [map_mul, map_pow]; rw [← h2, ← h3]
    _ = x ^ (3 ^ r) * IsLocalization.mk' S (P.1 (as * (ms : R) ^ (3 ^ r - 1))) (ms ^ (3 ^ r)) *
          (algebraMap R S (mx : R) ^ (3 ^ r * 3 ^ r) * algebraMap R S (ms : R) ^ (3 ^ r)) :=
          by ring

private lemma locDiffOp_charP {R : Type u} [CommRing R] [CharP R 3] (M : Submonoid R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (s : S) : (3 : S) * s = 0 := by
  rw [show (3 : S) = algebraMap R S ((3 : ℕ) : R) from (map_natCast _ 3).symm,
    CharP.cast_eq_zero R 3, map_zero, zero_mul]

private lemma locDiffOp_isDiffOp {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P : DiffOp R) {r : ℕ}
    (hP : IsFrobLinear r P.1.toAddMonoidHom) (M : Submonoid R) (S : Type u) [CommRing S]
    [Algebra R S] [IsLocalization M S] : IsDiffOpOfOrder (2 * 3 ^ r) (locDiffOp P M S) := by
  by_cases hnt : Nontrivial S
  · have _ : CharP S 3 :=
      ⟨fun n => by
        refine ⟨fun hn => ?_, fun h => by
          rw [← map_natCast (algebraMap R S) n, (CharP.cast_eq_zero_iff R 3 n).mpr h, map_zero]⟩
        by_contra hnd
        have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
        have h3 : (3 : S) = 0 := by simpa using locDiffOp_charP M S 1
        have hsplit : ((n : ℕ) : S) = ((n % 3 : ℕ) : S) := by
          conv_lhs => rw [show n = 3 * (n / 3) + n % 3 by omega]
          simp [Nat.cast_add, Nat.cast_mul, h3]
        rw [hsplit] at hn
        rcases hmod with h1 | h2
        · rw [h1, Nat.cast_one] at hn; exact one_ne_zero hn
        · rw [h2] at hn
          have : (1 : S) = 0 := by
            calc (1 : S) = (3 : S) - ((2 : ℕ) : S) := by rw [show (3 : S) = 2 + 1 by norm_num,
              Nat.cast_ofNat, add_sub_cancel_left]
              _ = 0 := by rw [h3, hn, sub_zero]
          exact one_ne_zero this⟩
    have _ : IsReduced S := ⟨fun z ⟨d, hzd⟩ => by
      obtain ⟨⟨az, mz⟩, hz⟩ := IsLocalization.surj M z
      have h0 : algebraMap R S (az ^ d) = 0 := by rw [map_pow, ← hz, mul_pow, hzd, zero_mul]
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp h0
      have htaz : (t : R) * az = 0 := IsNilpotent.eq_zero ⟨d, by
        rw [mul_pow]; cases d with
        | zero => simp at hzd
        | succ d' => rw [show (t : R) ^ (d' + 1) * az ^ (d' + 1) =
            (t : R) ^ d' * ((t : R) * az ^ (d' + 1)) by rw [pow_succ]; ring, ht, mul_zero]⟩
      apply (IsLocalization.map_units S mz).mul_left_injective
      dsimp only; rw [zero_mul, hz]
      exact (IsLocalization.map_eq_zero_iff M S _).mpr ⟨t, htaz⟩⟩
    exact isDiffOp_of_isFrobLinear (hasThreeBasis_localization hB M S) r
      (locDiffOp_frobLinear P hP M S)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hz : locDiffOp P M S = 0 := AddMonoidHom.ext fun s => Subsingleton.elim _ _
    rw [hz]; exact isDiffOpOfOrder_zero _

private lemma locDiffOp_add {R : Type u} [CommRing R] [CharP R 3] (P Q : DiffOp R)
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (s : S) :
    locDiffOp (P + Q) M S s = locDiffOp P M S s + locDiffOp Q M S s := by
  obtain ⟨n₁, h₁⟩ := P.2
  obtain ⟨n₂, h₂⟩ := Q.2
  let r := max n₁ n₂ + 1
  have hr₁ : IsFrobLinear r P.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₁
  have hr₂ : IsFrobLinear r Q.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₂
  have hr₁₂ : IsFrobLinear r (P + Q).1.toAddMonoidHom := fun a b => by
    have e1 : P.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P.1 b := hr₁ a b
    have e2 : Q.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * Q.1 b := hr₂ a b
    change P.1 _ + Q.1 _ = a ^ (3 ^ r) * (P.1 b + Q.1 b); rw [e1, e2, mul_add]
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M s
  apply (IsLocalization.map_units S (m ^ (3 ^ r))).mul_left_injective
  dsimp only
  rw [locDiffOp_eq (P + Q) hr₁₂, locDiffOp_eq P hr₁, locDiffOp_eq Q hr₂, add_mul,
    SubmonoidClass.coe_pow, locFrobHom_spec _ r hr₁₂ M S h, locFrobHom_spec _ r hr₁ M S h,
    locFrobHom_spec _ r hr₂ M S h]
  exact map_add (algebraMap R S) _ _

private lemma locDiffOp_mul {R : Type u} [CommRing R] [CharP R 3] (P Q : DiffOp R)
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (s : S) :
    locDiffOp (P * Q) M S s = locDiffOp P M S (locDiffOp Q M S s) := by
  obtain ⟨n₁, h₁⟩ := P.2
  obtain ⟨n₂, h₂⟩ := Q.2
  let r := max n₁ n₂ + 1
  have hr₁ : IsFrobLinear r P.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₁
  have hr₂ : IsFrobLinear r Q.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₂
  have hr₁₂ : IsFrobLinear (2 * r) (P * Q).1.toAddMonoidHom := fun a b => by
    have h₁' := isFrobLinear_mono (show r ≤ 2 * r by omega) hr₁
    have h₂' := isFrobLinear_mono (show r ≤ 2 * r by omega) hr₂
    have e2 : Q.1 (a ^ (3 ^ (2 * r)) * b) = a ^ (3 ^ (2 * r)) * Q.1 b := h₂' a b
    have e1 : P.1 (a ^ (3 ^ (2 * r)) * Q.1 b) = a ^ (3 ^ (2 * r)) * P.1 (Q.1 b) := h₁' a (Q.1 b)
    change P.1 (Q.1 (a ^ (3 ^ (2 * r)) * b)) = a ^ (3 ^ (2 * r)) * P.1 (Q.1 b); rw [e2, e1]
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M s
  have hQs : locDiffOp Q M S s * algebraMap R S (((m ^ (3 ^ r) : M) : R)) =
      algebraMap R S (Q.1 (a * (m : R) ^ (3 ^ r - 1))) := by
    rw [locDiffOp_eq Q hr₂]; exact locFrobHom_spec _ r hr₂ M S h
  have hPQs : locDiffOp P M S (locDiffOp Q M S s) *
      algebraMap R S ((((m ^ (3 ^ r)) ^ (3 ^ r) : M) : R)) =
      algebraMap R S (P.1 (Q.1 (a * (m : R) ^ (3 ^ r - 1)) *
        ((m : R) ^ (3 ^ r)) ^ (3 ^ r - 1))) := by
    rw [locDiffOp_eq P hr₁]; exact locFrobHom_spec _ r hr₁ M S hQs
  have hm2 : (m ^ (3 ^ r)) ^ (3 ^ r) = m ^ (3 ^ (2 * r)) := by
    rw [← pow_mul, ← pow_add, show r + r = 2 * r by omega]
  apply (IsLocalization.map_units S (m ^ (3 ^ (2 * r)))).mul_left_injective
  dsimp only
  rw [locDiffOp_eq (P * Q) hr₁₂, show (((m ^ (3 ^ (2 * r)) : M) : R)) = (m : R) ^ (3 ^ (2 * r))
      from SubmonoidClass.coe_pow m _, locFrobHom_spec _ (2 * r) hr₁₂ M S h]
  rw [hm2] at hPQs
  rw [show (m : R) ^ (3 ^ (2 * r)) = (((m ^ (3 ^ (2 * r)) : M) : R)) from
      (SubmonoidClass.coe_pow m _).symm, hPQs]
  congr 1
  change P.1 (Q.1 (a * (m : R) ^ (3 ^ (2 * r) - 1))) = _
  congr 1
  have eQ : ((m : R) ^ (3 ^ r - 1)) ^ (3 ^ r) * Q.1 (a * (m : R) ^ (3 ^ r - 1)) =
      Q.1 (((m : R) ^ (3 ^ r - 1)) ^ (3 ^ r) * (a * (m : R) ^ (3 ^ r - 1))) := (hr₂ _ _).symm
  have hcomm : Q.1 (a * (m : R) ^ (3 ^ r - 1)) * ((m : R) ^ (3 ^ r)) ^ (3 ^ r - 1) =
      ((m : R) ^ (3 ^ r - 1)) ^ (3 ^ r) * Q.1 (a * (m : R) ^ (3 ^ r - 1)) := by
    rw [mul_comm, ← pow_mul, ← pow_mul, mul_comm (3 ^ r) (3 ^ r - 1)]
  rw [hcomm, eQ]
  congr 1
  rw [← pow_mul, mul_left_comm, ← pow_add]
  congr 2
  have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
  have h32 : 3 ^ (2 * r) = 3 ^ r * 3 ^ r := by rw [show 2 * r = r + r by omega, pow_add]
  rw [h32]
  have hp2 : 1 ≤ 3 ^ r * 3 ^ r := Nat.mul_le_mul hp hp
  zify [hp, hp2]; ring

private lemma locDiffOp_ofRing {R : Type u} [CommRing R] [CharP R 3] (c : R)
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] (s : S) :
    locDiffOp (diffOpOfRing c) M S s = algebraMap R S c * s := by
  have h0 : IsFrobLinear 0 (diffOpOfRing c).1.toAddMonoidHom := fun a b => by
    change c * (a ^ 1 * b) = a ^ 1 * (c * b); ring
  obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M s
  apply (IsLocalization.map_units S m).mul_left_injective
  dsimp only
  have hsp := locFrobHom_spec (diffOpOfRing c).1.toAddMonoidHom 0 h0 M S h
  rw [locDiffOp_eq (diffOpOfRing c) h0]
  simp only [pow_zero, pow_one, Nat.sub_self] at hsp
  rw [hsp, mul_one, mul_assoc, h, ← map_mul]; rfl

private abbrev pCompl {R : Type u} [CommRing R] (p : PrimeSpectrum R) : Submonoid R :=
  p.asIdeal.primeCompl

private lemma exists_basicOpen_sub {R : Type u} [CommRing R] (U : (Spec (.of R)).Opens)
    {x : PrimeSpectrum R} (hx : x ∈ U) :
    ∃ (f : R), PrimeSpectrum.basicOpen f ≤ U ∧ x ∈ PrimeSpectrum.basicOpen f := by
  obtain ⟨_, ⟨V, ⟨f, rfl⟩, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
  exact ⟨f, hfU, hxf⟩

private noncomputable def liftSectionApp {R : Type u} [CommRing R] [CharP R 3] (P : DiffOp R)
    (V : (Spec (.of R)).Opens) : Γ(Spec (.of R), V) →+ Γ(Spec (.of R), V) where
  toFun s :=
    ⟨fun x => locDiffOp P (pCompl x.1) (StructureSheaf.Localizations R x.1) (s.1 x),
      fun x => by
        obtain ⟨n, hn⟩ := P.2
        let r := n + 1
        have hP : IsFrobLinear r P.1.toAddMonoidHom :=
          isFrobLinear_of_isDiffOp (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a :=
            3) (by omega))) hn
        obtain ⟨W, hxW, iWV, a, b, hW⟩ := s.2 x
        refine ⟨W, hxW, iWV, P.1 (a * b ^ (3 ^ r - 1)), b ^ (3 ^ r), fun y => ?_⟩
        obtain ⟨hby, hsy⟩ := hW y
        refine ⟨(pCompl y.1).pow_mem hby (3 ^ r), ?_⟩
        dsimp only
        have hspec : s.1 (iWV y) * algebraMap R (StructureSheaf.Localizations R y.1) b =
            algebraMap R (StructureSheaf.Localizations R y.1) a := by
          have hmk : (LocalizedModule.mk a (⟨b, hby⟩ : pCompl y.1) :
              StructureSheaf.Localizations R y.1) =
              IsLocalization.mk' (StructureSheaf.Localizations R y.1) a (⟨b, hby⟩ : pCompl y.1) :=
            congrFun (congrFun Localization.mk_eq_mk' a) ⟨b, hby⟩
          have h1 : s.1 (iWV y) =
            IsLocalization.mk' (StructureSheaf.Localizations R y.1) a (⟨b, hby⟩ : pCompl y.1) :=
            hsy.trans hmk
          rw [h1]
          exact IsLocalization.mk'_spec (StructureSheaf.Localizations R y.1) a (⟨b,
            hby⟩ : pCompl y.1)
        have hmk2 : IsLocalization.mk' (StructureSheaf.Localizations R y.1)
            (P.1 (a * b ^ (3 ^ r - 1))) ((⟨b, hby⟩ : pCompl y.1) ^ (3 ^ r)) =
            LocalizedModule.mk (P.1 (a * b ^ (3 ^ r - 1)))
              ⟨b ^ (3 ^ r), (pCompl y.1).pow_mem hby (3 ^ r)⟩ :=
          (congrFun (congrFun Localization.mk_eq_mk' (P.1 (a * b ^ (3 ^ r - 1))))
            ((⟨b, hby⟩ : pCompl y.1) ^ (3 ^ r))).symm
        exact (locDiffOp_eq P hP (pCompl y.1) (StructureSheaf.Localizations R y.1)
          (s.1 (iWV y))).trans ((locFrobHom_mk _ r hP (pCompl y.1)
            (StructureSheaf.Localizations R y.1) (m := ⟨b, hby⟩) hspec).trans hmk2)⟩
  map_zero' := Subtype.ext (funext fun x => map_zero _)
  map_add' s t := Subtype.ext (funext fun x => map_add _ (s.1 x) (t.1 x))

private noncomputable def liftSection {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P : DiffOp R) :
    DiffOpSection (Spec (.of R)) ⊤ where
  app V _ := liftSectionApp P V
  naturality _ _ _ _ _ := rfl
  locally_diffOp x _ := by
    obtain ⟨n, hn⟩ := P.2
    let r := n + 1
    have hP : IsFrobLinear r P.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a :=
        3) (by omega))) hn
    refine ⟨⊤, le_rfl, 2 * 3 ^ r, trivial, fun W _ => ?_⟩
    let ev : Γ(Spec (.of R), W) →+* ∀ y : W, StructureSheaf.Localizations R y.1 :=
      { toFun := Subtype.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact isDiffOpOfOrder_subring_pi ev Subtype.val_injective (2 * 3 ^ r)
      (fun y => locDiffOp P (pCompl y.1) (StructureSheaf.Localizations R y.1))
      (liftSectionApp P W) (fun _ _ => rfl)
      (fun y => locDiffOp_isDiffOp hB P hP (pCompl y.1) _)

private noncomputable def specConst {R : Type u} [CommRing R] (V : (Spec (.of R)).Opens) :
    R →+* Γ(Spec (.of R), V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.map (homOfLE le_top).op).hom

private lemma specConst_val {R : Type u} [CommRing R] (V : (Spec (.of R)).Opens) (a : R) (x : V) :
    (specConst V a).1 x = algebraMap R (StructureSheaf.Localizations R x.1) a := rfl

private lemma specConst_res {R : Type u} [CommRing R] {U V : (Spec (.of R)).Opens} (h : V ≤ U)
    (a : R) : (Spec (.of R)).presheaf.map (homOfLE h).op (specConst U a) = specConst V a := rfl

private lemma liftSection_specConst {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P : DiffOp R) (V : (Spec (.of R)).Opens) (a : R) :
    (liftSection hB P).app V le_top (specConst V a) = specConst V (P.1 a) :=
  Subtype.ext (funext fun x => locDiffOp_algebraMap P (pCompl x.1) _ a)

private lemma liftSection_add {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P Q : DiffOp R) (V : (Spec (.of R)).Opens) :
    (liftSection hB (P + Q)).app V le_top =
      (liftSection hB P).app V le_top + (liftSection hB Q).app V le_top :=
  AddMonoidHom.ext fun s => Subtype.ext (funext fun x => locDiffOp_add P Q (pCompl x.1) _ (s.1 x))

private lemma liftSection_mul {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (P Q : DiffOp R) (V : (Spec (.of R)).Opens) :
    (liftSection hB (P * Q)).app V le_top =
      ((liftSection hB P).app V le_top).comp ((liftSection hB Q).app V le_top) :=
  AddMonoidHom.ext fun s => Subtype.ext (funext fun x => locDiffOp_mul P Q (pCompl x.1) _ (s.1 x))

private lemma liftSection_ofRing {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (a : R) (V : (Spec (.of R)).Opens)
    (s : Γ(Spec (.of R), V)) :
    (liftSection hB (diffOpOfRing a)).app V le_top s = specConst V a * s :=
  Subtype.ext (funext fun x => locDiffOp_ofRing a (pCompl x.1) _ (s.1 x))

private def ofSectionDiffOp (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) : DiffOpSection X U where
  app V hV := mulLeftHom (X.presheaf.map (homOfLE hV).op a)
  naturality V W hW hV s := by
    simp only [mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  locally_diffOp x hx := ⟨U, le_rfl, 0, hx, fun W _ => isDiffOpOfOrder_mulLeft _⟩

private def addDiffOpSection {X : Scheme.{u}} {U : X.Opens} (P Q : DiffOpSection X U) :
    DiffOpSection X U where
  app V hV := P.app V hV + Q.app V hV
  naturality V W hW hV s := by
    simp only [AddMonoidHom.add_apply, map_add, P.naturality V W hW hV s, Q.naturality V W hW hV s]
  locally_diffOp x hx := by
    obtain ⟨V₁, hV₁, n₁, hx₁, hn₁⟩ := P.locally_diffOp x hx
    obtain ⟨V₂, hV₂, n₂, hx₂, hn₂⟩ := Q.locally_diffOp x hx
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, max n₁ n₂, ⟨hx₁, hx₂⟩, fun W hW => ?_⟩
    exact isDiffOpOfOrder_add _
      (isDiffOpOfOrder_mono (le_max_left n₁ n₂) (hn₁ W (hW.trans inf_le_left)))
      (isDiffOpOfOrder_mono (le_max_right n₁ n₂) (hn₂ W (hW.trans inf_le_right)))

private def mulDiffOpSection {X : Scheme.{u}} {U : X.Opens} (P Q : DiffOpSection X U) :
    DiffOpSection X U where
  app V hV := (P.app V hV).comp (Q.app V hV)
  naturality V W hW hV s := by
    simp only [AddMonoidHom.comp_apply, P.naturality V W hW hV (Q.app V hV s),
      Q.naturality V W hW hV s]
  locally_diffOp x hx := by
    obtain ⟨V₁, hV₁, n₁, hx₁, hn₁⟩ := P.locally_diffOp x hx
    obtain ⟨V₂, hV₂, n₂, hx₂, hn₂⟩ := Q.locally_diffOp x hx
    refine ⟨V₁ ⊓ V₂, inf_le_left.trans hV₁, n₁ + n₂, ⟨hx₁, hx₂⟩, fun W hW => ?_⟩
    exact isDiffOpOfOrder_comp (hn₁ W (hW.trans inf_le_left)) (hn₂ W (hW.trans inf_le_right))

private lemma spec_section_ext {R : Type u} [CommRing R] {U : (Spec (.of R)).Opens}
    {s t : Γ(Spec (.of R), U)} {ι : Type*} (V : ι → (Spec (.of R)).Opens) (hV : ∀ i, V i ≤ U)
    (hcov : ∀ x ∈ U, ∃ i, x ∈ V i)
    (heq : ∀ i, (Spec (.of R)).presheaf.map (homOfLE (hV i)).op s =
      (Spec (.of R)).presheaf.map (homOfLE (hV i)).op t) : s = t := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨i, hxi⟩ := hcov x.1 x.2
  exact congrFun (congrArg Subtype.val (heq i)) ⟨x.1, hxi⟩

private lemma isDiffOp_on_cover {R : Type u} [CommRing R] {U : (Spec (.of R)).Opens}
    {ι : Type*} (V : ι → (Spec (.of R)).Opens) (hV : ∀ i, V i ≤ U)
    (hcov : ∀ x ∈ U, ∃ i, x ∈ V i) :
    ∀ (n : ℕ) (QU : Γ(Spec (.of R), U) →+ Γ(Spec (.of R), U))
      (QV : ∀ i, Γ(Spec (.of R), V i) →+ Γ(Spec (.of R), V i)),
      (∀ i s, (Spec (.of R)).presheaf.map (homOfLE (hV i)).op (QU s) =
        QV i ((Spec (.of R)).presheaf.map (homOfLE (hV i)).op s)) →
      (∀ i, IsDiffOpOfOrder n (QV i)) → IsDiffOpOfOrder n QU
  | 0, QU, QV, hnat, hQ => fun a b =>
      spec_section_ext V hV hcov fun i => by
        rw [hnat, map_mul, hQ i, map_mul, hnat]
  | n + 1, QU, QV, hnat, hQ => (isDiffOpOfOrder_succ_iff n QU).mpr fun a =>
      isDiffOp_on_cover V hV hcov n (adLeft QU a)
        (fun i => adLeft (QV i) ((Spec (.of R)).presheaf.map (homOfLE (hV i)).op a))
        (fun i b => by
          simp only [adLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, map_mul, hnat])
        (fun i => (isDiffOpOfOrder_succ_iff n (QV i)).mp (hQ i) _)

private lemma exists_order_on_basicOpen {R : Type u} [CommRing R] (f : R)
    {U : (Spec (.of R)).Opens} (hf : PrimeSpectrum.basicOpen f ≤ U)
    (Q : DiffOpSection (Spec (.of R)) U) :
    ∃ n : ℕ, IsDiffOpOfOrder n (Q.app (PrimeSpectrum.basicOpen f) hf) := by
  let Qf := Q.restrict hf
  choose V hV n hxn hn using fun x : PrimeSpectrum.basicOpen f => Qf.locally_diffOp x.1 x.2
  have hcomp : IsCompact (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isCompact_basicOpen f
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x => (V x).1)
    (fun x => (V x).2) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxn ⟨y, hy⟩⟩)
  let N := s.sup n
  refine ⟨N, isDiffOp_on_cover (fun x : s => V x.1) (fun x => hV x.1) (fun y hy => ?_) N
    (Qf.app (PrimeSpectrum.basicOpen f) le_rfl) (fun x => Qf.app (V x.1) (hV x.1))
    (fun x t => Qf.naturality _ _ (hV x.1) le_rfl t)
    (fun x => isDiffOpOfOrder_mono (Finset.le_sup x.2) (hn x.1 (V x.1) le_rfl))⟩
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact ⟨⟨x, hxs⟩, hyx⟩

private lemma spec_frobLinear_of_isDiffOp {R : Type u} [CommRing R] [CharP R 3]
    (V : (Spec (.of R)).Opens) {n r : ℕ} (hnr : n < 3 ^ r)
    {P : Γ(Spec (.of R), V) →+ Γ(Spec (.of R), V)} (hP : IsDiffOpOfOrder n P) :
    IsFrobLinear r P := by
  by_cases hnt : Nontrivial Γ(Spec (.of R), V)
  · have h3 : (3 : Γ(Spec (.of R), V)) = 0 := by
      rw [show (3 : Γ(Spec (.of R), V)) = specConst V ((3 : ℕ) : R) from (map_natCast _ 3).symm,
        CharP.cast_eq_zero R 3, map_zero]
    have _ : CharP Γ(Spec (.of R), V) 3 := ⟨fun m => by
      refine ⟨fun hm => ?_, fun h => by
        obtain ⟨q, rfl⟩ := h; simp [Nat.cast_mul, h3]⟩
      by_contra hnd
      have hsp : (m : Γ(Spec (.of R), V)) = ((m % 3 : ℕ) : _) := by
        conv_lhs => rw [show m = 3 * (m / 3) + m % 3 by omega]
        simp [Nat.cast_add, Nat.cast_mul, h3]
      rw [hsp] at hm
      have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · rw [h1, Nat.cast_one] at hm; exact one_ne_zero hm
      · rw [h2] at hm
        exact one_ne_zero (show (1 : Γ(Spec (.of R), V)) = 0 by
          calc (1 : Γ(Spec (.of R),
            V)) = (3 : _) - ((2 : ℕ) : _) := by rw [show (3 : Γ(Spec (.of R),
              V)) = 2 + 1 by norm_num, Nat.cast_ofNat, add_sub_cancel_left]
            _ = 0 := by rw [h3, hm, sub_zero])⟩
    exact isFrobLinear_of_isDiffOp hnr hP
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro _ _; exact Subsingleton.elim _ _

private lemma diffOpSection_eq_on_basicOpen {R : Type u} [CommRing R] [CharP R 3] (f : R)
    {P Q : DiffOpSection (Spec (.of R)) (PrimeSpectrum.basicOpen f)}
    (hconst : ∀ a : R, P.app (PrimeSpectrum.basicOpen f) le_rfl (specConst _ a) =
      Q.app (PrimeSpectrum.basicOpen f) le_rfl (specConst _ a))
    (W : (Spec (.of R)).Opens) (hW : W ≤ PrimeSpectrum.basicOpen f)
    (s : Γ(Spec (.of R), W)) : P.app W hW s = Q.app W hW s := by
  have hbasic : ∀ (g : R) (hg : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
      (t : Γ(Spec (.of R), PrimeSpectrum.basicOpen g)),
      P.app _ hg t = Q.app _ hg t := by
    intro g hg t
    obtain ⟨n₁, hn₁⟩ := exists_order_on_basicOpen g hg P
    obtain ⟨n₂, hn₂⟩ := exists_order_on_basicOpen g hg Q
    let r := max n₁ n₂ + 1
    have hfl₁ : IsFrobLinear r (P.app _ hg) := spec_frobLinear_of_isDiffOp _
      (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) hn₁
    have hfl₂ : IsFrobLinear r (Q.app _ hg) := spec_frobLinear_of_isDiffOp _
      (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) hn₂
    let _ : Algebra R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) :=
      StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen g))
    have _ : IsLocalization.Away g Γ(Spec (.of R), PrimeSpectrum.basicOpen g) :=
      StructureSheaf.IsLocalization.to_basicOpen R g
    have halg : ∀ a : R, algebraMap R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) a =
        specConst _ a := fun _ => Subtype.ext (funext fun _ => rfl)
    obtain ⟨⟨a, ⟨_, d, rfl⟩⟩, htd⟩ := IsLocalization.surj (Submonoid.powers g) t
    dsimp only at htd
    have hu : IsUnit (algebraMap R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) (g ^ d)) :=
      IsLocalization.map_units (M := Submonoid.powers g) _ ⟨g ^ d, d, rfl⟩
    apply (hu.pow (3 ^ r)).mul_right_injective
    dsimp only
    have hta : (algebraMap R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) (g ^ d)) ^ (3 ^ r) * t =
        specConst _ (a * (g ^ d) ^ (3 ^ r - 1)) := by
      have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
      have hsp : 3 ^ r = 1 + (3 ^ r - 1) := by omega
      calc algebraMap R _ (g ^ d) ^ (3 ^ r) * t
          = (t * algebraMap R _ (g ^ d)) * algebraMap R _ (g ^ d) ^ (3 ^ r - 1) := by
              conv_lhs => rw [hsp]
              rw [pow_add, pow_one]; ring
        _ = specConst _ (a * (g ^ d) ^ (3 ^ r - 1)) := by
              rw [htd, ← map_pow, ← map_mul, halg]
    rw [← hfl₁, ← hfl₂, hta, ← specConst_res hg, ← P.naturality _ _ hg le_rfl,
      ← Q.naturality _ _ hg le_rfl, hconst]
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨g, hgW', hxg⟩ := exists_basicOpen_sub W x.2
  have heq := (P.naturality W (PrimeSpectrum.basicOpen g) hgW' hW s).trans
    ((hbasic g (hgW'.trans hW) ((Spec (.of R)).presheaf.map (homOfLE hgW').op s)).trans
      (Q.naturality W (PrimeSpectrum.basicOpen g) hgW' hW s).symm)
  exact congrFun (congrArg Subtype.val heq) ⟨x.1, hxg⟩

private lemma spec_basicOpen_surj {R : Type u} [CommRing R] (f : R)
    (t : Γ(Spec (.of R), PrimeSpectrum.basicOpen f)) :
    ∃ (d : ℕ) (b : R), specConst (PrimeSpectrum.basicOpen f) (f ^ d) * t = specConst _ b := by
  let _ : Algebra R Γ(Spec (.of R), PrimeSpectrum.basicOpen f) :=
    StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen f))
  have _ : IsLocalization.Away f Γ(Spec (.of R), PrimeSpectrum.basicOpen f) :=
    StructureSheaf.IsLocalization.to_basicOpen R f
  obtain ⟨⟨b, ⟨_, d, rfl⟩⟩, hbd⟩ := IsLocalization.surj (Submonoid.powers f) t
  have halg : ∀ a : R, specConst (PrimeSpectrum.basicOpen f) a = algebraMap R _ a :=
    fun _ => Subtype.ext (funext fun _ => rfl)
  exact ⟨d, b, by rw [halg, halg, mul_comm]; exact hbd⟩

private lemma clearDenomSection {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (f : R)
    (Q : DiffOpSection (Spec (.of R)) (PrimeSpectrum.basicOpen f)) :
    ∃ (r k : ℕ) (P : DiffOp R), IsFrobLinear r P.1.toAddMonoidHom ∧
      ∀ (W : (Spec (.of R)).Opens) (hW : W ≤ PrimeSpectrum.basicOpen f) (s : Γ(Spec (.of R), W)),
        specConst W (f ^ (3 ^ r * k)) * Q.app W hW s = (liftSection hB P).app W le_top s := by
  obtain ⟨n, hn⟩ := exists_order_on_basicOpen f le_rfl Q
  let r := n + 1
  have hfl : IsFrobLinear r (Q.app (PrimeSpectrum.basicOpen f) le_rfl) :=
    spec_frobLinear_of_isDiffOp _
      (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (a := 3) (by omega))) hn
  choose dij bij hbij using fun p : Fin (3 ^ r) × Fin (3 ^ r) =>
    spec_basicOpen_surj f
      (Q.app (PrimeSpectrum.basicOpen f) le_rfl (specConst _ (u ^ p.1.1 * w ^ p.2.1)))
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = Finset.univ.sup dij := ⟨_, rfl⟩
  have hkd : ∀ p : Fin (3 ^ r) × Fin (3 ^ r), dij p ≤ 3 ^ r * k := fun p =>
    le_trans (hk_eq ▸ Finset.le_sup (Finset.mem_univ p))
      (le_mul_of_one_le_left (Nat.zero_le k) (Nat.one_le_pow r 3 (by omega)))
  let val : Fin (3 ^ r) → Fin (3 ^ r) → R := fun i j =>
    f ^ (3 ^ r * k - dij (i, j)) * bij (i, j)
  have hval : ∀ i j : Fin (3 ^ r),
      specConst (PrimeSpectrum.basicOpen f) (f ^ (3 ^ r * k)) *
        Q.app (PrimeSpectrum.basicOpen f) le_rfl (specConst _ (u ^ i.1 * w ^ j.1)) =
      specConst _ (val i j) := fun i j => by
    rw [show 3 ^ r * k = (3 ^ r * k - dij (i, j)) + dij (i, j) by have := hkd (i, j); omega,
      pow_add, map_mul, mul_assoc, hbij (i, j), ← map_mul]
  obtain ⟨P, hPr, hPapp⟩ : ∃ P : DiffOp R, IsFrobLinear r P.1.toAddMonoidHom ∧
      ∀ a : R, P.1 a = mkFrobLin hB r val a :=
    ⟨⟨(mkFrobLin hB r val).toIntLinearMap,
      ⟨2 * 3 ^ r, isDiffOp_of_isFrobLinear hB r (mkFrobLin_frobLinear hB r val)⟩⟩,
      mkFrobLin_frobLinear hB r val, fun _ => rfl⟩
  refine ⟨r, k, P, hPr, fun W hW s => ?_⟩
  refine diffOpSection_eq_on_basicOpen f
    (P := mulDiffOpSection (ofSectionDiffOp (Spec (.of R)) (PrimeSpectrum.basicOpen f)
      (specConst (PrimeSpectrum.basicOpen f) (f ^ (3 ^ r * k)))) Q)
    (Q := (liftSection hB P).restrict le_top) (fun a => ?_) W hW s
  show specConst (PrimeSpectrum.basicOpen f) (f ^ (3 ^ r * k)) *
      Q.app (PrimeSpectrum.basicOpen f) le_rfl (specConst (PrimeSpectrum.basicOpen f) a) =
    (liftSection hB P).app (PrimeSpectrum.basicOpen f) le_top
      (specConst (PrimeSpectrum.basicOpen f) a)
  rw [liftSection_specConst hB P (PrimeSpectrum.basicOpen f) a]
  conv_lhs => rw [frobCoord_spec hB r a]
  conv_rhs => rw [hPapp a]
  have hmk : mkFrobLin hB r val a = ∑ i, ∑ j, (frobCoord hB r a i j) ^ (3 ^ r) * val i j := rfl
  rw [hmk]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : specConst (PrimeSpectrum.basicOpen f)
      (frobCoord hB r a i j ^ (3 ^ r) * (u ^ i.1 * w ^ j.1)) =
      specConst _ (frobCoord hB r a i j) ^ (3 ^ r) * specConst _ (u ^ i.1 * w ^ j.1) := by
    rw [map_mul, map_pow]
  rw [mul_assoc (frobCoord hB r a i j ^ (3 ^ r)), he, hfl, ← mul_assoc,
    mul_comm (specConst (PrimeSpectrum.basicOpen f) (f ^ (3 ^ r * k))), mul_assoc, hval i j,
    ← map_pow, ← map_mul]

private lemma liftSection_surjective {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (Q : DiffOpSection (Spec (.of R)) ⊤) :
    ∃ P : DiffOp R, ∀ V hV, (liftSection hB P).app V le_top = Q.app V hV := by
  have htop : PrimeSpectrum.basicOpen (1 : R) = ⊤ := PrimeSpectrum.basicOpen_one
  have hle : PrimeSpectrum.basicOpen (1 : R) ≤ ⊤ := le_top
  obtain ⟨r, k, P, _, hQP⟩ := clearDenomSection hB 1 (Q.restrict hle)
  refine ⟨P, fun V _ => AddMonoidHom.ext fun s => ?_⟩
  have hV : V ≤ PrimeSpectrum.basicOpen (1 : R) := by rw [htop]; exact le_top
  have h := (hQP V hV s).symm
  rw [one_pow, map_one, one_mul] at h
  exact h

/-! #### Localized module action and `tildeDMod ⊣ gammaDMod` -/

private lemma diffOp_comm_frob {R : Type u} [CommRing R] {P : DiffOp R} {r : ℕ}
    (hP : IsFrobLinear r P.1.toAddMonoidHom) (a : R) :
    P * diffOpOfRing (a ^ (3 ^ r)) = diffOpOfRing (a ^ (3 ^ r)) * P :=
  Subtype.ext (LinearMap.ext fun b => hP a b)

private lemma diffOp_smul_frob {R : Type u} [CommRing R] {N : Type u} [AddCommGroup N]
    [Module (DiffOp R) N] {P : DiffOp R} {r : ℕ} (hP : IsFrobLinear r P.1.toAddMonoidHom)
    (a : R) (x : N) :
    P • (diffOpOfRing (a ^ (3 ^ r)) • x) = diffOpOfRing (a ^ (3 ^ r)) • (P • x) := by
  rw [← mul_smul, diffOp_comm_frob hP a, mul_smul]

private structure ResCarrier {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) where
  val : N

private lemma ResCarrier.ext {R : Type u} [CommRing R] {N : ModuleCat.{u} (DiffOp R)}
    {x y : ResCarrier N} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instAddCommGroupRes {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) :
    AddCommGroup (ResCarrier N) where
  add x y := ⟨x.val + y.val⟩
  add_assoc a b c := ResCarrier.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := ResCarrier.ext (zero_add a.val)
  add_zero a := ResCarrier.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := ResCarrier.ext (zero_nsmul a.val)
  nsmul_succ n a := ResCarrier.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := ResCarrier.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := ResCarrier.ext (zero_zsmul a.val)
  zsmul_succ' n a := ResCarrier.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ResCarrier.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := ResCarrier.ext (neg_add_cancel a.val)
  add_comm a b := ResCarrier.ext (add_comm a.val b.val)

private instance instModuleRes {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) :
    Module R (ResCarrier N) where
  smul a x := ⟨diffOpOfRing a • x.val⟩
  one_smul x := ResCarrier.ext (by show diffOpOfRing 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul a b x := ResCarrier.ext (by
    show diffOpOfRing (a * b) • x.val = diffOpOfRing a • (diffOpOfRing b • x.val)
    rw [map_mul, mul_smul])
  smul_zero a := ResCarrier.ext (smul_zero _)
  smul_add a x y := ResCarrier.ext (smul_add _ x.val y.val)
  add_smul a b x := ResCarrier.ext (by
    show diffOpOfRing (a + b) • x.val = diffOpOfRing a • x.val + diffOpOfRing b • x.val
    rw [map_add, add_smul])
  zero_smul x := ResCarrier.ext (by show diffOpOfRing 0 • x.val = 0; rw [map_zero, zero_smul])

private noncomputable def resMod {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) :
    ModuleCat.{u} (CommRingCat.of R) :=
  ModuleCat.of (CommRingCat.of R) (ResCarrier N)

private noncomputable def resModMap {R : Type u} [CommRing R] {N₁ N₂ : ModuleCat.{u} (DiffOp R)}
    (φ : N₁ ⟶ N₂) : resMod N₁ ⟶ resMod N₂ :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨φ.hom x.val⟩
      map_add' := fun x y => ResCarrier.ext (map_add φ.hom x.val y.val)
      map_smul' := fun a x => ResCarrier.ext (map_smul φ.hom (diffOpOfRing a) x.val) }

private def dAct {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (P : DiffOp R) (x : ResCarrier N) : ResCarrier N :=
  ⟨P • x.val⟩

private lemma dAct_zero {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) (P : DiffOp R) :
    dAct N P 0 = 0 := ResCarrier.ext (smul_zero P)

private lemma dAct_add {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R)) (P : DiffOp R)
    (x y : ResCarrier N) : dAct N P (x + y) = dAct N P x + dAct N P y :=
  ResCarrier.ext (smul_add P x.val y.val)

private lemma dAct_add_left {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (P Q : DiffOp R) (x : ResCarrier N) : dAct N (P + Q) x = dAct N P x + dAct N Q x :=
  ResCarrier.ext (add_smul P Q x.val)

private lemma dAct_mul {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (P Q : DiffOp R) (x : ResCarrier N) : dAct N (P * Q) x = dAct N P (dAct N Q x) :=
  ResCarrier.ext (mul_smul P Q x.val)

private lemma dAct_ofRing {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (a : R) (x : ResCarrier N) : dAct N (diffOpOfRing a) x = a • x := rfl

private lemma dAct_smul_frob {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    {P : DiffOp R} {r : ℕ} (hP : IsFrobLinear r P.1.toAddMonoidHom) (a : R) (x : ResCarrier N) :
    dAct N P ((a ^ (3 ^ r)) • x) = (a ^ (3 ^ r)) • dAct N P x :=
  ResCarrier.ext (diffOp_smul_frob hP a x.val)

private lemma locModAct_wellDef {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) {P : DiffOp R} {r : ℕ} (hP : IsFrobLinear r P.1.toAddMonoidHom)
    (x₁ x₂ : ResCarrier N) (m₁ m₂ : M)
    (h : LocalizedModule.mk x₁ m₁ = LocalizedModule.mk x₂ m₂) :
    LocalizedModule.mk (dAct N P (((m₁ : R) ^ (3 ^ r - 1)) • x₁)) (m₁ ^ (3 ^ r)) =
    LocalizedModule.mk (dAct N P (((m₂ : R) ^ (3 ^ r - 1)) • x₂)) (m₂ ^ (3 ^ r)) := by
  obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp h
  have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
  have hsp : ∀ y : R, y ^ (3 ^ r) = y ^ (3 ^ r - 1) * y := fun y => by
    rw [← pow_succ, show 3 ^ r - 1 + 1 = 3 ^ r by omega]
  have hbig : (((t : R) * (m₂ : R)) ^ (3 ^ r)) • (((m₁ : R) ^ (3 ^ r - 1)) • x₁) =
      (((t : R) * (m₁ : R)) ^ (3 ^ r)) • (((m₂ : R) ^ (3 ^ r - 1)) • x₂) := by
    simp only [← mul_smul]
    have h1 : ((t : R) * (m₂ : R)) ^ (3 ^ r) * (m₁ : R) ^ (3 ^ r - 1) =
        ((t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1)) *
          ((t : R) * (m₂ : R)) := by
      rw [mul_pow, hsp (t : R), hsp (m₂ : R)]; ring
    have h2 : ((t : R) * (m₁ : R)) ^ (3 ^ r) * (m₂ : R) ^ (3 ^ r - 1) =
        ((t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1)) *
          ((t : R) * (m₁ : R)) := by
      rw [mul_pow, hsp (t : R), hsp (m₁ : R)]; ring
    have ht' : ((t : R) * (m₂ : R)) • x₁ = ((t : R) * (m₁ : R)) • x₂ := by
      have h0 : (t : R) • ((m₂ : R) • x₁) = (t : R) • ((m₁ : R) • x₂) := ht
      rwa [← mul_smul, ← mul_smul] at h0
    rw [h1, h2,
      mul_smul ((t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1)),
      mul_smul ((t : R) ^ (3 ^ r - 1) * (m₁ : R) ^ (3 ^ r - 1) * (m₂ : R) ^ (3 ^ r - 1)), ht']
  refine LocalizedModule.mk_eq.mpr ⟨t ^ (3 ^ r), ?_⟩
  simp only [Submonoid.smul_def, SubmonoidClass.coe_pow, ← mul_smul, ← mul_pow]
  change (((t : R) * (m₂ : R)) ^ (3 ^ r)) • dAct N P _ =
    (((t : R) * (m₁ : R)) ^ (3 ^ r)) • dAct N P _
  rw [← dAct_smul_frob N hP, ← dAct_smul_frob N hP]
  exact congrArg (dAct N P) hbig

private noncomputable def locModFrob {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (P : DiffOp R) (r : ℕ) (hP : IsFrobLinear r P.1.toAddMonoidHom) :
    LocalizedModule M (ResCarrier N) →+ LocalizedModule M (ResCarrier N) where
  toFun z := Quotient.liftOn' z
    (fun p : ResCarrier N × M =>
      LocalizedModule.mk (dAct N P (((p.2 : R) ^ (3 ^ r - 1)) • p.1))
        (p.2 ^ (3 ^ r)))
    (fun p₁ p₂ hp => locModAct_wellDef N M hP p₁.1 p₂.1 p₁.2 p₂.2 (Quotient.sound' hp))
  map_zero' := by
    rw [← LocalizedModule.zero_mk (1 : M)]
    show LocalizedModule.mk (dAct N P (((1 : R) ^ (3 ^ r - 1)) • (0 : ResCarrier N)))
      ((1 : M) ^ (3 ^ r)) = LocalizedModule.mk 0 1
    rw [smul_zero, dAct_zero, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h x₁ m₁ =>
      induction z₂ using LocalizedModule.induction_on with
      | h x₂ m₂ =>
        rw [LocalizedModule.mk_add_mk]
        change LocalizedModule.mk _ ((m₁ * m₂) ^ (3 ^ r)) =
          LocalizedModule.mk _ (m₁ ^ (3 ^ r)) + LocalizedModule.mk _ (m₂ ^ (3 ^ r))
        have h1 := locModAct_wellDef N M hP x₁ ((m₂ : R) • x₁) m₁ (m₁ * m₂)
          (LocalizedModule.mk_eq.mpr ⟨1, by
            simp only [one_smul, Submonoid.smul_def, mul_smul]⟩)
        have h2 := locModAct_wellDef N M hP x₂ ((m₁ : R) • x₂) m₂ (m₁ * m₂)
          (LocalizedModule.mk_eq.mpr ⟨1, by
            simp only [one_smul, Submonoid.smul_def, MulMemClass.coe_mul, ← mul_smul]
            exact congrArg (· • x₂) (mul_comm _ _)⟩)
        rw [h1, h2, LocalizedModule.mk_add_mk]
        refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, smul_add, dAct_add, MulMemClass.coe_mul, mul_smul]

private lemma locModFrob_mk {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (P : DiffOp R) (r : ℕ) (hP : IsFrobLinear r P.1.toAddMonoidHom)
    (x : ResCarrier N) (m : M) :
    locModFrob N M P r hP (LocalizedModule.mk x m) =
      LocalizedModule.mk (dAct N P (((m : R) ^ (3 ^ r - 1)) • x))
        (m ^ (3 ^ r)) := rfl

private lemma locModFrob_irrel {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (P : DiffOp R) {r₁ r₂ : ℕ}
    (h1 : IsFrobLinear r₁ P.1.toAddMonoidHom) (h2 : IsFrobLinear r₂ P.1.toAddMonoidHom)
    (z : LocalizedModule M (ResCarrier N)) :
    locModFrob N M P r₁ h1 z = locModFrob N M P r₂ h2 z := by
  induction z using LocalizedModule.induction_on with
  | h x m =>
    suffices hle : ∀ {a b : ℕ} (ha : IsFrobLinear a P.1.toAddMonoidHom)
        (hb : IsFrobLinear b P.1.toAddMonoidHom), a ≤ b →
        locModFrob N M P a ha (LocalizedModule.mk x m) =
          locModFrob N M P b hb (LocalizedModule.mk x m) by
      exact (hle h1 (isFrobLinear_mono (le_max_left r₁ r₂) h1) (le_max_left r₁ r₂)).trans
        (hle h2 (isFrobLinear_mono (le_max_right r₁ r₂) h2) (le_max_right r₁ r₂)).symm
    intro a b ha _ hab
    simp only [locModFrob_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    change (m : R) ^ (3 ^ b) • _ = (m : R) ^ (3 ^ a) • _
    have hpa : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
    have hpd : 1 ≤ 3 ^ (b - a) := Nat.one_le_pow (b - a) 3 (by omega)
    have hmul : 3 ^ a * 3 ^ (b - a) = 3 ^ b := by rw [← pow_add, show a + (b - a) = b by omega]
    have he1 : 3 ^ b - 1 = (3 ^ (b - a) - 1) * 3 ^ a + (3 ^ a - 1) := by
      rw [← hmul]
      have hpb : 1 ≤ 3 ^ a * 3 ^ (b - a) := Nat.mul_le_mul hpa hpd
      zify [hpa, hpd, hpb]; ring
    have he2 : 3 ^ b = 3 ^ a + (3 ^ (b - a) - 1) * 3 ^ a := by
      rw [← hmul]; zify [hpd]; ring
    rw [he1, pow_add, mul_smul, pow_mul, dAct_smul_frob N ha,
      ← mul_smul, ← pow_mul, ← pow_add, ← he2]

private noncomputable def locModAct {R : Type u} [CommRing R] [CharP R 3]
    (N : ModuleCat.{u} (DiffOp R)) (M : Submonoid R) (P : DiffOp R) :
    LocalizedModule M (ResCarrier N) →+ LocalizedModule M (ResCarrier N) :=
  locModFrob N M P (Classical.choose P.2 + 1) (diffOp_frobLinear_default P)

private lemma locModAct_mk {R : Type u} [CommRing R] [CharP R 3]
    (N : ModuleCat.{u} (DiffOp R)) (M : Submonoid R) (P : DiffOp R) {r : ℕ}
    (hP : IsFrobLinear r P.1.toAddMonoidHom) (x : ResCarrier N) (m : M) :
    locModAct N M P (LocalizedModule.mk x m) =
      LocalizedModule.mk (dAct N P (((m : R) ^ (3 ^ r - 1)) • x))
        (m ^ (3 ^ r)) :=
  locModFrob_irrel N M P (diffOp_frobLinear_default P) hP (LocalizedModule.mk x m)

private lemma locModAct_add {R : Type u} [CommRing R] [CharP R 3]
    (N : ModuleCat.{u} (DiffOp R)) (M : Submonoid R) (P Q : DiffOp R)
    (z : LocalizedModule M (ResCarrier N)) :
    locModAct N M (P + Q) z = locModAct N M P z + locModAct N M Q z := by
  induction z using LocalizedModule.induction_on with
  | h x m =>
    obtain ⟨n₁, h₁⟩ := P.2; obtain ⟨n₂, h₂⟩ := Q.2
    let r := max n₁ n₂ + 1
    have hr₁ : IsFrobLinear r P.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₁
    have hr₂ : IsFrobLinear r Q.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₂
    have hr₁₂ : IsFrobLinear r (P + Q).1.toAddMonoidHom := fun a b => by
      have e1 : P.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P.1 b := hr₁ a b
      have e2 : Q.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * Q.1 b := hr₂ a b
      change P.1 _ + Q.1 _ = a ^ (3 ^ r) * (P.1 b + Q.1 b); rw [e1, e2, mul_add]
    rw [locModAct_mk N M (P + Q) hr₁₂, locModAct_mk N M P hr₁, locModAct_mk N M Q hr₂,
      dAct_add_left, LocalizedModule.mk_add_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, smul_add, MulMemClass.coe_mul, ← mul_smul]

private lemma locModAct_mul {R : Type u} [CommRing R] [CharP R 3]
    (N : ModuleCat.{u} (DiffOp R)) (M : Submonoid R) (P Q : DiffOp R)
    (z : LocalizedModule M (ResCarrier N)) :
    locModAct N M (P * Q) z = locModAct N M P (locModAct N M Q z) := by
  induction z using LocalizedModule.induction_on with
  | h x m =>
    obtain ⟨n₁, h₁⟩ := P.2; obtain ⟨n₂, h₂⟩ := Q.2
    let r := max n₁ n₂ + 1
    have hr₁ : IsFrobLinear r P.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₁
    have hr₂ : IsFrobLinear r Q.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_of_le_of_lt (by omega) (Nat.lt_pow_self (a := 3) (by omega))) h₂
    have hr₁₂ : IsFrobLinear (2 * r) (P * Q).1.toAddMonoidHom := fun a b => by
      exact (congrArg P.1 (isFrobLinear_mono (show r ≤ 2 * r by omega) hr₂ a b)).trans
        (isFrobLinear_mono (show r ≤ 2 * r by omega) hr₁ a (Q.1 b))
    rw [locModAct_mk N M (P * Q) hr₁₂, locModAct_mk N M Q hr₂, locModAct_mk N M P hr₁]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, SubmonoidClass.coe_pow]
    rw [← pow_mul]
    have h32 : 3 ^ r * 3 ^ r = 3 ^ (2 * r) := by rw [← pow_add, show r + r = 2 * r by omega]
    rw [h32]; congr 1; rw [dAct_mul]; congr 1
    have hpm : ((m : R) ^ (3 ^ r)) ^ (3 ^ r - 1) = ((m : R) ^ (3 ^ r - 1)) ^ (3 ^ r) := by
      rw [← pow_mul, ← pow_mul, mul_comm (3 ^ r)]
    rw [hpm, ← dAct_smul_frob N hr₂, ← mul_smul, ← pow_mul, ← pow_add]
    congr 2
    have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
    refine congrArg ((m : R) ^ ·) ?_
    rw [← h32]
    generalize 3 ^ r = q at hp ⊢
    have hq : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
    rw [Nat.sub_mul, one_mul]; omega

private lemma locModAct_ofRing {R : Type u} [CommRing R] [CharP R 3]
    (N : ModuleCat.{u} (DiffOp R)) (M : Submonoid R) (a : R) (z : LocalizedModule M (ResCarrier N))
      :
    locModAct N M (diffOpOfRing a) z = a • z := by
  induction z using LocalizedModule.induction_on with
  | h x m =>
    have h0 : IsFrobLinear 0 (diffOpOfRing a).1.toAddMonoidHom := fun b c => by
      change a * (b ^ 1 * c) = b ^ 1 * (a * c); ring
    rw [locModAct_mk N M (diffOpOfRing a) h0, LocalizedModule.smul'_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    change (1 : R) • ((m : R) • dAct N (diffOpOfRing a) (((m : R) ^ 0) • x)) =
      (1 : R) • (((m : R) ^ 1) • (a • x))
    rw [pow_zero, pow_one, one_smul, one_smul, one_smul, dAct_ofRing]

private noncomputable def locModDiv {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (t : M) :
    LocalizedModule M (ResCarrier N) →+ LocalizedModule M (ResCarrier N) where
  toFun z := Quotient.liftOn' z (fun p : ResCarrier N × M => LocalizedModule.mk p.1 (t * p.2))
    (fun p₁ p₂ hp => by
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (Quotient.sound' hp)
      exact LocalizedModule.mk_eq.mpr ⟨u, by
        have hu' : (u : R) • ((p₂.2 : R) • p₁.1) = (u : R) • ((p₁.2 : R) • p₂.1) := hu
        have h0 : (u : R) • ((t : R) • ((p₂.2 : R) • p₁.1)) =
            (u : R) • ((t : R) • ((p₁.2 : R) • p₂.1)) := by
          rw [smul_comm (u : R) (t : R), smul_comm (u : R) (t : R), hu']
        simpa only [Submonoid.smul_def, MulMemClass.coe_mul, mul_smul] using h0⟩)
  map_zero' := by
    rw [← LocalizedModule.zero_mk (1 : M)]
    exact (LocalizedModule.zero_mk (t * 1)).trans (LocalizedModule.zero_mk (1 : M)).symm
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h x₁ m₁ =>
      induction z₂ using LocalizedModule.induction_on with
      | h x₂ m₂ =>
        rw [LocalizedModule.mk_add_mk]
        change LocalizedModule.mk _ (t * (m₁ * m₂)) =
          LocalizedModule.mk x₁ (t * m₁) + LocalizedModule.mk x₂ (t * m₂)
        rw [LocalizedModule.mk_add_mk]
        refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, MulMemClass.coe_mul, smul_add, ← mul_smul]
        congr 1
        · exact congrArg (· • x₁) (by ring)
        · exact congrArg (· • x₂) (by ring)

private lemma locModDiv_smul_cancel {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (t : M) (z : LocalizedModule M (ResCarrier N)) :
    (t : R) • locModDiv N M t z = z := by
  induction z using LocalizedModule.induction_on with
  | h x m =>
    change (t : R) • LocalizedModule.mk x (t * m) = LocalizedModule.mk x m
    rw [LocalizedModule.smul'_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, MulMemClass.coe_mul, ← mul_smul]
    exact congrArg (· • x) (mul_comm _ _)

private lemma locMod_smul_injective {R : Type u} [CommRing R] (N : ModuleCat.{u} (DiffOp R))
    (M : Submonoid R) (t : M) :
    Function.Injective (fun z : LocalizedModule M (ResCarrier N) => (t : R) • z) := by
  intro z₁ z₂ h
  induction z₁ using LocalizedModule.induction_on with
  | h x₁ m₁ =>
    induction z₂ using LocalizedModule.induction_on with
    | h x₂ m₂ =>
      have h' : LocalizedModule.mk ((t : R) • x₁) m₁ = LocalizedModule.mk ((t : R) • x₂) m₂ := by
        rw [← LocalizedModule.smul'_mk, ← LocalizedModule.smul'_mk]; exact h
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h'
      refine LocalizedModule.mk_eq.mpr ⟨u * t, ?_⟩
      simp only [Submonoid.smul_def, MulMemClass.coe_mul, ← mul_smul] at hu ⊢
      exact (congrArg (· • x₁) (by ring : (u : R) * (t : R) * (m₂ : R) =
        (u : R) * ((m₂ : R) * (t : R)))).trans
        (hu.trans (congrArg (· • x₂) (by ring : (u : R) * ((m₁ : R) * (t : R)) =
          (u : R) * (t : R) * (m₁ : R))))

private lemma clearDenom_compat {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) {U : (Spec (.of R)).Opens}
    {Q : DiffOpSection (Spec (.of R)) U} {p : PrimeSpectrum R}
    {f₁ f₂ : R} (hf₁ : PrimeSpectrum.basicOpen f₁ ≤ U) (hf₂ : PrimeSpectrum.basicOpen f₂ ≤ U)
    (hpf₁ : p ∈ PrimeSpectrum.basicOpen f₁) (hpf₂ : p ∈ PrimeSpectrum.basicOpen f₂)
    {r₁ k₁ r₂ k₂ : ℕ} {P₁ P₂ : DiffOp R}
    (hP₁ : IsFrobLinear r₁ P₁.1.toAddMonoidHom) (hP₂ : IsFrobLinear r₂ P₂.1.toAddMonoidHom)
    (hQ₁ : ∀ W (hW : W ≤ PrimeSpectrum.basicOpen f₁) s,
      specConst W (f₁ ^ (3 ^ r₁ * k₁)) * Q.app W (hW.trans hf₁) s =
        (liftSection hB P₁).app W le_top s)
    (hQ₂ : ∀ W (hW : W ≤ PrimeSpectrum.basicOpen f₂) s,
      specConst W (f₂ ^ (3 ^ r₂ * k₂)) * Q.app W (hW.trans hf₂) s =
        (liftSection hB P₂).app W le_top s) :
    ∃ t : (pCompl p),
      diffOpOfRing ((t : R) * f₂ ^ (3 ^ r₂ * k₂)) * P₁ =
        diffOpOfRing ((t : R) * f₁ ^ (3 ^ r₁ * k₁)) * P₂ := by
  let g : R := f₁ * f₂
  have hpg : g ∈ (pCompl p) := (pCompl p).mul_mem hpf₁ hpf₂
  have hg₁ : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f₁ := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left
  have hg₂ : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f₂ := by
    rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_right
  let _ : Algebra R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) :=
    StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen g))
  have _ : IsLocalization.Away g Γ(Spec (.of R), PrimeSpectrum.basicOpen g) :=
    StructureSheaf.IsLocalization.to_basicOpen R g
  have hagree : ∀ a : R, ∃ d : ℕ,
      g ^ d * (f₂ ^ (3 ^ r₂ * k₂) * P₁.1 a - f₁ ^ (3 ^ r₁ * k₁) * P₂.1 a) = 0 := by
    intro a
    have e1 := congrArg (specConst (PrimeSpectrum.basicOpen g) (f₂ ^ (3 ^ r₂ * k₂)) * ·)
      (hQ₁ _ hg₁ (specConst _ a))
    have e2 := congrArg (specConst (PrimeSpectrum.basicOpen g) (f₁ ^ (3 ^ r₁ * k₁)) * ·)
      (hQ₂ _ hg₂ (specConst _ a))
    dsimp only at e1 e2
    rw [liftSection_specConst hB P₁ (PrimeSpectrum.basicOpen g) a, ← map_mul] at e1
    rw [liftSection_specConst hB P₂ (PrimeSpectrum.basicOpen g) a, ← map_mul] at e2
    have heq : algebraMap R Γ(Spec (.of R), PrimeSpectrum.basicOpen g)
        (f₂ ^ (3 ^ r₂ * k₂) * P₁.1 a - f₁ ^ (3 ^ r₁ * k₁) * P₂.1 a) = 0 := by
      have halg : ∀ a : R, algebraMap R Γ(Spec (.of R), PrimeSpectrum.basicOpen g) a =
        specConst _ a := fun _ => Subtype.ext (funext fun _ => rfl)
      rw [halg, map_sub, ← e1, ← e2]; ring
    obtain ⟨⟨_, d, rfl⟩, hd⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mp heq
    exact ⟨d, by simpa [mul_comm] using hd⟩
  let r := max r₁ r₂
  choose d hd using fun ij : Fin (3 ^ r) × Fin (3 ^ r) => hagree (u ^ ij.1.1 * w ^ ij.2.1)
  let D : ℕ := Finset.univ.sup d
  let t : (pCompl p) := ⟨g ^ (3 ^ r * D), (pCompl p).pow_mem hpg _⟩
  refine ⟨t, Subtype.ext (LinearMap.ext fun a => ?_)⟩
  have hL : IsFrobLinear r (diffOpOfRing ((t : R) * f₂ ^ (3 ^ r₂ * k₂)) * P₁).1.toAddMonoidHom :=
    fun x b => by
      have e : P₁.1 (x ^ (3 ^ r) * b) = x ^ (3 ^ r) * P₁.1 b :=
        isFrobLinear_mono (le_max_left r₁ r₂) hP₁ x b
      change ((t : R) * f₂ ^ (3 ^ r₂ * k₂)) * P₁.1 (x ^ (3 ^ r) * b) =
        x ^ (3 ^ r) * (((t : R) * f₂ ^ (3 ^ r₂ * k₂)) * P₁.1 b); rw [e]; ring
  have hR : IsFrobLinear r (diffOpOfRing ((t : R) * f₁ ^ (3 ^ r₁ * k₁)) * P₂).1.toAddMonoidHom :=
    fun x b => by
      have e : P₂.1 (x ^ (3 ^ r) * b) = x ^ (3 ^ r) * P₂.1 b :=
        isFrobLinear_mono (le_max_right r₁ r₂) hP₂ x b
      change ((t : R) * f₁ ^ (3 ^ r₁ * k₁)) * P₂.1 (x ^ (3 ^ r) * b) =
        x ^ (3 ^ r) * (((t : R) * f₁ ^ (3 ^ r₁ * k₁)) * P₂.1 b); rw [e]; ring
  exact congrArg (fun F : R →+ R => F a) (frobLinear_ext hB r hL hR fun i j => by
    have hle : d (i, j) ≤ 3 ^ r * D := le_trans (Finset.le_sup (Finset.mem_univ (i, j)))
      (le_mul_of_one_le_left (Nat.zero_le D) (Nat.one_le_pow r 3 (by omega)))
    apply sub_eq_zero.mp
    change (t : R) * f₂ ^ (3 ^ r₂ * k₂) * P₁.1 _ - (t : R) * f₁ ^ (3 ^ r₁ * k₁) * P₂.1 _ = 0
    dsimp [t]
    rw [show 3 ^ r * D = (3 ^ r * D - d (i, j)) + d (i, j) by omega, pow_add]
    calc g ^ (3 ^ r * D - d (i, j)) * g ^ d (i, j) * f₂ ^ (3 ^ r₂ * k₂) * P₁.1 _ -
          g ^ (3 ^ r * D - d (i, j)) * g ^ d (i, j) * f₁ ^ (3 ^ r₁ * k₁) * P₂.1 _
        = g ^ (3 ^ r * D - d (i, j)) *
            (g ^ d (i, j) * (f₂ ^ (3 ^ r₂ * k₂) * P₁.1 _ - f₁ ^ (3 ^ r₁ * k₁) * P₂.1 _)) := by
            ring
      _ = 0 := by rw [hd (i, j), mul_zero])

private def IsClearedOn {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) {U : (Spec (.of R)).Opens}
    (Q : DiffOpSection (Spec (.of R)) U) (f : R) (hf : PrimeSpectrum.basicOpen f ≤ U)
    (r k : ℕ) (P : DiffOp R) : Prop :=
  IsFrobLinear r P.1.toAddMonoidHom ∧
    ∀ (W : (Spec (.of R)).Opens) (hW : W ≤ PrimeSpectrum.basicOpen f) (s : Γ(Spec (.of R), W)),
      specConst W (f ^ (3 ^ r * k)) * Q.app W (hW.trans hf) s = (liftSection hB P).app W le_top s

private lemma locModDiv_eq_of_cleared {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R))
    {U : (Spec (.of R)).Opens} {Q : DiffOpSection (Spec (.of R)) U} {p : PrimeSpectrum R}
    {f₁ f₂ : R} {hf₁ : PrimeSpectrum.basicOpen f₁ ≤ U} {hf₂ : PrimeSpectrum.basicOpen f₂ ≤ U}
    (hpf₁ : p ∈ PrimeSpectrum.basicOpen f₁) (hpf₂ : p ∈ PrimeSpectrum.basicOpen f₂)
    {r₁ k₁ r₂ k₂ : ℕ} {P₁ P₂ : DiffOp R}
    (h₁ : IsClearedOn hB Q f₁ hf₁ r₁ k₁ P₁) (h₂ : IsClearedOn hB Q f₂ hf₂ r₂ k₂ P₂)
    (z : LocalizedModule (pCompl p) (ResCarrier N)) :
    locModDiv N (pCompl p) ⟨f₁ ^ (3 ^ r₁ * k₁), (pCompl p).pow_mem hpf₁ _⟩
      (locModAct N (pCompl p) P₁ z) =
    locModDiv N (pCompl p) ⟨f₂ ^ (3 ^ r₂ * k₂), (pCompl p).pow_mem hpf₂ _⟩
      (locModAct N (pCompl p) P₂ z) := by
  obtain ⟨t, ht⟩ := clearDenom_compat hB hf₁ hf₂ hpf₁ hpf₂ h₁.1 h₂.1 h₁.2 h₂.2
  let m₁ : (pCompl p) := ⟨f₁ ^ (3 ^ r₁ * k₁), (pCompl p).pow_mem hpf₁ _⟩
  let m₂ : (pCompl p) := ⟨f₂ ^ (3 ^ r₂ * k₂), (pCompl p).pow_mem hpf₂ _⟩
  apply locMod_smul_injective N (pCompl p) (t * m₂ * m₁)
  dsimp only
  have h1 : ((t * m₂ * m₁ : pCompl p) : R) •
      locModDiv N (pCompl p) m₁ (locModAct N (pCompl p) P₁ z) =
      locModAct N (pCompl p) (diffOpOfRing ((t : R) * (m₂ : R)) * P₁) z := by
    rw [MulMemClass.coe_mul, mul_smul, locModDiv_smul_cancel, locModAct_mul, locModAct_ofRing]
    rfl
  have h2 : ((t * m₂ * m₁ : pCompl p) : R) •
      locModDiv N (pCompl p) m₂ (locModAct N (pCompl p) P₂ z) =
      locModAct N (pCompl p) (diffOpOfRing ((t : R) * (m₁ : R)) * P₂) z := by
    have hmc : ((t * m₂ * m₁ : pCompl p) : R) = ((t : R) * (m₁ : R)) * (m₂ : R) := by
      simp only [MulMemClass.coe_mul]; ring
    rw [hmc, mul_smul, locModDiv_smul_cancel, locModAct_mul, locModAct_ofRing]
  rw [h1, h2, ht]

private noncomputable def tildeActVal {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R))
    (U : (Spec (.of R)).Opens) (Q : DiffOpSection (Spec (.of R)) U) (x : U)
    (z : LocalizedModule (pCompl x.1) (ResCarrier N)) :
    LocalizedModule (pCompl x.1) (ResCarrier N) :=
  let d1 := exists_basicOpen_sub U x.2
  let f : R := Classical.choose d1
  let d1' := Classical.choose_spec d1
  let hf : PrimeSpectrum.basicOpen f ≤ U := d1'.1
  let hxf : x.1 ∈ PrimeSpectrum.basicOpen f := d1'.2
  let d2 := clearDenomSection hB f (Q.restrict hf)
  let r : ℕ := Classical.choose d2
  let d2' := Classical.choose_spec d2
  let k : ℕ := Classical.choose d2'
  let P : DiffOp R := Classical.choose (Classical.choose_spec d2')
  locModDiv N (pCompl x.1) ⟨f ^ (3 ^ r * k), (pCompl x.1).pow_mem hxf _⟩
    (locModAct N (pCompl x.1) P z)

private lemma tildeActVal_eq {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R))
    {U : (Spec (.of R)).Opens} {Q : DiffOpSection (Spec (.of R)) U}
    {f : R} {hf : PrimeSpectrum.basicOpen f ≤ U} {r k : ℕ} {P : DiffOp R}
    (hcl : IsClearedOn hB Q f hf r k P) (x : U) (hxf : x.1 ∈ PrimeSpectrum.basicOpen f)
    (z : LocalizedModule (pCompl x.1) (ResCarrier N)) :
    tildeActVal hB N U Q x z =
      locModDiv N (pCompl x.1) ⟨f ^ (3 ^ r * k), (pCompl x.1).pow_mem hxf _⟩
        (locModAct N (pCompl x.1) P z) := by
  let d1 := exists_basicOpen_sub U x.2
  let fx : R := Classical.choose d1
  let d1' := Classical.choose_spec d1
  let hfx : PrimeSpectrum.basicOpen fx ≤ U := d1'.1
  let hxfx : x.1 ∈ PrimeSpectrum.basicOpen fx := d1'.2
  let d2 := clearDenomSection hB fx (Q.restrict hfx)
  let rx : ℕ := Classical.choose d2
  let d2' := Classical.choose_spec d2
  let kx : ℕ := Classical.choose d2'
  let d2'' := Classical.choose_spec d2'
  let Px : DiffOp R := Classical.choose d2''
  have hclx : IsClearedOn hB Q fx hfx rx kx Px := Classical.choose_spec d2''
  exact locModDiv_eq_of_cleared hB N hxfx hxf hclx hcl z

private noncomputable def tildeAct {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R))
    (U : (Spec (.of R)).Opens) (Q : DiffOpSection (Spec (.of R)) U) :
    Γ(tilde (resMod N), U) →+ Γ(tilde (resMod N), U) where
  toFun s :=
    ⟨fun x => tildeActVal hB N U Q x (s.1 x), fun x => by
      obtain ⟨f, hf, hxf⟩ := exists_basicOpen_sub U x.2
      obtain ⟨r, k, P, hP, hQP⟩ := clearDenomSection hB f (Q.restrict hf)
      have hcl : IsClearedOn hB Q f hf r k P := ⟨hP, hQP⟩
      obtain ⟨W, hxW, iWU, n₀, m₀, hW⟩ := s.2 x
      refine ⟨PrimeSpectrum.basicOpen f ⊓ W, ⟨hxf, hxW⟩, homOfLE (inf_le_left.trans hf),
        dAct N P (m₀ ^ (3 ^ r - 1) • n₀), f ^ (3 ^ r * k) * m₀ ^ (3 ^ r), fun y => ?_⟩
      have hyf : y.1 ∈ PrimeSpectrum.basicOpen f := y.2.1
      obtain ⟨hmy, hsy⟩ := hW ⟨y.1, y.2.2⟩
      refine ⟨(pCompl y.1).mul_mem ((pCompl y.1).pow_mem hyf _) ((pCompl y.1).pow_mem hmy _), ?_⟩
      have hmy' : m₀ ∈ pCompl y.1 := hmy
      have hsy' : s.1 ⟨y.1, hf hyf⟩ = LocalizedModule.mk n₀ ⟨m₀, hmy'⟩ := hsy
      refine (tildeActVal_eq hB N hcl ⟨y.1, hf hyf⟩ hyf (s.1 ⟨y.1, hf hyf⟩)).trans ?_
      have hmk := locModAct_mk N (pCompl y.1) P hP n₀ ⟨m₀, hmy'⟩
      have harg : locModAct N (pCompl y.1) P (s.1 ⟨y.1, hf hyf⟩) =
          locModAct N (pCompl y.1) P (LocalizedModule.mk n₀ ⟨m₀, hmy'⟩) :=
        congrArg (locModAct N (pCompl y.1) P) hsy'
      rw [harg, hmk]; rfl⟩
  map_zero' := Subtype.ext (funext fun x => by
    obtain ⟨f, hf, hxf⟩ := exists_basicOpen_sub U x.2
    obtain ⟨r, k, P, hP, hQP⟩ := clearDenomSection hB f (Q.restrict hf)
    have h0 := tildeActVal_eq hB N (Q := Q) (hf := hf) ⟨hP, hQP⟩ ⟨x.1, x.2⟩ hxf 0
    rw [map_zero, map_zero] at h0; exact h0)
  map_add' s t := Subtype.ext (funext fun x => by
    obtain ⟨f, hf, hxf⟩ := exists_basicOpen_sub U x.2
    obtain ⟨r, k, P, hP, hQP⟩ := clearDenomSection hB f (Q.restrict hf)
    have he := tildeActVal_eq hB N (Q := Q) (hf := hf) ⟨hP, hQP⟩ ⟨x.1, x.2⟩ hxf
    exact (he (s.1 ⟨x.1, x.2⟩ + t.1 ⟨x.1, x.2⟩)).trans
      ((congrArg (locModDiv N (pCompl x.1) _) (map_add _ _ _)).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·)
          (he (s.1 ⟨x.1, x.2⟩)).symm (he (t.1 ⟨x.1, x.2⟩)).symm))))

private lemma tildeAct_apply_of_cleared {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R))
    {U : (Spec (.of R)).Opens} {Q : DiffOpSection (Spec (.of R)) U}
    {f : R} {hf : PrimeSpectrum.basicOpen f ≤ U} {r k : ℕ} {P : DiffOp R}
    (hcl : IsClearedOn hB Q f hf r k P) (s : Γ(tilde (resMod N), U)) (x : U)
    (hxf : x.1 ∈ PrimeSpectrum.basicOpen f) :
    (tildeAct hB N U Q s).1 x =
      locModDiv N (pCompl x.1) ⟨f ^ (3 ^ r * k), (pCompl x.1).pow_mem hxf _⟩
        (locModAct N (pCompl x.1) P (s.1 x)) :=
  tildeActVal_eq hB N hcl x hxf (s.1 x)

private lemma tildeAct_liftSection {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R)) (P : DiffOp R)
    (s : Γ(tilde (resMod N), ⊤)) (x : (⊤ : (Spec (.of R)).Opens)) :
    (tildeAct hB N ⊤ (liftSection hB P) s).1 x =
      locModAct N (pCompl x.1) P (s.1 x) := by
  obtain ⟨n, hn⟩ := P.2
  have hPr : IsFrobLinear (n + 1) P.1.toAddMonoidHom :=
    isFrobLinear_of_isDiffOp (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a :=
      3) (by omega))) hn
  have hcl : IsClearedOn hB (liftSection hB P) 1 le_top (n + 1) 0 P :=
    ⟨hPr, fun W _ t => by simp⟩
  have hx1 : x.1 ∈ PrimeSpectrum.basicOpen (1 : R) := by
    rw [PrimeSpectrum.basicOpen_one]; trivial
  rw [tildeAct_apply_of_cleared hB N hcl s x hx1]
  have h1 : (⟨(1 : R) ^ (3 ^ (n + 1) * 0), (pCompl x.1).pow_mem hx1 _⟩ :
      pCompl x.1) = 1 := Subtype.ext (one_pow _)
  rw [h1]
  have hc := locModDiv_smul_cancel N (pCompl x.1) 1 (locModAct N (pCompl x.1) P (s.1 x))
  rwa [Submonoid.coe_one, one_smul] at hc

private noncomputable def tildeDModObj {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (N : ModuleCat.{u} (DiffOp R)) :
    DMod (Spec (.of R)) where
  mod := tilde (resMod N)
  isQuasicoherent := inferInstance
  act := tildeAct hB N
  act_add U Q₁ Q₂ Q₃ hQ s := Subtype.ext (funext fun x => by
    obtain ⟨f, hfU', hxf⟩ := exists_basicOpen_sub U x.2
    obtain ⟨r₁, k₁, P₁, hP₁, hQ₁⟩ := clearDenomSection hB f (Q₁.restrict hfU')
    obtain ⟨r₂, k₂, P₂, hP₂, hQ₂⟩ := clearDenomSection hB f (Q₂.restrict hfU')
    let r := max r₁ r₂
    let k := 3 ^ r₁ * k₁ + 3 ^ r₂ * k₂
    let d₁ := 3 ^ r * k - 3 ^ r₁ * k₁
    let d₂ := 3 ^ r * k - 3 ^ r₂ * k₂
    have hd₁ : d₁ + 3 ^ r₁ * k₁ = 3 ^ r * k := by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
      have : k ≤ 3 ^ r * k := le_mul_of_one_le_left (Nat.zero_le k) this
      dsimp [d₁, k] at *; omega
    have hd₂ : d₂ + 3 ^ r₂ * k₂ = 3 ^ r * k := by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
      have : k ≤ 3 ^ r * k := le_mul_of_one_le_left (Nat.zero_le k) this
      dsimp [d₂, k] at *; omega
    let P₁' : DiffOp R := diffOpOfRing (f ^ d₁) * P₁
    let P₂' : DiffOp R := diffOpOfRing (f ^ d₂) * P₂
    have hfl₁ : IsFrobLinear r P₁'.1.toAddMonoidHom := fun a b => by
      have e : P₁.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P₁.1 b :=
        isFrobLinear_mono (le_max_left r₁ r₂) hP₁ a b
      change f ^ d₁ * P₁.1 _ = a ^ (3 ^ r) * (f ^ d₁ * P₁.1 b); rw [e]; ring
    have hfl₂ : IsFrobLinear r P₂'.1.toAddMonoidHom := fun a b => by
      have e : P₂.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P₂.1 b :=
        isFrobLinear_mono (le_max_right r₁ r₂) hP₂ a b
      change f ^ d₂ * P₂.1 _ = a ^ (3 ^ r) * (f ^ d₂ * P₂.1 b); rw [e]; ring
    have hcl₁ : IsClearedOn hB Q₁ f hfU' r k P₁' := ⟨hfl₁, fun W hW t => by
      rw [← hd₁, pow_add, map_mul, mul_assoc,
        show Q₁.app W (hW.trans hfU') t = (Q₁.restrict hfU').app W hW t from rfl, hQ₁ W hW t,
          liftSection_mul, AddMonoidHom.comp_apply,
        liftSection_ofRing]⟩
    have hcl₂ : IsClearedOn hB Q₂ f hfU' r k P₂' := ⟨hfl₂, fun W hW t => by
      rw [← hd₂, pow_add, map_mul, mul_assoc,
        show Q₂.app W (hW.trans hfU') t = (Q₂.restrict hfU').app W hW t from rfl, hQ₂ W hW t,
          liftSection_mul, AddMonoidHom.comp_apply,
        liftSection_ofRing]⟩
    have hcl₃ : IsClearedOn hB Q₃ f hfU' r k (P₁' + P₂') := ⟨fun a b => by
      have e1 : P₁'.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P₁'.1 b := hfl₁ a b
      have e2 : P₂'.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P₂'.1 b := hfl₂ a b
      change P₁'.1 _ + P₂'.1 _ = a ^ (3 ^ r) * (P₁'.1 b + P₂'.1 b)
      rw [e1, e2, mul_add], fun W hW t => by
      rw [hQ W (hW.trans hfU'), AddMonoidHom.add_apply, mul_add, hcl₁.2 W hW t, hcl₂.2 W hW t,
        liftSection_add, AddMonoidHom.add_apply]⟩
    have e3 := tildeAct_apply_of_cleared hB N hcl₃ s ⟨x.1, x.2⟩ hxf
    have e1 := tildeAct_apply_of_cleared hB N hcl₁ s ⟨x.1, x.2⟩ hxf
    have e2 := tildeAct_apply_of_cleared hB N hcl₂ s ⟨x.1, x.2⟩ hxf
    exact e3.trans ((congrArg (locModDiv N (pCompl x.1) _)
      (locModAct_add N (pCompl x.1) P₁' P₂' _)).trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) e1.symm e2.symm))))
  act_mul U Q₁ Q₂ Q₃ hQ s := Subtype.ext (funext fun x => by
    obtain ⟨f, hfU', hxf⟩ := exists_basicOpen_sub U x.2
    obtain ⟨r₁, k₁, P₁, hP₁, hQ₁⟩ := clearDenomSection hB f (Q₁.restrict hfU')
    obtain ⟨r₂, k₂, P₂, hP₂, hQ₂⟩ := clearDenomSection hB f (Q₂.restrict hfU')
    -- Note: f^(3^r₁*(k₁ + 3^r₂*k₂)) * Q₁(Q₂ s) = P₁(f^(3^r₁ * 3^r₂ * k₂) * Q₂ s)
    --   = P₁(f^(3^r₁*3^r₂*k₂ - 3^r₂*k₂) * P₂ s) since P₁ is Frob^{r₁}-linear!
    let r := r₁ + r₂
    let k := k₁ + k₂
    -- (f^(3^r₂ * k₂))^(3^r₁) = f^(3^(r₁+r₂) * k₂) commutes with P₁!
    have h3r : 3 ^ r = 3 ^ r₁ * 3 ^ r₂ := pow_add 3 r₁ r₂
    let d₁ := (3 ^ r₂ - 1) * (3 ^ r₁ * k₁)
    let d₂ := (3 ^ r₁ - 1) * (3 ^ r₂ * k₂)
    have hd₁ : d₁ + 3 ^ r₁ * k₁ = 3 ^ r * k₁ := by
      have hp : 1 ≤ 3 ^ r₂ := Nat.one_le_pow r₂ 3 (by omega)
      dsimp only [d₁]; rw [h3r]; zify [hp]; ring
    have hd₂ : d₂ + 3 ^ r₂ * k₂ = 3 ^ r * k₂ := by
      have hp : 1 ≤ 3 ^ r₁ := Nat.one_le_pow r₁ 3 (by omega)
      dsimp only [d₂]; rw [h3r]; zify [hp]; ring
    let P₃ : DiffOp R := diffOpOfRing (f ^ d₁) * P₁ * (diffOpOfRing (f ^ d₂) * P₂)
    have hfl₃ : IsFrobLinear r P₃.1.toAddMonoidHom := fun a b => by
      change f ^ d₁ * P₁.1 (f ^ d₂ * P₂.1 (a ^ (3 ^ r) * b)) =
        a ^ (3 ^ r) * (f ^ d₁ * P₁.1 (f ^ d₂ * P₂.1 b))
      have e2 : P₂.1 (a ^ (3 ^ r) * b) = a ^ (3 ^ r) * P₂.1 b :=
        isFrobLinear_mono (show r₂ ≤ r by omega) hP₂ a b
      have e1 : P₁.1 (a ^ (3 ^ r) * (f ^ d₂ * P₂.1 b)) = a ^ (3 ^ r) * P₁.1 (f ^ d₂ * P₂.1 b) :=
        isFrobLinear_mono (show r₁ ≤ r by omega) hP₁ a _
      rw [e2, show f ^ d₂ * (a ^ (3 ^ r) * P₂.1 b) = a ^ (3 ^ r) * (f ^ d₂ * P₂.1 b) by ring,
        e1]; ring
    have hcl₃ : IsClearedOn hB Q₃ f hfU' r k P₃ := ⟨hfl₃, fun W hW t => by
      have hpow : 3 ^ r * k = d₁ + 3 ^ r₁ * k₁ + 3 ^ r * k₂ := by
        dsimp [k]; rw [mul_add, hd₁]
      have hcomm : ∀ y : Γ(Spec (.of R), W),
          specConst W (f ^ (3 ^ r * k₂)) * (liftSection hB P₁).app W le_top y =
            (liftSection hB P₁).app W le_top (specConst W (f ^ (3 ^ r * k₂)) * y) := fun y => by
        have hfpow : f ^ (3 ^ r * k₂) = (f ^ (3 ^ r₂ * k₂)) ^ (3 ^ r₁) := by
          rw [← pow_mul, h3r]; congr 1; ring
        rw [hfpow, ← liftSection_ofRing hB, ← liftSection_ofRing hB,
          ← AddMonoidHom.comp_apply, ← liftSection_mul, ← diffOp_comm_frob hP₁,
          liftSection_mul, AddMonoidHom.comp_apply]
      have heq1 : specConst W (f ^ (d₁ + 3 ^ r₁ * k₁ + 3 ^ r * k₂)) =
          specConst W (f ^ d₁) * (specConst W (f ^ (3 ^ r * k₂)) * specConst W (f ^ (3 ^ r₁ *
            k₁))) := by
        simp only [pow_add, map_mul]; ring
      have hstep2 : specConst W (f ^ (3 ^ r * k₂)) * Q₂.app W (hW.trans hfU') t =
          specConst W (f ^ d₂) * (liftSection hB P₂).app W le_top t := by
        rw [← hd₂, pow_add, map_mul, mul_assoc,
          show Q₂.app W (hW.trans hfU') t = (Q₂.restrict hfU').app W hW t from rfl, hQ₂ W hW t]
      rw [hQ W (hW.trans hfU'), AddMonoidHom.comp_apply, hpow, heq1,
        mul_assoc (specConst W (f ^ d₁)), mul_assoc (specConst W (f ^ (3 ^ r * k₂))),
        show Q₁.app W (hW.trans hfU') _ = (Q₁.restrict hfU').app W hW _ from rfl,
        hQ₁ W hW (Q₂.app W (hW.trans hfU') t), hcomm, hstep2]
      simp only [P₃, liftSection_mul, AddMonoidHom.comp_apply, liftSection_ofRing]⟩
    have hcl₁ : IsClearedOn hB Q₁ f hfU' r₁ k₁ P₁ := ⟨hP₁, hQ₁⟩
    have hcl₂ : IsClearedOn hB Q₂ f hfU' r₂ k₂ P₂ := ⟨hP₂, hQ₂⟩
    refine (tildeAct_apply_of_cleared hB N hcl₃ s ⟨x.1, x.2⟩ hxf).trans ?_
    refine Eq.trans ?_ (tildeAct_apply_of_cleared hB N hcl₁ _ ⟨x.1, x.2⟩ hxf).symm
    rw [tildeAct_apply_of_cleared hB N hcl₂ s ⟨x.1, x.2⟩ hxf]
    let mf : (pCompl x.1) := ⟨f ^ (3 ^ r * k), (pCompl x.1).pow_mem hxf _⟩
    let mf₁ : (pCompl x.1) := ⟨f ^ (3 ^ r₁ * k₁), (pCompl x.1).pow_mem hxf _⟩
    let mf₂ : (pCompl x.1) := ⟨f ^ (3 ^ r₂ * k₂), (pCompl x.1).pow_mem hxf _⟩
    apply locMod_smul_injective N (pCompl x.1) mf
    dsimp only
    rw [locModDiv_smul_cancel]
    have hsplit1 : (mf : R) = f ^ d₁ * f ^ (3 ^ r * k₂) * (mf₁ : R) := by
      dsimp [mf, mf₁, k]; rw [mul_add, ← hd₁, pow_add, pow_add]; ring
    rw [hsplit1, mul_smul, locModDiv_smul_cancel, mul_smul, ← locModAct_ofRing, ← locModAct_ofRing,
      ← locModAct_mul, ← locModAct_mul]
    have hfc : diffOpOfRing (f ^ (3 ^ r * k₂)) * P₁ = P₁ * diffOpOfRing (f ^ (3 ^ r * k₂)) := by
      have : f ^ (3 ^ r * k₂) = (f ^ (3 ^ r₂ * k₂)) ^ (3 ^ r₁) := by
        rw [← pow_mul, h3r]; congr 1; ring
      rw [this, diffOp_comm_frob hP₁]
    have hmf2 : f ^ (3 ^ r * k₂) = f ^ d₂ * (mf₂ : R) := by dsimp [mf₂]; rw [← hd₂, pow_add]
    rw [mul_assoc (diffOpOfRing (f ^ d₁)), hfc, locModAct_mul, locModAct_mul,
      locModAct_ofRing N (pCompl x.1) (f ^ (3 ^ r * k₂)), hmf2, mul_smul, locModDiv_smul_cancel,
      ← locModAct_ofRing N (pCompl x.1) (f ^ d₂), ← locModAct_mul, ← locModAct_mul]
    exact (congrArg (fun D => locModAct N (pCompl x.1) D (s.1 ⟨x.1, x.2⟩))
      (mul_assoc (diffOpOfRing (f ^ d₁) * P₁) (diffOpOfRing (f ^ d₂)) P₂).symm).trans
      (locModAct_mul N (pCompl x.1) _ P₂ _))
  act_smul U a Q hQ s := Subtype.ext (funext fun x => by
    obtain ⟨W, hxW, iWU, ra, ma, ha⟩ := a.2 x
    obtain ⟨g, hgW', hxg⟩ := exists_basicOpen_sub W hxW
    have hma : ma ∉ x.1.asIdeal := (ha ⟨x.1, hxW⟩).1
    let f : R := g * ma
    have hxf : x.1 ∈ PrimeSpectrum.basicOpen f := (pCompl x.1).mul_mem hxg hma
    have hfW : PrimeSpectrum.basicOpen f ≤ W :=
      (by rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left : _ ≤ PrimeSpectrum.basicOpen g).trans
        hgW'
    have hfU : PrimeSpectrum.basicOpen f ≤ U := hfW.trans iWU.le
    have hma_eq : ∀ (V : (Spec (.of R)).Opens) (hV : V ≤ PrimeSpectrum.basicOpen f),
        specConst V f * (Spec (.of R)).presheaf.map (homOfLE (hV.trans hfU)).op a =
          specConst V (g * ra) := fun V hV => Subtype.ext (funext fun y => by
      obtain ⟨hmay, hay⟩ := ha ⟨y.1, hfW (hV y.2)⟩
      have hmay' : ma ∈ pCompl y.1 := hmay
      have hsp := IsLocalization.mk'_spec' (StructureSheaf.Localizations R y.1)
        ra (⟨ma, hmay'⟩ : pCompl y.1)
      have hmk : (fun z => a.1 (iWU z)) ⟨y.1, hfW (hV y.2)⟩ =
          IsLocalization.mk' (StructureSheaf.Localizations R y.1) ra (⟨ma, hmay'⟩ : pCompl y.1) :=
        hay.trans (congrFun (congrFun Localization.mk_eq_mk' ra) ⟨ma, hmay'⟩)
      change algebraMap R (StructureSheaf.Localizations R y.1) (g * ma) *
        (fun z => a.1 (iWU z)) ⟨y.1, hfW (hV y.2)⟩ =
        algebraMap R (StructureSheaf.Localizations R y.1) (g * ra)
      rw [hmk, map_mul, map_mul, mul_assoc, hsp])
    have hcl : IsClearedOn hB Q f hfU 0 1 (diffOpOfRing (g * ra)) :=
      ⟨fun b c => by change (g * ra) * (b ^ 1 * c) = b ^ 1 * ((g * ra) * c); ring, fun V hV t => by
        simp only [pow_zero, one_mul, pow_one, hQ V (hV.trans hfU) t, ← mul_assoc, hma_eq V hV,
          liftSection_ofRing]⟩
    refine (tildeAct_apply_of_cleared hB N hcl s ⟨x.1, x.2⟩ hxf).trans ?_
    refine (congrArg (locModDiv N (pCompl x.1) _)
      (locModAct_ofRing N (pCompl x.1) (g * ra) (s.1 ⟨x.1, x.2⟩))).trans ?_
    apply locMod_smul_injective N (pCompl x.1) ⟨f, hxf⟩
    dsimp only
    have hf1 : (⟨f ^ (3 ^ 0 * 1), (pCompl x.1).pow_mem hxf _⟩ :
        pCompl x.1) = ⟨f, hxf⟩ := Subtype.ext (by simp)
    have hcan := locModDiv_smul_cancel N (pCompl x.1) ⟨f, hxf⟩ ((g * ra) • s.1 ⟨x.1, x.2⟩)
    refine (congrArg (fun m => (⟨f, hxf⟩ : pCompl x.1).1 •
      locModDiv N (pCompl x.1) m ((g * ra) • s.1 ⟨x.1, x.2⟩)) hf1).trans (hcan.trans ?_)
    have hax : (a • s).1 x = (a.1 x) • (s.1 x) := rfl
    change (g * ra) • s.1 ⟨x.1, x.2⟩ = f • (a.1 ⟨x.1, x.2⟩ • s.1 ⟨x.1, x.2⟩)
    obtain ⟨hmax, hax'⟩ := ha ⟨x.1, hxW⟩
    have hax'' : a.1 ⟨x.1, x.2⟩ = LocalizedModule.mk ra (⟨ma, hmax⟩ : pCompl x.1) := hax'
    rw [hax'']
    have hma_sm : (f : R) • ((LocalizedModule.mk ra (⟨ma, hmax⟩ : pCompl x.1) :
          StructureSheaf.Localizations R x.1) • s.1 ⟨x.1, x.2⟩) =
        (g * ra) • s.1 ⟨x.1, x.2⟩ := by
      have hsp : algebraMap R (StructureSheaf.Localizations R x.1) (g * ma) *
          LocalizedModule.mk ra (⟨ma, hmax⟩ : pCompl x.1) =
          algebraMap R (StructureSheaf.Localizations R x.1) (g * ra) := by
        change algebraMap R (Localization (pCompl x.1)) (g * ma) *
          Localization.mk ra (⟨ma, hmax⟩ : pCompl x.1) =
          algebraMap R (Localization (pCompl x.1)) (g * ra)
        rw [Localization.mk_eq_mk', map_mul, map_mul, mul_assoc]
        exact congrArg (_ * ·)
          (IsLocalization.mk'_spec' (Localization (pCompl x.1)) ra (⟨ma, hmax⟩ : pCompl x.1))
      have halg_sm : ∀ (c : R) (w : LocalizedModule (pCompl x.1) (ResCarrier N)),
          c • w = (algebraMap R (StructureSheaf.Localizations R x.1) c) • w := fun c w =>
        (IsScalarTower.algebraMap_smul (StructureSheaf.Localizations R x.1) c w).symm
      exact ((halg_sm f _).trans ((mul_smul _ _ _).symm.trans (congrArg (· • _) hsp))).trans
        (halg_sm (g * ra) _).symm
    exact hma_sm.symm)
  act_res U V h Q s := Subtype.ext (funext fun x => by
    obtain ⟨f, hfV', hxf⟩ := exists_basicOpen_sub V x.2
    obtain ⟨r, k, P, hP, hQP⟩ := clearDenomSection hB f ((Q.restrict h).restrict hfV')
    have hclV : IsClearedOn hB (Q.restrict h) f hfV' r k P := ⟨hP, hQP⟩
    have hclU : IsClearedOn hB Q f (hfV'.trans h) r k P := ⟨hP, hQP⟩
    exact (tildeAct_apply_of_cleared hB N hclU s ⟨x.1, h x.2⟩ hxf).trans
      (tildeAct_apply_of_cleared hB N hclV
        ((tilde (resMod N)).presheaf.map (homOfLE h).op s) ⟨x.1, x.2⟩ hxf).symm)

private lemma sheafMod_map_smul {X : Scheme.{u}} {M₁ M₂ : X.Modules} (φ : M₁ ⟶ M₂)
    (U : X.Opens) (a : Γ(X, U)) (s : Γ(M₁, U)) :
    (φ.app U) (a • s) = a • (φ.app U) s :=
  (ModuleCat.Hom.hom (φ.val.app (op U))).map_smul a s

private lemma sheafMod_naturality {X : Scheme.{u}} {M₁ M₂ : X.Modules} (φ : M₁ ⟶ M₂)
    {U V : X.Opens} (h : V ≤ U) (s : Γ(M₁, U)) :
    M₂.presheaf.map (homOfLE h).op ((φ.app U) s) =
      (φ.app V) (M₁.presheaf.map (homOfLE h).op s) :=
  (ConcreteCategory.congr_hom (φ.val.naturality (homOfLE h).op) s).symm

private lemma tilde_map_mk {R : Type u} [CommRing R] {M₁ M₂ : ModuleCat.{u} (CommRingCat.of R)}
    (φ : M₁ ⟶ M₂) (U : (Spec (.of R)).Opens) (s : Γ(tilde M₁, U)) (x : U)
    (n₀ : M₁) (m₀ : pCompl x.1) (hs : s.1 x = LocalizedModule.mk n₀ m₀) :
    (((tilde.map φ).app U) s).1 x = LocalizedModule.mk (φ n₀) m₀ := by
  obtain ⟨W, hxW, iWU, n₁, m₁, hW⟩ := s.2 x
  obtain ⟨f, hfW, hxf⟩ := exists_basicOpen_sub W hxW
  have hm₁ : m₁ ∈ pCompl x.1 := (hW ⟨x.1, hxW⟩).1
  have heq : LocalizedModule.mk n₀ m₀ = LocalizedModule.mk n₁ ⟨m₁, hm₁⟩ :=
    hs.symm.trans (hW ⟨x.1, hxW⟩).2
  have hmap_eq : LocalizedModule.mk (φ n₀) m₀ = LocalizedModule.mk (φ n₁) ⟨m₁, hm₁⟩ := by
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp heq
    refine LocalizedModule.mk_eq.mpr ⟨t, ?_⟩
    simp only [Submonoid.smul_def] at ht ⊢
    have := congrArg φ.hom ht
    rwa [map_smul, map_smul, map_smul, map_smul] at this
  rw [hmap_eq]
  let g : R := f * m₁
  have hxg : x.1 ∈ PrimeSpectrum.basicOpen g := (pCompl x.1).mul_mem hxf hm₁
  have hgW : PrimeSpectrum.basicOpen g ≤ W :=
    (by rw [PrimeSpectrum.basicOpen_mul]; exact inf_le_left : _ ≤ PrimeSpectrum.basicOpen f).trans
      hfW
  have hgU : PrimeSpectrum.basicOpen g ≤ U := hgW.trans iWU.le
  let Vg : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen g
  have hms : specConst Vg m₁ •
      (show Γ(tilde M₁, Vg) from (tilde M₁).presheaf.map (homOfLE hgU).op s) =
      (show Γ(tilde M₁, Vg) from (tilde.toOpen M₁ Vg) n₁) := Subtype.ext (funext fun y => by
    obtain ⟨hmy, hsy⟩ := hW ⟨y.1, hgW y.2⟩
    have hmy' : m₁ ∈ pCompl y.1 := hmy
    have hsy' : s.1 (iWU ⟨y.1, hgW y.2⟩) = LocalizedModule.mk n₁ (⟨m₁, hmy'⟩ : pCompl y.1) := hsy
    show (algebraMap (CommRingCat.of R) (StructureSheaf.Localizations (CommRingCat.of R) y.1) m₁) •
        s.1 (iWU ⟨y.1, hgW y.2⟩) = LocalizedModule.mk n₁ 1
    rw [IsScalarTower.algebraMap_smul, hsy', LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_eq.mpr ⟨1, by
      simp only [one_smul, Submonoid.smul_def]⟩)
  have hnat := sheafMod_naturality (tilde.map φ) hgU s
  have hsm' : specConst Vg m₁ • ((tilde.map φ).app Vg)
      ((tilde M₁).presheaf.map (homOfLE hgU).op s) =
      ((tilde.map φ).app Vg) ((show Γ(tilde M₁, Vg) from (tilde.toOpen M₁ Vg) n₁)) :=
    (sheafMod_map_smul (tilde.map φ) Vg (specConst Vg m₁)
      ((tilde M₁).presheaf.map (homOfLE hgU).op s)).symm.trans
      (congrArg ((tilde.map φ).app Vg) hms)
  have hto : ((tilde.map φ).app Vg) ((show Γ(tilde M₁, Vg) from (tilde.toOpen M₁ Vg) n₁)) =
      (show Γ(tilde M₂, Vg) from (tilde.toOpen M₂ Vg) (φ n₁)) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app φ Vg) n₁
  have hres : specConst Vg m₁ • ((tilde.map φ).app Vg)
      ((tilde M₁).presheaf.map (homOfLE hgU).op s) = (tilde.toOpen M₂ Vg) (φ n₁) :=
    hsm'.trans hto
  have hpt := congrFun (congrArg Subtype.val hres) ⟨x.1, hxg⟩
  have hnat_pt : (((tilde.map φ).app Vg) ((tilde M₁).presheaf.map (homOfLE hgU).op s)).1
      ⟨x.1, hxg⟩ = (((tilde.map φ).app U) s).1 x :=
    (congrFun (congrArg Subtype.val hnat) ⟨x.1, hxg⟩).symm
  have hpt0 : (m₁ : CommRingCat.of R) •
      (((tilde.map φ).app Vg) ((tilde M₁).presheaf.map (homOfLE hgU).op s)).1 ⟨x.1, hxg⟩ =
      LocalizedModule.mk (φ n₁) 1 := by
    have hsm_pt : ∀ w : LocalizedModule (pCompl x.1) M₂,
        (algebraMap (CommRingCat.of R) (StructureSheaf.Localizations (CommRingCat.of R) x.1) m₁) • w
          =
          (m₁ : CommRingCat.of R) • w := fun w =>
      IsScalarTower.algebraMap_smul (StructureSheaf.Localizations (CommRingCat.of R) x.1) m₁ w
    exact (hsm_pt _).symm.trans hpt
  clear hpt; rename' hpt0 => hpt
  rw [hnat_pt] at hpt
  have hpt' : ∀ w : LocalizedModule (pCompl x.1) M₂,
      (m₁ : CommRingCat.of R) • w = LocalizedModule.mk (φ n₁) 1 →
        w = LocalizedModule.mk (φ n₁) ⟨m₁, hm₁⟩ := by
    intro w hw
    induction w using LocalizedModule.induction_on with
  | h nw mw =>
    rw [LocalizedModule.smul'_mk] at hw
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hw
    refine LocalizedModule.mk_eq.mpr ⟨t, ?_⟩
    simpa only [Submonoid.smul_def, Submonoid.coe_one, one_smul, ← mul_smul,
      mul_comm (m₁ : R)] using ht
  exact hpt' _ hpt

private noncomputable def tildeDModFunctor {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) :
    ModuleCat.{u} (DiffOp R) ⥤ DMod (Spec (.of R)) where
  obj := tildeDModObj hB
  map {N₁ N₂} φ :=
    ⟨tilde.map (resModMap φ), fun U Q s =>
      Subtype.ext (funext fun x => by
        obtain ⟨f, hfU', hxf⟩ := exists_basicOpen_sub U x.2
        obtain ⟨r, k, P, hP, hQP⟩ := clearDenomSection hB f (Q.restrict hfU')
        have hcl : IsClearedOn hB Q f hfU' r k P := ⟨hP, hQP⟩
        change (((tilde.map _).app U) (tildeAct hB N₁ U Q s)).1 x =
          (tildeAct hB N₂ U Q (((tilde.map _).app U) s)).1 x
        obtain ⟨n₀, m₀, hsx⟩ : ∃ (n₀ : ResCarrier N₁) (m₀ : pCompl x.1),
            s.1 ⟨x.1, x.2⟩ = LocalizedModule.mk n₀ m₀ := by
          induction h : s.1 ⟨x.1, x.2⟩ using LocalizedModule.induction_on with
          | h a b => exact ⟨a, b, rfl⟩
        have hact1 : (tildeAct hB N₁ U Q s).1 ⟨x.1, x.2⟩ =
            LocalizedModule.mk (dAct N₁ P (((m₀ : R) ^ (3 ^ r - 1)) • n₀))
              (⟨f ^ (3 ^ r * k), (pCompl x.1).pow_mem hxf _⟩ * m₀ ^ (3 ^ r)) :=
          (tildeAct_apply_of_cleared hB N₁ hcl s ⟨x.1, x.2⟩ hxf).trans (by
            have e1 := congrArg (locModAct N₁ (pCompl x.1) P) hsx
            have e2 := locModAct_mk N₁ (pCompl x.1) P hP n₀ m₀
            exact congrArg (locModDiv N₁ (pCompl x.1) _) (e1.trans e2))
        refine (tilde_map_mk (resModMap φ) U _ ⟨x.1, x.2⟩ _ _ hact1).trans ?_
        refine Eq.trans ?_ (tildeAct_apply_of_cleared hB N₂ hcl _ ⟨x.1, x.2⟩ hxf).symm
        have em := tilde_map_mk (resModMap φ) U s ⟨x.1, x.2⟩ n₀ m₀ hsx
        have e1 : locModAct N₂ (pCompl x.1) P ((((tilde.map (resModMap φ)).app U) s).1 ⟨x.1, x.2⟩) =
            LocalizedModule.mk ((resModMap φ) (dAct N₁ P (((m₀ : R) ^ (3 ^ r - 1)) • n₀)))
              (m₀ ^ (3 ^ r)) :=
          (congrArg (locModAct N₂ (pCompl x.1) P) em).trans
            ((locModAct_mk N₂ (pCompl x.1) P hP ((resModMap φ) n₀) m₀).trans
              (congrArg (fun z => LocalizedModule.mk z (m₀ ^ (3 ^ r)))
                (ResCarrier.ext (by
                  change P • (diffOpOfRing _ • φ.hom n₀.val) =
                    φ.hom (P • (diffOpOfRing _ • n₀.val))
                  rw [map_smul φ.hom, map_smul φ.hom]))))
        exact congrArg (locModDiv N₂ (pCompl x.1) _) e1.symm)⟩
  map_id N := Subtype.ext tilde.map_id
  map_comp f g := Subtype.ext (tilde.map_comp (resModMap f) (resModMap g))

private structure GammaCarrier {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (_hB : HasThreeBasis R u w) (M : DMod (Spec (.of R))) where
  val : Γ(M.mod, ⊤)

private lemma GammaCarrier.ext {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} {hB : HasThreeBasis R u w} {M : DMod (Spec (.of R))}
    {x y : GammaCarrier hB M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable instance instAddCommGroupGamma {R : Type u} [CommRing R] [CharP R 3]
    [IsReduced R] {u w : R} (hB : HasThreeBasis R u w) (M : DMod (Spec (.of R))) :
    AddCommGroup (GammaCarrier hB M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc a b c := GammaCarrier.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := GammaCarrier.ext (zero_add a.val)
  add_zero a := GammaCarrier.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := GammaCarrier.ext (zero_nsmul a.val)
  nsmul_succ n a := GammaCarrier.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := GammaCarrier.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := GammaCarrier.ext (zero_zsmul a.val)
  zsmul_succ' n a := GammaCarrier.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := GammaCarrier.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := GammaCarrier.ext (neg_add_cancel a.val)
  add_comm a b := GammaCarrier.ext (add_comm a.val b.val)

private noncomputable instance instModuleGamma {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (M : DMod (Spec (.of R))) :
    Module (DiffOp R) (GammaCarrier hB M) where
  smul P x := ⟨M.act ⊤ (liftSection hB P) x.val⟩
  one_smul x := GammaCarrier.ext (by
    have h := M.act_smul ⊤ 1 (liftSection hB (diffOpOfRing 1)) (fun V hV s =>
      (liftSection_ofRing hB 1 V s).trans (congrArg (· * s)
        ((specConst V).map_one.trans
          ((Spec (.of R)).presheaf.map (homOfLE hV).op).hom.map_one.symm))) x.val
    have h1 : (1 : DiffOp R) = diffOpOfRing 1 :=
      Subtype.ext (LinearMap.ext fun b => (one_mul b).symm)
    show M.act ⊤ (liftSection hB 1) x.val = x.val
    rw [h1]; exact h.trans (one_smul _ x.val))
  mul_smul P Q x := GammaCarrier.ext
    (M.act_mul ⊤ (liftSection hB P) (liftSection hB Q) (liftSection hB (P * Q))
      (fun V _ => liftSection_mul hB P Q V) x.val)
  smul_zero P := GammaCarrier.ext (map_zero (M.act ⊤ (liftSection hB P)))
  smul_add P x y := GammaCarrier.ext (map_add (M.act ⊤ (liftSection hB P)) x.val y.val)
  add_smul P Q x := GammaCarrier.ext
    (M.act_add ⊤ (liftSection hB P) (liftSection hB Q) (liftSection hB (P + Q))
      (fun V _ => liftSection_add hB P Q V) x.val)
  zero_smul x := GammaCarrier.ext (by
    have h := M.act_smul ⊤ 0 (liftSection hB (diffOpOfRing 0)) (fun V hV s =>
      (liftSection_ofRing hB 0 V s).trans (congrArg (· * s)
        ((specConst V).map_zero.trans
          ((Spec (.of R)).presheaf.map (homOfLE hV).op).hom.map_zero.symm))) x.val
    have h0 : (0 : DiffOp R) = diffOpOfRing 0 :=
      Subtype.ext (LinearMap.ext fun b => (zero_mul b).symm)
    show M.act ⊤ (liftSection hB 0) x.val = 0
    rw [h0]; exact h.trans (zero_smul _ x.val))

private noncomputable def gammaDModFunctor {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) :
    DMod (Spec (.of R)) ⥤ ModuleCat.{u} (DiffOp R) where
  obj M := ModuleCat.of (DiffOp R) (GammaCarrier hB M)
  map φ := ModuleCat.ofHom
    { toFun := fun x => ⟨(φ.1.app ⊤) x.val⟩
      map_add' := fun x y => GammaCarrier.ext (map_add (φ.1.app ⊤).hom x.val y.val)
      map_smul' := fun P x => GammaCarrier.ext (φ.2 ⊤ (liftSection hB P) x.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable instance instAdditiveGammaDMod {R : Type u} [CommRing R] [CharP R 3]
    [IsReduced R] {u w : R} (hB : HasThreeBasis R u w) :
    (gammaDModFunctor hB).Additive where
  map_add := rfl

private noncomputable def gammaResIso {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (M : DMod (Spec (.of R))) :
    resMod ((gammaDModFunctor hB).obj M) ≅
      ((modulesSpecToSheaf (R := CommRingCat.of R)).obj M.mod).presheaf.obj (op ⊤) :=
  let T : ModuleCat.{u} (CommRingCat.of R) :=
    ((modulesSpecToSheaf (R := CommRingCat.of R)).obj M.mod).presheaf.obj (op ⊤)
  { hom := ModuleCat.ofHom (X := resMod ((gammaDModFunctor hB).obj M)) (Y := T)
      { toFun := fun x => x.val.val
        map_add' := fun _ _ => rfl
        map_smul' := fun a x =>
          M.act_smul ⊤ (specConst ⊤ a) (liftSection hB (diffOpOfRing a))
            (fun V _ s => by rw [liftSection_ofRing hB a V s, specConst_res]) x.val.val }
    inv := ModuleCat.ofHom (X := T) (Y := resMod ((gammaDModFunctor hB).obj M))
      { toFun := fun y => ⟨⟨y⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun a y => ResCarrier.ext (GammaCarrier.ext
          (M.act_smul ⊤ (specConst ⊤ a) (liftSection hB (diffOpOfRing a))
            (fun V _ s => by rw [liftSection_ofRing hB a V s, specConst_res]) y).symm) }
    hom_inv_id := rfl
    inv_hom_id := rfl }

private lemma dmod_act_eq {X : Scheme.{u}} (M : DMod X) (U : X.Opens)
    (P Q : DiffOpSection X U) (h : ∀ V hV, P.app V hV = Q.app V hV) (m : Γ(M.mod, U)) :
    M.act U P m = M.act U Q m := by
  have hz : M.act U (ofSectionDiffOp X U 0) m = 0 := by
    rw [M.act_smul U 0 _ (fun V _ s => by simp [ofSectionDiffOp, mulLeftHom]), zero_smul]
  have h1 := M.act_add U Q (ofSectionDiffOp X U 0) P
    (fun V hV => AddMonoidHom.ext fun s => by
      simp [h V hV, ofSectionDiffOp, mulLeftHom]) m
  rw [hz, add_zero] at h1; exact h1

private lemma fromTildeΓ_comm_act {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) (M : DMod (Spec (.of R))) :
    let ψ : (tildeDModObj hB ((gammaDModFunctor hB).obj M)).mod ⟶ M.mod :=
      tilde.map (gammaResIso hB M).hom ≫ Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M.mod
    ∀ (U : (Spec (.of R)).Opens) (Q : DiffOpSection (Spec (.of R)) U)
      (s : Γ((tildeDModObj hB ((gammaDModFunctor hB).obj M)).mod, U)),
      (ψ.app U) (tildeAct hB ((gammaDModFunctor hB).obj M) U Q s) =
        M.act U Q ((ψ.app U) s) := by
  intro ψ U Q s
  let N := (gammaDModFunctor hB).obj M
  have hψ_toOpen : ∀ (V : (Spec (.of R)).Opens) (x : ResCarrier N),
      (ψ.app V) ((tilde.toOpen (resMod N) V) x) =
        M.mod.presheaf.map (homOfLE le_top).op x.val.val := by
    intro V x
    have h1 := ConcreteCategory.congr_hom (tilde.toOpen_map_app (gammaResIso hB M).hom V) x
    have h2 := ConcreteCategory.congr_hom
      (Scheme.Modules.toOpen_fromTildeΓ_app (R := CommRingCat.of R) M.mod V) x.val.val
    exact (congrArg ((Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M.mod).app V) h1).trans h2
  have htoOpen_act : ∀ (V : (Spec (.of R)).Opens) (P : DiffOp R) (x : ResCarrier N),
      tildeAct hB N V ((liftSection hB P).restrict le_top) ((tilde.toOpen (resMod N) V) x) =
        (tilde.toOpen (resMod N) V) (dAct N P x) := by
    intro V P x
    refine Subtype.ext (funext fun y => ?_)
    have hres : (tildeAct hB N V ((liftSection hB P).restrict le_top)
        ((tilde.toOpen (resMod N) V) x)).1 y =
        (tildeAct hB N ⊤ (liftSection hB P) ((tilde.toOpen (resMod N) ⊤) x)).1 ⟨y.1, trivial⟩ := by
      have h1 := ((tildeDModObj hB N).act_res ⊤ V le_top (liftSection hB P)
        ((tilde.toOpen (resMod N) ⊤) x)).symm
      have h2 : (tilde (resMod N)).presheaf.map (homOfLE le_top).op
          (show Γ(tilde (resMod N), ⊤) from (tilde.toOpen (resMod N) ⊤) x) =
          (show Γ(tilde (resMod N), V) from (tilde.toOpen (resMod N) V) x) :=
        Subtype.ext (funext fun _ => rfl)
      have h3 := (congrArg (tildeAct hB N V ((liftSection hB P).restrict le_top)) h2.symm).trans h1
      exact congrFun (congrArg Subtype.val h3) y
    refine hres.trans ((tildeAct_liftSection hB N P
      ((tilde.toOpen (resMod N) ⊤) x) ⟨y.1, trivial⟩).trans ?_)
    obtain ⟨n, hn⟩ := P.2
    have hPr : IsFrobLinear (n + 1) P.1.toAddMonoidHom :=
      isFrobLinear_of_isDiffOp (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a :=
        3) (by omega))) hn
    refine (locModAct_mk N (pCompl y.1) P hPr x 1).trans ?_
    simp only [Submonoid.coe_one, one_pow, one_smul]; rfl
  have hsmul_act : ∀ (V : (Spec (.of R)).Opens) (a : R) (Qv : DiffOpSection (Spec (.of R)) V)
      (m : Γ(M.mod, V)),
      specConst V a • M.act V Qv m =
        M.act V (mulDiffOpSection (ofSectionDiffOp _ V (specConst V a)) Qv) m := fun V a Qv m =>
    (M.act_smul V (specConst V a) (ofSectionDiffOp _ V (specConst V a))
      (fun _ _ _ => rfl) (M.act V Qv m)).symm.trans
      (M.act_mul V (ofSectionDiffOp _ V (specConst V a)) Qv
        (mulDiffOpSection (ofSectionDiffOp _ V (specConst V a)) Qv) (fun _ _ => rfl) m).symm
  have hsmul_tact : ∀ (V : (Spec (.of R)).Opens) (a : R) (Qv : DiffOpSection (Spec (.of R)) V)
      (t : Γ(tilde (resMod N), V)),
      specConst V a • tildeAct hB N V Qv t =
        tildeAct hB N V (mulDiffOpSection (ofSectionDiffOp _ V (specConst V a)) Qv) t :=
    fun V a Qv t => by
      let D := tildeDModObj hB N
      exact (D.act_smul V (specConst V a) (ofSectionDiffOp _ V (specConst V a))
        (fun _ _ _ => rfl) (D.act V Qv t)).symm.trans
        (D.act_mul V (ofSectionDiffOp _ V (specConst V a)) Qv
          (mulDiffOpSection (ofSectionDiffOp _ V (specConst V a)) Qv) (fun _ _ => rfl) t).symm
  -- Prove on any basicOpen g ≤ basicOpen f ≤ U where Q is cleared on basicOpen f
  have hbasic : ∀ (f g : R) (hf : PrimeSpectrum.basicOpen f ≤ U)
      (hgf : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
      (t : Γ(tilde (resMod N), PrimeSpectrum.basicOpen g)),
      (ψ.app (PrimeSpectrum.basicOpen g))
        (tildeAct hB N _ (Q.restrict (hgf.trans hf)) t) =
      M.act _ (Q.restrict (hgf.trans hf)) ((ψ.app _) t) := by
    intro f g hf hgf t
    let Vg : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen g
    let Qg := Q.restrict (hgf.trans hf)
    obtain ⟨r, k, P, hPr, hQP⟩ := clearDenomSection hB f (Q.restrict hf)
    have hsurj_g : ∀ (A : CommRingCat.{u}) (K : ModuleCat.{u} A) (g0 : A)
        (t0 : ↑(((modulesSpecToSheaf (R := A)).obj (tilde K)).presheaf.obj
          (op (PrimeSpectrum.basicOpen g0)))),
        ∃ (x0 : K) (d0 : ℕ), g0 ^ d0 • t0 = (tilde.toOpen K (PrimeSpectrum.basicOpen g0)) x0 :=
      fun A K g0 t0 => by
        obtain ⟨⟨x0, ⟨_, d0, rfl⟩⟩, h0⟩ := IsLocalizedModule.surj (Submonoid.powers g0)
          (tilde.toOpen K (PrimeSpectrum.basicOpen g0)).hom t0
        exact ⟨x0, d0, h0⟩
    obtain ⟨x, d, htd⟩ := hsurj_g (CommRingCat.of R) (resMod N) g t
    have htd' : specConst Vg (g ^ d) • t =
      (show Γ(tilde (resMod N), Vg) from (tilde.toOpen (resMod N) Vg) x) := htd
    clear htd; rename' htd' => htd
    -- Multiply by f^(3^r * k) (regular on Vg ≤ D(f)) and (g^d)^(3^r) (regular on Vg = D(g))
    have hreg_aux : ∀ (x0 : R) (hx0 : Vg ≤ PrimeSpectrum.basicOpen x0) (m : ℕ)
        (a b : Γ(M.mod, Vg)), specConst Vg (x0 ^ m) • a = specConst Vg (x0 ^ m) • b → a = b :=
      fun x0 hx0 m a b hab => by
        have hgen : ∀ (A : CommRingCat.{u}) (K : (Spec A).Modules) (W : (Spec A).Opens)
            (r0 : A) (hr0 : W ≤ PrimeSpectrum.basicOpen r0) (e : ℕ)
            (u0 v0 : ↑(((modulesSpecToSheaf (R := A)).obj K).presheaf.obj (op W))),
            r0 ^ e • u0 = r0 ^ e • v0 → u0 = v0 :=
          fun A K W r0 hr0 e u0 v0 huv => (K.isSMulRegular_of_le_basicOpen hr0).pow e huv
        exact hgen (CommRingCat.of R) M.mod Vg x0 hx0 m a b (by
          have hsm : ∀ z : Γ(M.mod, Vg),
              specConst Vg (x0 ^ m) • z =
                ((x0 : CommRingCat.of R) ^ m) •
                  (show ↑(((modulesSpecToSheaf (R := CommRingCat.of R)).obj M.mod).presheaf.obj
                    (op Vg)) from z) := fun _ => rfl
          rw [← hsm a, ← hsm b]; exact hab)
    have hreg_f := hreg_aux f hgf (3 ^ r * k)
    have hreg_g := fun a b hab => hreg_aux g (le_refl Vg) (d * 3 ^ r) a b (by rwa [pow_mul])
    apply hreg_f; apply hreg_g
    have hPQ : ∀ (W : (Spec (.of R)).Opens) (hW : W ≤ Vg),
        (mulDiffOpSection (ofSectionDiffOp _ Vg (specConst Vg (f ^ (3 ^ r * k)))) Qg).app W hW =
          ((liftSection hB P).restrict le_top).app W hW := fun W hW =>
      AddMonoidHom.ext fun z => by
        exact hQP W (hW.trans hgf) z
    have hPcomm : ∀ (W : (Spec (.of R)).Opens) (hW : W ≤ Vg),
        (mulDiffOpSection (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r))))
          ((liftSection hB P).restrict le_top)).app W hW =
        (mulDiffOpSection ((liftSection hB P).restrict le_top)
          (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r))))).app W hW := fun W _ =>
      AddMonoidHom.ext fun z => by
        change specConst W ((g ^ d) ^ (3 ^ r)) * (liftSection hB P).app W le_top z =
          (liftSection hB P).app W le_top (specConst W ((g ^ d) ^ (3 ^ r)) * z)
        rw [← liftSection_ofRing hB, ← liftSection_ofRing hB, ← AddMonoidHom.comp_apply,
          ← liftSection_mul, ← diffOp_comm_frob hPr, liftSection_mul, AddMonoidHom.comp_apply]
    have htx : specConst Vg ((g ^ d) ^ (3 ^ r)) • t =
        (tilde.toOpen (resMod N) Vg) (((g ^ d) ^ (3 ^ r - 1)) • x) := by
      have hp : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
      rw [show 3 ^ r = (3 ^ r - 1) + 1 by omega, pow_add, pow_one, map_mul, mul_smul, htd]
      exact (map_smul (tilde.toOpen (resMod N) Vg).hom ((g ^ d) ^ (3 ^ r -
        1) : CommRingCat.of R) x).symm
    have hx_sm : (((g ^ d) ^ (3 ^ r - 1) : CommRingCat.of R) • x).val.val =
        specConst ⊤ ((g ^ d) ^ (3 ^ r - 1)) • x.val.val :=
      M.act_smul ⊤ (specConst ⊤ ((g ^ d) ^ (3 ^ r - 1)))
        (liftSection hB (diffOpOfRing ((g ^ d) ^ (3 ^ r - 1))))
        (fun V _ z => by rw [liftSection_ofRing, specConst_res]) x.val.val
    have hψ_sm : ∀ (a : R) (z : Γ(tilde (resMod N), Vg)),
        specConst Vg a • (ψ.app Vg) z = (ψ.app Vg) (specConst Vg a • z) :=
      fun a z => (sheafMod_map_smul ψ Vg (specConst Vg a) z).symm
    have hL : specConst Vg ((g ^ d) ^ (3 ^ r)) •
          (specConst Vg (f ^ (3 ^ r * k)) • (ψ.app Vg) (tildeAct hB N Vg Qg t)) =
        M.mod.presheaf.map (homOfLE le_top).op
          (M.act ⊤ (liftSection hB P) (specConst ⊤ ((g ^ d) ^ (3 ^ r - 1)) • x.val.val)) := by
      rw [hψ_sm, hψ_sm]
      let x' : ResCarrier N := ((g ^ d) ^ (3 ^ r - 1) : R) • (x : ResCarrier N)
      have harg : specConst Vg ((g ^ d) ^ (3 ^ r)) •
            (specConst Vg (f ^ (3 ^ r * k)) • tildeAct hB N Vg Qg t) =
          (tilde.toOpen (resMod N) Vg) (dAct N P x') := by
        have e1 := hsmul_tact Vg (f ^ (3 ^ r * k)) Qg t
        have e2 : tildeAct hB N Vg _ t = tildeAct hB N Vg ((liftSection hB P).restrict le_top) t :=
          dmod_act_eq (tildeDModObj hB N) Vg _ _ hPQ t
        have e3 := hsmul_tact Vg ((g ^ d) ^ (3 ^ r)) ((liftSection hB P).restrict le_top) t
        have e4 : tildeAct hB N Vg _ t = tildeAct hB N Vg _ t :=
          dmod_act_eq (tildeDModObj hB N) Vg _ _ hPcomm t
        have e5 : tildeAct hB N Vg
              (mulDiffOpSection ((liftSection hB P).restrict le_top)
                (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r))))) t =
            tildeAct hB N Vg ((liftSection hB P).restrict le_top)
              (specConst Vg ((g ^ d) ^ (3 ^ r)) • t) :=
          ((tildeDModObj hB N).act_mul Vg ((liftSection hB P).restrict le_top)
            (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r))))
            (mulDiffOpSection ((liftSection hB P).restrict le_top)
              (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))))
            (fun _ _ => rfl) t).trans
            (congrArg (tildeAct hB N Vg ((liftSection hB P).restrict le_top))
              ((tildeDModObj hB N).act_smul Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))
                (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))) (fun _ _ _ => rfl) t))
        exact (congrArg (specConst Vg ((g ^ d) ^ (3 ^ r)) • ·) (e1.trans e2)).trans
          (e3.trans (e4.trans (e5.trans ((congrArg (tildeAct hB N Vg _) htx).trans
            (htoOpen_act Vg P x')))))
      exact (congrArg (ψ.app Vg) harg).trans
        ((hψ_toOpen Vg _).trans (congrArg (M.mod.presheaf.map (homOfLE le_top).op)
          (congrArg (M.act ⊤ (liftSection hB P)) hx_sm)))
    have hR : specConst Vg ((g ^ d) ^ (3 ^ r)) •
          (specConst Vg (f ^ (3 ^ r * k)) • M.act Vg Qg ((ψ.app Vg) t)) =
        M.mod.presheaf.map (homOfLE le_top).op
          (M.act ⊤ (liftSection hB P) (specConst ⊤ ((g ^ d) ^ (3 ^ r - 1)) • x.val.val)) := by
      rw [hsmul_act,
        dmod_act_eq M Vg _ _ hPQ, hsmul_act, dmod_act_eq M Vg _ _ hPcomm,
        M.act_mul Vg ((liftSection hB P).restrict le_top)
          (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))) _ (fun _ _ => rfl),
        M.act_smul Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))
          (ofSectionDiffOp _ Vg (specConst Vg ((g ^ d) ^ (3 ^ r)))) (fun _ _ _ => rfl),
        hψ_sm]
      exact (congrArg (fun z => M.act Vg ((liftSection hB P).restrict le_top) ((ψ.app Vg) z))
        htx).trans ((congrArg (M.act Vg ((liftSection hB P).restrict le_top))
          ((hψ_toOpen Vg _).trans (congrArg (M.mod.presheaf.map (homOfLE le_top).op) hx_sm))).trans
          (M.act_res ⊤ Vg le_top (liftSection hB P)
            (specConst ⊤ ((g ^ d) ^ (3 ^ r - 1)) • x.val.val)).symm)
    exact hL.trans hR.symm
  -- Glue over basic opens covering U using the sheaf property of M.mod
  apply TopCat.Presheaf.IsSheaf.section_ext M.mod.isSheaf
  intro x hxU
  obtain ⟨f, hfU', hxf⟩ := exists_basicOpen_sub U hxU
  refine ⟨PrimeSpectrum.basicOpen f, hfU', hxf, ?_⟩
  have hnat : ∀ z : Γ(tilde (resMod N), U),
      M.mod.presheaf.map (homOfLE hfU').op ((ψ.app U) z) =
        (ψ.app (PrimeSpectrum.basicOpen f))
          ((tilde (resMod N)).presheaf.map (homOfLE hfU').op z) :=
    fun z => sheafMod_naturality ψ hfU' z
  have eL := (hnat (tildeAct hB N U Q s)).trans
    (congrArg (ψ.app (PrimeSpectrum.basicOpen f))
      ((tildeDModObj hB N).act_res U (PrimeSpectrum.basicOpen f) hfU' Q s))
  have eR := (M.act_res U (PrimeSpectrum.basicOpen f) hfU' Q ((ψ.app U) s)).trans
    (congrArg (M.act (PrimeSpectrum.basicOpen f) (Q.restrict hfU')) (hnat s))
  exact eL.trans ((hbasic f f hfU' le_rfl _).trans eR.symm)

private noncomputable def affineDModEquiv {R : Type u} [CommRing R] [CharP R 3] [IsReduced R]
    {u w : R} (hB : HasThreeBasis R u w) :
    DMod (Spec (.of R)) ≌ ModuleCat.{u} (DiffOp R) := by
  let F := gammaDModFunctor hB
  let G := tildeDModFunctor hB
  let counitIso : F ⋙ G ≅ 𝟭 (DMod (Spec (.of R))) := NatIso.ofComponents
    (fun M => by
      have _ : M.mod.IsQuasicoherent := M.isQuasicoherent
      have hiso : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M.mod) :=
        Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of R) M.mod
      let ψ : (G.obj (F.obj M)).mod ≅ M.mod :=
        (tilde.functor (CommRingCat.of R)).mapIso (gammaResIso hB M) ≪≫
          @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M.mod) hiso
      have hcomm : ∀ U Q s, (ψ.hom.app U) ((G.obj (F.obj M)).act U Q s) =
          M.act U Q ((ψ.hom.app U) s) := fun U Q s => fromTildeΓ_comm_act hB M U Q s
      exact
        { hom := ⟨ψ.hom, hcomm⟩
          inv := ⟨ψ.inv, fun U Q m => by
            have h1 := hcomm U Q ((ψ.inv.app U) m)
            have hid : ∀ {A B : (Spec (.of R)).Modules} (e : A ≅ B) (x : Γ(B, U)),
                (e.hom.app U) ((e.inv.app U) x) = x := fun e x => by
              rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id]; rfl
            have hid' : ∀ {A B : (Spec (.of R)).Modules} (e : A ≅ B) (x : Γ(A, U)),
                (e.inv.app U) ((e.hom.app U) x) = x := fun e x => by
              rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]; rfl
            rw [hid ψ] at h1
            exact (congrArg (ψ.inv.app U) h1).symm.trans (hid' ψ _)⟩
          hom_inv_id := Subtype.ext ψ.hom_inv_id
          inv_hom_id := Subtype.ext ψ.inv_hom_id })
    (fun {M₁ M₂} φ => Subtype.ext (by
      change tilde.map (resModMap (F.map φ)) ≫
          (tilde.map (gammaResIso hB M₂).hom ≫
            Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₂.mod) =
        (tilde.map (gammaResIso hB M₁).hom ≫
          Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₁.mod) ≫ φ.1
      let φtop : ((modulesSpecToSheaf (R := CommRingCat.of R)).obj M₁.mod).presheaf.obj (op ⊤) ⟶
          ((modulesSpecToSheaf (R := CommRingCat.of R)).obj M₂.mod).presheaf.obj (op ⊤) :=
        ((modulesSpecToSheaf (R := CommRingCat.of R)).map φ.1).hom.app (op ⊤)
      have hnat : tilde.map φtop ≫ Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₂.mod =
          Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₁.mod ≫ φ.1 :=
        (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of R)).naturality φ.1
      have hcomm_map : resModMap (F.map φ) ≫ (gammaResIso hB M₂).hom =
          (gammaResIso hB M₁).hom ≫ φtop := rfl
      calc tilde.map (resModMap (F.map φ)) ≫
              (tilde.map (gammaResIso hB M₂).hom ≫
                Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₂.mod)
          = tilde.map (resModMap (F.map φ) ≫ (gammaResIso hB M₂).hom) ≫
              Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₂.mod := by
              rw [tilde.map_comp, Category.assoc]
        _ = tilde.map (gammaResIso hB M₁).hom ≫
              (tilde.map φtop ≫ Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₂.mod) := by
              rw [hcomm_map, tilde.map_comp, Category.assoc]
        _ = (tilde.map (gammaResIso hB M₁).hom ≫
              Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M₁.mod) ≫ φ.1 := by
              rw [hnat, Category.assoc]))
  let unitInv : G ⋙ F ≅ 𝟭 (ModuleCat.{u} (DiffOp R)) := NatIso.ofComponents
    (fun N => (LinearEquiv.toModuleIso (X₁ := N) (X₂ := F.obj (G.obj N))
      { toFun := fun (n : N) => (⟨(tilde.toOpen (resMod N) ⊤) (⟨n⟩ : ResCarrier N)⟩ :
          GammaCarrier hB (tildeDModObj hB N))
        map_add' := fun n₁ n₂ => GammaCarrier.ext
          (map_add (tilde.toOpen (resMod N) ⊤).hom (⟨n₁⟩ : ResCarrier N) ⟨n₂⟩)
        map_smul' := fun P n => GammaCarrier.ext (Subtype.ext (funext fun x => by
          symm
          refine (tildeAct_liftSection hB N P ((tilde.toOpen (resMod N) ⊤) ⟨n⟩)
            ⟨x.1, trivial⟩).trans ?_
          obtain ⟨m, hm⟩ := P.2
          have hPr : IsFrobLinear (m + 1) P.1.toAddMonoidHom :=
            isFrobLinear_of_isDiffOp
              (lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (a := 3) (by omega))) hm
          refine (locModAct_mk N (pCompl x.1) P hPr ⟨n⟩ 1).trans ?_
          simp only [Submonoid.coe_one, one_pow, one_smul, dAct]; rfl))
        invFun := fun (x : GammaCarrier hB (tildeDModObj hB N)) =>
          ((tilde.isoTop (resMod N)).inv x.val).val
        left_inv := fun n => congrArg ResCarrier.val
          (ConcreteCategory.congr_hom (tilde.isoTop (resMod N)).hom_inv_id (⟨n⟩ : ResCarrier N))
        right_inv := fun (x : GammaCarrier hB (tildeDModObj hB N)) => GammaCarrier.ext
          (ConcreteCategory.congr_hom (tilde.isoTop (resMod N)).inv_hom_id x.val) }).symm)
    (fun {N₁ N₂} φ => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      refine congrArg ResCarrier.val
        ((ConcreteCategory.bijective_of_isIso (tilde.isoTop (resMod N₂)).hom).1
          (show (tilde.toOpen (resMod N₂) ⊤) ⟨_⟩ = (tilde.toOpen (resMod N₂) ⊤) ⟨_⟩ from ?_))
      have h1 := ConcreteCategory.congr_hom (tilde.isoTop (resMod N₁)).inv_hom_id x.val
      have h2 := ConcreteCategory.congr_hom (tilde.isoTop (resMod N₂)).inv_hom_id
        (((G.map φ).1.app ⊤) x.val)
      have h3 := ConcreteCategory.congr_hom
        (tilde.toOpen_map_app (resModMap φ) ⊤)
        ((tilde.isoTop (resMod N₁)).inv x.val)
      dsimp at h1 h2 h3 ⊢
      exact h2.trans ((congrArg ((G.map φ).1.app ⊤) h1.symm).trans h3))
  exact
    { functor := F
      inverse := G
      unitIso := counitIso.symm
      counitIso := unitInv
      functor_unitIso_comp := fun M => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        refine congrArg ResCarrier.val
          ((ConcreteCategory.bijective_of_isIso (tilde.isoTop (resMod (F.obj M))).hom).1
            (show (tilde.toOpen (resMod (F.obj M)) ⊤) ⟨_⟩ =
              (tilde.toOpen (resMod (F.obj M)) ⊤) ⟨_⟩ from ?_))
        have h1 : (tilde.toOpen (resMod (F.obj M)) ⊤)
            ((tilde.isoTop (resMod (F.obj M))).inv (((counitIso.inv.app M).1.app ⊤) x.val)) =
            ((counitIso.inv.app M).1.app ⊤) x.val :=
          ConcreteCategory.congr_hom (tilde.isoTop (resMod (F.obj M))).inv_hom_id _
        exact h1.trans (by
        have hinj : Function.Injective ((counitIso.hom.app M).1.app ⊤) := fun a b hab => by
          have hid : ∀ z : Γ((G.obj (F.obj M)).mod, ⊤),
              ((counitIso.inv.app M).1.app ⊤) (((counitIso.hom.app M).1.app ⊤) z) = z := fun z =>
            (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app
              (counitIso.hom.app M).1 (counitIso.inv.app M).1 (U := ⊤)) z).symm.trans
              (by rw [show (counitIso.hom.app M).1 ≫ (counitIso.inv.app M).1 = 𝟙 _ from
                    congrArg Subtype.val (counitIso.hom_inv_id_app M)]; rfl)
          rw [← hid a, ← hid b, hab]
        apply hinj
        have h2 : ((counitIso.hom.app M).1.app ⊤) (((counitIso.inv.app M).1.app ⊤) x.val) =
            x.val :=
          (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app
            (counitIso.inv.app M).1 (counitIso.hom.app M).1 (U := ⊤)) x.val).symm.trans
            (by rw [show (counitIso.inv.app M).1 ≫ (counitIso.hom.app M).1 = 𝟙 _ from
                  congrArg Subtype.val (counitIso.inv_hom_id_app M)]; rfl)
        have h3 := ConcreteCategory.congr_hom
          (tilde.toOpen_map_app (gammaResIso hB M).hom ⊤) (⟨x⟩ : ResCarrier (F.obj M))
        have h4 := ConcreteCategory.congr_hom
          (Scheme.Modules.toOpen_fromTildeΓ_app (R := CommRingCat.of R) M.mod ⊤) x.val
        have h5 := ConcreteCategory.congr_hom (M.mod.presheaf.map_id (op ⊤)) x.val
        exact h2.trans (((congrArg ((Scheme.Modules.fromTildeΓ (R := CommRingCat.of R) M.mod).app ⊤)
          h3).trans (h4.trans h5)).symm)) }

/-! ### Section 8: Global 3-basis of `CurveRing c`, matrix isomorphism, and disproof -/

private noncomputable def laurFrob3 : Laur.{u} →+* Laur.{u} where
  toFun p := AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun a : BaseK.{u} => a ^ 3) (by simp) p.coeff)
  map_one' := by
    apply LaurentPolynomial.ext; intro n
    change ((1 : Laur.{u}).coeff n) ^ 3 = (1 : Laur.{u}).coeff n
    have h1 : (1 : Laur.{u}) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by simp
    rw [h1, coeff_CT]; by_cases h : (0 : ℤ) = n <;> simp [h]
  map_mul' p q := by
    apply LaurentPolynomial.ext; intro k
    change ((p * q).coeff k) ^ 3 = _
    rw [coeff_mul_laur, coeff_mul_laur]
    have hsum3 : ∀ (s : Finset ℤ) (g : ℤ → BaseK.{u}),
        (∑ x ∈ s, g x) ^ 3 = ∑ x ∈ s, (g x) ^ 3 := fun s g => by
      simpa only [pow_one] using frob_sum s g 1
    rw [hsum3]
    simp_rw [hsum3]
    have hsup : ∀ r : Laur.{u},
        (Finsupp.mapRange (fun a : BaseK.{u} => a ^ 3) (by simp) r.coeff).support =
          r.coeff.support := fun r => by
      ext m; simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq,
        pow_eq_zero_iff (show 3 ≠ 0 by omega)]
    rw [hsup p, hsup q]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a + b = k <;> simp [h, mul_pow]
  map_zero' := by apply LaurentPolynomial.ext; intro n; simp
  map_add' p q := by
    apply LaurentPolynomial.ext; intro n
    change (p.coeff n + q.coeff n) ^ 3 = (p.coeff n) ^ 3 + (q.coeff n) ^ 3
    exact add_pow_three_R _ _

private noncomputable def laurScale3 : Laur.{u} →+* Laur.{u} :=
  AddMonoidAlgebra.mapDomainRingHom BaseK.{u}
    { toFun := fun n : ℤ => 3 * n
      map_zero' := mul_zero 3
      map_add' := mul_add 3 }

private lemma laurScale3_C (a : BaseK.{u}) :
    laurScale3 (LaurentPolynomial.C a) = LaurentPolynomial.C a := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single 0 a) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  exact congrArg (fun k : ℤ => AddMonoidAlgebra.single k a) (mul_zero 3)

private lemma laurScale3_T (m : ℤ) :
    laurScale3 (LaurentPolynomial.T m : Laur.{u}) = LaurentPolynomial.T (3 * m) := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]; rfl

private lemma laurScale3_coeff_mul (p : Laur.{u}) (m : ℤ) :
    (laurScale3 p).coeff (3 * m) = p.coeff m := by
  have hinj : Function.Injective (fun n : ℤ => (3 : ℤ) * n) :=
    fun a b (h : (3 : ℤ) * a = 3 * b) => by omega
  exact Finsupp.mapDomain_apply hinj p.coeff m

private lemma laurScale3_coeff_off (p : Laur.{u}) {k : ℤ} (hk : k % 3 ≠ 0) :
    (laurScale3 p).coeff k = 0 := by
  change (Finsupp.mapDomain (fun n : ℤ => (3 : ℤ) * n) p.coeff) k = 0
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨m, hm⟩; change (3 : ℤ) * m = k at hm; omega

private lemma laur_pow_three (p : Laur.{u}) : p ^ 3 = laurScale3 (laurFrob3 p) := by
  refine Finsupp.induction_linear p.coeff (motive := fun f =>
    (AddMonoidAlgebra.ofCoeff f) ^ 3 = laurScale3 (laurFrob3 (AddMonoidAlgebra.ofCoeff f)))
    ?_ ?_ ?_
  · simp
  · intro f g hf hg
    have hadd : AddMonoidAlgebra.ofCoeff (f + g) =
        AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g := rfl
    rw [hadd, add_pow_three_R, map_add, map_add, hf, hg]
  · intro m a
    have hsg : AddMonoidAlgebra.ofCoeff (Finsupp.single m a) =
        LaurentPolynomial.C a * LaurentPolynomial.T m :=
      LaurentPolynomial.single_eq_C_mul_T a m
    have hlf : laurFrob3 (LaurentPolynomial.C a * LaurentPolynomial.T m) =
        LaurentPolynomial.C (a ^ 3) * LaurentPolynomial.T m := by
      apply LaurentPolynomial.ext; intro n
      change ((LaurentPolynomial.C a * LaurentPolynomial.T m).coeff n) ^ 3 = _
      rw [coeff_CT, coeff_CT]; by_cases h : m = n <;> simp [h]
    rw [hsg, hlf, mul_pow, ← map_pow, LaurentPolynomial.T_pow, map_mul, laurScale3_C,
      laurScale3_T]; rfl

private lemma laur_cube_decomp (p : Laur.{u}) :
    ∃ p0 p1 p2 : Laur.{u},
      p = laurFrob3 p0 + LaurentPolynomial.C tK.{u} * laurFrob3 p1 +
        LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 p2 := by
  choose c0 c1 c2 hc using baseK_cube_decomp.{u}
  have hz : ∀ m : ℤ, p.coeff m = 0 → c0 (p.coeff m) = 0 ∧ c1 (p.coeff m) = 0 ∧
      c2 (p.coeff m) = 0 := fun m hm =>
    baseK_cube_unique (by exact (hc (p.coeff m)).symm.trans hm)
  let p0 : Laur.{u} := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset p.coeff.support (fun m => c0 (p.coeff m))
      (fun m hm => Finsupp.mem_support_iff.mpr fun h => hm (hz m h).1))
  let p1 : Laur.{u} := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset p.coeff.support (fun m => c1 (p.coeff m))
      (fun m hm => Finsupp.mem_support_iff.mpr fun h => hm (hz m h).2.1))
  let p2 : Laur.{u} := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset p.coeff.support (fun m => c2 (p.coeff m))
      (fun m hm => Finsupp.mem_support_iff.mpr fun h => hm (hz m h).2.2))
  refine ⟨p0, p1, p2, LaurentPolynomial.ext fun m => ?_⟩
  have hcm : ∀ (a : BaseK.{u}) (q : Laur.{u}),
      (LaurentPolynomial.C a * q).coeff m = a * q.coeff m := fun a q => by
    change (AddMonoidAlgebra.single 0 a * q).coeff m = a * q.coeff m
    rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hcm]
  change p.coeff m = (c0 (p.coeff m)) ^ 3 + tK.{u} * (c1 (p.coeff m)) ^ 3 +
    tK.{u} ^ 2 * (c2 (p.coeff m)) ^ 3
  linear_combination hc (p.coeff m)

private lemma laur_cube_unique {p0 p1 p2 : Laur.{u}}
    (h : laurFrob3 p0 + LaurentPolynomial.C tK.{u} * laurFrob3 p1 +
      LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 p2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  have hcm : ∀ (m : ℤ) (a : BaseK.{u}) (q : Laur.{u}),
      (LaurentPolynomial.C a * q).coeff m = a * q.coeff m := fun m a q => by
    change (AddMonoidAlgebra.single 0 a * q).coeff m = a * q.coeff m
    rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
  have hall : ∀ m : ℤ, p0.coeff m = 0 ∧ p1.coeff m = 0 ∧ p2.coeff m = 0 := fun m => by
    have hm := congrArg (fun q : Laur.{u} => q.coeff m) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hcm,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
    exact baseK_cube_unique (by
      change (p0.coeff m) ^ 3 + tK.{u} * (p1.coeff m) ^ 3 +
        tK.{u} ^ 2 * (p2.coeff m) ^ 3 = 0 at hm
      linear_combination hm)
  exact ⟨LaurentPolynomial.ext fun m => (hall m).1,
    LaurentPolynomial.ext fun m => (hall m).2.1,
    LaurentPolynomial.ext fun m => (hall m).2.2⟩

private noncomputable def relFrob (c : BaseK.{u}) :
    CurveRing.{u} (c ^ 3) →+* CurveRing.{u} c where
  toFun b := ⟨laurScale3 b.fst, laurScale3 b.snd * rhsLaur c⟩
  map_one' := CurveRing.ext
    (by change laurScale3 (LaurentPolynomial.C 1) = 1; rw [laurScale3_C, map_one])
    (by change laurScale3 0 * rhsLaur c = 0; rw [map_zero, zero_mul])
  map_mul' b₁ b₂ := by
    have hrhs : laurScale3 (rhsLaur (c ^ 3)) = (rhsLaur c) ^ 3 := by
      simp only [rhsLaur, map_sub, laurScale3_T, laurScale3_C, sub_pow_three_R,
        LaurentPolynomial.T_pow, ← map_pow]
      norm_num
    refine CurveRing.ext ?_ ?_
    · change laurScale3 (b₁.fst * b₂.fst + b₁.snd * b₂.snd * rhsLaur (c ^ 3)) =
        laurScale3 b₁.fst * laurScale3 b₂.fst +
          (laurScale3 b₁.snd * rhsLaur c) * (laurScale3 b₂.snd * rhsLaur c) * rhsLaur c
      rw [map_add, map_mul, map_mul, map_mul, hrhs]; ring
    · change laurScale3 (b₁.fst * b₂.snd + b₁.snd * b₂.fst) * rhsLaur c =
        laurScale3 b₁.fst * (laurScale3 b₂.snd * rhsLaur c) +
          (laurScale3 b₁.snd * rhsLaur c) * laurScale3 b₂.fst
      rw [map_add, map_mul, map_mul]; ring
  map_zero' := CurveRing.ext (map_zero _)
    (by change laurScale3 0 * rhsLaur c = 0; rw [map_zero, zero_mul])
  map_add' b₁ b₂ := CurveRing.ext (map_add _ _ _)
    (by change laurScale3 (b₁.snd + b₂.snd) * rhsLaur c =
          laurScale3 b₁.snd * rhsLaur c + laurScale3 b₂.snd * rhsLaur c
        rw [map_add, add_mul])

private lemma relFrob_yCR (c : BaseK.{u}) :
    relFrob c (yCR (c ^ 3)) = (yCR c) ^ 3 := by
  have hy3 : (yCR c) ^ 3 = ⟨0, rhsLaur c⟩ := by
    rw [pow_succ, yCR_sq]
    have h : (xCR c) ^ 3 - (xCR c) ^ 2 - ofK c c = ofLaur c (rhsLaur c) := by
      simp only [xCR, ofK, RingHom.comp_apply, ← map_pow, LaurentPolynomial.T_pow, mul_one,
        ← map_sub, rhsLaur]; rfl
    rw [h]
    exact CurveRing.ext (by change rhsLaur c * 0 + 0 * 1 * rhsLaur c = 0; ring)
      (by change rhsLaur c * 1 + 0 * 0 = rhsLaur c; ring)
  rw [hy3]
  refine CurveRing.ext (map_zero _) ?_
  change laurScale3 (LaurentPolynomial.C 1) * rhsLaur c = rhsLaur c
  rw [laurScale3_C, map_one, one_mul]

private lemma relFrob_ofLaur (c : BaseK.{u}) (p : Laur.{u}) :
    relFrob c (ofLaur (c ^ 3) p) = ofLaur c (laurScale3 p) :=
  CurveRing.ext rfl (by change laurScale3 0 * rhsLaur c = 0; rw [map_zero, zero_mul])

private lemma relFrob_xCR (c : BaseK.{u}) (m : ℤ) :
    relFrob c (ofLaur (c ^ 3) (LaurentPolynomial.T m)) =
      ofLaur c (LaurentPolynomial.T (3 * m)) := by
  rw [relFrob_ofLaur, laurScale3_T]

private lemma relFrob_ofK (c a : BaseK.{u}) :
    relFrob c (ofK (c ^ 3) a) = ofK c a := by
  change relFrob c (ofLaur (c ^ 3) (LaurentPolynomial.C a)) = ofLaur c (LaurentPolynomial.C a)
  rw [relFrob_ofLaur, laurScale3_C]

private lemma cr_cube_eq_relFrob (c : BaseK.{u}) (z : CurveRing.{u} c) :
    z ^ 3 = relFrob c ⟨laurFrob3 z.fst, laurFrob3 z.snd⟩ := by
  have heq : z = ofLaur c z.fst + ofLaur c z.snd * yCR c := cr_decomp z
  calc z ^ 3
      = (ofLaur c z.fst) ^ 3 + (ofLaur c z.snd) ^ 3 * (yCR c) ^ 3 := by
          conv_lhs => rw [heq]
          rw [add_pow_three_R, mul_pow]
    _ = relFrob c (ofLaur (c ^ 3) (laurFrob3 z.fst) +
          ofLaur (c ^ 3) (laurFrob3 z.snd) * yCR (c ^ 3)) := by
          rw [← map_pow, ← map_pow, laur_pow_three, laur_pow_three, ← relFrob_ofLaur,
            ← relFrob_ofLaur, ← relFrob_yCR, ← map_mul, ← map_add]
    _ = relFrob c ⟨laurFrob3 z.fst, laurFrob3 z.snd⟩ :=
          congrArg (relFrob c) (cr_decomp ⟨laurFrob3 z.fst, laurFrob3 z.snd⟩).symm

private lemma laur_relFrob_unique (c : BaseK.{u}) {p0 p2 q1 : Laur.{u}}
    (h : laurScale3 p0 + laurScale3 p2 * rhsLaur c + laurScale3 q1 * (rhsLaur c) ^ 2 = 0) :
    p0 = 0 ∧ p2 = 0 ∧ q1 = 0 := by
  -- Expand rhsLaur c = (T 3 - C c) - T 2 and (rhsLaur c)^2 = (T 3 - C c)^2 + T 4 + (T 3 - C c) T 2
  let s : Laur.{u} := LaurentPolynomial.T 3 - LaurentPolynomial.C c
  have hs : s = laurScale3 (LaurentPolynomial.T 1 - LaurentPolynomial.C c) := by
    simp [s, map_sub, laurScale3_T, laurScale3_C]
  have hr1 : rhsLaur c = s - LaurentPolynomial.T 2 := by
    dsimp [rhsLaur, s]; ring
  have hr2 : (rhsLaur c) ^ 2 =
      s ^ 2 + laurScale3 (LaurentPolynomial.T 1) * LaurentPolynomial.T 1 +
        s * LaurentPolynomial.T 2 := by
    rw [hr1, laurScale3_T, mul_one,
      show LaurentPolynomial.T (3 : ℤ) * LaurentPolynomial.T 1 = (LaurentPolynomial.T 2) ^ 2 by
        rw [← LaurentPolynomial.T_add, LaurentPolynomial.T_pow]; norm_num]
    have h3 : (3 : Laur.{u}) = 0 := CharP.cast_eq_zero Laur.{u} 3
    calc (s - LaurentPolynomial.T 2) ^ 2
        = s ^ 2 + (LaurentPolynomial.T 2) ^ 2 + s * LaurentPolynomial.T 2 -
            (3 : Laur.{u}) * (s * LaurentPolynomial.T 2) := by ring
      _ = _ := by rw [h3, zero_mul, sub_zero]
  let s0 : Laur.{u} := LaurentPolynomial.T 1 - LaurentPolynomial.C c
  let a0 : Laur.{u} := p0 + p2 * s0 + q1 * s0 ^ 2
  let a1 : Laur.{u} := q1 * LaurentPolynomial.T 1
  let a2 : Laur.{u} := q1 * s0 - p2
  have hcomb : laurScale3 a0 + laurScale3 a1 * LaurentPolynomial.T 1 +
      laurScale3 a2 * LaurentPolynomial.T 2 = 0 := by
    have h' : laurScale3 a0 + laurScale3 a1 * LaurentPolynomial.T 1 +
        laurScale3 a2 * LaurentPolynomial.T 2 =
        laurScale3 p0 + laurScale3 p2 * rhsLaur c + laurScale3 q1 * (rhsLaur c) ^ 2 := by
      dsimp only [a0, a1, a2]
      rw [hr2, hr1, hs]
      change laurScale3 (p0 + p2 * s0 + q1 * s0 ^ 2) +
          laurScale3 (q1 * LaurentPolynomial.T 1) * LaurentPolynomial.T 1 +
          laurScale3 (q1 * s0 - p2) * LaurentPolynomial.T 2 =
        laurScale3 p0 + laurScale3 p2 * (laurScale3 s0 - LaurentPolynomial.T 2) +
          laurScale3 q1 * (laurScale3 s0 ^ 2 +
            laurScale3 (LaurentPolynomial.T 1) * LaurentPolynomial.T 1 +
            laurScale3 s0 * LaurentPolynomial.T 2)
      simp only [map_add, map_sub, map_mul, map_pow]; ring
    rw [h', h]
  have hmulT : ∀ (q : Laur.{u}) (d k : ℤ),
      (q * LaurentPolynomial.T d).coeff k = q.coeff (k - d) := fun q d k => by
    change (q * AddMonoidAlgebra.single d 1).coeff k = q.coeff (k - d)
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]
  have ha1 : a1 = 0 := LaurentPolynomial.ext fun m => by
    have hc := congrArg (fun q : Laur.{u} => q.coeff (3 * m + 1)) hcomb
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hmulT,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      show 3 * m + 1 - 1 = 3 * m by omega, show 3 * m + 1 - 2 = 3 * m - 1 by omega] at hc
    rw [laurScale3_coeff_off a0 (by omega), laurScale3_coeff_mul a1 m,
      laurScale3_coeff_off a2 (by omega)] at hc
    simpa using hc
  have hq1 : q1 = 0 := by
    have h0 := congrArg (· * LaurentPolynomial.T (-1)) ha1
    dsimp only [a1] at h0
    rwa [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one] at h0
  have ha2 : a2 = 0 := LaurentPolynomial.ext fun m => by
    have hc := congrArg (fun q : Laur.{u} => q.coeff (3 * m + 2)) hcomb
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hmulT,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      show 3 * m + 2 - 1 = 3 * m + 1 by omega, show 3 * m + 2 - 2 = 3 * m by omega] at hc
    rw [laurScale3_coeff_off a0 (by omega), laurScale3_coeff_off a1 (by omega),
      laurScale3_coeff_mul a2 m] at hc
    simpa using hc
  have hp2 : p2 = 0 := by
    dsimp [a2] at ha2; rw [hq1, zero_mul, zero_sub, neg_eq_zero] at ha2; exact ha2
  have ha0 : a0 = 0 := LaurentPolynomial.ext fun m => by
    have hc := congrArg (fun q : Laur.{u} => q.coeff (3 * m)) hcomb
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hmulT,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    rw [laurScale3_coeff_mul a0 m, laurScale3_coeff_off a1 (by omega),
      laurScale3_coeff_off a2 (by omega)] at hc
    simpa using hc
  have hp0 : p0 = 0 := by dsimp [a0] at ha0; simpa [hp2, hq1] using ha0
  exact ⟨hp0, hp2, hq1⟩

private lemma relFrob_basis (c : BaseK.{u}) (z : CurveRing.{u} c) :
    ∃! b : Fin 3 → CurveRing.{u} (c ^ 3),
      z = ∑ j : Fin 3, relFrob c (b j) * (yCR c) ^ j.1 := by
  have hex : ∀ a : CurveRing.{u} c, ∃ b : Fin 3 → CurveRing.{u} (c ^ 3),
      a = relFrob c (b 0) + relFrob c (b 1) * yCR c + relFrob c (b 2) * (yCR c) ^ 2 := by
    let S : Subring (CurveRing.{u} c) :=
      { carrier := { a | ∃ b0 b1 b2 : CurveRing.{u} (c ^ 3),
          a = relFrob c b0 + relFrob c b1 * yCR c + relFrob c b2 * (yCR c) ^ 2 }
        one_mem' := ⟨1, 0, 0, by simp⟩
        zero_mem' := ⟨0, 0, 0, by simp⟩
        add_mem' := fun ⟨a0, a1, a2, ha⟩ ⟨b0, b1, b2, hb⟩ =>
          ⟨a0 + b0, a1 + b1, a2 + b2, by rw [ha, hb]; simp only [map_add]; ring⟩
        neg_mem' := fun ⟨a0, a1, a2, ha⟩ =>
          ⟨-a0, -a1, -a2, by rw [ha]; simp only [map_neg]; ring⟩
        mul_mem' := fun ⟨a0, a1, a2, ha⟩ ⟨b0, b1, b2, hb⟩ =>
          ⟨a0 * b0 + (a1 * b2 + a2 * b1) * yCR (c ^ 3),
            a0 * b1 + a1 * b0 + a2 * b2 * yCR (c ^ 3),
            a0 * b2 + a1 * b1 + a2 * b0, by
              rw [ha, hb]
              simp only [map_add, map_mul, relFrob_yCR]; ring⟩ }
    have hyS : yCR c ∈ S := ⟨0, 1, 0, by simp⟩
    have hrfS : ∀ b, relFrob c b ∈ S := fun b => ⟨b, 0, 0, by simp⟩
    have hxS : xCR c ∈ S := by
      let u1 : CurveRing.{u} (c ^ 3) := xCR (c ^ 3)
      let ui : CurveRing.{u} (c ^ 3) := xInvCR (c ^ 3)
      let sc : CurveRing.{u} c := relFrob c u1 - relFrob c (ofK (c ^ 3) c)
      have hx2 : (xCR c) ^ 2 = sc - (yCR c) ^ 2 := by
        have h1 : relFrob c u1 = (xCR c) ^ 3 := by
          dsimp [u1, xCR]
          rw [relFrob_xCR, mul_one, ← map_pow, LaurentPolynomial.T_pow, mul_one]; rfl
        dsimp [sc]; rw [yCR_sq, relFrob_ofK, h1]; ring
      have hx4 : (xCR c) ^ 4 =
          relFrob c ((u1 - ofK (c ^ 3) c) ^ 2) + relFrob c (yCR (c ^ 3)) * yCR c +
            relFrob c (u1 - ofK (c ^ 3) c) * (yCR c) ^ 2 := by
        have h3 : (3 : CurveRing.{u} c) = 0 := CharP.cast_eq_zero _ 3
        rw [show (xCR c) ^ 4 = ((xCR c) ^ 2) ^ 2 by ring, hx2, relFrob_yCR, map_pow, map_sub]
        dsimp [sc]
        calc (relFrob c u1 - relFrob c (ofK (c ^ 3) c) - (yCR c) ^ 2) ^ 2
            = (relFrob c u1 - relFrob c (ofK (c ^ 3) c)) ^ 2 + (yCR c) ^ 3 * yCR c +
                (relFrob c u1 - relFrob c (ofK (c ^ 3) c)) * (yCR c) ^ 2 -
                (3 : CurveRing.{u} c) *
                  ((relFrob c u1 - relFrob c (ofK (c ^ 3) c)) * (yCR c) ^ 2) := by ring
          _ = _ := by rw [h3, zero_mul, sub_zero]
      have hui : relFrob c ui * (xCR c) ^ 4 = xCR c := by
        have h1 : relFrob c ui = (xInvCR c) ^ 3 := by
          dsimp [ui, xInvCR]
          rw [relFrob_xCR, ← map_pow, LaurentPolynomial.T_pow]; rfl
        rw [h1]
        calc (xInvCR c) ^ 3 * (xCR c) ^ 4 = (xCR c * xInvCR c) ^ 3 * xCR c := by ring
          _ = xCR c := by rw [xCR_mul_xInvCR, one_pow, one_mul]
      rw [← hui, hx4]
      exact S.mul_mem (hrfS ui) ⟨(u1 - ofK (c ^ 3) c) ^ 2, yCR (c ^ 3), u1 - ofK (c ^ 3) c, rfl⟩
    have hxiS : xInvCR c ∈ S := by
      have : xInvCR c = relFrob c (xInvCR (c ^ 3)) * (xCR c) ^ 2 := by
        have h1 : relFrob c (xInvCR (c ^ 3)) = (xInvCR c) ^ 3 := by
          dsimp [xInvCR]; rw [relFrob_xCR, ← map_pow, LaurentPolynomial.T_pow]; rfl
        rw [h1]; symm
        calc (xInvCR c) ^ 3 * (xCR c) ^ 2 = (xCR c * xInvCR c) ^ 2 * xInvCR c := by ring
          _ = xInvCR c := by rw [xCR_mul_xInvCR, one_pow, one_mul]
      rw [this]; exact S.mul_mem (hrfS _) (S.pow_mem hxS 2)
    have hLaurS : ∀ p : Laur.{u}, ofLaur c p ∈ S := fun p => by
      refine Finsupp.induction_linear p.coeff
        (motive := fun f => ofLaur c (AddMonoidAlgebra.ofCoeff f) ∈ S) S.zero_mem
        (fun f g hf hg => by
          have he : AddMonoidAlgebra.ofCoeff (f + g) =
              AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g := rfl
          rw [he, map_add]; exact S.add_mem hf hg) fun m a => ?_
      have hsg : AddMonoidAlgebra.ofCoeff (Finsupp.single m a) =
          LaurentPolynomial.C a * LaurentPolynomial.T m :=
        LaurentPolynomial.single_eq_C_mul_T a m
      rw [hsg, map_mul,
        show ofLaur c (LaurentPolynomial.C a) = relFrob c (ofK (c ^ 3) a) by
          rw [relFrob_ofK]; rfl]
      refine S.mul_mem (hrfS _) ?_
      cases m with
      | ofNat k =>
        have : ofLaur c (LaurentPolynomial.T (Int.ofNat k)) = (xCR c) ^ k := by
          dsimp [xCR]; rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
        rw [this]; exact S.pow_mem hxS k
      | negSucc k =>
        have : ofLaur c (LaurentPolynomial.T (Int.negSucc k)) = (xInvCR c) ^ (k + 1) := by
          dsimp [xInvCR]; rw [← map_pow, LaurentPolynomial.T_pow]
          congr 2; change Int.negSucc k = -((k : ℤ) + 1) * 1; omega
        rw [this]; exact S.pow_mem hxiS (k + 1)
    intro a
    obtain ⟨b0, b1, b2, hb⟩ :=
      (cr_decomp a ▸ S.add_mem (hLaurS a.fst) (S.mul_mem (hLaurS a.snd) hyS) : a ∈ S)
    exact ⟨![b0, b1, b2], hb⟩
  have huni : ∀ b : Fin 3 → CurveRing.{u} (c ^ 3),
      (∑ j : Fin 3, relFrob c (b j) * (yCR c) ^ j.1) = 0 → b = 0 := by
    intro b hb
    rw [Fin.sum_univ_three] at hb
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at hb
    have hy2 : (yCR c) ^ 2 = ⟨rhsLaur c, 0⟩ := by
      rw [yCR_sq]
      simp only [xCR, ofK, RingHom.comp_apply, ← map_pow, LaurentPolynomial.T_pow, mul_one,
        ← map_sub]; rfl
    rw [hy2] at hb
    have hfst : laurScale3 (b 0).fst + laurScale3 (b 2).fst * rhsLaur c +
        laurScale3 (b 1).snd * (rhsLaur c) ^ 2 = 0 := by
      have := congrArg CurveRing.fst hb
      change laurScale3 (b 0).fst +
          (laurScale3 (b 1).fst * 0 + (laurScale3 (b 1).snd * rhsLaur c) * 1 * rhsLaur c) +
          (laurScale3 (b 2).fst * rhsLaur c + (laurScale3 (b 2).snd * rhsLaur c) * 0 * rhsLaur c) =
        0 at this
      linear_combination this
    have hsnd : laurScale3 (b 1).fst + laurScale3 (b 0).snd * rhsLaur c +
        laurScale3 (b 2).snd * (rhsLaur c) ^ 2 = 0 := by
      have := congrArg CurveRing.snd hb
      change laurScale3 (b 0).snd * rhsLaur c +
          (laurScale3 (b 1).fst * 1 + (laurScale3 (b 1).snd * rhsLaur c) * 0) +
          (laurScale3 (b 2).fst * 0 + (laurScale3 (b 2).snd * rhsLaur c) * rhsLaur c) =
        0 at this
      linear_combination this
    obtain ⟨h0f, h2f, h1s⟩ := laur_relFrob_unique c hfst
    obtain ⟨h1f, h0s, h2s⟩ := laur_relFrob_unique c hsnd
    funext j; fin_cases j
    · exact CurveRing.ext h0f h0s
    · exact CurveRing.ext h1f h1s
    · exact CurveRing.ext h2f h2s
  obtain ⟨b, hb⟩ := hex z
  refine ⟨b, ?_, fun b' hb' => ?_⟩
  · dsimp only; rw [Fin.sum_univ_three]
    simpa [Fin.val_zero, Fin.val_one, Fin.val_two] using hb
  · have hd : ∑ j : Fin 3, relFrob c ((b' - b) j) * (yCR c) ^ j.1 = 0 := by
      simp_rw [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hb']
      refine sub_eq_zero.mpr ?_
      rw [Fin.sum_univ_three]
      simpa [Fin.val_zero, Fin.val_one, Fin.val_two] using hb
    exact sub_eq_zero.mp (huni (b' - b) hd)

private lemma hasThreeBasis_curveRing (c : BaseK.{u}) :
    HasThreeBasis (CurveRing.{u} c) (ofK c tK.{u}) (yCR c) := by
  have hcr_cube : ∀ b : CurveRing.{u} (c ^ 3),
      ∃! a : Fin 3 → CurveRing.{u} c,
        relFrob c b = ∑ i : Fin 3, (a i) ^ 3 * (ofK c tK.{u}) ^ i.1 := by
    intro b
    obtain ⟨f0, f1, f2, hf⟩ := laur_cube_decomp b.fst
    obtain ⟨s0, s1, s2, hs⟩ := laur_cube_decomp b.snd
    let a : Fin 3 → CurveRing.{u} c := ![⟨f0, s0⟩, ⟨f1, s1⟩, ⟨f2, s2⟩]
    have hterm : ∀ (d : Fin 3 → CurveRing.{u} c),
        (∑ i : Fin 3, (d i) ^ 3 * (ofK c tK.{u}) ^ i.1) =
          relFrob c ⟨laurFrob3 (d 0).fst + LaurentPolynomial.C tK.{u} * laurFrob3 (d 1).fst +
              LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (d 2).fst,
            laurFrob3 (d 0).snd + LaurentPolynomial.C tK.{u} * laurFrob3 (d 1).snd +
              LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (d 2).snd⟩ := fun d => by
      have ht1 : ofK c tK.{u} = relFrob c (ofK (c ^ 3) tK.{u}) := (relFrob_ofK c tK.{u}).symm
      have ht2 : (ofK c tK.{u}) ^ 2 = relFrob c (ofK (c ^ 3) (tK.{u} ^ 2)) := by
        rw [← map_pow, relFrob_ofK]
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
      rw [cr_cube_eq_relFrob, cr_cube_eq_relFrob, cr_cube_eq_relFrob, ht2, ht1,
        ← map_mul, ← map_mul, ← map_add, ← map_add]
      refine congrArg (relFrob c) (CurveRing.ext ?_ ?_)
      · change laurFrob3 (d 0).fst + (laurFrob3 (d 1).fst * LaurentPolynomial.C tK.{u} +
            laurFrob3 (d 1).snd * 0 * _) +
          (laurFrob3 (d 2).fst * LaurentPolynomial.C (tK.{u} ^ 2) +
            laurFrob3 (d 2).snd * 0 * _) = _; ring
      · change laurFrob3 (d 0).snd + (laurFrob3 (d 1).fst * 0 +
            laurFrob3 (d 1).snd * LaurentPolynomial.C tK.{u}) +
          (laurFrob3 (d 2).fst * 0 +
            laurFrob3 (d 2).snd * LaurentPolynomial.C (tK.{u} ^ 2)) = _; ring
    have hrf_inj : Function.Injective (relFrob c) := fun x y hxy => by
      have h0 : (0 : CurveRing.{u} c) =
          ∑ j : Fin 3, relFrob c (![x - y, 0, 0] j) * (yCR c) ^ j.1 := by
        simp [Fin.sum_univ_three, map_sub, hxy]
      have hz : (0 : CurveRing.{u} c) =
          ∑ j : Fin 3, relFrob c ((0 : Fin 3 → CurveRing.{u} (c ^ 3)) j) * (yCR c) ^ j.1 := by
        simp
      have := congrFun ((relFrob_basis c 0).unique h0 hz) 0
      exact sub_eq_zero.mp this
    refine ⟨a, ?_, fun a' ha' => ?_⟩
    · dsimp only; rw [hterm a]; exact congrArg (relFrob c) (CurveRing.ext hf hs)
    · dsimp only at ha'; rw [hterm a'] at ha'
      have heq := hrf_inj ha'.symm
      obtain ⟨ef0, ef1, ef2⟩ := laur_cube_unique
        (p0 := (a' 0).fst - f0) (p1 := (a' 1).fst - f1) (p2 := (a' 2).fst - f2) (by
          have h1 : laurFrob3 (a' 0).fst + LaurentPolynomial.C tK.{u} * laurFrob3 (a' 1).fst +
              LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (a' 2).fst = b.fst :=
            congrArg CurveRing.fst heq
          rw [hf] at h1; simp only [map_sub, mul_sub]; linear_combination h1)
      obtain ⟨es0, es1, es2⟩ := laur_cube_unique
        (p0 := (a' 0).snd - s0) (p1 := (a' 1).snd - s1) (p2 := (a' 2).snd - s2) (by
          have h1 : laurFrob3 (a' 0).snd + LaurentPolynomial.C tK.{u} * laurFrob3 (a' 1).snd +
              LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (a' 2).snd = b.snd :=
            congrArg CurveRing.snd heq
          rw [hs] at h1; simp only [map_sub, mul_sub]; linear_combination h1)
      funext i; fin_cases i
      · exact CurveRing.ext (sub_eq_zero.mp ef0) (sub_eq_zero.mp es0)
      · exact CurveRing.ext (sub_eq_zero.mp ef1) (sub_eq_zero.mp es1)
      · exact CurveRing.ext (sub_eq_zero.mp ef2) (sub_eq_zero.mp es2)
  intro z
  obtain ⟨b, hb, hbu⟩ := relFrob_basis c z
  let cm : Fin 3 → Fin 3 → CurveRing.{u} c :=
    fun i j => Classical.choose (hcr_cube (b j)) i
  have hcm : ∀ j : Fin 3, relFrob c (b j) =
      ∑ i : Fin 3, (cm i j) ^ 3 * (ofK c tK.{u}) ^ i.1 :=
    fun j => (Classical.choose_spec (hcr_cube (b j))).1
  refine ⟨cm, ?_, fun cm' hcm' => ?_⟩
  · dsimp only
    rw [Finset.sum_comm, hb]
    exact Finset.sum_congr rfl fun j _ => by rw [hcm j, Finset.sum_mul]
  · dsimp only at hcm'
    rw [Finset.sum_comm] at hcm'
    simp_rw [← Finset.sum_mul] at hcm'
    -- Each inner sum ∑ i, (cm' i j)^3 * t^i lies in range (relFrob c)
    have hinner : ∀ j : Fin 3, ∃ bj : CurveRing.{u} (c ^ 3),
        relFrob c bj = ∑ i : Fin 3, (cm' i j) ^ 3 * (ofK c tK.{u}) ^ i.1 := fun j =>
      ⟨⟨laurFrob3 (cm' 0 j).fst + LaurentPolynomial.C tK.{u} * laurFrob3 (cm' 1 j).fst +
          LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (cm' 2 j).fst,
        laurFrob3 (cm' 0 j).snd + LaurentPolynomial.C tK.{u} * laurFrob3 (cm' 1 j).snd +
          LaurentPolynomial.C (tK.{u} ^ 2) * laurFrob3 (cm' 2 j).snd⟩, by
        have ht1 : ofK c tK.{u} = relFrob c (ofK (c ^ 3) tK.{u}) := (relFrob_ofK c tK.{u}).symm
        have ht2 : (ofK c tK.{u}) ^ 2 = relFrob c (ofK (c ^ 3) (tK.{u} ^ 2)) := by
          rw [← map_pow, relFrob_ofK]
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
        rw [cr_cube_eq_relFrob, cr_cube_eq_relFrob, cr_cube_eq_relFrob, ht2, ht1,
          ← map_mul, ← map_mul, ← map_add, ← map_add]
        refine congrArg (relFrob c) (CurveRing.ext ?_ ?_)
        · change _ = laurFrob3 (cm' 0 j).fst +
            (laurFrob3 (cm' 1 j).fst * LaurentPolynomial.C tK.{u} +
              laurFrob3 (cm' 1 j).snd * 0 * _) +
            (laurFrob3 (cm' 2 j).fst * LaurentPolynomial.C (tK.{u} ^ 2) +
              laurFrob3 (cm' 2 j).snd * 0 * _); ring
        · change _ = laurFrob3 (cm' 0 j).snd +
            (laurFrob3 (cm' 1 j).fst * 0 + laurFrob3 (cm' 1 j).snd * LaurentPolynomial.C tK.{u}) +
            (laurFrob3 (cm' 2 j).fst * 0 +
              laurFrob3 (cm' 2 j).snd * LaurentPolynomial.C (tK.{u} ^ 2)); ring⟩
    choose b' hb' using hinner
    simp_rw [← hb'] at hcm'
    have hbb : b' = b := hbu b' hcm'
    funext i j
    have hbj : relFrob c (b j) = ∑ i' : Fin 3, (cm' i' j) ^ 3 * (ofK c tK.{u}) ^ i'.1 := by
      rw [← congrFun hbb j, hb' j]
    exact congrFun ((Classical.choose_spec (hcr_cube (b j))).2 (fun i' => cm' i' j) hbj) i

/-! #### Matrix ring isomorphism `DiffOp RingA ≃+* Matrix (Fin 3) (Fin 3) (DiffOp RingB)` -/

private noncomputable def basisCoordAB (a : RingA.{u}) : Fin 3 → RingB.{u} :=
  Classical.choose (relFrob_basis tK.{u} a)

private noncomputable def basisAssembleAB (v : Fin 3 → RingB.{u}) : RingA.{u} :=
  ∑ j : Fin 3, relFrob tK.{u} (v j) * (yCR tK.{u}) ^ j.1

private lemma basisAB_left_inv (a : RingA.{u}) : basisAssembleAB (basisCoordAB a) = a :=
  (Classical.choose_spec (relFrob_basis tK.{u} a)).1.symm

private lemma basisAB_right_inv (v : Fin 3 → RingB.{u}) : basisCoordAB (basisAssembleAB v) = v :=
  ((Classical.choose_spec (relFrob_basis tK.{u} (basisAssembleAB v))).2 v rfl).symm

private lemma basisAssembleAB_add (v w : Fin 3 → RingB.{u}) :
    basisAssembleAB (v + w) = basisAssembleAB v + basisAssembleAB w := by
  simp only [basisAssembleAB, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma basisAssembleAB_mul (b : RingB.{u}) (v : Fin 3 → RingB.{u}) :
    basisAssembleAB (fun j => b * v j) = relFrob tK.{u} b * basisAssembleAB v := by
  simp only [basisAssembleAB, map_mul, Finset.mul_sum, mul_assoc]

private lemma basisCoordAB_add (a₁ a₂ : RingA.{u}) :
    basisCoordAB (a₁ + a₂) = basisCoordAB a₁ + basisCoordAB a₂ := by
  rw [← basisAB_right_inv (basisCoordAB a₁ + basisCoordAB a₂), basisAssembleAB_add,
    basisAB_left_inv, basisAB_left_inv]

private lemma basisCoordAB_mul (b : RingB.{u}) (a : RingA.{u}) :
    basisCoordAB (relFrob tK.{u} b * a) = fun j => b * basisCoordAB a j := by
  conv_lhs => rw [← basisAB_left_inv a, ← basisAssembleAB_mul, basisAB_right_inv]

private lemma diffOpA_iff_relFrobLinear (P : RingA.{u} →+ RingA.{u}) :
    (∃ n : ℕ, IsDiffOpOfOrder n P) ↔
      ∃ r : ℕ, ∀ (b : RingB.{u}) (a : RingA.{u}),
        P (relFrob tK.{u} (b ^ (3 ^ r)) * a) = relFrob tK.{u} (b ^ (3 ^ r)) * P a := by
  rw [isDiffOp_iff_isFrobLinear (hasThreeBasis_curveRing tK.{u}) P]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun b a => by rw [map_pow]; exact hr (relFrob tK.{u} b) a⟩
  · rintro ⟨r, hr⟩
    refine ⟨r + 1, fun x a => ?_⟩
    have hx : x ^ (3 ^ (r + 1)) =
        relFrob tK.{u} ((⟨laurFrob3 x.fst, laurFrob3 x.snd⟩ : RingB.{u}) ^ (3 ^ r)) := by
      rw [pow_succ', pow_mul, cr_cube_eq_relFrob, map_pow]
    rw [hx]; exact hr _ a

private noncomputable def diffOpRingAEquivMatrix :
    DiffOp RingA.{u} ≃+* Matrix (Fin 3) (Fin 3) (DiffOp RingB.{u}) where
  toFun P i j :=
    let entry : RingB.{u} →+ RingB.{u} :=
      { toFun := fun b => basisCoordAB (P.1 (basisAssembleAB (Pi.single j b))) i
        map_zero' := by
          have h0 : basisAssembleAB (Pi.single j (0 : RingB.{u})) = 0 := by
            simp [basisAssembleAB]
          rw [h0, map_zero]
          have hc0 : basisCoordAB (0 : RingA.{u}) = 0 := by
            rw [← basisAB_right_inv 0]; simp [basisAssembleAB]
          rw [hc0]; rfl
        map_add' := fun b₁ b₂ => by
          rw [Pi.single_add, basisAssembleAB_add, map_add, basisCoordAB_add]; rfl }
    ⟨entry.toIntLinearMap, (isDiffOp_iff_isFrobLinear (hasThreeBasis_curveRing (tK.{u} ^ 3))
      entry).mpr (by
        obtain ⟨r, hr⟩ := (diffOpA_iff_relFrobLinear P.1.toAddMonoidHom).mp P.2
        refine ⟨r, fun x b => ?_⟩
        have hsg : (Pi.single j (x ^ (3 ^ r) * b) : Fin 3 → RingB.{u}) =
            fun l => x ^ (3 ^ r) * (Pi.single j b : Fin 3 → RingB.{u}) l := by
          funext l; by_cases h : l = j <;> simp [h]
        change basisCoordAB (P.1 (basisAssembleAB (Pi.single j (x ^ (3 ^ r) * b)))) i = _
        have hrx : P.1 (relFrob tK.{u} (x ^ (3 ^ r)) * basisAssembleAB (Pi.single j b)) =
            relFrob tK.{u} (x ^ (3 ^ r)) * P.1 (basisAssembleAB (Pi.single j b)) := hr x _
        rw [hsg, basisAssembleAB_mul, hrx, basisCoordAB_mul]; rfl)⟩
  invFun M :=
    let op : RingA.{u} →+ RingA.{u} :=
      { toFun := fun a =>
          basisAssembleAB (fun i => ∑ j : Fin 3, (M i j).1 (basisCoordAB a j))
        map_zero' := by
          have hc0 : basisCoordAB (0 : RingA.{u}) = 0 := by
            rw [← basisAB_right_inv 0]; simp [basisAssembleAB]
          simp [hc0, basisAssembleAB]
        map_add' := fun a₁ a₂ => by
          rw [← basisAssembleAB_add, basisCoordAB_add]
          congr 1; funext i; simp [map_add, Finset.sum_add_distrib] }
    ⟨op.toIntLinearMap, by
      have hop : ∀ (op0 : RingA.{u} →+ RingA.{u}),
          (∀ a, op0 a = basisAssembleAB (fun i => ∑ j : Fin 3, (M i j).1 (basisCoordAB a j))) →
          ∃ n : ℕ, IsDiffOpOfOrder n op0 := fun op0 hop0 =>
        (diffOpA_iff_relFrobLinear op0).mpr (by
          have hex : ∀ p : Fin 3 × Fin 3, ∃ r : ℕ,
              IsFrobLinear r (M p.1 p.2).1.toAddMonoidHom := fun p =>
            (isDiffOp_iff_isFrobLinear (hasThreeBasis_curveRing (tK.{u} ^ 3)) _).mp (M p.1 p.2).2
          choose r hr using hex
          let Rmax : ℕ := Finset.univ.sup r
          refine ⟨Rmax, fun b a => ?_⟩
          rw [hop0, hop0, basisCoordAB_mul, ← basisAssembleAB_mul]
          congr 1; funext i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ =>
            isFrobLinear_mono (Finset.le_sup (f := r) (Finset.mem_univ (i, j))) (hr (i, j)) b _)
      exact hop op fun _ => rfl⟩
  left_inv P := Subtype.ext (LinearMap.ext fun a => by
    have hsum : ∀ v : Fin 3 → RingB.{u}, v = ∑ j : Fin 3, Pi.single j (v j) := fun v => by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    change basisAssembleAB (fun i => ∑ j : Fin 3,
      basisCoordAB (P.1 (basisAssembleAB (Pi.single j (basisCoordAB a j)))) i) = P.1 a
    have hlin : (fun i => ∑ j : Fin 3,
        basisCoordAB (P.1 (basisAssembleAB (Pi.single j (basisCoordAB a j)))) i) =
        basisCoordAB (P.1 (basisAssembleAB (∑ j : Fin 3, Pi.single j (basisCoordAB a j)))) := by
      rw [Fin.sum_univ_three, basisAssembleAB_add, basisAssembleAB_add, map_add, map_add,
        basisCoordAB_add, basisCoordAB_add]
      funext i; simp [Fin.sum_univ_three]
    rw [hlin, ← hsum, basisAB_left_inv, basisAB_left_inv])
  right_inv M := by
    ext i j : 2; apply LinearMap.ext; intro b
    change basisCoordAB (basisAssembleAB (fun i' =>
      ∑ j' : Fin 3, (M i' j').1 (basisCoordAB (basisAssembleAB (Pi.single j b)) j'))) i =
      (M i j).1 b
    rw [basisAB_right_inv, basisAB_right_inv, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  map_mul' P Q := by
    ext i j : 2; apply LinearMap.ext; intro b
    have hsum : ∀ v : Fin 3 → RingB.{u}, v = ∑ k : Fin 3, Pi.single k (v k) := fun v => by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    change basisCoordAB (P.1 (Q.1 (basisAssembleAB (Pi.single j b)))) i =
      ∑ k : Fin 3, basisCoordAB (P.1 (basisAssembleAB
        (Pi.single k (basisCoordAB (Q.1 (basisAssembleAB (Pi.single j b))) k)))) i
    let vq : Fin 3 → RingB.{u} := basisCoordAB (Q.1 (basisAssembleAB (Pi.single j b)))
    have hrew : Q.1 (basisAssembleAB (Pi.single j b)) =
        basisAssembleAB (∑ k : Fin 3, Pi.single k (vq k)) := by
      rw [← hsum vq]; exact (basisAB_left_inv _).symm
    conv_lhs => rw [hrew]
    rw [Fin.sum_univ_three, basisAssembleAB_add, basisAssembleAB_add, map_add, map_add,
      basisCoordAB_add, basisCoordAB_add]
    simp only [Fin.sum_univ_three]; rfl
  map_add' P Q := by
    ext i j : 2; apply LinearMap.ext; intro b
    change basisCoordAB (P.1 _ + Q.1 _) i = _
    rw [basisCoordAB_add]; rfl

private structure EqvMod {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] (_e : D₁ →+* D₂) (M : Type u) where
  val : M

private lemma EqvMod.ext {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] {e : D₁ →+* D₂} {M : Type u}
    {x y : EqvMod e M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instAddCommGroupEqvMod {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] (e : D₁ →+* D₂)
    (M : Type u) [AddCommGroup M] : AddCommGroup (EqvMod e M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc a b c := EqvMod.ext (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := EqvMod.ext (zero_add a.val)
  add_zero a := EqvMod.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := EqvMod.ext (zero_nsmul a.val)
  nsmul_succ n a := EqvMod.ext (succ_nsmul a.val n)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := EqvMod.ext (sub_eq_add_neg a.val b.val)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := EqvMod.ext (zero_zsmul a.val)
  zsmul_succ' n a := EqvMod.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := EqvMod.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := EqvMod.ext (neg_add_cancel a.val)
  add_comm a b := EqvMod.ext (add_comm a.val b.val)

private instance instModuleEqvMod {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] (e : D₁ →+* D₂)
    (M : Type u) [AddCommGroup M] [Module D₂ M] : Module D₁ (EqvMod e M) where
  smul d x := ⟨e d • x.val⟩
  one_smul x := EqvMod.ext (by change e 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul a b x := EqvMod.ext (by change e (a * b) • x.val = _; rw [map_mul, mul_smul]; rfl)
  smul_zero d := EqvMod.ext (smul_zero (e d))
  smul_add d x y := EqvMod.ext (smul_add (e d) x.val y.val)
  add_smul a b x := EqvMod.ext (by change e (a + b) • x.val = _; rw [map_add, add_smul]; rfl)
  zero_smul x := EqvMod.ext (by change e 0 • x.val = 0; rw [map_zero, zero_smul])

private def eqvModFunctor {D₁ D₂ : Type u} [Ring D₁] [Ring D₂] (e : D₁ →+* D₂) :
    ModuleCat.{u} D₂ ⥤ ModuleCat.{u} D₁ where
  obj M := ModuleCat.of D₁ (EqvMod e M)
  map φ := ModuleCat.ofHom
    { toFun := fun x => ⟨φ.hom x.val⟩
      map_add' := fun x y => EqvMod.ext (map_add φ.hom x.val y.val)
      map_smul' := fun d x => EqvMod.ext (map_smul φ.hom (e d) x.val) }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def ringEquivModuleEquiv {D₁ D₂ : Type u} [Ring D₁] [Ring D₂]
    (e : D₁ ≃+* D₂) : ModuleCat.{u} D₁ ≌ ModuleCat.{u} D₂ where
  functor := eqvModFunctor e.symm.toRingHom
  inverse := eqvModFunctor e.toRingHom
  unitIso := NatIso.ofComponents
    (fun M =>
      { hom := ModuleCat.ofHom
          { toFun := fun m => ⟨⟨m⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun d m => EqvMod.ext (EqvMod.ext (by
              change d • m = e.symm (e d) • m; rw [e.symm_apply_apply])) }
        inv := ModuleCat.ofHom
          { toFun := fun m => m.val.val
            map_add' := fun _ _ => rfl
            map_smul' := fun d m => by
              change e.symm (e d) • m.val.val = d • m.val.val; rw [e.symm_apply_apply] }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)
  counitIso := NatIso.ofComponents
    (fun N =>
      { hom := ModuleCat.ofHom
          { toFun := fun n => n.val.val
            map_add' := fun _ _ => rfl
            map_smul' := fun d n => by
              change e (e.symm d) • n.val.val = d • n.val.val; rw [e.apply_symm_apply] }
        inv := ModuleCat.ofHom
          { toFun := fun n => ⟨⟨n⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun d n => EqvMod.ext (EqvMod.ext (by
              change d • n = e (e.symm d) • n; rw [e.apply_symm_apply])) }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)
  functor_unitIso_comp _ := rfl

private lemma isRegularScheme_spec_curveRing {c : BaseK.{u}} (hc : c ≠ 0) :
    IsRegularScheme (Spec (.of (CurveRing.{u} c))) := by
  have _ : IsRegularRing (CurveRing.{u} c) := isRegularRing_curveRing hc
  intro x
  have _ : x.asIdeal.IsPrime := x.isPrime
  have _ : IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization x.asIdeal
  let _ : Algebra (CurveRing.{u} c)
      ((Spec (.of (CurveRing.{u} c))).presheaf.stalk x) :=
    (StructureSheaf.toStalk (CurveRing.{u} c) x).hom.toAlgebra
  have _ : IsLocalization.AtPrime
      ((Spec (.of (CurveRing.{u} c))).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CurveRing.{u} c) x
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv x.asIdeal.primeCompl
      (Localization.AtPrime x.asIdeal)
      ((Spec (.of (CurveRing.{u} c))).presheaf.stalk x)).toRingEquiv

private theorem disproof_univ :
    ¬ (∀ (X Y : Scheme.{u}) [IsNoetherian X] [IsNoetherian Y],
        IsRegularScheme X → IsRegularScheme Y →
        (∃ E : DMod X ≌ DMod Y, E.functor.Additive) →
        Nonempty (X ≅ Y)) := by
  intro hmain
  let X : Scheme.{u} := Spec (.of RingA.{u})
  let Y : Scheme.{u} := Spec (.of RingB.{u})
  have hregX : IsRegularScheme X := isRegularScheme_spec_curveRing tK_ne_zero
  have hregY : IsRegularScheme Y := isRegularScheme_spec_curveRing (pow_ne_zero 3 tK_ne_zero)
  let E₁ := affineDModEquiv (hasThreeBasis_curveRing tK.{u})
  let E₂ := ringEquivModuleEquiv diffOpRingAEquivMatrix.{u}
  let E₃ := moritaMatrixEquiv (DiffOp RingB.{u})
  let E₄ := (affineDModEquiv (hasThreeBasis_curveRing (tK.{u} ^ 3))).symm
  let E : DMod X ≌ DMod Y := E₁.trans (E₂.trans (E₃.trans E₄))
  have hadd : E.functor.Additive := by
    have _ : E₁.functor.Additive := instAdditiveGammaDMod (hasThreeBasis_curveRing tK.{u})
    have _ : E₂.functor.Additive := { map_add := rfl }
    have _ : E₃.functor.Additive := instAdditiveMoritaFunctor (DiffOp RingB.{u})
    have _ : E₄.functor.Additive :=
      Functor.additive_of_preserves_binary_products E₄.functor
    show (E₁.functor ⋙ E₂.functor ⋙ E₃.functor ⋙ E₄.functor).Additive
    exact inferInstance
  obtain ⟨isoXY⟩ := hmain X Y hregX hregY ⟨E, hadd⟩
  have isoBA : CommRingCat.of RingB.{u} ≅ CommRingCat.of RingA.{u} :=
    (Scheme.ΓSpecIso (.of RingB.{u})).symm ≪≫
      Scheme.Γ.mapIso isoXY.op ≪≫
      Scheme.ΓSpecIso (.of RingA.{u})
  exact not_nonempty_ringEquiv_BA ⟨isoBA.commRingCatIsoToRingEquiv⟩

end Sol344143

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344143.main) := Sol344143.disproof_univ
