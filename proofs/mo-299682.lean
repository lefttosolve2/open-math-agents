import OMAStatements.S_mo_299682
import Mathlib

/-!
# Disproof of MO 299682 — Endomorphism sheaves of vector bundles

We refute the question on the smooth projective genus-2 complex hyperelliptic curve
`C2 : y² = (x - 1)(x - 2)(x - 3)(x - 4)(x - 5)(x - 6)` with `E = E' = 𝒪_{ℙ¹} ⊕ 𝒪_{ℙ¹}`
carrying single-point parabolic line filtrations at `w = 1` vs `w = 2`, and rank-2
involution-invariant bundles `F₁ = L₁ ⊕ 𝒪_{C2}`, `F₂ = L₂ ⊕ 𝒪_{C2}` where `L_w = 𝒪(w)`.
Both `End(E) ≃ End(E')` (as `𝒪_{ℙ¹}`-algebras) and `ParEnd(E) ≃ ParEnd(E')` (as
`𝒪_{ℙ¹}`-modules) hold, yet `End(F₁) ≄ End(F₂)` as `𝒪_{C2}`-modules because
`Hom(L₁, L₂) = H⁰(C2, 𝒪(w₂ - w₁)) = 0` and `H⁰(C2, 𝒪(-w₁)) = H⁰(C2, 𝒪(w₂ - w₁)) = 0`,
forcing every global `𝒪_{C2}`-linear map `L₁ → End(F₂)` to vanish.
-/

namespace MO299682Proof

open OMA.S_mo_299682 Polynomial LaurentPolynomial

/-! ### Part 1: Explicit quadratic algebra `QuadAlg` and Laurent coefficient lemmas -/

/-- Explicit model `R × R` of the quadratic extension `R[y] / (y² - p)`. -/
structure QuadAlg (R : Type*) (p : R) where
  a : R
  b : R

lemma QuadAlg.ext {R : Type*} {p : R} {x y : QuadAlg R p}
    (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; subst ha; subst hb; rfl

section QuadAlgInstances

variable {R : Type*} [CommRing R] {p : R}

instance : Zero (QuadAlg R p) := ⟨⟨0, 0⟩⟩
instance : One (QuadAlg R p) := ⟨⟨1, 0⟩⟩
instance : Add (QuadAlg R p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (QuadAlg R p) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (QuadAlg R p) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (QuadAlg R p) :=
  ⟨fun x y => ⟨x.a * y.a + p * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

instance : CommRing (QuadAlg R p) where
  add_assoc _ _ _ := QuadAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := QuadAlg.ext (zero_add _) (zero_add _)
  add_zero _ := QuadAlg.ext (add_zero _) (add_zero _)
  add_comm _ _ := QuadAlg.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := QuadAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := QuadAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z :=
    QuadAlg.ext
      (by
        change (x.a * y.a + p * x.b * y.b) * z.a + p * (x.a * y.b + x.b * y.a) * z.b =
          x.a * (y.a * z.a + p * y.b * z.b) + p * x.b * (y.a * z.b + y.b * z.a)
        ring)
      (by
        change (x.a * y.a + p * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
          x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + p * y.b * z.b)
        ring)
  one_mul x := QuadAlg.ext (by change 1 * x.a + p * 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a = x.b; ring)
  mul_one x := QuadAlg.ext (by change x.a * 1 + p * x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 = x.b; ring)
  left_distrib x y z :=
    QuadAlg.ext
      (by
        change x.a * (y.a + z.a) + p * x.b * (y.b + z.b) =
          (x.a * y.a + p * x.b * y.b) + (x.a * z.a + p * x.b * z.b)
        ring)
      (by
        change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
          (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
        ring)
  right_distrib x y z :=
    QuadAlg.ext
      (by
        change (x.a + y.a) * z.a + p * (x.b + y.b) * z.b =
          (x.a * z.a + p * x.b * z.b) + (y.a * z.a + p * y.b * z.b)
        ring)
      (by
        change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
          (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a)
        ring)
  zero_mul x := QuadAlg.ext (by change 0 * x.a + p * 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a = 0; ring)
  mul_zero x := QuadAlg.ext (by change x.a * 0 + p * x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 = 0; ring)
  mul_comm x y :=
    QuadAlg.ext
      (by change x.a * y.a + p * x.b * y.b = y.a * x.a + p * y.b * x.b; ring)
      (by change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring)

def quadOfHom (R : Type*) [CommRing R] (p : R) : R →+* QuadAlg R p where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := QuadAlg.ext (by change x * y = x * y + p * 0 * 0; ring)
    (by change 0 = x * 0 + 0 * y; ring)
  map_zero' := rfl
  map_add' _ _ := QuadAlg.ext rfl (by change 0 = 0 + 0; ring)

lemma quadRoot_sq (p : R) :
    (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C p)) ^ 2 =
      AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C p) p :=
  sub_eq_zero.mp
    ((congrArg₂ (· - ·)
      (Polynomial.eval₂_X_pow (AdjoinRoot.of _) (AdjoinRoot.root _)).symm
      (Polynomial.eval₂_C (AdjoinRoot.of _) (AdjoinRoot.root _)).symm).trans
      ((Polynomial.eval₂_sub (AdjoinRoot.of _)).symm.trans (AdjoinRoot.eval₂_root _)))

noncomputable def adjoinRootToQuad (p : R) :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) →+* QuadAlg R p :=
  quadLift (quadOfHom R p) ⟨0, 1⟩ (by
    rw [sq]
    exact QuadAlg.ext (by change 0 * 0 + p * 1 * 1 = p; ring)
      (by change 0 * 1 + 1 * 0 = 0; ring))

lemma adjoinRootToQuad_of (p r : R) :
    adjoinRootToQuad p (AdjoinRoot.of _ r) = ⟨r, 0⟩ := by
  unfold adjoinRootToQuad quadLift
  exact AdjoinRoot.lift_of _

lemma adjoinRootToQuad_root (p : R) :
    adjoinRootToQuad p (AdjoinRoot.root _) = ⟨0, 1⟩ := by
  unfold adjoinRootToQuad quadLift
  exact AdjoinRoot.lift_root _

/-- Ring isomorphism `AdjoinRoot (X ^ 2 - C p) ≃+* QuadAlg R p`. -/
noncomputable def adjoinRootEquivQuad (p : R) :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) ≃+* QuadAlg R p :=
  let toF := adjoinRootToQuad p
  let invF : QuadAlg R p →+* AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) :=
    { toFun := fun z => AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _
      map_one' := by simp [show (1 : QuadAlg R p) = ⟨1, 0⟩ from rfl]
      map_zero' := by simp [show (0 : QuadAlg R p) = ⟨0, 0⟩ from rfl]
      map_add' := fun x y => by
        change AdjoinRoot.of _ (x.a + y.a) + AdjoinRoot.of _ (x.b + y.b) * AdjoinRoot.root _ = _
        simp only [map_add]; ring
      map_mul' := fun x y => by
        change AdjoinRoot.of _ (x.a * y.a + p * x.b * y.b) +
            AdjoinRoot.of _ (x.a * y.b + x.b * y.a) * AdjoinRoot.root _ = _
        have hr := quadRoot_sq p
        simp only [map_add, map_mul]
        linear_combination -(AdjoinRoot.of _ x.b * AdjoinRoot.of _ y.b) * hr }
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      have hcomp : invF.comp toF = RingHom.id _ := by
        apply AdjoinRoot.ringHom_ext
        · ext r
          change invF (adjoinRootToQuad p (AdjoinRoot.of _ r)) = AdjoinRoot.of _ r
          rw [adjoinRootToQuad_of]
          change AdjoinRoot.of _ r + AdjoinRoot.of _ 0 * AdjoinRoot.root _ = AdjoinRoot.of _ r
          simp
        · change invF (adjoinRootToQuad p (AdjoinRoot.root _)) = AdjoinRoot.root _
          rw [adjoinRootToQuad_root]
          change AdjoinRoot.of _ (0 : R) + AdjoinRoot.of _ (1 : R) * AdjoinRoot.root _ =
            AdjoinRoot.root _
          simp
      exact DFunLike.congr_fun hcomp x
    right_inv := fun z => by
      change adjoinRootToQuad p (AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _) = z
      rw [map_add, map_mul, adjoinRootToQuad_of, adjoinRootToQuad_of, adjoinRootToQuad_root]
      exact QuadAlg.ext (by change z.a + (z.b * 0 + p * 0 * 1) = z.a; ring)
        (by change 0 + (z.b * 1 + 0 * 0) = z.b; ring)
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

lemma adjoinRootEquivQuad_of (p r : R) :
    adjoinRootEquivQuad p (AdjoinRoot.of _ r) = ⟨r, 0⟩ :=
  adjoinRootToQuad_of p r

lemma adjoinRootEquivQuad_root (p : R) :
    adjoinRootEquivQuad p (AdjoinRoot.root _) = ⟨0, 1⟩ :=
  adjoinRootToQuad_root p

lemma adjoinRootEquivQuad_symm_apply (p : R) (z : QuadAlg R p) :
    (adjoinRootEquivQuad p).symm z =
      AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _ := rfl

lemma quadInvolution_of (p r : R) :
    quadInvolution p (AdjoinRoot.of _ r) = AdjoinRoot.of _ r := by
  unfold quadInvolution quadLift
  exact AdjoinRoot.lift_of _

lemma quadInvolution_root (p : R) :
    quadInvolution p (AdjoinRoot.root _) = -AdjoinRoot.root _ := by
  unfold quadInvolution quadLift
  exact AdjoinRoot.lift_root _

lemma adjoinRootEquivQuad_involution (p : R)
    (x : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) :
    adjoinRootEquivQuad p (quadInvolution p x) =
      ⟨(adjoinRootEquivQuad p x).a, -(adjoinRootEquivQuad p x).b⟩ := by
  set z := adjoinRootEquivQuad p x
  have hx : x = (adjoinRootEquivQuad p).symm z := ((adjoinRootEquivQuad p).symm_apply_apply x).symm
  rw [hx, adjoinRootEquivQuad_symm_apply, map_add, map_mul, quadInvolution_of, quadInvolution_of,
    quadInvolution_root, map_add, map_mul, map_neg, adjoinRootEquivQuad_of, adjoinRootEquivQuad_of,
    adjoinRootEquivQuad_root]
  exact QuadAlg.ext (by change z.a + (z.b * (-0) + p * 0 * (-1)) = z.a; ring)
    (by change 0 + (z.b * (-1) + 0 * (-0)) = -z.b; ring)

end QuadAlgInstances

lemma toLaurentHom_eq_toLaurent (f : Polynomial ℂ) : toLaurentHom f = f.toLaurent := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    unfold toLaurentHom
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    have hpow :
        (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ^ n = LaurentPolynomial.T (n : ℤ) := by
      induction n with
      | zero => simp
      | succ k hk =>
        rw [pow_succ, hk, ← LaurentPolynomial.T_add, Nat.cast_succ]
    rw [hpow]

lemma toLaurentHom_coeff_nat (f : Polynomial ℂ) (k : ℕ) :
    (toLaurentHom f).coeff (k : ℤ) = f.coeff k := by
  rw [toLaurentHom_eq_toLaurent, LaurentPolynomial.coeff_toLaurent]
  change (Finsupp.mapDomain Nat.castEmbedding f.toFinsupp.coeff) (Nat.castEmbedding k) = f.coeff k
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  rfl

lemma toLaurentHom_coeff_neg (f : Polynomial ℂ) {n : ℤ} (hn : n < 0) :
    (toLaurentHom f).coeff n = 0 := by
  rw [toLaurentHom_eq_toLaurent]
  by_contra hne
  have hmem : n ∈ f.toLaurent.coeff.support := Finsupp.mem_support_iff.mpr hne
  rw [LaurentPolynomial.support_coeff_toLaurent] at hmem
  rcases Finset.mem_map.mp hmem with ⟨k, _, rfl⟩
  simp only [Nat.castEmbedding_apply] at hn
  omega

lemma invLaurentHom_coeff_pos (f : Polynomial ℂ) {n : ℤ} (hn : 0 < n) :
    (invLaurentHom f).coeff n = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k c =>
    unfold invLaurentHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    have hpow : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ^ k =
        LaurentPolynomial.T (-(k : ℤ)) := by
      induction k with
      | zero => simp
      | succ m hm =>
        rw [pow_succ, hm, ← LaurentPolynomial.T_add]
        congr 1; omega
    rw [hpow, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (-(k : ℤ)) c) n = 0
    rw [Finsupp.single_eq_of_ne (by omega)]

lemma laurent_coeff_T_mul (m n : ℤ) (f : LaurentPolynomial ℂ) :
    (LaurentPolynomial.T m * f).coeff n = f.coeff (n - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
  | C_mul_T k c =>
    have h1 : LaurentPolynomial.T m * (LaurentPolynomial.C c * LaurentPolynomial.T k) =
        LaurentPolynomial.C c * LaurentPolynomial.T (m + k) := by
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T m) (LaurentPolynomial.C c), mul_assoc,
        ← LaurentPolynomial.T_add]
    rw [h1, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (m + k) c) n = (Finsupp.single k c) (n - m)
    by_cases h : m + k = n
    · have h' : k = n - m := by omega
      rw [h, h', Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have h' : k ≠ n - m := by omega
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h')]

lemma laurent_coeff_C_mul (c : ℂ) (n : ℤ) (f : LaurentPolynomial ℂ) :
    (LaurentPolynomial.C c * f).coeff n = c * f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T k a =>
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single k (c * a)) n = c * (Finsupp.single k a) n
    by_cases h : k = n
    · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

lemma T1_sub_C_ne_zero (w : ℂ) :
    (LaurentPolynomial.T 1 - LaurentPolynomial.C w : LaurentPolynomial ℂ) ≠ 0 := by
  have h : toLaurentHom (Polynomial.X - Polynomial.C w) =
      LaurentPolynomial.T 1 - LaurentPolynomial.C w := by
    unfold toLaurentHom; simp
  intro h0
  rw [← h] at h0
  have hc := congrArg (fun f : LaurentPolynomial ℂ => f.coeff (1 : ℕ)) h0
  rw [toLaurentHom_coeff_nat] at hc
  simp at hc

lemma Tneg1_sub_C_ne_zero (c : ℂ) :
    (LaurentPolynomial.T (-1) - LaurentPolynomial.C c : LaurentPolynomial ℂ) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : LaurentPolynomial ℂ => (LaurentPolynomial.T 1 * f).coeff (0 : ℕ)) h0
  have hl : LaurentPolynomial.T 1 * (LaurentPolynomial.T (-1) - LaurentPolynomial.C c) =
      toLaurentHom (Polynomial.C 1 - Polynomial.C c * Polynomial.X) := by
    unfold toLaurentHom
    simp only [map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [mul_sub, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by ring,
      LaurentPolynomial.T_zero, map_one, mul_comm (LaurentPolynomial.T 1)]
  rw [hl, mul_zero, toLaurentHom_coeff_nat] at h1
  simp at h1

lemma Tneg1_sub_C_inv_eq (w : ℂ) (hw0 : w ≠ 0) :
    (LaurentPolynomial.T (-1) - LaurentPolynomial.C w⁻¹ : LaurentPolynomial ℂ) =
      (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.C w) := by
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  have hcw : (LaurentPolynomial.C w⁻¹ : LaurentPolynomial ℂ) * LaurentPolynomial.C w = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
  linear_combination LaurentPolynomial.C w⁻¹ * hT - LaurentPolynomial.T (-1) * hcw

lemma eq_C_of_toLaurent_eq_invLaurent {p q : Polynomial ℂ}
    (h : toLaurentHom p = invLaurentHom q) : p = Polynomial.C (p.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_C_succ]
    have hc := congrArg (fun f : LaurentPolynomial ℂ => f.coeff ((m + 1 : ℕ) : ℤ)) h
    rw [toLaurentHom_coeff_nat, invLaurentHom_coeff_pos q (by positivity)] at hc
    exact hc

lemma eq_zero_of_toLaurent_eq_Tneg3_invLaurent {p q : Polynomial ℂ}
    (h : toLaurentHom p = LaurentPolynomial.T (-3) * invLaurentHom q) : p = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  have hc := congrArg (fun f : LaurentPolynomial ℂ => f.coeff (k : ℤ)) h
  rw [toLaurentHom_coeff_nat, laurent_coeff_T_mul,
    invLaurentHom_coeff_pos q (by omega)] at hc
  exact hc

lemma eq_zero_of_C_Tneg1_toLaurent_eq_Tneg3_invLaurent {c : ℂ} (hc0 : c ≠ 0)
    {p q : Polynomial ℂ}
    (h : LaurentPolynomial.C c * LaurentPolynomial.T (-1) * toLaurentHom p =
      LaurentPolynomial.T (-3) * invLaurentHom q) : p = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  have hck := congrArg (fun f : LaurentPolynomial ℂ => f.coeff ((k : ℤ) - 1)) h
  rw [mul_assoc, laurent_coeff_C_mul, laurent_coeff_T_mul,
    show (k : ℤ) - 1 - -1 = (k : ℤ) by ring, toLaurentHom_coeff_nat,
    laurent_coeff_T_mul, invLaurentHom_coeff_pos q (by omega)] at hck
  exact (mul_eq_zero.mp hck).resolve_left hc0

lemma eq_C_of_C_Tneg1_toLaurent_mul_linear_eq_invLaurent {c w : ℂ} (hc0 : c ≠ 0)
    {d q : Polynomial ℂ}
    (h : LaurentPolynomial.C c * LaurentPolynomial.T (-1) *
        toLaurentHom ((Polynomial.X - Polynomial.C w) * d) = invLaurentHom q) :
    d = Polynomial.C (d.coeff 0) := by
  have hdeg : ∀ k : ℕ, 2 ≤ k → ((Polynomial.X - Polynomial.C w) * d).coeff k = 0 := by
    intro k hk
    have hck := congrArg (fun f : LaurentPolynomial ℂ => f.coeff ((k : ℤ) - 1)) h
    rw [mul_assoc, laurent_coeff_C_mul, laurent_coeff_T_mul,
      show (k : ℤ) - 1 - -1 = (k : ℤ) by ring, toLaurentHom_coeff_nat,
      invLaurentHom_coeff_pos q (by omega)] at hck
    exact (mul_eq_zero.mp hck).resolve_left hc0
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hmul : ((Polynomial.X - Polynomial.C w) * d).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact hdeg k (by omega)
    have hX : (Polynomial.X - Polynomial.C w : Polynomial ℂ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C w
    have hX0 : (Polynomial.X - Polynomial.C w : Polynomial ℂ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero w
    rw [Polynomial.natDegree_mul hX0 hd0, hX] at hmul
    have hd_deg : d.natDegree = 0 := by omega
    exact Polynomial.eq_C_of_natDegree_eq_zero hd_deg

/-! ### Part 2: Concrete smooth genus-2 hyperelliptic curve `C2` -/

noncomputable def P2 : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
  (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 4) *
  (Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 6)

noncomputable def Q2 : Polynomial ℂ :=
  (Polynomial.C 1 - Polynomial.X) * (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 3 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 4 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 5 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 6 * Polynomial.X)

lemma P2_monic : P2.Monic := by
  unfold P2
  exact (((((Polynomial.monic_X_sub_C (1 : ℂ)).mul (Polynomial.monic_X_sub_C 2)).mul
    (Polynomial.monic_X_sub_C 3)).mul (Polynomial.monic_X_sub_C 4)).mul
    (Polynomial.monic_X_sub_C 5)).mul (Polynomial.monic_X_sub_C 6)

lemma P2_natDegree : P2.natDegree = 6 := by
  unfold P2
  have hm1 : (Polynomial.X - Polynomial.C (1 : ℂ)).Monic := Polynomial.monic_X_sub_C 1
  have hm2 : (Polynomial.X - Polynomial.C (2 : ℂ)).Monic := Polynomial.monic_X_sub_C 2
  have hm3 : (Polynomial.X - Polynomial.C (3 : ℂ)).Monic := Polynomial.monic_X_sub_C 3
  have hm4 : (Polynomial.X - Polynomial.C (4 : ℂ)).Monic := Polynomial.monic_X_sub_C 4
  have hm5 : (Polynomial.X - Polynomial.C (5 : ℂ)).Monic := Polynomial.monic_X_sub_C 5
  have hm6 : (Polynomial.X - Polynomial.C (6 : ℂ)).Monic := Polynomial.monic_X_sub_C 6
  rw [Polynomial.Monic.natDegree_mul' ((((hm1.mul hm2).mul hm3).mul hm4).mul hm5) hm6.ne_zero,
    Polynomial.Monic.natDegree_mul' (((hm1.mul hm2).mul hm3).mul hm4) hm5.ne_zero,
    Polynomial.Monic.natDegree_mul' ((hm1.mul hm2).mul hm3) hm4.ne_zero,
    Polynomial.Monic.natDegree_mul' (hm1.mul hm2) hm3.ne_zero,
    Polynomial.Monic.natDegree_mul' hm1 hm2.ne_zero]
  simp only [Polynomial.natDegree_X_sub_C]

lemma P2_eval_zero_ne : P2.eval 0 ≠ 0 := by
  unfold P2; norm_num [Polynomial.eval_mul, Polynomial.eval_sub]

lemma isCoprime_X_sub_C {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, Polynomial.C (a - b)⁻¹, ?_⟩
  have h1 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h3 : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by
    rw [show a - b = -(b - a) by ring, inv_neg, add_neg_cancel]
  have h4 : -(b - a)⁻¹ * a - (a - b)⁻¹ * b = 1 := by
    rw [show a - b = -(b - a) by ring, inv_neg]
    field_simp [h1]; ring
  ext k
  cases k with
  | zero =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      Polynomial.coeff_one_zero]
    linear_combination h4
  | succ m =>
    cases m with
    | zero =>
      change (Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)).coeff 1 =
        (1 : Polynomial ℂ).coeff 1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero, mul_one,
        Polynomial.coeff_one]
      simpa using h3
    | succ n =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_one]
      simp

lemma squarefree_X_sub_C (a : ℂ) : Squarefree (Polynomial.X - Polynomial.C a) :=
  (Polynomial.irreducible_X_sub_C a).squarefree

lemma P2_squarefree : Squarefree P2 := by
  unfold P2
  have s1 := squarefree_X_sub_C 1
  have s2 := squarefree_X_sub_C 2
  have s3 := squarefree_X_sub_C 3
  have s4 := squarefree_X_sub_C 4
  have s5 := squarefree_X_sub_C 5
  have s6 := squarefree_X_sub_C 6
  have h12 : (1 : ℂ) ≠ 2 := by norm_num
  have h13 : (1 : ℂ) ≠ 3 := by norm_num
  have h23 : (2 : ℂ) ≠ 3 := by norm_num
  have h14 : (1 : ℂ) ≠ 4 := by norm_num
  have h24 : (2 : ℂ) ≠ 4 := by norm_num
  have h34 : (3 : ℂ) ≠ 4 := by norm_num
  have h15 : (1 : ℂ) ≠ 5 := by norm_num
  have h25 : (2 : ℂ) ≠ 5 := by norm_num
  have h35 : (3 : ℂ) ≠ 5 := by norm_num
  have h45 : (4 : ℂ) ≠ 5 := by norm_num
  have h16 : (1 : ℂ) ≠ 6 := by norm_num
  have h26 : (2 : ℂ) ≠ 6 := by norm_num
  have h36 : (3 : ℂ) ≠ 6 := by norm_num
  have h46 : (4 : ℂ) ≠ 6 := by norm_num
  have h56 : (5 : ℂ) ≠ 6 := by norm_num
  have c12 := isCoprime_X_sub_C h12
  have s12 := squarefree_mul_iff.mpr ⟨c12.isRelPrime, s1, s2⟩
  have c123 := (isCoprime_X_sub_C h13).mul_left (isCoprime_X_sub_C h23)
  have s123 := squarefree_mul_iff.mpr ⟨c123.isRelPrime, s12, s3⟩
  have c1234 := ((isCoprime_X_sub_C h14).mul_left (isCoprime_X_sub_C h24)).mul_left
    (isCoprime_X_sub_C h34)
  have s1234 := squarefree_mul_iff.mpr ⟨c1234.isRelPrime, s123, s4⟩
  have c12345 := (((isCoprime_X_sub_C h15).mul_left (isCoprime_X_sub_C h25)).mul_left
    (isCoprime_X_sub_C h35)).mul_left (isCoprime_X_sub_C h45)
  have s12345 := squarefree_mul_iff.mpr ⟨c12345.isRelPrime, s1234, s5⟩
  have c123456 := ((((isCoprime_X_sub_C h16).mul_left (isCoprime_X_sub_C h26)).mul_left
    (isCoprime_X_sub_C h36)).mul_left (isCoprime_X_sub_C h46)).mul_left (isCoprime_X_sub_C h56)
  exact squarefree_mul_iff.mpr ⟨c123456.isRelPrime, s12345, s6⟩

lemma invLaurent_linear_factor (a : ℂ) :
    invLaurentHom (Polynomial.C 1 - Polynomial.C a * Polynomial.X) =
      LaurentPolynomial.T (-1) * toLaurentHom (Polynomial.X - Polynomial.C a) := by
  simp only [invLaurentHom, toLaurentHom, map_sub, map_mul, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [mul_sub, ← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by ring, LaurentPolynomial.T_zero,
    map_one, mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C a)]

lemma Q2_glue :
    invLaurentHom Q2 =
      LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) * toLaurentHom P2 := by
  unfold Q2 P2
  simp only [map_mul]
  have h1 : invLaurentHom (Polynomial.C 1 - Polynomial.X) =
      LaurentPolynomial.T (-1) * toLaurentHom (Polynomial.X - Polynomial.C 1) := by
    have := invLaurent_linear_factor 1
    simpa [map_one, one_mul] using this
  rw [h1, invLaurent_linear_factor 2, invLaurent_linear_factor 3,
    invLaurent_linear_factor 4, invLaurent_linear_factor 5, invLaurent_linear_factor 6]
  have hT : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) * LaurentPolynomial.T (-1) *
      LaurentPolynomial.T (-1) = LaurentPolynomial.T (-3) := by
    rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
  linear_combination
    (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) +
      LaurentPolynomial.T (-3)) *
    (toLaurentHom (Polynomial.X - Polynomial.C 1) *
      toLaurentHom (Polynomial.X - Polynomial.C 2) *
      toLaurentHom (Polynomial.X - Polynomial.C 3) *
      toLaurentHom (Polynomial.X - Polynomial.C 4) *
      toLaurentHom (Polynomial.X - Polynomial.C 5) *
      toLaurentHom (Polynomial.X - Polynomial.C 6)) * hT

lemma P2_eval_eq_zero_iff (w : ℂ) :
    P2.eval w = 0 ↔ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
  unfold P2
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero]
  tauto

lemma Q2_eval_inv (w : ℂ) (hw : P2.eval w = 0) : Q2.eval w⁻¹ = 0 := by
  rcases (P2_eval_eq_zero_iff w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Q2; norm_num [Polynomial.eval_mul, Polynomial.eval_sub])

/-- Concrete smooth genus-2 hyperelliptic curve `y² = (x-1)(x-2)(x-3)(x-4)(x-5)(x-6)`. -/
noncomputable def C2 : HyperellipticCurve where
  genus := 2
  genus_ge_two := le_rfl
  poly := P2
  poly_monic := P2_monic
  poly_natDegree := P2_natDegree
  poly_squarefree := P2_squarefree
  poly_eval_zero_ne := P2_eval_zero_ne
  polyInf := Q2
  polyInf_glue := Q2_glue
  polyInf_eval_inv := Q2_eval_inv

lemma w1_mem : (1 : ℂ) ∈ C2.WeierstrassPoints :=
  (P2_eval_eq_zero_iff 1).mpr (Or.inl rfl)

lemma w2_mem : (2 : ℂ) ∈ C2.WeierstrassPoints :=
  (P2_eval_eq_zero_iff 2).mpr (Or.inr (Or.inl rfl))

/-- Cofactor `P2 / (X - C 1)`. -/
noncomputable def P2_div1 : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) *
  (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 5) *
  (Polynomial.X - Polynomial.C 6)

/-- Cofactor `P2 / (X - C 2)`. -/
noncomputable def P2_div2 : Polynomial ℂ :=
  (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
  (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 5) *
  (Polynomial.X - Polynomial.C 6)

/-- Cofactor `Q2 / (X - C 1)`. -/
noncomputable def Q2_div1 : Polynomial ℂ :=
  -(Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 3 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 4 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 5 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 6 * Polynomial.X)

/-- Cofactor `Q2 / (X - C 2⁻¹)`. -/
noncomputable def Q2_div2 : Polynomial ℂ :=
  -Polynomial.C 2 * (Polynomial.C 1 - Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 3 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 4 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 5 * Polynomial.X) *
  (Polynomial.C 1 - Polynomial.C 6 * Polynomial.X)

lemma P2_eq_div1 : C2.poly = (Polynomial.X - Polynomial.C 1) * P2_div1 := by
  change P2 = (Polynomial.X - Polynomial.C 1) * P2_div1
  unfold P2 P2_div1; ring

lemma P2_eq_div2 : C2.poly = (Polynomial.X - Polynomial.C 2) * P2_div2 := by
  change P2 = (Polynomial.X - Polynomial.C 2) * P2_div2
  unfold P2 P2_div2; ring

lemma Q2_eq_div1 : Q2 = (Polynomial.X - Polynomial.C 1) * Q2_div1 := by
  unfold Q2 Q2_div1; ring

lemma Q2_eq_div1' : C2.polyInf = (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹) * Q2_div1 := by
  change Q2 = (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹) * Q2_div1
  simpa using Q2_eq_div1

lemma Q2_eq_div2 : C2.polyInf = (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * Q2_div2 := by
  change Q2 = (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * Q2_div2
  unfold Q2 Q2_div2
  have h : (Polynomial.C 1 - Polynomial.C (2 : ℂ) * Polynomial.X) =
      (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * (-Polynomial.C 2) := by
    have hc : Polynomial.C (2 : ℂ)⁻¹ * Polynomial.C (2 : ℂ) = Polynomial.C 1 := by
      rw [← map_mul]; norm_num
    linear_combination -hc
  rw [h]; ring

lemma P2_div1_eval1 : P2_div1.eval 1 ≠ 0 := by
  unfold P2_div1; norm_num [Polynomial.eval_mul, Polynomial.eval_sub]

lemma P2_div2_eval2 : P2_div2.eval 2 ≠ 0 := by
  unfold P2_div2; norm_num [Polynomial.eval_mul, Polynomial.eval_sub]

lemma Q2_div1_eval1 : Q2_div1.eval 1 ≠ 0 := by
  unfold Q2_div1; norm_num [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg]

lemma Q2_div1_eval1' : Q2_div1.eval (1 : ℂ)⁻¹ ≠ 0 := by
  simpa using Q2_div1_eval1

lemma Q2_div2_eval2 : Q2_div2.eval (2 : ℂ)⁻¹ ≠ 0 := by
  unfold Q2_div2; norm_num [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg]

lemma quad_norm_ne_zero {P P' : Polynomial ℂ} {w : ℂ}
    (hP : P = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    ∀ (n : ℕ) (a b : Polynomial ℂ), a.natDegree + b.natDegree ≤ n →
      a ^ 2 = P * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b hdeg hsq
    have ha0 : a.natDegree = 0 := by omega
    have hb0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha0,
      Polynomial.eq_C_of_natDegree_eq_zero hb0] at hsq ⊢
    have hev := congrArg (Polynomial.eval w) hsq
    simp only [hP, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev
    have hca : a.coeff 0 = 0 := sq_eq_zero_iff.mp hev
    rw [hca, map_zero, zero_pow (by norm_num)] at hsq
    have hP0 : P ≠ 0 := by
      intro h0
      have h1 : (Polynomial.X - Polynomial.C w) * P' = 0 := by rw [← hP, h0]
      rcases mul_eq_zero.mp h1 with hx | hp
      · exact Polynomial.X_sub_C_ne_zero w hx
      · exact hP' (by rw [hp, Polynomial.eval_zero])
    have hb2 : (Polynomial.C (b.coeff 0)) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq.symm).resolve_left hP0
    have hcb : b.coeff 0 = 0 := by
      have := sq_eq_zero_iff.mp hb2
      exact Polynomial.C_eq_zero.mp this
    exact ⟨by simp [hca], by simp [hcb]⟩
  | succ m ih =>
    intro a b hdeg hsq
    by_cases ha0 : a = 0
    · subst ha0
      have hP0 : P ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp (hP.symm.trans h0) with hx | hp
        · exact Polynomial.X_sub_C_ne_zero w hx
        · exact hP' (by rw [hp, Polynomial.eval_zero])
      have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp (by simpa using hsq.symm)).resolve_left hP0
      exact ⟨rfl, sq_eq_zero_iff.mp hb2⟩
    · have heva : a.eval w = 0 := by
        have := congrArg (Polynomial.eval w) hsq
        simp only [hP, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at this
        exact sq_eq_zero_iff.mp this
      rcases Polynomial.dvd_iff_isRoot.mpr heva with ⟨a', ha'⟩
      have hsq1 : (Polynomial.X - Polynomial.C w) * ((Polynomial.X - Polynomial.C w) * a' ^ 2) =
          (Polynomial.X - Polynomial.C w) * (P' * b ^ 2) := by
        calc (Polynomial.X - Polynomial.C w) * ((Polynomial.X - Polynomial.C w) * a' ^ 2)
            = ((Polynomial.X - Polynomial.C w) * a') ^ 2 := by ring
          _ = a ^ 2 := by rw [← ha']
          _ = P * b ^ 2 := hsq
          _ = (Polynomial.X - Polynomial.C w) * (P' * b ^ 2) := by rw [hP, mul_assoc]
      have hsq2 : (Polynomial.X - Polynomial.C w) * a' ^ 2 = P' * b ^ 2 :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w) hsq1
      have hevb : b.eval w = 0 := by
        have := congrArg (Polynomial.eval w) hsq2
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, Polynomial.eval_pow] at this
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this.symm).resolve_left hP')
      rcases Polynomial.dvd_iff_isRoot.mpr hevb with ⟨b', hb'⟩
      have hsq3 : (Polynomial.X - Polynomial.C w) * a' ^ 2 =
          (Polynomial.X - Polynomial.C w) * (P * b' ^ 2) := by
        calc (Polynomial.X - Polynomial.C w) * a' ^ 2
            = P' * b ^ 2 := hsq2
          _ = P' * ((Polynomial.X - Polynomial.C w) * b') ^ 2 := by rw [hb']
          _ = (Polynomial.X - Polynomial.C w) * (((Polynomial.X - Polynomial.C w) * P') * b' ^ 2) :=
              by ring
          _ = (Polynomial.X - Polynomial.C w) * (P * b' ^ 2) := by rw [← hP]
      have hsq4 : a' ^ 2 = P * b' ^ 2 :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w) hsq3
      have ha'0 : a' ≠ 0 := by intro h; apply ha0; rw [ha', h, mul_zero]
      have hda : a.natDegree = 1 + a'.natDegree := by
        rw [ha', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) ha'0,
          Polynomial.natDegree_X_sub_C]
      have hdb : b'.natDegree ≤ b.natDegree := by
        by_cases hb'0 : b' = 0
        · simp [hb'0]
        · rw [hb', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hb'0,
            Polynomial.natDegree_X_sub_C]; omega
      have ⟨ha'z, _⟩ := ih a' b' (by omega) hsq4
      exact (ha'0 ha'z).elim

lemma isDomain_quadAlg_of_simple_root {P P' : Polynomial ℂ} {w : ℂ}
    (hP : P = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    IsDomain (QuadAlg (Polynomial ℂ) P) := by
  have hnt : Nontrivial (QuadAlg (Polynomial ℂ) P) :=
    ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, fun h => one_ne_zero (congrArg QuadAlg.a h)⟩⟩
  have hnz : NoZeroDivisors (QuadAlg (Polynomial ℂ) P) := ⟨fun {x y} hxy => by
    have hnorm : (x.a ^ 2 - P * x.b ^ 2) * (y.a ^ 2 - P * y.b ^ 2) = 0 := by
      have ha : x.a * y.a + P * x.b * y.b = 0 := congrArg QuadAlg.a hxy
      have hb : x.a * y.b + x.b * y.a = 0 := congrArg QuadAlg.b hxy
      have h1 : (x.a * y.a + P * x.b * y.b) ^ 2 - P * (x.a * y.b + x.b * y.a) ^ 2 =
          (x.a ^ 2 - P * x.b ^ 2) * (y.a ^ 2 - P * y.b ^ 2) := by ring
      rw [← h1, ha, hb]; ring
    rcases mul_eq_zero.mp hnorm with hx | hy
    · left
      have ⟨ha, hb⟩ := quad_norm_ne_zero hP hP' _ x.a x.b le_rfl (sub_eq_zero.mp hx)
      exact QuadAlg.ext ha hb
    · right
      have ⟨ha, hb⟩ := quad_norm_ne_zero hP hP' _ y.a y.b le_rfl (sub_eq_zero.mp hy)
      exact QuadAlg.ext ha hb⟩
  exact NoZeroDivisors.to_isDomain _

instance instIsDomainC2A0 : IsDomain C2.A0 := by
  have : IsDomain (QuadAlg (Polynomial ℂ) P2) :=
    isDomain_quadAlg_of_simple_root P2_eq_div1 P2_div1_eval1
  exact (adjoinRootEquivQuad P2).toMulEquiv.isDomain _

instance instIsDomainC2AInf : IsDomain C2.AInf := by
  have : IsDomain (QuadAlg (Polynomial ℂ) Q2) :=
    isDomain_quadAlg_of_simple_root Q2_eq_div1 Q2_div1_eval1
  exact (adjoinRootEquivQuad Q2).toMulEquiv.isDomain _

/-- Transport lemmas for `C2`'s ring homomorphisms via `adjoinRootEquivQuad`. -/
noncomputable abbrev eqA0 := adjoinRootEquivQuad C2.poly
noncomputable abbrev eqAInf := adjoinRootEquivQuad C2.polyInf
noncomputable abbrev eqA0Inf := adjoinRootEquivQuad (toLaurentHom C2.poly)

lemma C2_iota0_of (r : Polynomial ℂ) :
    C2.iota0 (AdjoinRoot.of _ r) = AdjoinRoot.of _ (toLaurentHom r) := by
  unfold HyperellipticCurve.iota0 quadLift; exact AdjoinRoot.lift_of _

lemma C2_iota0_root :
    C2.iota0 (AdjoinRoot.root _) = AdjoinRoot.root _ := by
  unfold HyperellipticCurve.iota0 quadLift; exact AdjoinRoot.lift_root _

lemma C2_iotaInf_of (r : Polynomial ℂ) :
    C2.iotaInf (AdjoinRoot.of _ r) = AdjoinRoot.of _ (invLaurentHom r) := by
  unfold HyperellipticCurve.iotaInf quadLift; exact AdjoinRoot.lift_of _

lemma C2_iotaInf_root :
    C2.iotaInf (AdjoinRoot.root _) =
      AdjoinRoot.of _ (LaurentPolynomial.T (-3)) * AdjoinRoot.root _ := by
  unfold HyperellipticCurve.iotaInf quadLift; exact AdjoinRoot.lift_root _

lemma eqA0_sigma0 (x : C2.A0) :
    eqA0 (C2.sigma0 x) = ⟨(eqA0 x).a, -(eqA0 x).b⟩ :=
  adjoinRootEquivQuad_involution C2.poly x

lemma eqAInf_sigmaInf (x : C2.AInf) :
    eqAInf (C2.sigmaInf x) = ⟨(eqAInf x).a, -(eqAInf x).b⟩ :=
  adjoinRootEquivQuad_involution C2.polyInf x

lemma eqA0Inf_sigma0Inf (x : C2.A0Inf) :
    eqA0Inf (C2.sigma0Inf x) = ⟨(eqA0Inf x).a, -(eqA0Inf x).b⟩ :=
  adjoinRootEquivQuad_involution (toLaurentHom C2.poly) x

lemma eqA0Inf_iota0 (x : C2.A0) :
    eqA0Inf (C2.iota0 x) = ⟨toLaurentHom (eqA0 x).a, toLaurentHom (eqA0 x).b⟩ := by
  set z := eqA0 x
  have hx : x = eqA0.symm z := (eqA0.symm_apply_apply x).symm
  rw [hx]
  have hsymm : eqA0.symm z = AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _ := rfl
  rw [hsymm, map_add, map_mul, C2_iota0_of, C2_iota0_of, C2_iota0_root,
    map_add, map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
  exact QuadAlg.ext (by change toLaurentHom z.a + (toLaurentHom z.b * 0 + _ * 0 * 1) = _; ring)
    (by change 0 + (toLaurentHom z.b * 1 + 0 * 0) = _; ring)

lemma eqA0Inf_iotaInf (x : C2.AInf) :
    eqA0Inf (C2.iotaInf x) =
      ⟨invLaurentHom (eqAInf x).a, LaurentPolynomial.T (-3) * invLaurentHom (eqAInf x).b⟩ := by
  set z := eqAInf x
  have hx : x = eqAInf.symm z := (eqAInf.symm_apply_apply x).symm
  rw [hx]
  have hsymm : eqAInf.symm z = AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _ := rfl
  rw [hsymm, map_add, map_mul, C2_iotaInf_of, C2_iotaInf_of, C2_iotaInf_root,
    map_add, map_mul, map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_of,
    adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
  exact QuadAlg.ext
    (by change invLaurentHom z.a +
        (invLaurentHom z.b * (LaurentPolynomial.T (-3) * 0 + _ * 0 * 1) +
        _ * 0 * (LaurentPolynomial.T (-3) * 1 + 0 * 0)) = _; ring)
    (by change 0 + (invLaurentHom z.b * (LaurentPolynomial.T (-3) * 1 + 0 * 0) +
        0 * (LaurentPolynomial.T (-3) * 0 + _ * 0 * 1)) = _; ring)

lemma ev0_eq_eval_a (w : ℂ) (hw : w ∈ C2.WeierstrassPoints) (x : C2.A0) :
    C2.ev0 w hw x = (eqA0 x).a.eval w := by
  set z := eqA0 x
  have hx : x = eqA0.symm z := (eqA0.symm_apply_apply x).symm
  rw [hx]
  have hsymm : eqA0.symm z = AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _ := rfl
  rw [hsymm, map_add, map_mul]
  have h1 : C2.ev0 w hw (AdjoinRoot.of _ z.a) = z.a.eval w := by
    unfold HyperellipticCurve.ev0 quadLift; exact AdjoinRoot.lift_of _
  have h2 : C2.ev0 w hw (AdjoinRoot.root _) = 0 := by
    unfold HyperellipticCurve.ev0 quadLift; exact AdjoinRoot.lift_root _
  rw [h1, h2, mul_zero, add_zero]

lemma evInf_eq_eval_a (w : ℂ) (hw : w ∈ C2.WeierstrassPoints) (x : C2.AInf) :
    C2.evInf w hw x = (eqAInf x).a.eval w⁻¹ := by
  set z := eqAInf x
  have hx : x = eqAInf.symm z := (eqAInf.symm_apply_apply x).symm
  rw [hx]
  have hsymm : eqAInf.symm z = AdjoinRoot.of _ z.a + AdjoinRoot.of _ z.b * AdjoinRoot.root _ := rfl
  rw [hsymm, map_add, map_mul]
  have h1 : C2.evInf w hw (AdjoinRoot.of _ z.a) = z.a.eval w⁻¹ := by
    unfold HyperellipticCurve.evInf quadLift; exact AdjoinRoot.lift_of _
  have h2 : C2.evInf w hw (AdjoinRoot.root _) = 0 := by
    unfold HyperellipticCurve.evInf quadLift; exact AdjoinRoot.lift_root _
  rw [h1, h2, mul_zero, add_zero]

/-! ### Part 3: Trivial rank-2 bundle on `ℙ¹`, parabolic bundles `E1, E2`, and `ParEndModuleIso` -/

lemma isBaseChange_prod_self {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') :
    IsBaseChange i
      (⟨⟨fun x : R × R => (i x.1, i x.2), fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩ : (R × R) →ₛₗ[i] (R' × R')) := by
  intro P _ _ g
  refine ⟨⟨⟨fun x => x.1 • g (1, 0) + x.2 • g (0, 1), fun x y => ?_⟩, fun r x => ?_⟩, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, mul_smul, RingHom.id_apply]
  · intro m
    change i m.1 • g (1, 0) + i m.2 • g (0, 1) = g m
    have hm : m = m.1 • (1, 0) + m.2 • (0, 1) := by ext <;> simp
    conv_rhs => rw [hm, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  · intro g' hg'
    apply LinearMap.ext
    intro x
    have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
    have h1 := hg' (1, 0)
    change g' (i 1, i 0) = g (1, 0) at h1
    simp only [map_one, map_zero] at h1
    have h2 := hg' (0, 1)
    change g' (i 0, i 1) = g (0, 1) at h2
    simp only [map_one, map_zero] at h2
    conv_lhs => rw [hx, map_add, map_smul, map_smul, h1, h2]
    rfl

/-- Trivial rank-2 vector bundle `𝒪_{ℙ¹} ⊕ 𝒪_{ℙ¹}` on `ℙ¹`. -/
noncomputable def ETriv : VectorBundle toLaurentHom invLaurentHom where
  M0 := Polynomial ℂ × Polynomial ℂ
  MInf := Polynomial ℂ × Polynomial ℂ
  M0Inf := LaurentPolynomial ℂ × LaurentPolynomial ℂ
  loc0 := ⟨⟨fun x => (toLaurentHom x.1, toLaurentHom x.2),
      fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
    fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
  locInf := ⟨⟨fun x => (invLaurentHom x.1, invLaurentHom x.2),
      fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
    fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
  base0 := isBaseChange_prod_self toLaurentHom
  baseInf := isBaseChange_prod_self invLaurentHom

/-- Evaluation of a Laurent polynomial at a nonzero complex number `w`. -/
noncomputable def laurentEval (w : ℂ) (hw0 : w ≠ 0) : LaurentPolynomial ℂ →+* ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 w hw0)

lemma laurentEval_toLaurent (w : ℂ) (hw0 : w ≠ 0) (p : Polynomial ℂ) :
    laurentEval w hw0 (toLaurentHom p) = p.eval w := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | monomial n c =>
    unfold toLaurentHom laurentEval
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.eval_monomial,
      map_mul, map_pow, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
      zpow_one, Units.val_mk0]

lemma laurentEval_invLaurent (w : ℂ) (hw0 : w ≠ 0) (p : Polynomial ℂ) :
    laurentEval w hw0 (invLaurentHom p) = p.eval w⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | monomial n c =>
    unfold invLaurentHom laurentEval
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.eval_monomial,
      map_mul, map_pow, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
      zpow_neg_one, Units.val_inv_eq_inv_val, Units.val_mk0]

lemma weierstrass_ne_zero {w : ℂ} (hw : w ∈ C2.WeierstrassPoints) : w ≠ 0 := by
  intro h0
  subst h0
  exact P2_eval_zero_ne hw

/-- Helper submodules for `parE`. -/
noncomputable def parFilPolyLine (w : ℂ) :
    Submodule (Polynomial ℂ) (Polynomial ℂ × Polynomial ℂ) where
  carrier := Set.ofPred fun x => x.2.eval w = 0
  zero_mem' := by change (0 : Polynomial ℂ).eval w = 0; simp
  add_mem' := fun {a b} ha hb => by
    change (a.2 + b.2).eval w = 0
    change a.2.eval w = 0 at ha; change b.2.eval w = 0 at hb
    simp [Polynomial.eval_add, ha, hb]
  smul_mem' := fun r x hx => by
    change (r * x.2).eval w = 0
    change x.2.eval w = 0 at hx
    simp [Polynomial.eval_mul, hx]

noncomputable def parFilPolyZero (w : ℂ) :
    Submodule (Polynomial ℂ) (Polynomial ℂ × Polynomial ℂ) where
  carrier := Set.ofPred fun x => x.1.eval w = 0 ∧ x.2.eval w = 0
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {a b} ha hb => by
    change (a.1 + b.1).eval w = 0 ∧ (a.2 + b.2).eval w = 0
    exact ⟨by simp [Polynomial.eval_add, ha.1, hb.1],
      by simp [Polynomial.eval_add, ha.2, hb.2]⟩
  smul_mem' := fun r x hx => by
    change (r * x.1).eval w = 0 ∧ (r * x.2).eval w = 0
    exact ⟨by simp [Polynomial.eval_mul, hx.1], by simp [Polynomial.eval_mul, hx.2]⟩

noncomputable def parFilLaurentLine (w : ℂ) (hw0 : w ≠ 0) :
    Submodule (LaurentPolynomial ℂ) (LaurentPolynomial ℂ × LaurentPolynomial ℂ) where
  carrier := Set.ofPred fun x => laurentEval w hw0 x.2 = 0
  zero_mem' := by change laurentEval w hw0 0 = 0; simp
  add_mem' := fun {a b} ha hb => by
    change laurentEval w hw0 (a.2 + b.2) = 0
    change laurentEval w hw0 a.2 = 0 at ha; change laurentEval w hw0 b.2 = 0 at hb
    simp [map_add, ha, hb]
  smul_mem' := fun r x hx => by
    change laurentEval w hw0 (r * x.2) = 0
    change laurentEval w hw0 x.2 = 0 at hx
    simp [map_mul, hx]

noncomputable def parFilLaurentZero (w : ℂ) (hw0 : w ≠ 0) :
    Submodule (LaurentPolynomial ℂ) (LaurentPolynomial ℂ × LaurentPolynomial ℂ) where
  carrier := Set.ofPred fun x => laurentEval w hw0 x.1 = 0 ∧ laurentEval w hw0 x.2 = 0
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {a b} ha hb => by
    change laurentEval w hw0 (a.1 + b.1) = 0 ∧ laurentEval w hw0 (a.2 + b.2) = 0
    exact ⟨by simp [map_add, ha.1, hb.1], by simp [map_add, ha.2, hb.2]⟩
  smul_mem' := fun r x hx => by
    change laurentEval w hw0 (r * x.1) = 0 ∧ laurentEval w hw0 (r * x.2) = 0
    exact ⟨by simp [map_mul, hx.1], by simp [map_mul, hx.2]⟩

/-- Parabolic vector bundle `E(w₀)` on `ℙ¹` with underlying bundle `𝒪_{ℙ¹} ⊕ 𝒪_{ℙ¹}`,
parabolic line `ℂ ⊕ 0` at `w₀`, and trivial parabolic structure at `w ≠ w₀`. -/
noncomputable def parE (w₀ : ℂ) : ParabolicBundle C2 where
  bundle := ETriv
  parFil0 w _ := if w = w₀ then parFilPolyLine w else parFilPolyZero w
  parFilInf w _ := if w = w₀ then parFilPolyLine w⁻¹ else parFilPolyZero w⁻¹
  parFil0Inf w hw :=
    if w = w₀ then parFilLaurentLine w (weierstrass_ne_zero hw)
    else parFilLaurentZero w (weierstrass_ne_zero hw)
  parFil0_ge w _ := by
    rw [Submodule.smul_le]
    intro r hr x _
    rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
    by_cases hww : w = w₀
    · simp only [hww, ↓reduceIte]
      change ((Polynomial.X - Polynomial.C w₀) * s * x.2).eval w₀ = 0
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    · simp only [hww, ↓reduceIte]
      exact ⟨by change ((Polynomial.X - Polynomial.C w) * s * x.1).eval w = 0
                simp [Polynomial.eval_mul, Polynomial.eval_sub],
             by change ((Polynomial.X - Polynomial.C w) * s * x.2).eval w = 0
                simp [Polynomial.eval_mul, Polynomial.eval_sub]⟩
  parFilInf_ge w _ := by
    rw [Submodule.smul_le]
    intro r hr x _
    rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
    by_cases hww : w = w₀
    · simp only [hww, ↓reduceIte]
      change ((Polynomial.X - Polynomial.C w₀⁻¹) * s * x.2).eval w₀⁻¹ = 0
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
    · simp only [hww, ↓reduceIte]
      exact ⟨by change ((Polynomial.X - Polynomial.C w⁻¹) * s * x.1).eval w⁻¹ = 0
                simp [Polynomial.eval_mul, Polynomial.eval_sub],
             by change ((Polynomial.X - Polynomial.C w⁻¹) * s * x.2).eval w⁻¹ = 0
                simp [Polynomial.eval_mul, Polynomial.eval_sub]⟩
  parFil0Inf_ge w hw := by
    rw [Submodule.smul_le]
    intro r hr x _
    rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
    have h0 : laurentEval w (weierstrass_ne_zero hw)
        (LaurentPolynomial.T 1 - LaurentPolynomial.C w) = 0 := by
      unfold laurentEval
      simp
    by_cases hww : w = w₀
    · simp only [hww, ↓reduceIte]
      change laurentEval w₀ (weierstrass_ne_zero (hww ▸ hw))
        ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * s * x.2) = 0
      subst hww
      simp [map_mul, h0]
    · simp only [hww, ↓reduceIte]
      exact ⟨by change laurentEval w (weierstrass_ne_zero hw)
                  ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * s * x.1) = 0
                simp [map_mul, h0],
             by change laurentEval w (weierstrass_ne_zero hw)
                  ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * s * x.2) = 0
                simp [map_mul, h0]⟩
  parFil_loc0 w hw m := by
    by_cases hww : w = w₀
    · simp only [hww, ↓reduceIte]
      subst hww
      change m.2.eval w = 0 ↔ laurentEval w (weierstrass_ne_zero hw) (toLaurentHom m.2) = 0
      rw [laurentEval_toLaurent]
    · simp only [hww, ↓reduceIte]
      change (m.1.eval w = 0 ∧ m.2.eval w = 0) ↔
        (laurentEval w (weierstrass_ne_zero hw) (toLaurentHom m.1) = 0 ∧
         laurentEval w (weierstrass_ne_zero hw) (toLaurentHom m.2) = 0)
      rw [laurentEval_toLaurent, laurentEval_toLaurent]
  parFil_locInf w hw m := by
    by_cases hww : w = w₀
    · simp only [hww, ↓reduceIte]
      subst hww
      change m.2.eval w⁻¹ = 0 ↔ laurentEval w (weierstrass_ne_zero hw) (invLaurentHom m.2) = 0
      rw [laurentEval_invLaurent]
    · simp only [hww, ↓reduceIte]
      change (m.1.eval w⁻¹ = 0 ∧ m.2.eval w⁻¹ = 0) ↔
        (laurentEval w (weierstrass_ne_zero hw) (invLaurentHom m.1) = 0 ∧
         laurentEval w (weierstrass_ne_zero hw) (invLaurentHom m.2) = 0)
      rw [laurentEval_invLaurent, laurentEval_invLaurent]

lemma endAlgIso_parE1_parE2 : EndAlgIso (parE 1).bundle (parE 2).bundle :=
  ⟨AlgEquiv.refl, AlgEquiv.refl, AlgEquiv.refl,
    fun _ _ h m => h m, fun _ _ h m => h m⟩

/-- Build an endomorphism of `R × R` from its 4 matrix entries `(a, b, c, d)`. -/
def matEnd {R : Type*} [CommRing R] (a b c d : R) : Module.End R (R × R) where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add' x y := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' r x := Prod.ext (by simp; ring) (by simp; ring)

lemma end_eq_matEnd {R : Type*} [CommRing R] (φ : Module.End R (R × R)) :
    φ = matEnd (φ (1, 0)).1 (φ (0, 1)).1 (φ (1, 0)).2 (φ (0, 1)).2 := by
  apply LinearMap.ext
  intro x
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  apply Prod.ext <;> simp [matEnd, mul_comm]

lemma mem_parEnd0_iff (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (φ : Module.End (Polynomial ℂ) (Polynomial ℂ × Polynomial ℂ)) :
    φ ∈ parEnd0 C2 (parE w₀) ↔ (φ (1, 0)).2.eval w₀ = 0 := by
  constructor
  · intro h
    have h1 := h w₀ hw₀ (1, 0) (by
      simp only [parE, ↓reduceIte]
      change (0 : Polynomial ℂ).eval w₀ = 0; simp)
    simp only [parE, ↓reduceIte] at h1
    exact h1
  · intro h0 w hw m hm
    by_cases hww : w = w₀
    · subst hww
      simp only [parE, ↓reduceIte] at hm ⊢
      have hm2 : m.2.eval w = 0 := hm
      change (φ m).2.eval w = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, Polynomial.eval_add, Polynomial.eval_mul, h0, hm2]
    · simp only [parE, hww, ↓reduceIte] at hm ⊢
      have hm12 : m.1.eval w = 0 ∧ m.2.eval w = 0 := hm
      change (φ m).1.eval w = 0 ∧ (φ m).2.eval w = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, Polynomial.eval_add, Polynomial.eval_mul, hm12.1, hm12.2]

lemma mem_parEndInf_iff (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (φ : Module.End (Polynomial ℂ) (Polynomial ℂ × Polynomial ℂ)) :
    φ ∈ parEndInf C2 (parE w₀) ↔ (φ (1, 0)).2.eval w₀⁻¹ = 0 := by
  constructor
  · intro h
    have h1 := h w₀ hw₀ (1, 0) (by
      simp only [parE, ↓reduceIte]
      change (0 : Polynomial ℂ).eval w₀⁻¹ = 0; simp)
    simp only [parE, ↓reduceIte] at h1
    exact h1
  · intro h0 w hw m hm
    by_cases hww : w = w₀
    · subst hww
      simp only [parE, ↓reduceIte] at hm ⊢
      have hm2 : m.2.eval w⁻¹ = 0 := hm
      change (φ m).2.eval w⁻¹ = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, Polynomial.eval_add, Polynomial.eval_mul, h0, hm2]
    · simp only [parE, hww, ↓reduceIte] at hm ⊢
      have hm12 : m.1.eval w⁻¹ = 0 ∧ m.2.eval w⁻¹ = 0 := hm
      change (φ m).1.eval w⁻¹ = 0 ∧ (φ m).2.eval w⁻¹ = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, Polynomial.eval_add, Polynomial.eval_mul, hm12.1, hm12.2]

lemma mem_parEnd0Inf_iff (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (φ : Module.End (LaurentPolynomial ℂ) (LaurentPolynomial ℂ × LaurentPolynomial ℂ)) :
    φ ∈ parEnd0Inf C2 (parE w₀) ↔ laurentEval w₀ (weierstrass_ne_zero hw₀) (φ (1, 0)).2 = 0 := by
  constructor
  · intro h
    have h1 := h w₀ hw₀ (1, 0) (by
      simp only [parE, ↓reduceIte]
      change laurentEval w₀ (weierstrass_ne_zero hw₀) 0 = 0; simp)
    simp only [parE, ↓reduceIte] at h1
    exact h1
  · intro h0 w hw m hm
    by_cases hww : w = w₀
    · subst hww
      simp only [parE, ↓reduceIte] at hm ⊢
      have hm2 : laurentEval w (weierstrass_ne_zero hw) m.2 = 0 := hm
      change laurentEval w (weierstrass_ne_zero hw) (φ m).2 = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, map_add, map_mul, h0, hm2]
    · simp only [parE, hww, ↓reduceIte] at hm ⊢
      have hm12 : laurentEval w (weierstrass_ne_zero hw) m.1 = 0 ∧
          laurentEval w (weierstrass_ne_zero hw) m.2 = 0 := hm
      change laurentEval w (weierstrass_ne_zero hw) (φ m).1 = 0 ∧
        laurentEval w (weierstrass_ne_zero hw) (φ m).2 = 0
      rw [end_eq_matEnd φ]
      simp [matEnd, map_add, map_mul, hm12.1, hm12.2]

lemma laurent_dvd_T_sub_C_iff {w : ℂ} (hw0 : w ≠ 0) (f : LaurentPolynomial ℂ) :
    laurentEval w hw0 f = 0 ↔ (LaurentPolynomial.T 1 - LaurentPolynomial.C w) ∣ f := by
  constructor
  · intro hf
    obtain ⟨n, p, hnp⟩ := f.exists_T_pow
    have hf_eq : f = LaurentPolynomial.T (-(n : ℤ)) * p.toLaurent := by
      calc f = f * (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ))) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
        _ = (f * LaurentPolynomial.T (n : ℤ)) * LaurentPolynomial.T (-(n : ℤ)) := by ring
        _ = p.toLaurent * LaurentPolynomial.T (-(n : ℤ)) := by rw [← hnp]
        _ = LaurentPolynomial.T (-(n : ℤ)) * p.toLaurent := by ring
    have hp : p.eval w = 0 := by
      have h1 : laurentEval w hw0 (LaurentPolynomial.T (-(n : ℤ)) * p.toLaurent) = 0 := by
        rw [← hf_eq]; exact hf
      rw [map_mul, ← toLaurentHom_eq_toLaurent, laurentEval_toLaurent] at h1
      have hTn : laurentEval w hw0 (LaurentPolynomial.T (-(n : ℤ))) ≠ 0 := by
        unfold laurentEval; simp [hw0]
      exact (mul_eq_zero.mp h1).resolve_left hTn
    rcases Polynomial.dvd_iff_isRoot.mpr hp with ⟨q, rfl⟩
    refine ⟨LaurentPolynomial.T (-(n : ℤ)) * toLaurentHom q, ?_⟩
    rw [hf_eq, ← toLaurentHom_eq_toLaurent, map_mul]
    have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
        LaurentPolynomial.T 1 - LaurentPolynomial.C w := by
      unfold toLaurentHom; simp
    rw [hl]; ring
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    have h0 : laurentEval w hw0 (LaurentPolynomial.T 1 - LaurentPolynomial.C w) = 0 := by
      unfold laurentEval; simp
    rw [h0, zero_mul]

/-- Linear map `ℂ[X]^4 →ₗ parEnd0 C2 (parE w₀)`. -/
noncomputable def parEnd0Map (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) →ₗ[Polynomial ℂ]
      parEnd0 C2 (parE w₀) where
  toFun t :=
    ⟨matEnd t.1 t.2.1 ((Polynomial.X - Polynomial.C w₀) * t.2.2.1) t.2.2.2,
      (mem_parEnd0_iff w₀ hw₀ _).mpr (by
        simp [matEnd, Polynomial.eval_mul, Polynomial.eval_sub])⟩
  map_add' x y := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (x.1 + y.1) * v.1 + (x.2.1 + y.2.1) * v.2 =
        (x.1 * v.1 + x.2.1 * v.2) + (y.1 * v.1 + y.2.1 * v.2); ring
    · change (Polynomial.X - Polynomial.C w₀) * (x.2.2.1 + y.2.2.1) * v.1 +
          (x.2.2.2 + y.2.2.2) * v.2 =
        ((Polynomial.X - Polynomial.C w₀) * x.2.2.1 * v.1 + x.2.2.2 * v.2) +
          ((Polynomial.X - Polynomial.C w₀) * y.2.2.1 * v.1 + y.2.2.2 * v.2); ring
  map_smul' r x := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (r * x.1) * v.1 + (r * x.2.1) * v.2 = r * (x.1 * v.1 + x.2.1 * v.2); ring
    · change (Polynomial.X - Polynomial.C w₀) * (r * x.2.2.1) * v.1 + (r * x.2.2.2) * v.2 =
        r * ((Polynomial.X - Polynomial.C w₀) * x.2.2.1 * v.1 + x.2.2.2 * v.2); ring

/-- Linear equivalence `parEnd0 C2 (parE w₀) ≃ₗ[ℂ[X]] ℂ[X]^4`. -/
noncomputable def parEnd0Equiv (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) ≃ₗ[Polynomial ℂ]
      parEnd0 C2 (parE w₀) :=
  LinearEquiv.ofBijective (parEnd0Map w₀ hw₀)
    ⟨by
      intro x y hxy
      have h1 := congrArg (fun (z : parEnd0 C2 (parE w₀)) => z.1 (1, 0)) hxy
      have h2 := congrArg (fun (z : parEnd0 C2 (parE w₀)) => z.1 (0, 1)) hxy
      change (x.1 * 1 + x.2.1 * 0, (Polynomial.X - Polynomial.C w₀) * x.2.2.1 * 1 + x.2.2.2 * 0) =
        (y.1 * 1 + y.2.1 * 0, (Polynomial.X - Polynomial.C w₀) * y.2.2.1 * 1 + y.2.2.2 * 0) at h1
      change (x.1 * 0 + x.2.1 * 1, (Polynomial.X - Polynomial.C w₀) * x.2.2.1 * 0 + x.2.2.2 * 1) =
        (y.1 * 0 + y.2.1 * 1, (Polynomial.X - Polynomial.C w₀) * y.2.2.1 * 0 + y.2.2.2 * 1) at h2
      simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
      have hx1 : x.1 = y.1 := (Prod.mk.inj h1).1
      have hx2 : x.2.1 = y.2.1 := (Prod.mk.inj h2).1
      have hc : x.2.2.1 = y.2.2.1 :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w₀) (Prod.mk.inj h1).2
      have hx4 : x.2.2.2 = y.2.2.2 := (Prod.mk.inj h2).2
      exact Prod.ext hx1 (Prod.ext hx2 (Prod.ext hc hx4)),
     by
      intro φ
      have hroot : (φ.1 (1, 0)).2.eval w₀ = 0 := (mem_parEnd0_iff w₀ hw₀ φ.1).mp φ.2
      rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨c, hc⟩
      refine ⟨((φ.1 (1, 0)).1, (φ.1 (0, 1)).1, c, (φ.1 (0, 1)).2), Subtype.ext ?_⟩
      change matEnd (φ.1 (1, 0)).1 (φ.1 (0, 1)).1 ((Polynomial.X - Polynomial.C w₀) * c)
          (φ.1 (0, 1)).2 = φ.1
      rw [← hc]
      exact (end_eq_matEnd φ.1).symm⟩

lemma parEnd0Equiv_apply (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (t : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) :
    (parEnd0Equiv w₀ hw₀ t).1 =
      matEnd t.1 t.2.1 ((Polynomial.X - Polynomial.C w₀) * t.2.2.1) t.2.2.2 := rfl

/-- Linear map `ℂ[X]^4 →ₗ parEndInf C2 (parE w₀)`. -/
noncomputable def parEndInfMap (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) →ₗ[Polynomial ℂ]
      parEndInf C2 (parE w₀) where
  toFun t :=
    ⟨matEnd t.1 t.2.1 ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * t.2.2.1))
        t.2.2.2,
      (mem_parEndInf_iff w₀ hw₀ _).mpr (by
        simp [matEnd, Polynomial.eval_mul, Polynomial.eval_sub])⟩
  map_add' x y := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (x.1 + y.1) * v.1 + (x.2.1 + y.2.1) * v.2 =
        (x.1 * v.1 + x.2.1 * v.2) + (y.1 * v.1 + y.2.1 * v.2); ring
    · change (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * (x.2.2.1 + y.2.2.1)) *
          v.1 + (x.2.2.2 + y.2.2.2) * v.2 =
        ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * x.2.2.1) * v.1 +
          x.2.2.2 * v.2) +
        ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * y.2.2.1) * v.1 +
          y.2.2.2 * v.2); ring
  map_smul' r x := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (r * x.1) * v.1 + (r * x.2.1) * v.2 = r * (x.1 * v.1 + x.2.1 * v.2); ring
    · change (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * (r * x.2.2.1)) * v.1 +
          (r * x.2.2.2) * v.2 =
        r * ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * x.2.2.1) * v.1 +
          x.2.2.2 * v.2); ring

/-- Linear equivalence `parEndInf C2 (parE w₀) ≃ₗ[ℂ[X]] ℂ[X]^4`. -/
noncomputable def parEndInfEquiv (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) ≃ₗ[Polynomial ℂ]
      parEndInf C2 (parE w₀) :=
  LinearEquiv.ofBijective (parEndInfMap w₀ hw₀)
    ⟨by
      intro x y hxy
      have h1 := congrArg (fun (z : parEndInf C2 (parE w₀)) => z.1 (1, 0)) hxy
      have h2 := congrArg (fun (z : parEndInf C2 (parE w₀)) => z.1 (0, 1)) hxy
      change (x.1 * 1 + x.2.1 * 0,
          (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * x.2.2.1) * 1 + x.2.2.2 * 0) =
        (y.1 * 1 + y.2.1 * 0,
          (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * y.2.2.1) * 1 + y.2.2.2 * 0) at h1
      change (x.1 * 0 + x.2.1 * 1,
          (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * x.2.2.1) * 0 + x.2.2.2 * 1) =
        (y.1 * 0 + y.2.1 * 1,
          (Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * y.2.2.1) * 0 + y.2.2.2 * 1) at h2
      simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
      have hw0 : (Polynomial.C w₀ : Polynomial ℂ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (weierstrass_ne_zero hw₀)
      have hx1 : x.1 = y.1 := (Prod.mk.inj h1).1
      have hx2 : x.2.1 = y.2.1 := (Prod.mk.inj h2).1
      have hc : x.2.2.1 = y.2.2.1 :=
        mul_left_cancel₀ hw0 (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero w₀⁻¹)
          (Prod.mk.inj h1).2)
      have hx4 : x.2.2.2 = y.2.2.2 := (Prod.mk.inj h2).2
      exact Prod.ext hx1 (Prod.ext hx2 (Prod.ext hc hx4)),
     by
      intro φ
      have hroot : (φ.1 (1, 0)).2.eval w₀⁻¹ = 0 := (mem_parEndInf_iff w₀ hw₀ φ.1).mp φ.2
      rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨c, hc⟩
      refine ⟨((φ.1 (1, 0)).1, (φ.1 (0, 1)).1, Polynomial.C w₀⁻¹ * c, (φ.1 (0, 1)).2),
        Subtype.ext ?_⟩
      change matEnd (φ.1 (1, 0)).1 (φ.1 (0, 1)).1
          ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * (Polynomial.C w₀⁻¹ * c)))
          (φ.1 (0, 1)).2 = φ.1
      have hinv : (Polynomial.C w₀ : Polynomial ℂ) * (Polynomial.C w₀⁻¹ * c) = c := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (weierstrass_ne_zero hw₀), map_one, one_mul]
      rw [hinv, ← hc]
      exact (end_eq_matEnd φ.1).symm⟩

lemma parEndInfEquiv_apply (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (t : Polynomial ℂ × Polynomial ℂ × Polynomial ℂ × Polynomial ℂ) :
    (parEndInfEquiv w₀ hw₀ t).1 =
      matEnd t.1 t.2.1 ((Polynomial.X - Polynomial.C w₀⁻¹) * (Polynomial.C w₀ * t.2.2.1))
        t.2.2.2 := rfl

/-- Linear map `ℂ[T;T⁻¹]^4 →ₗ parEnd0Inf C2 (parE w₀)`. -/
noncomputable def parEnd0InfMap (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ) →ₗ[
      LaurentPolynomial ℂ] parEnd0Inf C2 (parE w₀) where
  toFun t :=
    ⟨matEnd t.1 t.2.1 ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * t.2.2.1) t.2.2.2,
      (mem_parEnd0Inf_iff w₀ hw₀ _).mpr (by
        simp [matEnd, map_mul, laurentEval])⟩
  map_add' x y := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (x.1 + y.1) * v.1 + (x.2.1 + y.2.1) * v.2 =
        (x.1 * v.1 + x.2.1 * v.2) + (y.1 * v.1 + y.2.1 * v.2); ring
    · change (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * (x.2.2.1 + y.2.2.1) * v.1 +
          (x.2.2.2 + y.2.2.2) * v.2 =
        ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * x.2.2.1 * v.1 + x.2.2.2 * v.2) +
          ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * y.2.2.1 * v.1 + y.2.2.2 * v.2)
      ring
  map_smul' r x := by
    apply Subtype.ext; apply LinearMap.ext; intro v
    apply Prod.ext
    · change (r * x.1) * v.1 + (r * x.2.1) * v.2 = r * (x.1 * v.1 + x.2.1 * v.2); ring
    · change (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * (r * x.2.2.1) * v.1 +
          (r * x.2.2.2) * v.2 =
        r * ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * x.2.2.1 * v.1 +
          x.2.2.2 * v.2)
      ring

/-- Linear equivalence `parEnd0Inf C2 (parE w₀) ≃ₗ[ℂ[T;T⁻¹]] ℂ[T;T⁻¹]^4`. -/
noncomputable def parEnd0InfEquiv (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints) :
    (LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ) ≃ₗ[
      LaurentPolynomial ℂ] parEnd0Inf C2 (parE w₀) :=
  LinearEquiv.ofBijective (parEnd0InfMap w₀ hw₀)
    ⟨by
      intro x y hxy
      have h1 := congrArg (fun (z : parEnd0Inf C2 (parE w₀)) => z.1 (1, 0)) hxy
      have h2 := congrArg (fun (z : parEnd0Inf C2 (parE w₀)) => z.1 (0, 1)) hxy
      change (x.1 * 1 + x.2.1 * 0,
          (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * x.2.2.1 * 1 + x.2.2.2 * 0) =
        (y.1 * 1 + y.2.1 * 0,
          (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * y.2.2.1 * 1 + y.2.2.2 * 0) at h1
      change (x.1 * 0 + x.2.1 * 1,
          (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * x.2.2.1 * 0 + x.2.2.2 * 1) =
        (y.1 * 0 + y.2.1 * 1,
          (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * y.2.2.1 * 0 + y.2.2.2 * 1) at h2
      simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
      have hx1 : x.1 = y.1 := (Prod.mk.inj h1).1
      have hx2 : x.2.1 = y.2.1 := (Prod.mk.inj h2).1
      have hc : x.2.2.1 = y.2.2.1 :=
        mul_left_cancel₀ (T1_sub_C_ne_zero w₀) (Prod.mk.inj h1).2
      have hx4 : x.2.2.2 = y.2.2.2 := (Prod.mk.inj h2).2
      exact Prod.ext hx1 (Prod.ext hx2 (Prod.ext hc hx4)),
     by
      intro φ
      have hroot : laurentEval w₀ (weierstrass_ne_zero hw₀) (φ.1 (1, 0)).2 = 0 :=
        (mem_parEnd0Inf_iff w₀ hw₀ φ.1).mp φ.2
      rcases (laurent_dvd_T_sub_C_iff (weierstrass_ne_zero hw₀) _).mp hroot with ⟨c, hc⟩
      refine ⟨((φ.1 (1, 0)).1, (φ.1 (0, 1)).1, c, (φ.1 (0, 1)).2), Subtype.ext ?_⟩
      change matEnd (φ.1 (1, 0)).1 (φ.1 (0, 1)).1
          ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * c) (φ.1 (0, 1)).2 = φ.1
      rw [← hc]
      exact (end_eq_matEnd φ.1).symm⟩

lemma parEnd0InfEquiv_apply (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (t : LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ × LaurentPolynomial ℂ) :
    (parEnd0InfEquiv w₀ hw₀ t).1 =
      matEnd t.1 t.2.1 ((LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) * t.2.2.1) t.2.2.2 := rfl

lemma parEndModuleIso_parE1_parE2 : ParEndModuleIso C2 (parE 1) (parE 2) := by
  let e0 := (parEnd0Equiv 1 w1_mem).symm.trans (parEnd0Equiv 2 w2_mem)
  let eInf := (parEndInfEquiv 1 w1_mem).symm.trans (parEndInfEquiv 2 w2_mem)
  let e0Inf := (parEnd0InfEquiv 1 w1_mem).symm.trans (parEnd0InfEquiv 2 w2_mem)
  refine ⟨e0, eInf, e0Inf, ?_, ?_⟩
  · intro φ ψ hcomm
    obtain ⟨t, rfl⟩ := (parEnd0Equiv 1 w1_mem).surjective φ
    obtain ⟨u, rfl⟩ := (parEnd0InfEquiv 1 w1_mem).surjective ψ
    have h10 := hcomm (1, 0)
    have h01 := hcomm (0, 1)
    rw [parEnd0Equiv_apply, parEnd0InfEquiv_apply] at h10 h01
    change (u.1 * toLaurentHom 1 + u.2.1 * toLaurentHom 0,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) * u.2.2.1 * toLaurentHom 1 +
          u.2.2.2 * toLaurentHom 0) =
      (toLaurentHom (t.1 * 1 + t.2.1 * 0),
        toLaurentHom ((Polynomial.X - Polynomial.C 1) * t.2.2.1 * 1 + t.2.2.2 * 0)) at h10
    change (u.1 * toLaurentHom 0 + u.2.1 * toLaurentHom 1,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) * u.2.2.1 * toLaurentHom 0 +
          u.2.2.2 * toLaurentHom 1) =
      (toLaurentHom (t.1 * 0 + t.2.1 * 1),
        toLaurentHom ((Polynomial.X - Polynomial.C 1) * t.2.2.1 * 0 + t.2.2.2 * 1)) at h01
    simp only [map_zero, mul_one, mul_zero, add_zero, zero_add,
      show toLaurentHom 1 = 1 from map_one toLaurentHom] at h10 h01
    have hu1 : u.1 = toLaurentHom t.1 := congrArg Prod.fst h10
    have hu2 : u.2.1 = toLaurentHom t.2.1 := congrArg Prod.fst h01
    have hu4 : u.2.2.2 = toLaurentHom t.2.2.2 := congrArg Prod.snd h01
    have hu3 : u.2.2.1 = toLaurentHom t.2.2.1 := by
      have h21 := congrArg Prod.snd h10
      rw [map_mul] at h21
      have hl : toLaurentHom (Polynomial.X - Polynomial.C (1 : ℂ)) =
          LaurentPolynomial.T 1 - LaurentPolynomial.C 1 := by
        unfold toLaurentHom; simp
      rw [hl] at h21
      exact mul_left_cancel₀ (T1_sub_C_ne_zero 1) h21
    intro m
    have he0 : e0 (parEnd0Equiv 1 w1_mem t) = parEnd0Equiv 2 w2_mem t := by
      dsimp only [e0, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
    have he0Inf : e0Inf (parEnd0InfEquiv 1 w1_mem u) = parEnd0InfEquiv 2 w2_mem u := by
      dsimp only [e0Inf, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
    rw [he0, he0Inf, parEnd0Equiv_apply, parEnd0InfEquiv_apply]
    change (u.1 * toLaurentHom m.1 + u.2.1 * toLaurentHom m.2,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 2) * u.2.2.1 * toLaurentHom m.1 +
          u.2.2.2 * toLaurentHom m.2) =
      (toLaurentHom (t.1 * m.1 + t.2.1 * m.2),
        toLaurentHom ((Polynomial.X - Polynomial.C 2) * t.2.2.1 * m.1 + t.2.2.2 * m.2))
    simp only [hu1, hu2, hu3, hu4, map_add, map_mul]
    have hl2 : toLaurentHom (Polynomial.X - Polynomial.C (2 : ℂ)) =
        LaurentPolynomial.T 1 - LaurentPolynomial.C 2 := by
      unfold toLaurentHom; simp
    rw [hl2]
  · intro φ ψ hcomm
    obtain ⟨t, rfl⟩ := (parEndInfEquiv 1 w1_mem).surjective φ
    obtain ⟨u, rfl⟩ := (parEnd0InfEquiv 1 w1_mem).surjective ψ
    have h10 := hcomm (1, 0)
    have h01 := hcomm (0, 1)
    rw [parEndInfEquiv_apply, parEnd0InfEquiv_apply] at h10 h01
    change (u.1 * invLaurentHom 1 + u.2.1 * invLaurentHom 0,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) * u.2.2.1 * invLaurentHom 1 +
          u.2.2.2 * invLaurentHom 0) =
      (invLaurentHom (t.1 * 1 + t.2.1 * 0),
        invLaurentHom ((Polynomial.X - Polynomial.C 1⁻¹) * (Polynomial.C 1 * t.2.2.1) * 1 +
          t.2.2.2 * 0)) at h10
    change (u.1 * invLaurentHom 0 + u.2.1 * invLaurentHom 1,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) * u.2.2.1 * invLaurentHom 0 +
          u.2.2.2 * invLaurentHom 1) =
      (invLaurentHom (t.1 * 0 + t.2.1 * 1),
        invLaurentHom ((Polynomial.X - Polynomial.C 1⁻¹) * (Polynomial.C 1 * t.2.2.1) * 0 +
          t.2.2.2 * 1)) at h01
    simp only [map_zero, mul_one, mul_zero, add_zero, zero_add,
      show invLaurentHom 1 = 1 from map_one invLaurentHom] at h10 h01
    have hu1 : u.1 = invLaurentHom t.1 := congrArg Prod.fst h10
    have hu2 : u.2.1 = invLaurentHom t.2.1 := congrArg Prod.fst h01
    have hu4 : u.2.2.2 = invLaurentHom t.2.2.2 := congrArg Prod.snd h01
    have hlin : ∀ (w : ℂ) (hw : w ≠ 0),
        invLaurentHom ((Polynomial.X - Polynomial.C w⁻¹) * Polynomial.C w) =
          -LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 - LaurentPolynomial.C w) := by
      intro w hw
      simp only [invLaurentHom, map_mul, map_sub, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [neg_mul, mul_sub, ← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by ring,
        LaurentPolynomial.T_zero, sub_mul, ← map_mul, inv_mul_cancel₀ hw, map_one]
      ring
    have hu3 : u.2.2.1 = -LaurentPolynomial.T (-1) * invLaurentHom t.2.2.1 := by
      have h21 := congrArg Prod.snd h10
      dsimp only at h21
      rw [show (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹) * (Polynomial.C 1 * t.2.2.1) =
          ((Polynomial.X - Polynomial.C (1 : ℂ)⁻¹) * Polynomial.C 1) * t.2.2.1 by ring,
        map_mul, hlin 1 one_ne_zero] at h21
      have h21' : (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) * u.2.2.1 =
          (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) *
            (-LaurentPolynomial.T (-1) * invLaurentHom t.2.2.1) := by
        rw [h21]; ring
      exact mul_left_cancel₀ (T1_sub_C_ne_zero 1) h21'
    intro m
    have heInf : eInf (parEndInfEquiv 1 w1_mem t) = parEndInfEquiv 2 w2_mem t := by
      dsimp only [eInf, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
    have he0Inf : e0Inf (parEnd0InfEquiv 1 w1_mem u) = parEnd0InfEquiv 2 w2_mem u := by
      dsimp only [e0Inf, LinearEquiv.trans_apply]; rw [LinearEquiv.symm_apply_apply]
    rw [heInf, he0Inf, parEndInfEquiv_apply, parEnd0InfEquiv_apply]
    change (u.1 * invLaurentHom m.1 + u.2.1 * invLaurentHom m.2,
        (LaurentPolynomial.T 1 - LaurentPolynomial.C 2) * u.2.2.1 * invLaurentHom m.1 +
          u.2.2.2 * invLaurentHom m.2) =
      (invLaurentHom (t.1 * m.1 + t.2.1 * m.2),
        invLaurentHom ((Polynomial.X - Polynomial.C 2⁻¹) * (Polynomial.C 2 * t.2.2.1) * m.1 +
          t.2.2.2 * m.2))
    simp only [hu1, hu2, hu3, hu4, map_add, map_mul]
    apply Prod.ext
    · rfl
    · have h2 := hlin 2 (by norm_num)
      simp only [map_mul] at h2
      calc (LaurentPolynomial.T 1 - LaurentPolynomial.C 2) *
            (-LaurentPolynomial.T (-1) * invLaurentHom t.2.2.1) * invLaurentHom m.1 +
            invLaurentHom t.2.2.2 * invLaurentHom m.2
          = (-LaurentPolynomial.T (-1) * (LaurentPolynomial.T 1 - LaurentPolynomial.C 2)) *
              invLaurentHom t.2.2.1 * invLaurentHom m.1 +
              invLaurentHom t.2.2.2 * invLaurentHom m.2 := by ring
        _ = invLaurentHom (Polynomial.X - Polynomial.C 2⁻¹) * invLaurentHom (Polynomial.C 2) *
              invLaurentHom t.2.2.1 * invLaurentHom m.1 +
              invLaurentHom t.2.2.2 * invLaurentHom m.2 := by rw [← h2]
        _ = invLaurentHom (Polynomial.X - Polynomial.C 2⁻¹) *
              (invLaurentHom (Polynomial.C 2) * invLaurentHom t.2.2.1) * invLaurentHom m.1 +
              invLaurentHom t.2.2.2 * invLaurentHom m.2 := by ring

/-! ### Part 4: Line bundles `L_w`, rank-2 involution bundles `invF 1, invF 2`, and exact seqs -/

-- General dual-basis / split construction for the ideal `I = {x | d ∣ (eq x).a}` in
-- `AdjoinRoot (X^2 - C p)` when `p = d * p'` and `u * d + v * p' = 1` with `d ≠ 0`.
section QuadIdealSplit

variable {R : Type} [CommRing R] {p d p' u v : R}

/-- The ideal `{x | d ∣ (adjoinRootEquivQuad p x).a}` in `AdjoinRoot (X^2 - C p)`
when `p = d * p'`. -/
noncomputable def quadIdeal (p d p' : R) (hP : p = d * p') :
    Ideal (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) where
  carrier := Set.ofPred fun x => d ∣ (adjoinRootEquivQuad p x).a
  zero_mem' := by
    change d ∣ (adjoinRootEquivQuad p 0).a
    rw [map_zero]; exact dvd_zero d
  add_mem' := fun {x y} hx hy => by
    change d ∣ (adjoinRootEquivQuad p (x + y)).a
    rw [map_add]
    exact dvd_add hx hy
  smul_mem' := fun r x hx => by
    change d ∣ (adjoinRootEquivQuad p (r * x)).a
    rw [map_mul]
    rcases hx with ⟨a', ha'⟩
    refine ⟨(adjoinRootEquivQuad p r).a * a' +
        p' * (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p x).b, ?_⟩
    change (adjoinRootEquivQuad p r).a * (adjoinRootEquivQuad p x).a +
        p * (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p x).b = _
    rw [ha']
    linear_combination ((adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p x).b) * hP

/-- Exact quotient `(eq x).a / d` for `x ∈ quadIdeal p d p' hP` when `d ≠ 0`. -/
noncomputable def quadIdealQuot (hP : p = d * p') (m : quadIdeal p d p' hP) : R :=
  Classical.choose m.2

lemma quadIdealQuot_spec (hP : p = d * p') (m : quadIdeal p d p' hP) :
    (adjoinRootEquivQuad p m.1).a = d * quadIdealQuot hP m :=
  Classical.choose_spec m.2

lemma quadIdealQuot_unique [IsDomain R] (hP : p = d * p') (hd0 : d ≠ 0)
    (m : quadIdeal p d p' hP) (q : R)
    (hq : (adjoinRootEquivQuad p m.1).a = d * q) : quadIdealQuot hP m = q :=
  mul_left_cancel₀ hd0 ((quadIdealQuot_spec hP m).symm.trans hq)

noncomputable def quadIdealE1 (hP : p = d * p') : quadIdeal p d p' hP :=
  ⟨AdjoinRoot.of _ d, by
    change d ∣ (adjoinRootEquivQuad p (AdjoinRoot.of _ d)).a
    rw [adjoinRootEquivQuad_of]⟩

noncomputable def quadIdealE2 (hP : p = d * p') : quadIdeal p d p' hP :=
  ⟨AdjoinRoot.root _, by
    change d ∣ (adjoinRootEquivQuad p (AdjoinRoot.root _)).a
    rw [adjoinRootEquivQuad_root]; exact dvd_zero d⟩

noncomputable def quadIdealSurj (hP : p = d * p') :
    (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) ×
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) →ₗ[
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)] quadIdeal p d p' hP where
  toFun z := z.1 • quadIdealE1 hP + z.2 • quadIdealE2 hP
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

noncomputable def quadIdealRetr [IsDomain R] (hP : p = d * p') (hd0 : d ≠ 0) (u v : R) :
    quadIdeal p d p' hP →ₗ[AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)]
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) ×
        AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) where
  toFun m :=
    (AdjoinRoot.of _ u * m.1,
      (adjoinRootEquivQuad p).symm
        ⟨v * p' * (adjoinRootEquivQuad p m.1).b, v * quadIdealQuot hP m⟩)
  map_add' m n := by
    have hq : quadIdealQuot hP (m + n) = quadIdealQuot hP m + quadIdealQuot hP n := by
      apply quadIdealQuot_unique hP hd0
      change (adjoinRootEquivQuad p (m.1 + n.1)).a = _
      rw [map_add]
      change (adjoinRootEquivQuad p m.1).a + (adjoinRootEquivQuad p n.1).a = _
      rw [quadIdealQuot_spec hP m, quadIdealQuot_spec hP n]; ring
    apply Prod.ext
    · change AdjoinRoot.of _ u * (m.1 + n.1) =
        AdjoinRoot.of _ u * m.1 + AdjoinRoot.of _ u * n.1
      ring
    · apply (adjoinRootEquivQuad p).injective
      change adjoinRootEquivQuad p ((adjoinRootEquivQuad p).symm
          ⟨v * p' * (adjoinRootEquivQuad p (m.1 + n.1)).b, v * quadIdealQuot hP (m + n)⟩) =
        adjoinRootEquivQuad p ((adjoinRootEquivQuad p).symm
            ⟨v * p' * (adjoinRootEquivQuad p m.1).b, v * quadIdealQuot hP m⟩ +
          (adjoinRootEquivQuad p).symm
            ⟨v * p' * (adjoinRootEquivQuad p n.1).b, v * quadIdealQuot hP n⟩)
      conv_lhs => rw [(adjoinRootEquivQuad p).apply_symm_apply, hq, map_add]
      conv_rhs =>
        rw [map_add, (adjoinRootEquivQuad p).apply_symm_apply,
          (adjoinRootEquivQuad p).apply_symm_apply]
      exact QuadAlg.ext
        (by change v * p' * ((adjoinRootEquivQuad p m.1).b + (adjoinRootEquivQuad p n.1).b) =
              v * p' * (adjoinRootEquivQuad p m.1).b + v * p' * (adjoinRootEquivQuad p n.1).b
            ring)
        (by change v * (quadIdealQuot hP m + quadIdealQuot hP n) =
              v * quadIdealQuot hP m + v * quadIdealQuot hP n
            ring)
  map_smul' r m := by
    have hq : quadIdealQuot hP (r • m) =
        (adjoinRootEquivQuad p r).a * quadIdealQuot hP m +
          p' * (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p m.1).b := by
      apply quadIdealQuot_unique hP hd0
      change (adjoinRootEquivQuad p (r * m.1)).a = _
      rw [map_mul]
      change (adjoinRootEquivQuad p r).a * (adjoinRootEquivQuad p m.1).a +
          p * (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p m.1).b = _
      rw [quadIdealQuot_spec hP m]
      linear_combination ((adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p m.1).b) * hP
    apply Prod.ext
    · change AdjoinRoot.of _ u * (r * m.1) = r * (AdjoinRoot.of _ u * m.1); ring
    · apply (adjoinRootEquivQuad p).injective
      change adjoinRootEquivQuad p ((adjoinRootEquivQuad p).symm
          ⟨v * p' * (adjoinRootEquivQuad p (r * m.1)).b, v * quadIdealQuot hP (r • m)⟩) =
        adjoinRootEquivQuad p (r * (adjoinRootEquivQuad p).symm
          ⟨v * p' * (adjoinRootEquivQuad p m.1).b, v * quadIdealQuot hP m⟩)
      conv_lhs => rw [(adjoinRootEquivQuad p).apply_symm_apply, hq, map_mul]
      conv_rhs => rw [map_mul, (adjoinRootEquivQuad p).apply_symm_apply]
      exact QuadAlg.ext
        (by
          change v * p' * ((adjoinRootEquivQuad p r).a * (adjoinRootEquivQuad p m.1).b +
              (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p m.1).a) =
            (adjoinRootEquivQuad p r).a * (v * p' * (adjoinRootEquivQuad p m.1).b) +
              p * (adjoinRootEquivQuad p r).b * (v * quadIdealQuot hP m)
          rw [quadIdealQuot_spec hP m]
          linear_combination -((adjoinRootEquivQuad p r).b * (v * quadIdealQuot hP m)) * hP)
        (by
          change v * ((adjoinRootEquivQuad p r).a * quadIdealQuot hP m +
              p' * (adjoinRootEquivQuad p r).b * (adjoinRootEquivQuad p m.1).b) =
            (adjoinRootEquivQuad p r).a * (v * quadIdealQuot hP m) +
              (adjoinRootEquivQuad p r).b * (v * p' * (adjoinRootEquivQuad p m.1).b)
          ring)

lemma quadIdealSurj_comp_retr [IsDomain R] (hP : p = d * p') (hd0 : d ≠ 0)
    (huv : u * d + v * p' = 1) :
    (quadIdealSurj hP).comp (quadIdealRetr hP hd0 u v) = LinearMap.id := by
  ext m
  apply (adjoinRootEquivQuad p).injective
  change adjoinRootEquivQuad p
      ((AdjoinRoot.of _ u * m.1) * AdjoinRoot.of _ d +
        (adjoinRootEquivQuad p).symm
          ⟨v * p' * (adjoinRootEquivQuad p m.1).b, v * quadIdealQuot hP m⟩ *
          AdjoinRoot.root _) = adjoinRootEquivQuad p m.1
  rw [map_add, map_mul, map_mul, map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_of,
    RingEquiv.apply_symm_apply, adjoinRootEquivQuad_root]
  apply QuadAlg.ext
  · change ((u * (adjoinRootEquivQuad p m.1).a + p * 0 * (adjoinRootEquivQuad p m.1).b) * d +
        p * (u * (adjoinRootEquivQuad p m.1).b + 0 * (adjoinRootEquivQuad p m.1).a) * 0) +
      (v * p' * (adjoinRootEquivQuad p m.1).b * 0 + p * (v * quadIdealQuot hP m) * 1) =
      (adjoinRootEquivQuad p m.1).a
    rw [quadIdealQuot_spec hP m]
    linear_combination (d * quadIdealQuot hP m) * huv + (v * quadIdealQuot hP m) * hP
  · change ((u * (adjoinRootEquivQuad p m.1).a + p * 0 * (adjoinRootEquivQuad p m.1).b) * 0 +
        (u * (adjoinRootEquivQuad p m.1).b + 0 * (adjoinRootEquivQuad p m.1).a) * d) +
      (v * p' * (adjoinRootEquivQuad p m.1).b * 1 + (v * quadIdealQuot hP m) * 0) =
      (adjoinRootEquivQuad p m.1).b
    linear_combination (adjoinRootEquivQuad p m.1).b * huv

lemma quadIdeal_projective [IsDomain R] (hP : p = d * p') (hd0 : d ≠ 0)
    (huv : u * d + v * p' = 1) :
    Module.Projective (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) (quadIdeal p d p' hP) :=
  Module.Projective.of_split (quadIdealRetr hP hd0 u v) (quadIdealSurj hP)
    (quadIdealSurj_comp_retr hP hd0 huv)

lemma quadIdeal_finite [IsDomain R] (hP : p = d * p') (hd0 : d ≠ 0) (huv : u * d + v * p' = 1) :
    Module.Finite (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)) (quadIdeal p d p' hP) := by
  have hsr := quadIdealSurj_comp_retr hP hd0 huv
  refine Module.Finite.of_surjective (quadIdealSurj hP) fun m => ?_
  exact ⟨quadIdealRetr hP hd0 u v m, congrArg (fun f => f m) hsr⟩

end QuadIdealSplit

/-- Generic `IsBaseChange` criterion from a compatible 2-element split `(r, e1, e2)` and `r'`. -/
lemma isBaseChange_of_compat_split {A A' : Type} [CommRing A] [CommRing A'] (ι : A →+* A')
    {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A' N]
    (loc : M →ₛₗ[ι] N)
    (e1 e2 : M) (r : M →ₗ[A] A × A) (r' : N →ₗ[A'] A' × A')
    (hsr : ∀ m : M, (r m).1 • e1 + (r m).2 • e2 = m)
    (hsr' : ∀ n : N, (r' n).1 • loc e1 + (r' n).2 • loc e2 = n)
    (hcompat : ∀ m : M, r' (loc m) = (ι (r m).1, ι (r m).2)) :
    IsBaseChange ι loc := by
  intro P _ _ g
  refine ⟨{
    toFun := fun n => (r' n).1 • g e1 + (r' n).2 • g e2
    map_add' := fun x y => by simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul]; abel
    map_smul' := fun c x => by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
        smul_add, mul_smul] }, ?_, ?_⟩
  · intro m
    change (r' (loc m)).1 • g e1 + (r' (loc m)).2 • g e2 = g m
    rw [hcompat m]
    dsimp only
    rw [← LinearMap.map_smulₛₗ, ← LinearMap.map_smulₛₗ, ← map_add, hsr m]
  · intro g' hg'
    ext n
    change g' n = (r' n).1 • g e1 + (r' n).2 • g e2
    conv_lhs => rw [← hsr' n, map_add, map_smul, map_smul, hg' e1, hg' e2]

/-- Bézout witness `u * (X - C w) + v * P' = 1` in `ℂ[X]` from `P'.eval w ≠ 0`. -/
lemma bezout_X_sub_C {P' : Polynomial ℂ} {w : ℂ} (hP' : P'.eval w ≠ 0) :
    ∃ (u v : Polynomial ℂ), u * (Polynomial.X - Polynomial.C w) + v * P' = 1 := by
  have hroot : (1 - Polynomial.C (P'.eval w)⁻¹ * P').eval w = 0 := by
    simp [Polynomial.eval_sub, Polynomial.eval_mul, inv_mul_cancel₀ hP']
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨u, hu⟩
  refine ⟨u, Polynomial.C (P'.eval w)⁻¹, ?_⟩
  linear_combination -hu

/-- Explicit line bundle `L_w` for `w ∈ {1, 2}` as a `VectorBundle C2.iota0 C2.iotaInf`. -/
noncomputable def lineM0 (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') : Ideal C2.A0 :=
  quadIdeal C2.poly (Polynomial.X - Polynomial.C w) P' hP

noncomputable def lineMInf (w : ℂ) (Q' : Polynomial ℂ)
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') : Ideal C2.AInf :=
  quadIdeal C2.polyInf (Polynomial.X - Polynomial.C w⁻¹) Q' hQ

lemma toLaurent_P2_factor (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') :
    toLaurentHom C2.poly = (LaurentPolynomial.T 1 - LaurentPolynomial.C w) * toLaurentHom P' := by
  rw [hP, map_mul]
  congr 1
  unfold toLaurentHom; simp

noncomputable def lineM0Inf (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') : Ideal C2.A0Inf :=
  quadIdeal (toLaurentHom C2.poly) (LaurentPolynomial.T 1 - LaurentPolynomial.C w)
    (toLaurentHom P') (toLaurent_P2_factor w P' hP)

/-- Localization map `lineM0 w →ₛₗ lineM0Inf w` with transition cocycle `-w⁻¹ T⁻¹`. -/
noncomputable def lineLoc0 (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') :
    lineM0 w P' hP →ₛₗ[C2.iota0] lineM0Inf w P' hP where
  toFun m :=
    ⟨AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * C2.iota0 m.1, by
      rcases m.2 with ⟨a', ha'⟩
      refine ⟨(-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * toLaurentHom a', ?_⟩
      change (eqA0Inf (AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
        C2.iota0 m.1)).a = _
      rw [map_mul, adjoinRootEquivQuad_of, eqA0Inf_iota0]
      change (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
          toLaurentHom (eqA0 m.1).a + _ * 0 * _ = _
      rw [ha', map_mul]
      have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
          LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
      rw [hl]; ring⟩
  map_add' x y := Subtype.ext (by
    change AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
        C2.iota0 (x.1 + y.1) =
      AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * C2.iota0 x.1 +
      AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * C2.iota0 y.1
    rw [map_add]; ring)
  map_smul' r x := Subtype.ext (by
    change AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
        C2.iota0 (r * x.1) =
      C2.iota0 r *
        (AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * C2.iota0 x.1)
    rw [C2.iota0.map_mul]; ring)

/-- Localization map `lineMInf w →ₛₗ lineM0Inf w`. -/
noncomputable def lineLocInf (w : ℂ) (hw0 : w ≠ 0) (P' Q' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P')
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') :
    lineMInf w Q' hQ →ₛₗ[C2.iotaInf] lineM0Inf w P' hP where
  toFun m := ⟨C2.iotaInf m.1, by
    rcases m.2 with ⟨a', ha'⟩
    refine ⟨(-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * invLaurentHom a', ?_⟩
    change (eqA0Inf (C2.iotaInf m.1)).a = _
    rw [eqA0Inf_iotaInf]
    change invLaurentHom (eqAInf m.1).a = _
    rw [ha', map_mul]
    have hlin : invLaurentHom (Polynomial.X - Polynomial.C w⁻¹) =
        (LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
          (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) := by
      simp only [invLaurentHom, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      rw [Tneg1_sub_C_inv_eq w hw0]; ring
    rw [hlin]; ring⟩
  map_add' x y := Subtype.ext (by
    change C2.iotaInf (x.1 + y.1) = C2.iotaInf x.1 + C2.iotaInf y.1; rw [map_add])
  map_smul' r x := Subtype.ext (by
    change C2.iotaInf (r * x.1) = C2.iotaInf r * C2.iotaInf x.1; rw [map_mul])

lemma lineM0_projective (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    Module.Projective C2.A0 (lineM0 w P' hP) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
  exact quadIdeal_projective hP (Polynomial.X_sub_C_ne_zero w) huv

lemma lineM0_finite (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    Module.Finite C2.A0 (lineM0 w P' hP) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
  exact quadIdeal_finite hP (Polynomial.X_sub_C_ne_zero w) huv

lemma lineMInf_projective (w : ℂ) (Q' : Polynomial ℂ)
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') (hQ' : Q'.eval w⁻¹ ≠ 0) :
    Module.Projective C2.AInf (lineMInf w Q' hQ) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hQ'
  exact quadIdeal_projective hQ (Polynomial.X_sub_C_ne_zero w⁻¹) huv

lemma lineMInf_finite (w : ℂ) (Q' : Polynomial ℂ)
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') (hQ' : Q'.eval w⁻¹ ≠ 0) :
    Module.Finite C2.AInf (lineMInf w Q' hQ) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hQ'
  exact quadIdeal_finite hQ (Polynomial.X_sub_C_ne_zero w⁻¹) huv

lemma lineM0Inf_projective (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    Module.Projective C2.A0Inf (lineM0Inf w P' hP) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
  have huv' : toLaurentHom u * (LaurentPolynomial.T 1 - LaurentPolynomial.C w) +
      toLaurentHom v * toLaurentHom P' = 1 := by
    have h1 := congrArg toLaurentHom huv
    rw [map_add, map_mul, map_mul, map_one] at h1
    have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
        LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
    rwa [hl] at h1
  exact quadIdeal_projective (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w) huv'

lemma lineM0Inf_finite (w : ℂ) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    Module.Finite C2.A0Inf (lineM0Inf w P' hP) := by
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
  have huv' : toLaurentHom u * (LaurentPolynomial.T 1 - LaurentPolynomial.C w) +
      toLaurentHom v * toLaurentHom P' = 1 := by
    have h1 := congrArg toLaurentHom huv
    rw [map_add, map_mul, map_mul, map_one] at h1
    have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
        LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
    rwa [hl] at h1
  exact quadIdeal_finite (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w) huv'

lemma lineBase0 (w : ℂ) (hw0 : w ≠ 0) (P' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0) :
    IsBaseChange C2.iota0 (lineLoc0 w P' hP) := by
  let c0 : C2.A0Inf := AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))
  let c0inv : C2.A0Inf := AdjoinRoot.of _ (-LaurentPolynomial.C w * LaurentPolynomial.T 1)
  have hc0 : c0 * c0inv = 1 := by
    dsimp only [c0, c0inv]
    rw [← map_mul]
    have : (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
        (-LaurentPolynomial.C w * LaurentPolynomial.T 1) = (1 : LaurentPolynomial ℂ) := by
      calc (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
            (-LaurentPolynomial.C w * LaurentPolynomial.T 1)
          = (LaurentPolynomial.C w⁻¹ * LaurentPolynomial.C w) *
              (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by ring
        _ = LaurentPolynomial.C (w⁻¹ * w) * LaurentPolynomial.T ((-1 : ℤ) + 1) := by
            rw [← map_mul, ← LaurentPolynomial.T_add]
        _ = 1 := by rw [inv_mul_cancel₀ hw0, map_one, show (-1 : ℤ) + 1 = 0 by ring,
            LaurentPolynomial.T_zero, mul_one]
    rw [this, map_one]
  let loc0F := lineLoc0 w P' hP
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
  have huv' : toLaurentHom u * (LaurentPolynomial.T 1 - LaurentPolynomial.C w) +
      toLaurentHom v * toLaurentHom P' = 1 := by
    have h1 := congrArg toLaurentHom huv
    rw [map_add, map_mul, map_mul, map_one] at h1
    have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
        LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
    rwa [hl] at h1
  let r0 : lineM0 w P' hP →ₗ[C2.A0] C2.A0 × C2.A0 :=
    quadIdealRetr hP (Polynomial.X_sub_C_ne_zero w) u v
  let r0' : lineM0Inf w P' hP →ₗ[C2.A0Inf] C2.A0Inf × C2.A0Inf :=
    quadIdealRetr (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w)
      (toLaurentHom u) (toLaurentHom v)
  let rScaled : lineM0Inf w P' hP →ₗ[C2.A0Inf] C2.A0Inf × C2.A0Inf :=
    c0inv • r0'
  let e1' : lineM0Inf w P' hP := quadIdealE1 (toLaurent_P2_factor w P' hP)
  let e2' : lineM0Inf w P' hP := quadIdealE2 (toLaurent_P2_factor w P' hP)
  refine isBaseChange_of_compat_split C2.iota0 loc0F
    (quadIdealE1 hP) (quadIdealE2 hP) r0 rScaled ?_ ?_ ?_
  · intro m
    exact congrArg (fun f => f m) (quadIdealSurj_comp_retr hP (Polynomial.X_sub_C_ne_zero w) huv)
  · intro n
    have hn := congrArg (fun f => f n)
      (quadIdealSurj_comp_retr (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w) huv')
    apply Subtype.ext
    have he1 : (loc0F (quadIdealE1 hP)).1 = c0 * e1'.1 := by
      change c0 * C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w)) =
        c0 * AdjoinRoot.of _ (LaurentPolynomial.T 1 - LaurentPolynomial.C w)
      rw [C2_iota0_of]
      have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
          LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
      rw [hl]
    have he2 : (loc0F (quadIdealE2 hP)).1 = c0 * e2'.1 := by
      change c0 * C2.iota0 (AdjoinRoot.root _) = c0 * AdjoinRoot.root _
      rw [C2_iota0_root]
    change (c0inv * (r0' n).1) * (loc0F (quadIdealE1 hP)).1 +
        (c0inv * (r0' n).2) * (loc0F (quadIdealE2 hP)).1 = n.1
    rw [he1, he2]
    have hn1 : (r0' n).1 * e1'.1 + (r0' n).2 * e2'.1 = n.1 :=
      congrArg Subtype.val hn
    calc (c0inv * (r0' n).1) * (c0 * e1'.1) + (c0inv * (r0' n).2) * (c0 * e2'.1)
        = (c0 * c0inv) * ((r0' n).1 * e1'.1 + (r0' n).2 * e2'.1) := by ring
      _ = n.1 := by rw [hc0, one_mul, hn1]
  · intro m
    have hq : quadIdealQuot (toLaurent_P2_factor w P' hP) (loc0F m) =
        (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
          toLaurentHom (quadIdealQuot hP m) := by
      apply quadIdealQuot_unique (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w)
      change (eqA0Inf (c0 * C2.iota0 m.1)).a = _
      dsimp only [c0]
      rw [map_mul, adjoinRootEquivQuad_of, eqA0Inf_iota0]
      change (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
          toLaurentHom (eqA0 m.1).a + _ * 0 * _ = _
      rw [quadIdealQuot_spec hP m, map_mul]
      have hl : toLaurentHom (Polynomial.X - Polynomial.C w) =
          LaurentPolynomial.T 1 - LaurentPolynomial.C w := by unfold toLaurentHom; simp
      rw [hl]; ring
    apply Prod.ext
    · change c0inv * (AdjoinRoot.of _ (toLaurentHom u) * (c0 * C2.iota0 m.1)) =
          C2.iota0 (AdjoinRoot.of _ u * m.1)
      rw [map_mul, C2_iota0_of]
      calc c0inv * (AdjoinRoot.of _ (toLaurentHom u) * (c0 * C2.iota0 m.1))
          = (c0 * c0inv) * (AdjoinRoot.of _ (toLaurentHom u) * C2.iota0 m.1) := by ring
        _ = AdjoinRoot.of _ (toLaurentHom u) * C2.iota0 m.1 := by rw [hc0, one_mul]
    · apply eqA0Inf.injective
      change eqA0Inf (c0inv * (r0' (loc0F m)).2) = eqA0Inf (C2.iota0 (r0 m).2)
      rw [map_mul, eqA0Inf_iota0]
      change eqA0Inf c0inv * eqA0Inf (eqA0Inf.symm
          ⟨toLaurentHom v * toLaurentHom P' * (eqA0Inf (loc0F m).1).b,
            toLaurentHom v * quadIdealQuot (toLaurent_P2_factor w P' hP) (loc0F m)⟩) =
        ⟨toLaurentHom (eqA0 (eqA0.symm
            ⟨v * P' * (eqA0 m.1).b, v * quadIdealQuot hP m⟩)).a,
          toLaurentHom (eqA0 (eqA0.symm
            ⟨v * P' * (eqA0 m.1).b, v * quadIdealQuot hP m⟩)).b⟩
      rw [eqA0Inf.apply_symm_apply, eqA0.apply_symm_apply, hq]
      have hb : (eqA0Inf (loc0F m).1).b =
          (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) * toLaurentHom (eqA0 m.1).b := by
        change (eqA0Inf (c0 * C2.iota0 m.1)).b = _
        dsimp only [c0]
        rw [map_mul, adjoinRootEquivQuad_of, eqA0Inf_iota0]
        change (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
            toLaurentHom (eqA0 m.1).b + 0 * _ = _
        ring
      dsimp only [c0inv]
      rw [hb, adjoinRootEquivQuad_of]
      have hc0val : (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
          (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) =
            (1 : LaurentPolynomial ℂ) := by
        have := congrArg (fun x => (eqA0Inf x).a) hc0
        dsimp only [c0, c0inv] at this
        rw [map_mul, map_one, adjoinRootEquivQuad_of, adjoinRootEquivQuad_of] at this
        change (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
            (-LaurentPolynomial.C w * LaurentPolynomial.T 1) + _ * 0 * 0 = 1 at this
        linear_combination this
      apply QuadAlg.ext
      · change (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            (toLaurentHom v * toLaurentHom P' *
              ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (eqA0 m.1).b)) + _ * 0 * _ =
          toLaurentHom (v * P' * (eqA0 m.1).b)
        simp only [map_mul]
        calc (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              (toLaurentHom v * toLaurentHom P' *
                ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                  toLaurentHom (eqA0 m.1).b)) + _ * 0 * _
            = ((-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))) *
              (toLaurentHom v * toLaurentHom P' * toLaurentHom (eqA0 m.1).b) := by ring
          _ = toLaurentHom v * toLaurentHom P' * toLaurentHom (eqA0 m.1).b := by
              rw [hc0val, one_mul]
      · change (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            (toLaurentHom v *
              ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (quadIdealQuot hP m))) + 0 * _ =
          toLaurentHom (v * quadIdealQuot hP m)
        simp only [map_mul]
        calc (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              (toLaurentHom v *
                ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                  toLaurentHom (quadIdealQuot hP m))) + 0 * _
            = ((-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))) *
              (toLaurentHom v * toLaurentHom (quadIdealQuot hP m)) := by ring
          _ = toLaurentHom v * toLaurentHom (quadIdealQuot hP m) := by
              rw [hc0val, one_mul]

lemma lineBaseInf (w : ℂ) (hw0 : w ≠ 0) (P' Q' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P')
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') (hQ' : Q'.eval w⁻¹ ≠ 0) :
    IsBaseChange C2.iotaInf (lineLocInf w hw0 P' Q' hP hQ) := by
  let locInfF := lineLocInf w hw0 P' Q' hP hQ
  obtain ⟨u, v, huv⟩ := bezout_X_sub_C hQ'
  let dInf : LaurentPolynomial ℂ := invLaurentHom (Polynomial.X - Polynomial.C w⁻¹)
  have hdInf : dInf = (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
      (LaurentPolynomial.T 1 - LaurentPolynomial.C w) := by
    dsimp only [dInf]
    simp only [invLaurentHom, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    exact Tneg1_sub_C_inv_eq w hw0
  have hP'_eq : invLaurentHom Q' =
      LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
        (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * toLaurentHom P' := by
    have hQglue : invLaurentHom C2.polyInf =
        LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) * toLaurentHom C2.poly := Q2_glue
    rw [hQ, map_mul, toLaurent_P2_factor w P' hP] at hQglue
    change dInf * invLaurentHom Q' = _ at hQglue
    rw [hdInf] at hQglue
    have hc0val : (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
        (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) =
          (1 : LaurentPolynomial ℂ) := by
      calc (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))
          = (LaurentPolynomial.C w * LaurentPolynomial.C w⁻¹) *
              (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
        _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw0, map_one, ← LaurentPolynomial.T_add,
            show (1 : ℤ) + -1 = 0 by ring, LaurentPolynomial.T_zero, mul_one]
    have hmul : (LaurentPolynomial.T 1 - LaurentPolynomial.C w) * invLaurentHom Q' =
        (LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
          (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
            (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * toLaurentHom P') := by
      calc (LaurentPolynomial.T 1 - LaurentPolynomial.C w) * invLaurentHom Q'
          = ((-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))) *
            ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * invLaurentHom Q') := by
              rw [hc0val, one_mul]
        _ = (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
              (LaurentPolynomial.T 1 - LaurentPolynomial.C w) * invLaurentHom Q') := by ring
        _ = (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
              ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * toLaurentHom P')) := by
              rw [hQglue]
        _ = (LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
            (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
              (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * toLaurentHom P') := by ring
    exact mul_left_cancel₀ (T1_sub_C_ne_zero w) hmul
  have hc0val : (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
      (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) =
        (1 : LaurentPolynomial ℂ) := by
    calc (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
          (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))
        = (LaurentPolynomial.C w * LaurentPolynomial.C w⁻¹) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw0, map_one, ← LaurentPolynomial.T_add,
          show (1 : ℤ) + -1 = 0 by ring, LaurentPolynomial.T_zero, mul_one]
  have hT3 : (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) * LaurentPolynomial.T (-3) = 1 := by
    rw [← LaurentPolynomial.T_add]; norm_num
  let rInf : lineMInf w Q' hQ →ₗ[C2.AInf] C2.AInf × C2.AInf :=
    quadIdealRetr hQ (Polynomial.X_sub_C_ne_zero w⁻¹) u v
  -- Build r' on lineM0Inf matching C2.iotaInf ∘ rInf directly!
  let rInf' : lineM0Inf w P' hP →ₗ[C2.A0Inf] C2.A0Inf × C2.A0Inf :=
    { toFun := fun n =>
        (AdjoinRoot.of _ (invLaurentHom u) * n.1,
          eqA0Inf.symm
            ⟨invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf n.1).b,
              invLaurentHom v * LaurentPolynomial.T (-3) *
                (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n⟩)
      map_add' := fun x y => by
        have hq : quadIdealQuot (toLaurent_P2_factor w P' hP) (x + y) =
            quadIdealQuot (toLaurent_P2_factor w P' hP) x +
              quadIdealQuot (toLaurent_P2_factor w P' hP) y := by
          apply quadIdealQuot_unique (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w)
          change (eqA0Inf (x.1 + y.1)).a = _
          rw [map_add]
          change (eqA0Inf x.1).a + (eqA0Inf y.1).a = _
          rw [quadIdealQuot_spec _ x, quadIdealQuot_spec _ y]; ring
        apply Prod.ext
        · change AdjoinRoot.of _ (invLaurentHom u) * (x.1 + y.1) =
            AdjoinRoot.of _ (invLaurentHom u) * x.1 + AdjoinRoot.of _ (invLaurentHom u) * y.1
          ring
        · apply eqA0Inf.injective
          dsimp only [Prod.snd_add]
          have hadd : (x + y).1 = x.1 + y.1 := rfl
          conv_lhs => rw [eqA0Inf.apply_symm_apply, hq, hadd, map_add]
          conv_rhs => rw [map_add, eqA0Inf.apply_symm_apply, eqA0Inf.apply_symm_apply]
          exact QuadAlg.ext
            (by
              change invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
                  ((eqA0Inf x.1).b + (eqA0Inf y.1).b) =
                invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf x.1).b +
                invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf y.1).b
              ring)
            (by
              change invLaurentHom v * LaurentPolynomial.T (-3) *
                  (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                  (quadIdealQuot _ x + quadIdealQuot _ y) =
                invLaurentHom v * LaurentPolynomial.T (-3) *
                  (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * quadIdealQuot _ x +
                invLaurentHom v * LaurentPolynomial.T (-3) *
                  (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * quadIdealQuot _ y
              ring)
      map_smul' := fun r n => by
        have hq : quadIdealQuot (toLaurent_P2_factor w P' hP) (r • n) =
            (eqA0Inf r).a * quadIdealQuot (toLaurent_P2_factor w P' hP) n +
              toLaurentHom P' * (eqA0Inf r).b * (eqA0Inf n.1).b := by
          apply quadIdealQuot_unique (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w)
          change (eqA0Inf (r * n.1)).a = _
          rw [map_mul]
          change (eqA0Inf r).a * (eqA0Inf n.1).a +
              toLaurentHom C2.poly * (eqA0Inf r).b * (eqA0Inf n.1).b = _
          rw [quadIdealQuot_spec _ n]
          linear_combination ((eqA0Inf r).b * (eqA0Inf n.1).b) * (toLaurent_P2_factor w P' hP)
        apply Prod.ext
        · change AdjoinRoot.of _ (invLaurentHom u) * (r * n.1) =
            r * (AdjoinRoot.of _ (invLaurentHom u) * n.1); ring
        · apply eqA0Inf.injective
          dsimp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          have hsmul : (r • n).1 = r * n.1 := rfl
          conv_lhs => rw [eqA0Inf.apply_symm_apply, hq, hsmul, map_mul]
          conv_rhs => rw [map_mul, eqA0Inf.apply_symm_apply]
          apply QuadAlg.ext
          · change invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
                ((eqA0Inf r).a * (eqA0Inf n.1).b + (eqA0Inf r).b * (eqA0Inf n.1).a) =
              (eqA0Inf r).a * (invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
                (eqA0Inf n.1).b) +
              toLaurentHom C2.poly * (eqA0Inf r).b *
                (invLaurentHom v * LaurentPolynomial.T (-3) *
                  (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                  quadIdealQuot (toLaurent_P2_factor w P' hP) n)
            rw [quadIdealQuot_spec _ n]
            have hP2f := toLaurent_P2_factor w P' hP
            have hT3' : (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) *
                (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3)) =
                LaurentPolynomial.T (-3) := by rw [← mul_assoc, hT3, one_mul]
            rw [hP'_eq]
            have hmid :
                invLaurentHom v * LaurentPolynomial.T 3 *
                  (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
                    (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * toLaurentHom P') *
                  ((eqA0Inf r).a * (eqA0Inf n.1).b +
                    (eqA0Inf r).b * ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
                      quadIdealQuot (toLaurent_P2_factor w P' hP) n)) =
                (eqA0Inf r).a * (invLaurentHom v * LaurentPolynomial.T 3 *
                    (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
                      (-LaurentPolynomial.C w * LaurentPolynomial.T 1) * toLaurentHom P') *
                    (eqA0Inf n.1).b) +
                  ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * toLaurentHom P') *
                    (eqA0Inf r).b *
                    (invLaurentHom v * LaurentPolynomial.T (-3) *
                      (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                      quadIdealQuot (toLaurent_P2_factor w P' hP) n) := by
              linear_combination
                (invLaurentHom v * (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                  toLaurentHom P' * (eqA0Inf r).b *
                  ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
                    quadIdealQuot (toLaurent_P2_factor w P' hP) n)) * hT3'
            linear_combination hmid - ((eqA0Inf r).b *
              (invLaurentHom v * LaurentPolynomial.T (-3) *
                (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n)) * hP2f
          · change invLaurentHom v * LaurentPolynomial.T (-3) *
                (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                ((eqA0Inf r).a * quadIdealQuot (toLaurent_P2_factor w P' hP) n +
                  toLaurentHom P' * (eqA0Inf r).b * (eqA0Inf n.1).b) =
              (eqA0Inf r).a * (invLaurentHom v * LaurentPolynomial.T (-3) *
                (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n) +
              (eqA0Inf r).b * (invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
                (eqA0Inf n.1).b)
            rw [hP'_eq]
            have hT3' : (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) *
                (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3)) =
                LaurentPolynomial.T (-3) := by rw [← mul_assoc, hT3, one_mul]
            linear_combination -(invLaurentHom v *
              (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              toLaurentHom P' * (eqA0Inf r).b * (eqA0Inf n.1).b) * hT3' }
  refine isBaseChange_of_compat_split C2.iotaInf locInfF
    (quadIdealE1 hQ) (quadIdealE2 hQ) rInf rInf' ?_ ?_ ?_
  · intro m
    exact congrArg (fun f => f m)
      (quadIdealSurj_comp_retr hQ (Polynomial.X_sub_C_ne_zero w⁻¹) huv)
  · intro n
    apply Subtype.ext
    apply eqA0Inf.injective
    change eqA0Inf ((rInf' n).1 * C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹)) +
      (rInf' n).2 * C2.iotaInf (AdjoinRoot.root _)) = eqA0Inf n.1
    rw [C2_iotaInf_of, C2_iotaInf_root]
    dsimp only [rInf', LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add, map_mul, map_mul, map_mul, map_mul, adjoinRootEquivQuad_of,
      adjoinRootEquivQuad_of, RingEquiv.apply_symm_apply, adjoinRootEquivQuad_of,
      adjoinRootEquivQuad_root]
    have huvI : invLaurentHom u * dInf + invLaurentHom v * invLaurentHom Q' = 1 := by
      have := congrArg invLaurentHom huv
      simpa [dInf, map_add, map_mul, map_one] using this
    apply QuadAlg.ext
    · change ((invLaurentHom u * (eqA0Inf n.1).a + _ * 0 * _) * dInf + _ * 0) +
        ((invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf n.1).b) *
          (LaurentPolynomial.T (-3) * 0 + _ * 0 * 1) +
         toLaurentHom C2.poly * (invLaurentHom v * LaurentPolynomial.T (-3) *
          (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
          quadIdealQuot (toLaurent_P2_factor w P' hP) n) *
          (LaurentPolynomial.T (-3) * 1 + 0 * 0)) = (eqA0Inf n.1).a
      simp only [mul_zero, zero_mul, add_zero, mul_one]
      rw [quadIdealQuot_spec _ n]
      have hP2f := toLaurent_P2_factor w P' hP
      have hterm : toLaurentHom P' *
          (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
            (-LaurentPolynomial.C w * LaurentPolynomial.T 1)) = invLaurentHom Q' := by
        rw [hP'_eq]; ring
      have hlhs : invLaurentHom u * ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
            quadIdealQuot (toLaurent_P2_factor w P' hP) n) * dInf +
          ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * toLaurentHom P') *
            (invLaurentHom v * LaurentPolynomial.T (-3) *
              (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              quadIdealQuot (toLaurent_P2_factor w P' hP) n) *
            LaurentPolynomial.T (-3) =
          (LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
            quadIdealQuot (toLaurent_P2_factor w P' hP) n := by
        calc invLaurentHom u * ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
              quadIdealQuot (toLaurent_P2_factor w P' hP) n) * dInf +
            ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) * toLaurentHom P') *
              (invLaurentHom v * LaurentPolynomial.T (-3) *
                (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n) *
              LaurentPolynomial.T (-3)
            = (invLaurentHom u * dInf + invLaurentHom v *
                (toLaurentHom P' * (LaurentPolynomial.T (-3) * LaurentPolynomial.T (-3) *
                  (-LaurentPolynomial.C w * LaurentPolynomial.T 1)))) *
              ((LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n) := by ring
          _ = (LaurentPolynomial.T 1 - LaurentPolynomial.C w) *
                quadIdealQuot (toLaurent_P2_factor w P' hP) n := by rw [hterm, huvI, one_mul]
      linear_combination hlhs + (invLaurentHom v * LaurentPolynomial.T (-3) *
        (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
        quadIdealQuot (toLaurent_P2_factor w P' hP) n) * LaurentPolynomial.T (-3) * hP2f
    · change ((invLaurentHom u * (eqA0Inf n.1).a + _ * 0 * _) * 0 +
          (invLaurentHom u * (eqA0Inf n.1).b + 0 * _) * dInf) +
        ((invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf n.1).b) *
          (LaurentPolynomial.T (-3) * 1 + 0 * 0) +
         _ * (LaurentPolynomial.T (-3) * 0 + _ * 0 * 1)) = (eqA0Inf n.1).b
      calc ((invLaurentHom u * (eqA0Inf n.1).a + _ * 0 * _) * 0 +
            (invLaurentHom u * (eqA0Inf n.1).b + 0 * _) * dInf) +
          ((invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' * (eqA0Inf n.1).b) *
            (LaurentPolynomial.T (-3) * 1 + 0 * 0) +
           _ * (LaurentPolynomial.T (-3) * 0 + _ * 0 * 1))
          = (invLaurentHom u * dInf +
              (LaurentPolynomial.T 3 * LaurentPolynomial.T (-3)) *
                (invLaurentHom v * invLaurentHom Q')) * (eqA0Inf n.1).b := by ring
        _ = (eqA0Inf n.1).b := by rw [hT3, one_mul, huvI, one_mul]
  · intro m
    have hq : quadIdealQuot (toLaurent_P2_factor w P' hP) (locInfF m) =
        (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
          invLaurentHom (quadIdealQuot hQ m) := by
      apply quadIdealQuot_unique (toLaurent_P2_factor w P' hP) (T1_sub_C_ne_zero w)
      change (eqA0Inf (C2.iotaInf m.1)).a = _
      rw [eqA0Inf_iotaInf]
      change invLaurentHom (eqAInf m.1).a = _
      rw [quadIdealQuot_spec hQ m, map_mul]
      change dInf * invLaurentHom (quadIdealQuot hQ m) = _
      rw [hdInf]; ring
    apply Prod.ext
    · change AdjoinRoot.of _ (invLaurentHom u) * C2.iotaInf m.1 =
        C2.iotaInf (AdjoinRoot.of _ u * m.1)
      rw [map_mul, C2_iotaInf_of]
    · apply eqA0Inf.injective
      change eqA0Inf (rInf' (locInfF m)).2 = eqA0Inf (C2.iotaInf (rInf m).2)
      rw [eqA0Inf_iotaInf]
      change eqA0Inf (eqA0Inf.symm
          ⟨invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
              (eqA0Inf (locInfF m).1).b,
            invLaurentHom v * LaurentPolynomial.T (-3) *
              (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              quadIdealQuot (toLaurent_P2_factor w P' hP) (locInfF m)⟩) =
        ⟨invLaurentHom (eqAInf (eqAInf.symm
            ⟨v * Q' * (eqAInf m.1).b, v * quadIdealQuot hQ m⟩)).a,
          LaurentPolynomial.T (-3) * invLaurentHom (eqAInf (eqAInf.symm
            ⟨v * Q' * (eqAInf m.1).b, v * quadIdealQuot hQ m⟩)).b⟩
      rw [eqA0Inf.apply_symm_apply, eqAInf.apply_symm_apply, hq]
      have hb : (eqA0Inf (locInfF m).1).b =
          LaurentPolynomial.T (-3) * invLaurentHom (eqAInf m.1).b := by
        change (eqA0Inf (C2.iotaInf m.1)).b = _
        rw [eqA0Inf_iotaInf]
      rw [hb]
      apply QuadAlg.ext
      · change invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
            (LaurentPolynomial.T (-3) * invLaurentHom (eqAInf m.1).b) =
          invLaurentHom (v * Q' * (eqAInf m.1).b)
        simp only [map_mul]
        calc invLaurentHom v * LaurentPolynomial.T 3 * invLaurentHom Q' *
              (LaurentPolynomial.T (-3) * invLaurentHom (eqAInf m.1).b)
            = (LaurentPolynomial.T 3 * LaurentPolynomial.T (-3)) *
              (invLaurentHom v * invLaurentHom Q' * invLaurentHom (eqAInf m.1).b) := by ring
          _ = invLaurentHom v * invLaurentHom Q' * invLaurentHom (eqAInf m.1).b := by
              rw [hT3, one_mul]
      · change invLaurentHom v * LaurentPolynomial.T (-3) *
            (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
            ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
              invLaurentHom (quadIdealQuot hQ m)) =
          LaurentPolynomial.T (-3) * invLaurentHom (v * quadIdealQuot hQ m)
        simp only [map_mul]
        calc invLaurentHom v * LaurentPolynomial.T (-3) *
              (-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
              ((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                invLaurentHom (quadIdealQuot hQ m))
            = ((-LaurentPolynomial.C w * LaurentPolynomial.T 1) *
                (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1))) *
              (LaurentPolynomial.T (-3) *
                (invLaurentHom v * invLaurentHom (quadIdealQuot hQ m))) := by ring
          _ = LaurentPolynomial.T (-3) *
                (invLaurentHom v * invLaurentHom (quadIdealQuot hQ m)) := by rw [hc0val, one_mul]

lemma isBaseChange_self {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R') :
    IsBaseChange i
      (⟨⟨i, map_add i⟩, map_mul i⟩ : R →ₛₗ[i] R') := by
  intro P _ _ g
  refine ⟨⟨⟨fun r => r • g 1, fun x y => add_smul x y (g 1)⟩,
      fun r x => mul_smul r x (g 1)⟩, ?_, ?_⟩
  · intro m
    change i m • g 1 = g m
    rw [← LinearMap.map_smulₛₗ, smul_eq_mul, mul_one]
  · intro g' hg'
    apply LinearMap.ext
    intro r
    have h1 := hg' 1
    change g' (i 1) = g 1 at h1
    rw [map_one] at h1
    change g' r = r • g 1
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]

lemma isBaseChange_prod {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R')
    {M1 N1 M2 N2 : Type} [AddCommGroup M1] [Module R M1] [AddCommGroup N1] [Module R' N1]
    [AddCommGroup M2] [Module R M2] [AddCommGroup N2] [Module R' N2]
    {loc1 : M1 →ₛₗ[i] N1} {loc2 : M2 →ₛₗ[i] N2}
    (hb1 : IsBaseChange i loc1) (hb2 : IsBaseChange i loc2) :
    IsBaseChange i
      (⟨⟨fun x : M1 × M2 => (loc1 x.1, loc2 x.2),
        fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun r x => Prod.ext (loc1.map_smul' r x.1) (loc2.map_smul' r x.2)⟩ :
        (M1 × M2) →ₛₗ[i] (N1 × N2)) := by
  intro P _ _ g
  let g1 : M1 →ₛₗ[i] P :=
    ⟨⟨fun m => g (m, 0), fun x y => by rw [← map_add]; congr 1; ext <;> simp⟩,
      fun r m => by
        change g (r • m, 0) = i r • g (m, 0)
        have : (r • m, (0 : M2)) = r • (m, (0 : M2)) := by ext <;> simp
        rw [this, LinearMap.map_smulₛₗ]⟩
  let g2 : M2 →ₛₗ[i] P :=
    ⟨⟨fun m => g (0, m), fun x y => by rw [← map_add]; congr 1; ext <;> simp⟩,
      fun r m => by
        change g (0, r • m) = i r • g (0, m)
        have : ((0 : M1), r • m) = r • ((0 : M1), m) := by ext <;> simp
        rw [this, LinearMap.map_smulₛₗ]⟩
  obtain ⟨g1', hg1', hu1⟩ := hb1 P g1
  obtain ⟨g2', hg2', hu2⟩ := hb2 P g2
  refine ⟨{
    toFun := fun x => g1' x.1 + g2' x.2
    map_add' := fun x y => by
      change g1' (x.1 + y.1) + g2' (x.2 + y.2) = (g1' x.1 + g2' x.2) + (g1' y.1 + g2' y.2)
      rw [map_add, map_add]; abel
    map_smul' := fun r x => by
      change g1' (r • x.1) + g2' (r • x.2) = r • (g1' x.1 + g2' x.2)
      rw [map_smul, map_smul, smul_add] }, ?_, ?_⟩
  · intro m
    change g1' (loc1 m.1) + g2' (loc2 m.2) = g m
    rw [hg1', hg2']
    change g (m.1, 0) + g (0, m.2) = g m
    rw [← map_add]; congr 1; ext <;> simp
  · intro g' hg'
    let h1 : N1 →ₗ[R'] P :=
      ⟨⟨fun n => g' (n, 0), fun x y => by rw [← map_add]; congr 1; ext <;> simp⟩,
        fun r n => by
          change g' (r • n, 0) = r • g' (n, 0)
          have : (r • n, (0 : N2)) = r • (n, (0 : N2)) := by ext <;> simp
          rw [this, map_smul]⟩
    let h2 : N2 →ₗ[R'] P :=
      ⟨⟨fun n => g' (0, n), fun x y => by rw [← map_add]; congr 1; ext <;> simp⟩,
        fun r n => by
          change g' (0, r • n) = r • g' (0, n)
          have : ((0 : N1), r • n) = r • ((0 : N1), n) := by ext <;> simp
          rw [this, map_smul]⟩
    have hh1 : h1 = g1' := hu1 h1 fun m => by
      have := hg' (m, 0)
      simpa [h1, g1] using this
    have hh2 : h2 = g2' := hu2 h2 fun m => by
      have := hg' (0, m)
      simpa [h2, g2] using this
    apply LinearMap.ext
    intro x
    have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    conv_lhs => rw [hx, map_add]
    change h1 x.1 + h2 x.2 = g1' x.1 + g2' x.2
    rw [hh1, hh2]

/-- Build the rank-2 involution-invariant bundle `F(w) = L_w ⊕ 𝒪_X` on `C2`. -/
noncomputable def mkInvF (w : ℂ) (hw0 : w ≠ 0)
    (P' Q' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w) * P') (hP' : P'.eval w ≠ 0)
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w⁻¹) * Q') (hQ' : Q'.eval w⁻¹ ≠ 0) :
    InvolutionBundle C2 :=
  have : Module.Finite C2.A0 (lineM0 w P' hP) := lineM0_finite w P' hP hP'
  have : Module.Projective C2.A0 (lineM0 w P' hP) := lineM0_projective w P' hP hP'
  have : Module.Finite C2.AInf (lineMInf w Q' hQ) := lineMInf_finite w Q' hQ hQ'
  have : Module.Projective C2.AInf (lineMInf w Q' hQ) := lineMInf_projective w Q' hQ hQ'
  have : Module.Finite C2.A0Inf (lineM0Inf w P' hP) := lineM0Inf_finite w P' hP hP'
  have : Module.Projective C2.A0Inf (lineM0Inf w P' hP) := lineM0Inf_projective w P' hP hP'
  let loc0L : lineM0 w P' hP →ₛₗ[C2.iota0] lineM0Inf w P' hP := lineLoc0 w P' hP
  let locInfL : lineMInf w Q' hQ →ₛₗ[C2.iotaInf] lineM0Inf w P' hP := lineLocInf w hw0 P' Q' hP hQ
  let B : VectorBundle C2.iota0 C2.iotaInf :=
    { M0 := lineM0 w P' hP × C2.A0
      MInf := lineMInf w Q' hQ × C2.AInf
      M0Inf := lineM0Inf w P' hP × C2.A0Inf
      loc0 := ⟨⟨fun x => (loc0L x.1, C2.iota0 x.2),
          fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun r x => Prod.ext (loc0L.map_smul' r x.1) (map_mul _ _ _)⟩
      locInf := ⟨⟨fun x => (locInfL x.1, C2.iotaInf x.2),
          fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun r x => Prod.ext (locInfL.map_smul' r x.1) (map_mul _ _ _)⟩
      base0 := isBaseChange_prod C2.iota0 (lineBase0 w hw0 P' hP hP') (isBaseChange_self C2.iota0)
      baseInf := isBaseChange_prod C2.iotaInf (lineBaseInf w hw0 P' Q' hP hQ hQ')
        (isBaseChange_self C2.iotaInf)
      fin0 := inferInstance
      proj0 := inferInstance
      finInf := inferInstance
      projInf := inferInstance
      fin0Inf := inferInstance
      proj0Inf := inferInstance }
  let hsig0_mem : ∀ m : lineM0 w P' hP, C2.sigma0 m.1 ∈ lineM0 w P' hP := fun m => by
    change (Polynomial.X - Polynomial.C w) ∣ (eqA0 (C2.sigma0 m.1)).a
    rw [eqA0_sigma0]
    exact m.2
  let hsigInf_mem : ∀ m : lineMInf w Q' hQ, C2.sigmaInf m.1 ∈ lineMInf w Q' hQ := fun m => by
    change (Polynomial.X - Polynomial.C w⁻¹) ∣ (eqAInf (C2.sigmaInf m.1)).a
    rw [eqAInf_sigmaInf]
    exact m.2
  let hsig0Inf_mem : ∀ m : lineM0Inf w P' hP, C2.sigma0Inf m.1 ∈ lineM0Inf w P' hP := fun m => by
    change (LaurentPolynomial.T 1 - LaurentPolynomial.C w) ∣ (eqA0Inf (C2.sigma0Inf m.1)).a
    rw [eqA0Inf_sigma0Inf]
    exact m.2
  let hsig_sq : ∀ {R : Type} [CommRing R] (p : R)
      (x : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p)),
      quadInvolution p (quadInvolution p x) = x := fun p x => by
    apply (adjoinRootEquivQuad p).injective
    rw [adjoinRootEquivQuad_involution, adjoinRootEquivQuad_involution]
    exact QuadAlg.ext rfl (neg_neg _)
  { bundle := B
    tau0 := ⟨⟨fun x => (⟨C2.sigma0 x.1.1, hsig0_mem x.1⟩, C2.sigma0 x.2),
        fun _ _ => Prod.ext (Subtype.ext (map_add _ _ _)) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (Subtype.ext (map_mul _ _ _)) (map_mul _ _ _)⟩
    tauInf := ⟨⟨fun x => (⟨C2.sigmaInf x.1.1, hsigInf_mem x.1⟩, C2.sigmaInf x.2),
        fun _ _ => Prod.ext (Subtype.ext (map_add _ _ _)) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (Subtype.ext (map_mul _ _ _)) (map_mul _ _ _)⟩
    tau0Inf := ⟨⟨fun x => (⟨C2.sigma0Inf x.1.1, hsig0Inf_mem x.1⟩, C2.sigma0Inf x.2),
        fun _ _ => Prod.ext (Subtype.ext (map_add _ _ _)) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (Subtype.ext (map_mul _ _ _)) (map_mul _ _ _)⟩
    tau0_sq := fun x => Prod.ext (Subtype.ext (hsig_sq C2.poly x.1.1)) (hsig_sq C2.poly x.2)
    tauInf_sq := fun x =>
      Prod.ext (Subtype.ext (hsig_sq C2.polyInf x.1.1)) (hsig_sq C2.polyInf x.2)
    tau0Inf_sq := fun x =>
      Prod.ext (Subtype.ext (hsig_sq _ x.1.1)) (hsig_sq _ x.2)
    tau_loc0 := fun x => by
      apply Prod.ext
      · apply Subtype.ext
        apply eqA0Inf.injective
        change eqA0Inf (C2.sigma0Inf
            (AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
              C2.iota0 x.1.1)) =
          eqA0Inf (AdjoinRoot.of _ (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
            C2.iota0 (C2.sigma0 x.1.1))
        rw [eqA0Inf_sigma0Inf, eqA0Inf.map_mul, eqA0Inf.map_mul, adjoinRootEquivQuad_of,
          eqA0Inf_iota0, eqA0Inf_iota0, eqA0_sigma0]
        exact QuadAlg.ext
          (by
            change (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (eqA0 x.1.1).a + _ * 0 * _ =
              (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (eqA0 x.1.1).a + _ * 0 * _
            ring)
          (by
            change -((-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (eqA0 x.1.1).b + 0 * _) =
              (-LaurentPolynomial.C w⁻¹ * LaurentPolynomial.T (-1)) *
                toLaurentHom (-(eqA0 x.1.1).b) + 0 * _
            rw [map_neg]; ring)
      · apply eqA0Inf.injective
        change eqA0Inf (C2.sigma0Inf (C2.iota0 x.2)) = eqA0Inf (C2.iota0 (C2.sigma0 x.2))
        rw [eqA0Inf_sigma0Inf, eqA0Inf_iota0, eqA0Inf_iota0, eqA0_sigma0]
        exact QuadAlg.ext rfl (map_neg toLaurentHom _).symm
    tau_locInf := fun x => by
      apply Prod.ext
      · apply Subtype.ext
        apply eqA0Inf.injective
        change eqA0Inf (C2.sigma0Inf (C2.iotaInf x.1.1)) =
          eqA0Inf (C2.iotaInf (C2.sigmaInf x.1.1))
        rw [eqA0Inf_sigma0Inf, eqA0Inf_iotaInf, eqA0Inf_iotaInf, eqAInf_sigmaInf]
        exact QuadAlg.ext rfl (by simp [map_neg])
      · apply eqA0Inf.injective
        change eqA0Inf (C2.sigma0Inf (C2.iotaInf x.2)) = eqA0Inf (C2.iotaInf (C2.sigmaInf x.2))
        rw [eqA0Inf_sigma0Inf, eqA0Inf_iotaInf, eqA0Inf_iotaInf, eqAInf_sigmaInf]
        exact QuadAlg.ext rfl (by simp [map_neg]) }

noncomputable def F1 : InvolutionBundle C2 :=
  mkInvF 1 one_ne_zero P2_div1 Q2_div1 P2_eq_div1 P2_div1_eval1 Q2_eq_div1' Q2_div1_eval1'

noncomputable def F2 : InvolutionBundle C2 :=
  mkInvF 2 (by norm_num) P2_div2 Q2_div2 P2_eq_div2 P2_div2_eval2 Q2_eq_div2 Q2_div2_eval2

/-- Auxiliary lemma: `x ∈ ker (ev0 w) • (M × A0)` for `M = lineM0 w₀` characterized cleanly. -/
lemma mem_ker_ev0_smul_lineM0_prod (w₀ w : ℂ) (hw : w ∈ C2.WeierstrassPoints)
    (P' : Polynomial ℂ) (hP : C2.poly = (Polynomial.X - Polynomial.C w₀) * P')
    (hP' : P'.eval w₀ ≠ 0) (x : lineM0 w₀ P' hP × C2.A0) :
    x ∈ RingHom.ker (C2.ev0 w hw) • (⊤ : Submodule C2.A0 (lineM0 w₀ P' hP × C2.A0)) ↔
      ((if w = w₀ then (eqA0 x.1.1).b.eval w₀ = 0
        else (eqA0 x.1.1).a.eval w = 0) ∧ (eqA0 x.2).a.eval w = 0) := by
  have hmem_ker : ∀ r : C2.A0, r ∈ RingHom.ker (C2.ev0 w hw) ↔ (eqA0 r).a.eval w = 0 := by
    intro r
    rw [RingHom.mem_ker, ev0_eq_eval_a]
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      have hr0 : (eqA0 r).a.eval w = 0 := (hmem_ker r).mp hr
      constructor
      · split_ifs with hww
        · subst hww
          change (eqA0 (r * y.1.1)).b.eval w = 0
          rw [map_mul]
          change ((eqA0 r).a * (eqA0 y.1.1).b + (eqA0 r).b * (eqA0 y.1.1).a).eval w = 0
          rcases y.1.2 with ⟨a', ha'⟩
          rw [ha']
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, hr0]
        · change (eqA0 (r * y.1.1)).a.eval w = 0
          rw [map_mul]
          change ((eqA0 r).a * (eqA0 y.1.1).a + P2 * (eqA0 r).b * (eqA0 y.1.1).b).eval w = 0
          have hPw : P2.eval w = 0 := hw
          simp [Polynomial.eval_add, Polynomial.eval_mul, hr0, hPw]
      · change (eqA0 (r * y.2)).a.eval w = 0
        rw [map_mul]
        change ((eqA0 r).a * (eqA0 y.2).a + P2 * (eqA0 r).b * (eqA0 y.2).b).eval w = 0
        have hPw : P2.eval w = 0 := hw
        simp [Polynomial.eval_add, Polynomial.eval_mul, hr0, hPw]
    · intro y z hy hz
      refine ⟨?_, by
        change (eqA0 (y.2 + z.2)).a.eval w = 0
        rw [map_add]
        change ((eqA0 y.2).a + (eqA0 z.2).a).eval w = 0
        simp [Polynomial.eval_add, hy.2, hz.2]⟩
      split_ifs with hww
      · subst hww
        simp only [↓reduceIte] at hy hz
        change (eqA0 (y.1.1 + z.1.1)).b.eval w = 0
        rw [map_add]
        change ((eqA0 y.1.1).b + (eqA0 z.1.1).b).eval w = 0
        simp [Polynomial.eval_add, hy.1, hz.1]
      · simp only [hww, ↓reduceIte] at hy hz
        change (eqA0 (y.1.1 + z.1.1)).a.eval w = 0
        rw [map_add]
        change ((eqA0 y.1.1).a + (eqA0 z.1.1).a).eval w = 0
        simp [Polynomial.eval_add, hy.1, hz.1]
  · rintro ⟨h1, h2⟩
    have hx2 : ((0 : lineM0 w₀ P' hP), x.2) ∈
        RingHom.ker (C2.ev0 w hw) • (⊤ : Submodule C2.A0 (lineM0 w₀ P' hP × C2.A0)) := by
      have : ((0 : lineM0 w₀ P' hP), x.2) = x.2 • ((0 : lineM0 w₀ P' hP), (1 : C2.A0)) := by
        ext <;> simp
      rw [this]
      exact Submodule.smul_mem_smul ((hmem_ker x.2).mpr h2) Submodule.mem_top
    have hx1 : (x.1, (0 : C2.A0)) ∈
        RingHom.ker (C2.ev0 w hw) • (⊤ : Submodule C2.A0 (lineM0 w₀ P' hP × C2.A0)) := by
      split_ifs at h1 with hww
      · subst hww
        -- x.1.a is div by (X - w) and x.1.b is div by (X - w), so x.1 = (X - w) * z = r1*m1 + r2*m2
        rcases x.1.2 with ⟨a', ha'⟩
        rcases Polynomial.dvd_iff_isRoot.mpr h1 with ⟨b', hb'⟩
        have heq : x.1.1 = AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) *
            eqA0.symm ⟨a', b'⟩ := by
          apply eqA0.injective
          rw [map_mul, adjoinRootEquivQuad_of, RingEquiv.apply_symm_apply]
          exact QuadAlg.ext
            (by
              change (eqA0 x.1.1).a = (Polynomial.X - Polynomial.C w) * a' + P2 * 0 * b'
              rw [ha']; ring)
            (by
              change (eqA0 x.1.1).b = (Polynomial.X - Polynomial.C w) * b' + 0 * a'
              rw [hb']; ring)
        obtain ⟨u, v, huv⟩ := bezout_X_sub_C hP'
        -- (X - w) = u*(X-w)*(X-w) + v*P'*(X-w) = (u*(X-w))*(X-w) + (v*root)*root
        let z := eqA0.symm ⟨a', b'⟩
        let t1 : lineM0 w P' hP × C2.A0 := (⟨AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) * z,
          by change (Polynomial.X - Polynomial.C w) ∣ _; rw [map_mul, adjoinRootEquivQuad_of]
             exact ⟨(eqA0 z).a, by change _ + _ * 0 * _ = _; ring⟩⟩, 0)
        let t2 : lineM0 w P' hP × C2.A0 := (⟨AdjoinRoot.root _ * z,
          by change (Polynomial.X - Polynomial.C w) ∣ _; rw [map_mul, adjoinRootEquivQuad_root]
             refine ⟨P' * (eqA0 z).b, ?_⟩
             change 0 * _ + C2.poly * 1 * (eqA0 z).b = (Polynomial.X - Polynomial.C w) *
               (P' * (eqA0 z).b)
             linear_combination (eqA0 z).b * hP⟩, 0)
        have hdecomp : (x.1, (0 : C2.A0)) =
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
              (u * (Polynomial.X - Polynomial.C w)) : C2.A0) • t1 +
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly) v *
              AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • t2 := by
          apply Prod.ext
          · apply Subtype.ext
            rw [heq]
            change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) * z =
              AdjoinRoot.of _ (u * (Polynomial.X - Polynomial.C w)) *
                (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) * z) +
              (AdjoinRoot.of _ v * AdjoinRoot.root _) * (AdjoinRoot.root _ * z)
            have hr2 := quadRoot_sq C2.poly
            have h1 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
                  (u * (Polynomial.X - Polynomial.C w)) *
                  AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) +
                AdjoinRoot.of _ v * (AdjoinRoot.root _ ^ 2) =
                AdjoinRoot.of _ (Polynomial.X - Polynomial.C w) := by
              rw [hr2, ← map_mul, ← map_mul, ← map_add, hP]
              congr 1
              linear_combination (Polynomial.X - Polynomial.C w) * huv
            linear_combination -z * h1
          · simp [t1, t2]
        rw [hdecomp]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [adjoinRootEquivQuad_of]
          simp [Polynomial.eval_mul, Polynomial.eval_sub]
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
          change (v * 0 + P2 * 0 * 1).eval w = 0; simp
      · -- w ≠ w₀: x.1.a vanishes at w AND w₀; use Bézout on (X - w) and (X - w₀)
        have hcop := isCoprime_X_sub_C (a := w) (b := w₀) hww
        rcases hcop with ⟨u, v, huv⟩
        let e1 : lineM0 w₀ P' hP := quadIdealE1 hP
        have hdecomp : (x.1, (0 : C2.A0)) =
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
              (u * (Polynomial.X - Polynomial.C w)) : C2.A0) • (x.1, (0 : C2.A0)) +
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly) v * x.1.1 : C2.A0) •
              (e1, (0 : C2.A0)) := by
          apply Prod.ext
          · apply Subtype.ext
            change x.1.1 = AdjoinRoot.of _ (u * (Polynomial.X - Polynomial.C w)) * x.1.1 +
              (AdjoinRoot.of _ v * x.1.1) * AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀)
            have h1 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
                  (u * (Polynomial.X - Polynomial.C w)) +
                AdjoinRoot.of _ v * AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) = 1 := by
              rw [← map_mul, ← map_add, huv, map_one]
            linear_combination -x.1.1 * h1
          · simp
        rw [hdecomp]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [adjoinRootEquivQuad_of]; simp [Polynomial.eval_mul, Polynomial.eval_sub]
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [map_mul, adjoinRootEquivQuad_of]
          change (v * (eqA0 x.1.1).a + P2 * 0 * _).eval w = 0
          simp [Polynomial.eval_mul, h1]
    have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem _ hx1 hx2

lemma mem_ker_evInf_smul_lineMInf_prod (w₀ w : ℂ) (hw₀ : w₀ ≠ 0) (hw : w ∈ C2.WeierstrassPoints)
    (Q' : Polynomial ℂ) (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w₀⁻¹) * Q')
    (hQ' : Q'.eval w₀⁻¹ ≠ 0) (x : lineMInf w₀ Q' hQ × C2.AInf) :
    x ∈ RingHom.ker (C2.evInf w hw) • (⊤ : Submodule C2.AInf (lineMInf w₀ Q' hQ × C2.AInf)) ↔
      ((if w = w₀ then (eqAInf x.1.1).b.eval w₀⁻¹ = 0
        else (eqAInf x.1.1).a.eval w⁻¹ = 0) ∧ (eqAInf x.2).a.eval w⁻¹ = 0) := by
  have hmem_ker : ∀ r : C2.AInf, r ∈ RingHom.ker (C2.evInf w hw) ↔ (eqAInf r).a.eval w⁻¹ = 0 := by
    intro r
    rw [RingHom.mem_ker, evInf_eq_eval_a]
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y _
      have hr0 : (eqAInf r).a.eval w⁻¹ = 0 := (hmem_ker r).mp hr
      constructor
      · split_ifs with hww
        · subst hww
          change (eqAInf (r * y.1.1)).b.eval w⁻¹ = 0
          rw [map_mul]
          change ((eqAInf r).a * (eqAInf y.1.1).b + (eqAInf r).b * (eqAInf y.1.1).a).eval w⁻¹ = 0
          rcases y.1.2 with ⟨a', ha'⟩
          rw [ha']
          simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, hr0]
        · change (eqAInf (r * y.1.1)).a.eval w⁻¹ = 0
          rw [map_mul]
          change ((eqAInf r).a * (eqAInf y.1.1).a +
            Q2 * (eqAInf r).b * (eqAInf y.1.1).b).eval w⁻¹ = 0
          have hQw : Q2.eval w⁻¹ = 0 := Q2_eval_inv w hw
          simp [Polynomial.eval_add, Polynomial.eval_mul, hr0, hQw]
      · change (eqAInf (r * y.2)).a.eval w⁻¹ = 0
        rw [map_mul]
        change ((eqAInf r).a * (eqAInf y.2).a + Q2 * (eqAInf r).b * (eqAInf y.2).b).eval w⁻¹ = 0
        have hQw : Q2.eval w⁻¹ = 0 := Q2_eval_inv w hw
        simp [Polynomial.eval_add, Polynomial.eval_mul, hr0, hQw]
    · intro y z hy hz
      refine ⟨?_, by
        change (eqAInf (y.2 + z.2)).a.eval w⁻¹ = 0
        rw [map_add]
        change ((eqAInf y.2).a + (eqAInf z.2).a).eval w⁻¹ = 0
        simp [Polynomial.eval_add, hy.2, hz.2]⟩
      split_ifs with hww
      · subst hww
        simp only [↓reduceIte] at hy hz
        change (eqAInf (y.1.1 + z.1.1)).b.eval w⁻¹ = 0
        rw [map_add]
        change ((eqAInf y.1.1).b + (eqAInf z.1.1).b).eval w⁻¹ = 0
        simp [Polynomial.eval_add, hy.1, hz.1]
      · simp only [hww, ↓reduceIte] at hy hz
        change (eqAInf (y.1.1 + z.1.1)).a.eval w⁻¹ = 0
        rw [map_add]
        change ((eqAInf y.1.1).a + (eqAInf z.1.1).a).eval w⁻¹ = 0
        simp [Polynomial.eval_add, hy.1, hz.1]
  · rintro ⟨h1, h2⟩
    have hx2 : ((0 : lineMInf w₀ Q' hQ), x.2) ∈
        RingHom.ker (C2.evInf w hw) • (⊤ : Submodule C2.AInf (lineMInf w₀ Q' hQ × C2.AInf)) := by
      have : ((0 : lineMInf w₀ Q' hQ), x.2) = x.2 • ((0 : lineMInf w₀ Q' hQ), (1 : C2.AInf)) := by
        ext <;> simp
      rw [this]
      exact Submodule.smul_mem_smul ((hmem_ker x.2).mpr h2) Submodule.mem_top
    have hx1 : (x.1, (0 : C2.AInf)) ∈
        RingHom.ker (C2.evInf w hw) • (⊤ : Submodule C2.AInf (lineMInf w₀ Q' hQ × C2.AInf)) := by
      split_ifs at h1 with hww
      · subst hww
        rcases x.1.2 with ⟨a', ha'⟩
        rcases Polynomial.dvd_iff_isRoot.mpr h1 with ⟨b', hb'⟩
        have heq : x.1.1 = AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) *
            eqAInf.symm ⟨a', b'⟩ := by
          apply eqAInf.injective
          rw [map_mul, adjoinRootEquivQuad_of, RingEquiv.apply_symm_apply]
          exact QuadAlg.ext
            (by
              change (eqAInf x.1.1).a = (Polynomial.X - Polynomial.C w⁻¹) * a' + Q2 * 0 * b'
              rw [ha']; ring)
            (by
              change (eqAInf x.1.1).b = (Polynomial.X - Polynomial.C w⁻¹) * b' + 0 * a'
              rw [hb']; ring)
        obtain ⟨u, v, huv⟩ := bezout_X_sub_C hQ'
        let z := eqAInf.symm ⟨a', b'⟩
        let t1 : lineMInf w Q' hQ × C2.AInf :=
          (⟨AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) * z,
            by change (Polynomial.X - Polynomial.C w⁻¹) ∣ _; rw [map_mul, adjoinRootEquivQuad_of]
               exact ⟨(eqAInf z).a, by change _ + _ * 0 * _ = _; ring⟩⟩, 0)
        let t2 : lineMInf w Q' hQ × C2.AInf :=
          (⟨AdjoinRoot.root _ * z,
            by change (Polynomial.X - Polynomial.C w⁻¹) ∣ _; rw [map_mul, adjoinRootEquivQuad_root]
               refine ⟨Q' * (eqAInf z).b, ?_⟩
               change 0 * _ + C2.polyInf * 1 * (eqAInf z).b = (Polynomial.X - Polynomial.C w⁻¹) *
                 (Q' * (eqAInf z).b)
               linear_combination (eqAInf z).b * hQ⟩, 0)
        have hdecomp : (x.1, (0 : C2.AInf)) =
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
              (u * (Polynomial.X - Polynomial.C w⁻¹)) : C2.AInf) • t1 +
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) v *
              AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) : C2.AInf) • t2 := by
          apply Prod.ext
          · apply Subtype.ext
            rw [heq]
            change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) * z =
              AdjoinRoot.of _ (u * (Polynomial.X - Polynomial.C w⁻¹)) *
                (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) * z) +
              (AdjoinRoot.of _ v * AdjoinRoot.root _) * (AdjoinRoot.root _ * z)
            have hr2 := quadRoot_sq C2.polyInf
            have h1 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
                  (u * (Polynomial.X - Polynomial.C w⁻¹)) *
                  AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) +
                AdjoinRoot.of _ v * (AdjoinRoot.root _ ^ 2) =
                AdjoinRoot.of _ (Polynomial.X - Polynomial.C w⁻¹) := by
              rw [hr2, ← map_mul, ← map_mul, ← map_add, hQ]
              congr 1
              linear_combination (Polynomial.X - Polynomial.C w⁻¹) * huv
            linear_combination -z * h1
          · simp [t1, t2]
        rw [hdecomp]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [adjoinRootEquivQuad_of]
          simp [Polynomial.eval_mul, Polynomial.eval_sub]
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
          change (v * 0 + Q2 * 0 * 1).eval w⁻¹ = 0; simp
      · have hne_inv : w⁻¹ ≠ w₀⁻¹ := fun heq => hww (inv_injective heq)
        rcases isCoprime_X_sub_C hne_inv with ⟨u, v, huv⟩
        let e1 : lineMInf w₀ Q' hQ := quadIdealE1 hQ
        have hdecomp : (x.1, (0 : C2.AInf)) =
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
              (u * (Polynomial.X - Polynomial.C w⁻¹)) : C2.AInf) • (x.1, (0 : C2.AInf)) +
            (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) v * x.1.1 : C2.AInf) •
              (e1, (0 : C2.AInf)) := by
          apply Prod.ext
          · apply Subtype.ext
            change x.1.1 = AdjoinRoot.of _ (u * (Polynomial.X - Polynomial.C w⁻¹)) * x.1.1 +
              (AdjoinRoot.of _ v * x.1.1) * AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹)
            have h1 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
                  (u * (Polynomial.X - Polynomial.C w⁻¹)) +
                AdjoinRoot.of _ v * AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) = 1 := by
              rw [← map_mul, ← map_add, huv, map_one]
            linear_combination -x.1.1 * h1
          · simp
        rw [hdecomp]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [adjoinRootEquivQuad_of]; simp [Polynomial.eval_mul, Polynomial.eval_sub]
        · refine Submodule.smul_mem_smul ((hmem_ker _).mpr ?_) Submodule.mem_top
          rw [map_mul, adjoinRootEquivQuad_of]
          change (v * (eqAInf x.1.1).a + Q2 * 0 * _).eval w⁻¹ = 0
          simp [Polynomial.eval_mul, h1]
    have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem _ hx1 hx2

/-- Proof that `parE w₀` and `mkInvF w₀` fit in the exact sequence of MO 299682. -/
lemma fitsInExactSeq_mkInvF (w₀ : ℂ) (hw₀ : w₀ ∈ C2.WeierstrassPoints)
    (P' Q' : Polynomial ℂ)
    (hP : C2.poly = (Polynomial.X - Polynomial.C w₀) * P') (hP' : P'.eval w₀ ≠ 0)
    (hQ : C2.polyInf = (Polynomial.X - Polynomial.C w₀⁻¹) * Q') (hQ' : Q'.eval w₀⁻¹ ≠ 0) :
    FitsInExactSeq C2 (parE w₀)
      (mkInvF w₀ (weierstrass_ne_zero hw₀) P' Q' hP hP' hQ hQ') := by
  have hw0 : w₀ ≠ 0 := weierstrass_ne_zero hw₀
  let F := mkInvF w₀ hw0 P' Q' hP hP' hQ hQ'
  let piStarE : VectorBundle C2.iota0 C2.iotaInf :=
    { M0 := C2.A0 × C2.A0
      MInf := C2.AInf × C2.AInf
      M0Inf := C2.A0Inf × C2.A0Inf
      loc0 := ⟨⟨fun x => (C2.iota0 x.1, C2.iota0 x.2),
          fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
      locInf := ⟨⟨fun x => (C2.iotaInf x.1, C2.iotaInf x.2),
          fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
        fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
      base0 := isBaseChange_prod_self C2.iota0
      baseInf := isBaseChange_prod_self C2.iotaInf }
  let pb0 : (parE w₀).bundle.M0 →ₛₗ[AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)]
      piStarE.M0 :=
    ⟨⟨fun x => (AdjoinRoot.of _ x.1, AdjoinRoot.of _ x.2),
        fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
  let pbInf : (parE w₀).bundle.MInf →ₛₗ[AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)]
      piStarE.MInf :=
    ⟨⟨fun x => (AdjoinRoot.of _ x.1, AdjoinRoot.of _ x.2),
        fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
  let pb0Inf :
      (parE w₀).bundle.M0Inf →ₛₗ[
          AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (toLaurentHom C2.poly))]
        piStarE.M0Inf :=
    ⟨⟨fun x => (AdjoinRoot.of _ x.1, AdjoinRoot.of _ x.2),
        fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)⟩,
      fun _ _ => Prod.ext (map_mul _ _ _) (map_mul _ _ _)⟩
  let α : GluedHom piStarE.toGluedQcoh F.bundle.toGluedQcoh :=
    { f0 := ⟨⟨fun x => (⟨AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * x.1, by
            change (Polynomial.X - Polynomial.C w₀) ∣ _
            rw [map_mul, adjoinRootEquivQuad_of]
            exact ⟨(eqA0 x.1).a, by change _ + _ * 0 * _ = _; ring⟩⟩, x.2),
          fun x y => Prod.ext (Subtype.ext (by
            change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * (x.1 + y.1) =
              AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * x.1 +
              AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * y.1
            ring)) rfl⟩,
        fun r x => Prod.ext (Subtype.ext (by
          change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * (r * x.1) =
            r * (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * x.1)
          ring)) rfl⟩
      fInf := ⟨⟨fun x => (⟨AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * x.1, by
            change (Polynomial.X - Polynomial.C w₀⁻¹) ∣ _
            rw [map_mul, adjoinRootEquivQuad_of]
            exact ⟨(eqAInf x.1).a, by change _ + _ * 0 * _ = _; ring⟩⟩, x.2),
          fun x y => Prod.ext (Subtype.ext (by
            change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * (x.1 + y.1) =
              AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * x.1 +
              AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * y.1
            ring)) rfl⟩,
        fun r x => Prod.ext (Subtype.ext (by
          change AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * (r * x.1) =
            r * (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * x.1)
          ring)) rfl⟩
      f0Inf := ⟨⟨fun x => (⟨AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
            x.1, by
            change (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) ∣ _
            rw [map_mul, adjoinRootEquivQuad_of]
            refine ⟨(-LaurentPolynomial.C w₀⁻¹ * LaurentPolynomial.T (-1)) * (eqA0Inf x.1).a, ?_⟩
            change (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * (eqA0Inf x.1).a +
              _ * 0 * _ = _
            have hlin := Tneg1_sub_C_inv_eq w₀ hw0
            rw [hlin]; ring⟩, x.2),
          fun x y => Prod.ext (Subtype.ext (by
            change AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
                (x.1 + y.1) =
              AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * x.1 +
              AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * y.1
            ring)) rfl⟩,
        fun r x => Prod.ext (Subtype.ext (by
          change AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
              (r * x.1) =
            r * (AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * x.1)
          ring)) rfl⟩
      comm0 := fun x => by
        apply Prod.ext
        · apply Subtype.ext
          change AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
              C2.iota0 x.1 =
            AdjoinRoot.of _ (-LaurentPolynomial.C w₀⁻¹ * LaurentPolynomial.T (-1)) *
              C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * x.1)
          have h1 : C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀)) =
              AdjoinRoot.of _ (LaurentPolynomial.T 1 - LaurentPolynomial.C w₀) := by
            rw [C2_iota0_of]; congr 1; unfold toLaurentHom; simp
          rw [C2.iota0.map_mul, h1, ← mul_assoc, ← map_mul]
          congr 2
          exact Tneg1_sub_C_inv_eq w₀ hw0
        · rfl
      commInf := fun x => by
        apply Prod.ext
        · apply Subtype.ext
          change AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
              C2.iotaInf x.1 =
            C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * x.1)
          have h1 : C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹)) =
              AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) := by
            rw [C2_iotaInf_of]; congr 1; unfold invLaurentHom; simp
          rw [C2.iotaInf.map_mul, h1]
        · rfl }
  let β0 : ∀ w : C2.WeierstrassPoints,
      F.bundle.M0 →ₛₗ[C2.ev0 w.1 w.2] (PLift (w.1 = w₀) → ℂ) := fun w =>
    { toFun := fun m _ => (eqA0 m.1.1).b.eval w₀
      map_add' := fun x y => funext fun _ => by
        change (eqA0 (x.1.1 + y.1.1)).b.eval w₀ = _
        rw [map_add]
        change ((eqA0 x.1.1).b + (eqA0 y.1.1).b).eval w₀ = _
        exact Polynomial.eval_add
      map_smul' := fun r m => funext fun ⟨hww⟩ => by
        change (eqA0 (r * m.1.1)).b.eval w₀ = C2.ev0 w.1 w.2 r * (eqA0 m.1.1).b.eval w₀
        rw [map_mul, ev0_eq_eval_a, hww]
        rcases m.1.2 with ⟨a', ha'⟩
        change ((eqA0 r).a * (eqA0 m.1.1).b + (eqA0 r).b * (eqA0 m.1.1).a).eval w₀ = _
        rw [ha']
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub] }
  let βInf : ∀ w : C2.WeierstrassPoints,
      F.bundle.MInf →ₛₗ[C2.evInf w.1 w.2] (PLift (w.1 = w₀) → ℂ) := fun w =>
    { toFun := fun m _ => (eqAInf m.1.1).b.eval w₀⁻¹
      map_add' := fun x y => funext fun _ => by
        change (eqAInf (x.1.1 + y.1.1)).b.eval w₀⁻¹ = _
        rw [map_add]
        change ((eqAInf x.1.1).b + (eqAInf y.1.1).b).eval w₀⁻¹ = _
        exact Polynomial.eval_add
      map_smul' := fun r m => funext fun ⟨hww⟩ => by
        change (eqAInf (r * m.1.1)).b.eval w₀⁻¹ =
          C2.evInf w.1 w.2 r * (eqAInf m.1.1).b.eval w₀⁻¹
        rw [map_mul, evInf_eq_eval_a, hww]
        rcases m.1.2 with ⟨a', ha'⟩
        change ((eqAInf r).a * (eqAInf m.1.1).b + (eqAInf r).b * (eqAInf m.1.1).a).eval w₀⁻¹ = _
        rw [ha']
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub] }
  refine ⟨piStarE, pb0, pbInf, pb0Inf, α, fun w => PLift (w.1 = w₀) → ℂ, fun _ => inferInstance,
    fun _ => inferInstance, β0, βInf, isBaseChange_prod_self _, isBaseChange_prod_self _,
    isBaseChange_prod_self _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; apply Prod.ext <;> exact C2_iota0_of _
  · intro e; apply Prod.ext <;> exact C2_iotaInf_of _
  · intro e
    apply Prod.ext
    · apply Subtype.ext; apply eqA0.injective
      change eqA0 (C2.sigma0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) *
          AdjoinRoot.of _ e.1)) =
        eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * AdjoinRoot.of _ e.1)
      rw [eqA0_sigma0, ← map_mul, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
    · apply eqA0.injective
      change eqA0 (C2.sigma0 (AdjoinRoot.of _ e.2)) = eqA0 (AdjoinRoot.of _ e.2)
      rw [eqA0_sigma0, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
  · intro e
    apply Prod.ext
    · apply Subtype.ext; apply eqAInf.injective
      change eqAInf (C2.sigmaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) *
          AdjoinRoot.of _ e.1)) =
        eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * AdjoinRoot.of _ e.1)
      rw [eqAInf_sigmaInf, ← map_mul, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
    · apply eqAInf.injective
      change eqAInf (C2.sigmaInf (AdjoinRoot.of _ e.2)) = eqAInf (AdjoinRoot.of _ e.2)
      rw [eqAInf_sigmaInf, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
  · intro e
    apply Prod.ext
    · apply Subtype.ext; apply eqA0Inf.injective
      change eqA0Inf (C2.sigma0Inf (AdjoinRoot.of _ (LaurentPolynomial.T (-1) -
          LaurentPolynomial.C w₀⁻¹) * AdjoinRoot.of _ e.1)) =
        eqA0Inf (AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) *
          AdjoinRoot.of _ e.1)
      rw [eqA0Inf_sigma0Inf, ← map_mul, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
    · apply eqA0Inf.injective
      change eqA0Inf (C2.sigma0Inf (AdjoinRoot.of _ e.2)) = eqA0Inf (AdjoinRoot.of _ e.2)
      rw [eqA0Inf_sigma0Inf, adjoinRootEquivQuad_of]
      exact QuadAlg.ext rfl neg_zero
  · intro x y hxy
    have h1 := congrArg (fun z => z.1.1) hxy
    have h2 := congrArg Prod.snd hxy
    have hne : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C w₀) : C2.A0) ≠ 0 := by
      intro h0
      have := congrArg (fun z => (eqA0 z).a) h0
      rw [adjoinRootEquivQuad_of, map_zero] at this
      exact Polynomial.X_sub_C_ne_zero w₀ this
    exact Prod.ext (mul_left_cancel₀ hne h1) h2
  · intro x y hxy
    have h1 := congrArg (fun z => z.1.1) hxy
    have h2 := congrArg Prod.snd hxy
    have hne : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
        (Polynomial.X - Polynomial.C w₀⁻¹) : C2.AInf) ≠ 0 := by
      intro h0
      have := congrArg (fun z => (eqAInf z).a) h0
      rw [adjoinRootEquivQuad_of, map_zero] at this
      exact Polynomial.X_sub_C_ne_zero w₀⁻¹ this
    exact Prod.ext (mul_left_cancel₀ hne h1) h2
  · intro x y hxy
    have h1 := congrArg (fun z => z.1.1) hxy
    have h2 := congrArg Prod.snd hxy
    have h1' := congrArg eqA0Inf h1
    change eqA0Inf (AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * x.1) =
      eqA0Inf (AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * y.1) at h1'
    rw [map_mul, map_mul, adjoinRootEquivQuad_of] at h1'
    have hne := Tneg1_sub_C_ne_zero w₀⁻¹
    have ha : (eqA0Inf x.1).a = (eqA0Inf y.1).a := by
      have := congrArg QuadAlg.a h1'
      change (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * (eqA0Inf x.1).a + _ * 0 * _ =
        (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * (eqA0Inf y.1).a + _ * 0 * _ at this
      simp only [mul_zero, zero_mul, add_zero] at this
      exact mul_left_cancel₀ hne this
    have hb : (eqA0Inf x.1).b = (eqA0Inf y.1).b := by
      have := congrArg QuadAlg.b h1'
      change (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * (eqA0Inf x.1).b + 0 * _ =
        (LaurentPolynomial.T (-1) - LaurentPolynomial.C w₀⁻¹) * (eqA0Inf y.1).b + 0 * _ at this
      simp only [zero_mul, add_zero] at this
      exact mul_left_cancel₀ hne this
    exact Prod.ext (eqA0Inf.injective (QuadAlg.ext ha hb)) h2
  · -- Surjectivity of β0 w
    intro w f
    by_cases hww : w.1 = w₀
    · let c : ℂ := f ⟨hww⟩
      refine ⟨(⟨AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _, by
        change (Polynomial.X - Polynomial.C w₀) ∣ _
        rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
        change (Polynomial.X - Polynomial.C w₀) ∣ Polynomial.C c * 0 + P2 * 0 * 1
        simp⟩, 0), funext fun _ => ?_⟩
      change (eqA0 (AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _)).b.eval w₀ = c
      rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
      change (Polynomial.C c * 1 + 0 * 0).eval w₀ = c
      simp
    · exact ⟨0, funext fun ⟨h⟩ => (hww h).elim⟩
  · -- Surjectivity of βInf w
    intro w f
    by_cases hww : w.1 = w₀
    · let c : ℂ := f ⟨hww⟩
      refine ⟨(⟨AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _, by
        change (Polynomial.X - Polynomial.C w₀⁻¹) ∣ _
        rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
        change (Polynomial.X - Polynomial.C w₀⁻¹) ∣ Polynomial.C c * 0 + Q2 * 0 * 1
        simp⟩, 0), funext fun _ => ?_⟩
      change (eqAInf (AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _)).b.eval w₀⁻¹ = c
      rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
      change (Polynomial.C c * 1 + 0 * 0).eval w₀⁻¹ = c
      simp
    · exact ⟨0, funext fun ⟨h⟩ => (hww h).elim⟩
  · -- ker(β0 w) = {m | m - tau0 m ∈ ker(ev0 w) • ⊤}
    intro w m
    let y : lineM0 w₀ P' hP × C2.A0 := m - F.tau0 m
    change β0 w m = 0 ↔
      y ∈ RingHom.ker (C2.ev0 w.1 w.2) • (⊤ : Submodule C2.A0 (lineM0 w₀ P' hP × C2.A0))
    rw [mem_ker_ev0_smul_lineM0_prod w₀ w.1 w.2 P' hP hP']
    have ha1 : (eqA0 (m.1.1 - C2.sigma0 m.1.1)).a = 0 := by
      rw [map_sub, eqA0_sigma0]
      exact sub_self _
    have hb1 : (eqA0 (m.1.1 - C2.sigma0 m.1.1)).b = 2 * (eqA0 m.1.1).b := by
      rw [map_sub, eqA0_sigma0]
      change (eqA0 m.1.1).b - -(eqA0 m.1.1).b = _; ring
    have ha2 : (eqA0 (m.2 - C2.sigma0 m.2)).a = 0 := by
      rw [map_sub, eqA0_sigma0]
      exact sub_self _
    by_cases hww : w.1 = w₀
    · rw [if_pos hww]
      change β0 w m = 0 ↔
        (eqA0 (m.1.1 - C2.sigma0 m.1.1)).b.eval w₀ = 0 ∧
        (eqA0 (m.2 - C2.sigma0 m.2)).a.eval w.1 = 0
      rw [hb1, ha2, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_ofNat]
      simp only [and_true]
      constructor
      · intro h
        have h0 : (eqA0 m.1.1).b.eval w₀ = 0 := congrFun h ⟨hww⟩
        simp [h0]
      · intro h
        exact funext fun _ => (mul_eq_zero.mp h).resolve_left (by norm_num)
    · rw [if_neg hww]
      change β0 w m = 0 ↔
        (eqA0 (m.1.1 - C2.sigma0 m.1.1)).a.eval w.1 = 0 ∧
        (eqA0 (m.2 - C2.sigma0 m.2)).a.eval w.1 = 0
      rw [ha1, ha2, Polynomial.eval_zero]
      simp only [and_self, iff_true]
      exact funext fun ⟨h⟩ => (hww h).elim
  · -- ker(βInf w) = {m | m - tauInf m ∈ ker(evInf w) • ⊤}
    intro w m
    let y : lineMInf w₀ Q' hQ × C2.AInf := m - F.tauInf m
    change βInf w m = 0 ↔
      y ∈ RingHom.ker (C2.evInf w.1 w.2) • (⊤ : Submodule C2.AInf (lineMInf w₀ Q' hQ × C2.AInf))
    rw [mem_ker_evInf_smul_lineMInf_prod w₀ w.1 hw0 w.2 Q' hQ hQ']
    have ha1 : (eqAInf (m.1.1 - C2.sigmaInf m.1.1)).a = 0 := by
      rw [map_sub, eqAInf_sigmaInf]
      exact sub_self _
    have hb1 : (eqAInf (m.1.1 - C2.sigmaInf m.1.1)).b = 2 * (eqAInf m.1.1).b := by
      rw [map_sub, eqAInf_sigmaInf]
      change (eqAInf m.1.1).b - -(eqAInf m.1.1).b = _; ring
    have ha2 : (eqAInf (m.2 - C2.sigmaInf m.2)).a = 0 := by
      rw [map_sub, eqAInf_sigmaInf]
      exact sub_self _
    by_cases hww : w.1 = w₀
    · rw [if_pos hww]
      change βInf w m = 0 ↔
        (eqAInf (m.1.1 - C2.sigmaInf m.1.1)).b.eval w₀⁻¹ = 0 ∧
        (eqAInf (m.2 - C2.sigmaInf m.2)).a.eval w.1⁻¹ = 0
      rw [hb1, ha2, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_ofNat]
      simp only [and_true]
      constructor
      · intro h
        have h0 : (eqAInf m.1.1).b.eval w₀⁻¹ = 0 := congrFun h ⟨hww⟩
        simp [h0]
      · intro h
        exact funext fun _ => (mul_eq_zero.mp h).resolve_left (by norm_num)
    · rw [if_neg hww]
      change βInf w m = 0 ↔
        (eqAInf (m.1.1 - C2.sigmaInf m.1.1)).a.eval w.1⁻¹ = 0 ∧
        (eqAInf (m.2 - C2.sigmaInf m.2)).a.eval w.1⁻¹ = 0
      rw [ha1, ha2, Polynomial.eval_zero]
      simp only [and_self, iff_true]
      exact funext fun ⟨h⟩ => (hww h).elim
  · -- Joint surjectivity of β0
    intro f
    let c : ℂ := f ⟨w₀, hw₀⟩ ⟨rfl⟩
    refine ⟨(⟨AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _, by
      change (Polynomial.X - Polynomial.C w₀) ∣ _
      rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
      change (Polynomial.X - Polynomial.C w₀) ∣ Polynomial.C c * 0 + P2 * 0 * 1
      simp⟩, 0), fun w => funext fun ⟨hww⟩ => ?_⟩
    have hw_eq : w = ⟨w₀, hw₀⟩ := Subtype.ext hww
    subst hw_eq
    change (eqA0 (AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _)).b.eval w₀ = c
    rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
    change (Polynomial.C c * 1 + 0 * 0).eval w₀ = c
    simp
  · -- Joint surjectivity of βInf
    intro f
    let c : ℂ := f ⟨w₀, hw₀⟩ ⟨rfl⟩
    refine ⟨(⟨AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _, by
      change (Polynomial.X - Polynomial.C w₀⁻¹) ∣ _
      rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
      change (Polynomial.X - Polynomial.C w₀⁻¹) ∣ Polynomial.C c * 0 + Q2 * 0 * 1
      simp⟩, 0), fun w => funext fun ⟨hww⟩ => ?_⟩
    have hw_eq : w = ⟨w₀, hw₀⟩ := Subtype.ext hww
    subst hw_eq
    change (eqAInf (AdjoinRoot.of _ (Polynomial.C c) * AdjoinRoot.root _)).b.eval w₀⁻¹ = c
    rw [map_mul, adjoinRootEquivQuad_of, adjoinRootEquivQuad_root]
    change (Polynomial.C c * 1 + 0 * 0).eval w₀⁻¹ = c
    simp
  · -- Exactness at F.M0
    intro m
    constructor
    · intro hall
      have hb0 : (eqA0 m.1.1).b.eval w₀ = 0 := congrFun (hall ⟨w₀, hw₀⟩) ⟨rfl⟩
      rcases m.1.2 with ⟨a', ha'⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hb0 with ⟨b', hb'⟩
      refine ⟨(eqA0.symm ⟨a', b'⟩, m.2), Prod.ext (Subtype.ext ?_) rfl⟩
      apply eqA0.injective
      change eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * eqA0.symm ⟨a', b'⟩) =
        eqA0 m.1.1
      rw [map_mul, adjoinRootEquivQuad_of, RingEquiv.apply_symm_apply]
      exact QuadAlg.ext
        (by change (Polynomial.X - Polynomial.C w₀) * a' + P2 * 0 * b' = _; rw [ha']; ring)
        (by change (Polynomial.X - Polynomial.C w₀) * b' + 0 * a' = _; rw [hb']; ring)
    · rintro ⟨⟨z1, z2⟩, rfl⟩ w
      refine funext fun _ => ?_
      change (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * z1)).b.eval w₀ = 0
      rw [map_mul, adjoinRootEquivQuad_of]
      change ((Polynomial.X - Polynomial.C w₀) * (eqA0 z1).b + 0 * _).eval w₀ = 0
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
  · -- Exactness at F.MInf
    intro m
    constructor
    · intro hall
      have hb0 : (eqAInf m.1.1).b.eval w₀⁻¹ = 0 := congrFun (hall ⟨w₀, hw₀⟩) ⟨rfl⟩
      rcases m.1.2 with ⟨a', ha'⟩
      rcases Polynomial.dvd_iff_isRoot.mpr hb0 with ⟨b', hb'⟩
      refine ⟨(eqAInf.symm ⟨a', b'⟩, m.2), Prod.ext (Subtype.ext ?_) rfl⟩
      apply eqAInf.injective
      change eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * eqAInf.symm ⟨a', b'⟩) =
        eqAInf m.1.1
      rw [map_mul, adjoinRootEquivQuad_of, RingEquiv.apply_symm_apply]
      exact QuadAlg.ext
        (by change (Polynomial.X - Polynomial.C w₀⁻¹) * a' + Q2 * 0 * b' = _; rw [ha']; ring)
        (by change (Polynomial.X - Polynomial.C w₀⁻¹) * b' + 0 * a' = _; rw [hb']; ring)
    · rintro ⟨⟨z1, z2⟩, rfl⟩ w
      refine funext fun _ => ?_
      change (eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) * z1)).b.eval w₀⁻¹ = 0
      rw [map_mul, adjoinRootEquivQuad_of]
      change ((Polynomial.X - Polynomial.C w₀⁻¹) * (eqAInf z1).b + 0 * _).eval w₀⁻¹ = 0
      simp [Polynomial.eval_mul, Polynomial.eval_sub]
  · -- Parabolic filtration compatibility on U0
    intro w e
    let y : lineM0 w₀ P' hP × C2.A0 := α.f0 (pb0 e)
    change e ∈ (parE w₀).parFil0 w.1 w.2 ↔
      y ∈ RingHom.ker (C2.ev0 w.1 w.2) • (⊤ : Submodule C2.A0 (lineM0 w₀ P' hP × C2.A0))
    rw [mem_ker_ev0_smul_lineM0_prod w₀ w.1 w.2 P' hP hP']
    have ha1 : (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * AdjoinRoot.of _ e.1)).a =
        (Polynomial.X - Polynomial.C w₀) * e.1 := by
      rw [← map_mul, adjoinRootEquivQuad_of]
    have hb1 : (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) * AdjoinRoot.of _ e.1)).b =
        0 := by
      rw [← map_mul, adjoinRootEquivQuad_of]
    have ha2 : (eqA0 (AdjoinRoot.of _ e.2)).a = e.2 := by rw [adjoinRootEquivQuad_of]
    dsimp only [parE]
    by_cases hww : w.1 = w₀
    · have htrue : (w.1 = w₀) = True := eq_true hww
      simp only [htrue, ↓reduceIte]
      change e.2.eval w.1 = 0 ↔
        (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) *
          AdjoinRoot.of _ e.1)).b.eval w₀ = 0 ∧
        (eqA0 (AdjoinRoot.of _ e.2)).a.eval w.1 = 0
      rw [hb1, ha2]; simp
    · have hfalse : (w.1 = w₀) = False := eq_false hww
      simp only [hfalse, ↓reduceIte]
      change (e.1.eval w.1 = 0 ∧ e.2.eval w.1 = 0) ↔
        (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀) *
          AdjoinRoot.of _ e.1)).a.eval w.1 = 0 ∧
        (eqA0 (AdjoinRoot.of _ e.2)).a.eval w.1 = 0
      rw [ha1, ha2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero]
      simp [hww]
  · -- Parabolic filtration compatibility on UInf
    intro w e
    let y : lineMInf w₀ Q' hQ × C2.AInf := α.fInf (pbInf e)
    change e ∈ (parE w₀).parFilInf w.1 w.2 ↔
      y ∈ RingHom.ker (C2.evInf w.1 w.2) • (⊤ : Submodule C2.AInf (lineMInf w₀ Q' hQ × C2.AInf))
    rw [mem_ker_evInf_smul_lineMInf_prod w₀ w.1 hw0 w.2 Q' hQ hQ']
    have ha1 : (eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) *
        AdjoinRoot.of _ e.1)).a = (Polynomial.X - Polynomial.C w₀⁻¹) * e.1 := by
      rw [← map_mul, adjoinRootEquivQuad_of]
    have hb1 : (eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) *
        AdjoinRoot.of _ e.1)).b = 0 := by
      rw [← map_mul, adjoinRootEquivQuad_of]
    have ha2 : (eqAInf (AdjoinRoot.of _ e.2)).a = e.2 := by rw [adjoinRootEquivQuad_of]
    dsimp only [parE]
    by_cases hww : w.1 = w₀
    · have htrue : (w.1 = w₀) = True := eq_true hww
      simp only [htrue, ↓reduceIte]
      change e.2.eval w.1⁻¹ = 0 ↔
        (eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) *
          AdjoinRoot.of _ e.1)).b.eval w₀⁻¹ = 0 ∧
        (eqAInf (AdjoinRoot.of _ e.2)).a.eval w.1⁻¹ = 0
      rw [hb1, ha2]; simp
    · have hfalse : (w.1 = w₀) = False := eq_false hww
      simp only [hfalse, ↓reduceIte]
      change (e.1.eval w.1⁻¹ = 0 ∧ e.2.eval w.1⁻¹ = 0) ↔
        (eqAInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C w₀⁻¹) *
          AdjoinRoot.of _ e.1)).a.eval w.1⁻¹ = 0 ∧
        (eqAInf (AdjoinRoot.of _ e.2)).a.eval w.1⁻¹ = 0
      have hne_inv : w.1⁻¹ ≠ w₀⁻¹ := fun heq => hww (inv_injective heq)
      rw [ha1, ha2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero]
      simp [hne_inv]

/-! ### Part 5: Proof that `¬ EndModuleIso F1.bundle F2.bundle` and `OMA.disproof` -/

/-- Every `A0`-linear endomorphism of `lineM0 2` is scalar multiplication by some `z : C2.A0`. -/
lemma end_lineM0_eq_mul (φ : Module.End C2.A0 (lineM0 2 P2_div2 P2_eq_div2)) :
    ∃ z : C2.A0, ∀ m : lineM0 2 P2_div2 P2_eq_div2, (φ m).1 = z * m.1 := by
  let g1 : lineM0 2 P2_div2 P2_eq_div2 := quadIdealE1 P2_eq_div2
  let g2 : lineM0 2 P2_div2 P2_eq_div2 := quadIdealE2 P2_eq_div2
  rcases (φ g1).2 with ⟨a, ha⟩
  rcases (φ g2).2 with ⟨c', hc'⟩
  have hrel : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • φ g1 =
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) : C2.A0) • φ g2 := by
    rw [← map_smul, ← map_smul]
    congr 1; apply Subtype.ext
    change AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) *
        AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) =
      AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly)
    ring
  have hrel' := congrArg (fun m => eqA0 m.1) hrel
  rw [show ((AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • φ g1).1 =
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) * (φ g1).1 from rfl,
    show ((AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) : C2.A0) • φ g2).1 =
      AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) * (φ g2).1 from rfl,
    map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of] at hrel'
  have h1 := congrArg QuadAlg.a hrel'
  have h2 := congrArg QuadAlg.b hrel'
  change 0 * (eqA0 (φ g1).1).a + C2.poly * 1 * (eqA0 (φ g1).1).b =
      (Polynomial.X - Polynomial.C 2) * (eqA0 (φ g2).1).a + C2.poly * 0 * _ at h1
  change 0 * (eqA0 (φ g1).1).b + 1 * (eqA0 (φ g1).1).a =
      (Polynomial.X - Polynomial.C 2) * (eqA0 (φ g2).1).b + 0 * _ at h2
  rw [hc'] at h1
  rw [ha] at h2
  have hd : (eqA0 (φ g2).1).b = a := by
    have h2' : (Polynomial.X - Polynomial.C 2) * a =
        (Polynomial.X - Polynomial.C 2) * (eqA0 (φ g2).1).b := by linear_combination h2
    exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 2) h2').symm
  have hdiv : (Polynomial.X - Polynomial.C 2) ∣ (eqA0 (φ g1).1).b := by
    have h1' : (Polynomial.X - Polynomial.C 2) * (P2_div2 * (eqA0 (φ g1).1).b) =
        (Polynomial.X - Polynomial.C 2) * ((Polynomial.X - Polynomial.C 2) * c') := by
      linear_combination h1 - (eqA0 (φ g1).1).b * P2_eq_div2
    have h1'' := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 2) h1'
    have hev := congrArg (Polynomial.eval 2) h1''
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul] at hev
    exact Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hev).resolve_left P2_div2_eval2)
  rcases hdiv with ⟨b, hb⟩
  refine ⟨eqA0.symm ⟨a, b⟩, fun m => ?_⟩
  have hmg1 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) * (φ m).1 = (φ g1).1 * m.1 := by
    have : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) : C2.A0) • φ m = m.1 • φ g1 := by
      rw [← map_smul, ← map_smul]; congr 1; apply Subtype.ext
      change AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) * m.1 =
        m.1 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2); ring
    have := congrArg Subtype.val this
    simpa [mul_comm] using this
  have hfg1 : (φ g1).1 = eqA0.symm ⟨a, b⟩ * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) := by
    apply eqA0.injective
    rw [map_mul, RingEquiv.apply_symm_apply, adjoinRootEquivQuad_of]
    exact QuadAlg.ext
      (by
        change (eqA0 (φ g1).1).a = a * (Polynomial.X - Polynomial.C 2) + P2 * b * 0
        rw [ha]; ring)
      (by
        change (eqA0 (φ g1).1).b = a * 0 + b * (Polynomial.X - Polynomial.C 2)
        rw [hb]; ring)
  rw [hfg1] at hmg1
  have hne : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
      (Polynomial.X - Polynomial.C 2) : C2.A0) ≠ 0 := by
    intro h0
    have := congrArg (fun z => (eqA0 z).a) h0
    rw [adjoinRootEquivQuad_of, map_zero] at this
    exact Polynomial.X_sub_C_ne_zero 2 this
  exact mul_left_cancel₀ hne (by linear_combination hmg1)

/-- Every `AInf`-linear endomorphism of `lineMInf 2` sends `quadIdealE1` to a scalar multiple. -/
lemma end_lineMInf_eq_mul_e1 (φ : Module.End C2.AInf (lineMInf 2 Q2_div2 Q2_eq_div2)) :
    ∃ zInf : C2.AInf, (φ (quadIdealE1 Q2_eq_div2)).1 = zInf * (quadIdealE1 Q2_eq_div2).1 := by
  let g1 : lineMInf 2 Q2_div2 Q2_eq_div2 := quadIdealE1 Q2_eq_div2
  let g2 : lineMInf 2 Q2_div2 Q2_eq_div2 := quadIdealE2 Q2_eq_div2
  rcases (φ g1).2 with ⟨a, ha⟩
  rcases (φ g2).2 with ⟨c', hc'⟩
  have hg : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) : C2.AInf) • g1 =
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
        (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) : C2.AInf) • g2 := by
    apply Subtype.ext
    change AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) *
        AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) =
      AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) *
        AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
    ring
  have hrel :
      (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) : C2.AInf) • φ g1 =
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
        (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) : C2.AInf) • φ g2 := by
    rw [← map_smul, ← map_smul, hg]
  have hrel' := congrArg (fun m => eqAInf m.1) hrel
  rw [show ((AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) : C2.AInf) •
        φ g1).1 =
      AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.polyInf) * (φ g1).1 from rfl,
    show ((AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
        (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) : C2.AInf) • φ g2).1 =
      AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.polyInf)
        (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * (φ g2).1 from rfl,
    map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of] at hrel'
  have h1 := congrArg QuadAlg.a hrel'
  change 0 * _ + C2.polyInf * 1 * (eqAInf (φ g1).1).b =
    (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * (eqAInf (φ g2).1).a +
      C2.polyInf * 0 * _ at h1
  rw [hc'] at h1
  have h1' : (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * (Q2_div2 * (eqAInf (φ g1).1).b) =
      (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) *
        ((Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) * c') := by
    linear_combination h1 - (eqAInf (φ g1).1).b * Q2_eq_div2
  have h1'' := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (2 : ℂ)⁻¹) h1'
  have hev := congrArg (Polynomial.eval (2 : ℂ)⁻¹) h1''
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at hev
  rcases Polynomial.dvd_iff_isRoot.mpr
    ((mul_eq_zero.mp hev).resolve_left Q2_div2_eval2) with ⟨b, hb⟩
  refine ⟨eqAInf.symm ⟨a, b⟩, ?_⟩
  apply eqAInf.injective
  change eqAInf (φ g1).1 =
    eqAInf (eqAInf.symm ⟨a, b⟩ * AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹))
  rw [map_mul, RingEquiv.apply_symm_apply, adjoinRootEquivQuad_of]
  exact QuadAlg.ext
    (by change (eqAInf (φ g1).1).a =
        a * (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹) + Q2 * b * 0; rw [ha]; ring)
    (by change (eqAInf (φ g1).1).b =
        a * 0 + b * (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹); rw [hb]; ring)

/-- Vanishing of pushed-forward endomorphism `ν0_g1` on `(0, 1) : F2.bundle.M0`. -/
lemma nu_vanish_01
    (ν0_g1 ν0_g2 : Module.End C2.A0 F2.bundle.M0)
    (νInf_g1 : Module.End C2.AInf F2.bundle.MInf)
    (ν0Inf_g1 : Module.End C2.A0Inf F2.bundle.M0Inf)
    (hν0 : ∀ y : F2.bundle.M0, ν0Inf_g1 (F2.bundle.loc0 y) = F2.bundle.loc0 (ν0_g1 y))
    (hνInf : ∀ y : F2.bundle.MInf, ν0Inf_g1 (F2.bundle.locInf y) = F2.bundle.locInf (νInf_g1 y))
    (hrel_eval : ∀ y : F2.bundle.M0,
      (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • ν0_g1 y =
        (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
          (Polynomial.X - Polynomial.C 1) : C2.A0) • ν0_g2 y) :
    (ν0_g1 (0, 1)).1 = 0 ∧ (ν0_g1 (0, 1)).2 = 0 := by
  have hloc_01 : F2.bundle.loc0 (0, 1) = F2.bundle.locInf (0, 1) := by
    apply Prod.ext
    · apply Subtype.ext
      change AdjoinRoot.of _ (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
          C2.iota0 0 = C2.iotaInf 0
      simp
    · change C2.iota0 1 = C2.iotaInf 1
      simp
  have h01_snd : (ν0_g1 (0, 1)).2 = 0 := by
    have hEq := congrArg Prod.snd
      (((hν0 (0, 1)).symm.trans (congrArg ν0Inf_g1 hloc_01)).trans (hνInf (0, 1)))
    change C2.iota0 (ν0_g1 (0, 1)).2 = C2.iotaInf (νInf_g1 (0, 1)).2 at hEq
    have hEq' := congrArg eqA0Inf hEq
    rw [eqA0Inf_iota0, eqA0Inf_iotaInf] at hEq'
    have ha := congrArg QuadAlg.a hEq'
    have hb := congrArg QuadAlg.b hEq'
    change toLaurentHom (eqA0 (ν0_g1 (0, 1)).2).a =
      invLaurentHom (eqAInf (νInf_g1 (0, 1)).2).a at ha
    change toLaurentHom (eqA0 (ν0_g1 (0, 1)).2).b =
      LaurentPolynomial.T (-3) * invLaurentHom (eqAInf (νInf_g1 (0, 1)).2).b at hb
    have hb0 : (eqA0 (ν0_g1 (0, 1)).2).b = 0 :=
      eq_zero_of_toLaurent_eq_Tneg3_invLaurent hb
    have haC : (eqA0 (ν0_g1 (0, 1)).2).a = Polynomial.C ((eqA0 (ν0_g1 (0, 1)).2).a.coeff 0) :=
      eq_C_of_toLaurent_eq_invLaurent ha
    have hr := congrArg (fun z => (eqA0 z.2).b) (hrel_eval (0, 1))
    change (eqA0 (AdjoinRoot.root _ * (ν0_g1 (0, 1)).2)).b =
      (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) * (ν0_g2 (0, 1)).2)).b at hr
    rw [map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of] at hr
    change 0 * _ + 1 * (eqA0 (ν0_g1 (0, 1)).2).a =
      (Polynomial.X - Polynomial.C 1) * (eqA0 (ν0_g2 (0, 1)).2).b + 0 * _ at hr
    have hev := congrArg (Polynomial.eval 1) hr
    simp only [zero_mul, zero_add, one_mul, add_zero, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self] at hev
    rw [haC, Polynomial.eval_C] at hev
    apply eqA0.injective
    rw [map_zero]
    exact QuadAlg.ext (by change (eqA0 (ν0_g1 (0, 1)).2).a = 0; rw [haC, hev, map_zero]) hb0
  have h01_fst : (ν0_g1 (0, 1)).1 = 0 := by
    have hEq := congrArg (fun z => z.1.1)
      (((hν0 (0, 1)).symm.trans (congrArg ν0Inf_g1 hloc_01)).trans (hνInf (0, 1)))
    change AdjoinRoot.of _ (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
        C2.iota0 (ν0_g1 (0, 1)).1.1 = C2.iotaInf (νInf_g1 (0, 1)).1.1 at hEq
    have hEq' := congrArg eqA0Inf hEq
    rw [eqA0Inf.map_mul, adjoinRootEquivQuad_of, eqA0Inf_iota0, eqA0Inf_iotaInf] at hEq'
    have ha := congrArg QuadAlg.a hEq'
    have hb := congrArg QuadAlg.b hEq'
    change (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
        toLaurentHom (eqA0 (ν0_g1 (0, 1)).1.1).a + _ * 0 * _ =
      invLaurentHom (eqAInf (νInf_g1 (0, 1)).1.1).a at ha
    change (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
        toLaurentHom (eqA0 (ν0_g1 (0, 1)).1.1).b + 0 * _ =
      LaurentPolynomial.T (-3) * invLaurentHom (eqAInf (νInf_g1 (0, 1)).1.1).b at hb
    simp only [mul_zero, zero_mul, add_zero] at ha hb
    have hb' : LaurentPolynomial.C (-(2 : ℂ)⁻¹) * LaurentPolynomial.T (-1) *
        toLaurentHom (eqA0 (ν0_g1 (0, 1)).1.1).b =
      LaurentPolynomial.T (-3) * invLaurentHom (eqAInf (νInf_g1 (0, 1)).1.1).b := by
      simpa [map_neg] using hb
    have hb0 : (eqA0 (ν0_g1 (0, 1)).1.1).b = 0 :=
      eq_zero_of_C_Tneg1_toLaurent_eq_Tneg3_invLaurent (by norm_num) hb'
    -- From hrel_eval, (X - 1) divides (eqA0 (ν0_g1 (0, 1)).1.1).a!
    have hr := congrArg (fun z => (eqA0 z.1.1).b) (hrel_eval (0, 1))
    change (eqA0 (AdjoinRoot.root _ * (ν0_g1 (0, 1)).1.1)).b =
      (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) * (ν0_g2 (0, 1)).1.1)).b at hr
    rw [map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of] at hr
    change 0 * _ + 1 * (eqA0 (ν0_g1 (0, 1)).1.1).a =
      (Polynomial.X - Polynomial.C 1) * (eqA0 (ν0_g2 (0, 1)).1.1).b + 0 * _ at hr
    simp only [zero_mul, zero_add, one_mul, add_zero] at hr
    set d := (eqA0 (ν0_g2 (0, 1)).1.1).b
    have ha' : LaurentPolynomial.C (-(2 : ℂ)⁻¹) * LaurentPolynomial.T (-1) *
        toLaurentHom ((Polynomial.X - Polynomial.C 1) * d) =
      invLaurentHom (eqAInf (νInf_g1 (0, 1)).1.1).a := by
      rw [← hr]; simpa [map_neg] using ha
    have hdC : d = Polynomial.C (d.coeff 0) :=
      eq_C_of_C_Tneg1_toLaurent_mul_linear_eq_invLaurent (by norm_num) ha'
    -- AND (ν0_g1 (0, 1)).1 ∈ lineM0 2, so (X - 2) divides (X - 1) * d!
    rcases (ν0_g1 (0, 1)).1.2 with ⟨a', ha'2⟩
    have hev2 := congrArg (Polynomial.eval 2) (hr.symm.trans ha'2)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul] at hev2
    have hd2 : d.eval 2 = 0 := (mul_eq_zero.mp hev2).resolve_left (by norm_num)
    rw [hdC, Polynomial.eval_C] at hd2
    apply Subtype.ext; apply eqA0.injective
    change eqA0 (ν0_g1 (0, 1)).1.1 = eqA0 0
    rw [map_zero]
    exact QuadAlg.ext
      (by change (eqA0 (ν0_g1 (0, 1)).1.1).a = 0; rw [hr, hdC, hd2, map_zero, mul_zero]) hb0
  exact ⟨h01_fst, h01_snd⟩

/-- Vanishing of pushed-forward endomorphism `ν0_g1` on `(e1_2, 0) : F2.bundle.M0`. -/
lemma nu_vanish_e12
    (ν0_g1 ν0_g2 : Module.End C2.A0 F2.bundle.M0)
    (νInf_g1 : Module.End C2.AInf F2.bundle.MInf)
    (ν0Inf_g1 : Module.End C2.A0Inf F2.bundle.M0Inf)
    (hν0 : ∀ y : F2.bundle.M0, ν0Inf_g1 (F2.bundle.loc0 y) = F2.bundle.loc0 (ν0_g1 y))
    (hνInf : ∀ y : F2.bundle.MInf, ν0Inf_g1 (F2.bundle.locInf y) = F2.bundle.locInf (νInf_g1 y))
    (hrel_eval : ∀ y : F2.bundle.M0,
      (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • ν0_g1 y =
        (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
          (Polynomial.X - Polynomial.C 1) : C2.A0) • ν0_g2 y) :
    (ν0_g1 ((quadIdealE1 P2_eq_div2 : lineM0 2 P2_div2 P2_eq_div2), 0)).1 = 0 ∧
    (ν0_g1 ((quadIdealE1 P2_eq_div2 : lineM0 2 P2_div2 P2_eq_div2), 0)).2 = 0 := by
  let e1_2 : lineM0 2 P2_div2 P2_eq_div2 := quadIdealE1 P2_eq_div2
  let e1_2' : lineMInf 2 Q2_div2 Q2_eq_div2 := quadIdealE1 Q2_eq_div2
  have hloc_e12 : F2.bundle.loc0 (e1_2, 0) = F2.bundle.locInf (e1_2', 0) := by
    apply Prod.ext
    · apply Subtype.ext
      change AdjoinRoot.of _ (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
          C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2)) =
        C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹))
      have h1 : C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2)) =
          AdjoinRoot.of _ (LaurentPolynomial.T 1 - LaurentPolynomial.C 2) := by
        rw [C2_iota0_of]; congr 1; unfold toLaurentHom; simp
      have h2 : C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹)) =
          AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) := by
        rw [C2_iotaInf_of]; congr 1; unfold invLaurentHom; simp
      rw [h1, h2, ← map_mul]; congr 1
      exact (Tneg1_sub_C_inv_eq 2 (by norm_num)).symm
    · change C2.iota0 0 = C2.iotaInf 0; simp
  have h10_snd : (ν0_g1 (e1_2, 0)).2 = 0 := by
    have hEq := congrArg Prod.snd (((hν0 (e1_2, 0)).symm.trans
      (congrArg ν0Inf_g1 hloc_e12)).trans (hνInf (e1_2', 0)))
    change C2.iota0 (ν0_g1 (e1_2, 0)).2 = C2.iotaInf (νInf_g1 (e1_2', 0)).2 at hEq
    have hEq' := congrArg eqA0Inf hEq
    rw [eqA0Inf_iota0, eqA0Inf_iotaInf] at hEq'
    have ha := congrArg QuadAlg.a hEq'
    have hb := congrArg QuadAlg.b hEq'
    change toLaurentHom (eqA0 (ν0_g1 (e1_2, 0)).2).a =
      invLaurentHom (eqAInf (νInf_g1 (e1_2', 0)).2).a at ha
    change toLaurentHom (eqA0 (ν0_g1 (e1_2, 0)).2).b =
      LaurentPolynomial.T (-3) * invLaurentHom (eqAInf (νInf_g1 (e1_2', 0)).2).b at hb
    have hb0 : (eqA0 (ν0_g1 (e1_2, 0)).2).b = 0 :=
      eq_zero_of_toLaurent_eq_Tneg3_invLaurent hb
    have haC : (eqA0 (ν0_g1 (e1_2, 0)).2).a =
        Polynomial.C ((eqA0 (ν0_g1 (e1_2, 0)).2).a.coeff 0) :=
      eq_C_of_toLaurent_eq_invLaurent ha
    have hr := congrArg (fun z => (eqA0 z.2).b) (hrel_eval (e1_2, 0))
    change (eqA0 (AdjoinRoot.root _ * (ν0_g1 (e1_2, 0)).2)).b =
      (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) * (ν0_g2 (e1_2, 0)).2)).b at hr
    rw [map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of] at hr
    change 0 * _ + 1 * (eqA0 (ν0_g1 (e1_2, 0)).2).a =
      (Polynomial.X - Polynomial.C 1) * (eqA0 (ν0_g2 (e1_2, 0)).2).b + 0 * _ at hr
    have hev := congrArg (Polynomial.eval 1) hr
    simp only [zero_mul, zero_add, one_mul, add_zero, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self] at hev
    rw [haC, Polynomial.eval_C] at hev
    apply eqA0.injective; rw [map_zero]
    exact QuadAlg.ext (by change (eqA0 (ν0_g1 (e1_2, 0)).2).a = 0; rw [haC, hev, map_zero]) hb0
  have h10_fst : (ν0_g1 (e1_2, 0)).1 = 0 := by
    -- Restrict ν0_g1 and νInf_g1 to End(lineM0 2) and End(lineMInf 2)!
    let φ0 : Module.End C2.A0 (lineM0 2 P2_div2 P2_eq_div2) :=
      { toFun := fun m => (ν0_g1 (m, 0)).1
        map_add' := fun x y => by
          have h : ((x + y, (0 : C2.A0)) : F2.bundle.M0) =
              ((x, (0 : C2.A0)) : F2.bundle.M0) + ((y, (0 : C2.A0)) : F2.bundle.M0) :=
            Prod.ext rfl (add_zero 0).symm
          exact congrArg Prod.fst ((congrArg ν0_g1 h).trans (ν0_g1.map_add (x, 0) (y, 0)))
        map_smul' := fun r x => by
          have h : ((r • x, (0 : C2.A0)) : F2.bundle.M0) =
              r • ((x, (0 : C2.A0)) : F2.bundle.M0) :=
            Prod.ext rfl (smul_zero r).symm
          exact congrArg Prod.fst ((congrArg ν0_g1 h).trans (ν0_g1.map_smul r (x, 0))) }
    obtain ⟨z0, hz0⟩ := end_lineM0_eq_mul φ0
    let φInf : Module.End C2.AInf (lineMInf 2 Q2_div2 Q2_eq_div2) :=
      { toFun := fun m => (νInf_g1 (m, 0)).1
        map_add' := fun x y => by
          have h : ((x + y, (0 : C2.AInf)) : F2.bundle.MInf) =
              ((x, (0 : C2.AInf)) : F2.bundle.MInf) + ((y, (0 : C2.AInf)) : F2.bundle.MInf) :=
            Prod.ext rfl (add_zero 0).symm
          exact congrArg Prod.fst ((congrArg νInf_g1 h).trans (νInf_g1.map_add (x, 0) (y, 0)))
        map_smul' := fun r x => by
          have h : ((r • x, (0 : C2.AInf)) : F2.bundle.MInf) =
              r • ((x, (0 : C2.AInf)) : F2.bundle.MInf) :=
            Prod.ext rfl (smul_zero r).symm
          exact congrArg Prod.fst ((congrArg νInf_g1 h).trans (νInf_g1.map_smul r (x, 0))) }
    obtain ⟨zInf, hzInf⟩ := end_lineMInf_eq_mul_e1 φInf
    have hEq := congrArg (fun z => z.1.1) (((hν0 (e1_2, 0)).symm.trans
      (congrArg ν0Inf_g1 hloc_e12)).trans (hνInf (e1_2', 0)))
    have hloc0_e12 : (F2.bundle.loc0 (e1_2, 0)).1.1 = (F2.bundle.locInf (e1_2', 0)).1.1 :=
      congrArg (fun z => z.1.1) hloc_e12
    have hEq2 : C2.iota0 z0 * (F2.bundle.locInf (e1_2', 0)).1.1 =
        C2.iotaInf zInf * (F2.bundle.locInf (e1_2', 0)).1.1 := by
      have hL : (F2.bundle.loc0 (ν0_g1 (e1_2, 0))).1.1 =
          C2.iota0 z0 * (F2.bundle.loc0 (e1_2, 0)).1.1 := by
        change AdjoinRoot.of _ (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
            C2.iota0 (φ0 e1_2).1 =
          C2.iota0 z0 *
            (AdjoinRoot.of _ (-LaurentPolynomial.C (2 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
              C2.iota0 e1_2.1)
        rw [hz0 e1_2, C2.iota0.map_mul]; ring
      have hR : (F2.bundle.locInf (νInf_g1 (e1_2', 0))).1.1 =
          C2.iotaInf zInf * (F2.bundle.locInf (e1_2', 0)).1.1 := by
        change C2.iotaInf (φInf e1_2').1 = C2.iotaInf zInf * C2.iotaInf e1_2'.1
        rw [hzInf, map_mul]
      calc C2.iota0 z0 * (F2.bundle.locInf (e1_2', 0)).1.1
          = C2.iota0 z0 * (F2.bundle.loc0 (e1_2, 0)).1.1 := by rw [hloc0_e12]
        _ = (F2.bundle.loc0 (ν0_g1 (e1_2, 0))).1.1 := hL.symm
        _ = (F2.bundle.locInf (νInf_g1 (e1_2', 0))).1.1 := hEq
        _ = C2.iotaInf zInf * (F2.bundle.locInf (e1_2', 0)).1.1 := hR
    have hval : (F2.bundle.locInf (e1_2', 0)).1.1 =
        AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) := by
      change C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C (2 : ℂ)⁻¹)) = _
      rw [C2_iotaInf_of]; congr 1; unfold invLaurentHom; simp
    rw [hval] at hEq2
    have hEq2' := congrArg eqA0Inf hEq2
    rw [map_mul, map_mul, adjoinRootEquivQuad_of, eqA0Inf_iota0, eqA0Inf_iotaInf] at hEq2'
    have hne := Tneg1_sub_C_ne_zero (2 : ℂ)⁻¹
    have ha : toLaurentHom (eqA0 z0).a = invLaurentHom (eqAInf zInf).a := by
      have := congrArg QuadAlg.a hEq2'
      change toLaurentHom (eqA0 z0).a *
            (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) + _ * 0 =
        invLaurentHom (eqAInf zInf).a *
            (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) + _ * 0 at this
      simp only [mul_zero, add_zero] at this
      exact mul_right_cancel₀ hne this
    have hb : toLaurentHom (eqA0 z0).b =
        LaurentPolynomial.T (-3) * invLaurentHom (eqAInf zInf).b := by
      have := congrArg QuadAlg.b hEq2'
      change toLaurentHom (eqA0 z0).a * 0 +
          toLaurentHom (eqA0 z0).b * (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) =
        invLaurentHom (eqAInf zInf).a * 0 +
          (LaurentPolynomial.T (-3) * invLaurentHom (eqAInf zInf).b) *
            (LaurentPolynomial.T (-1) - LaurentPolynomial.C (2 : ℂ)⁻¹) at this
      simp only [mul_zero, zero_add] at this
      exact mul_right_cancel₀ hne this
    have hb0 : (eqA0 z0).b = 0 := eq_zero_of_toLaurent_eq_Tneg3_invLaurent hb
    have haC : (eqA0 z0).a = Polynomial.C ((eqA0 z0).a.coeff 0) :=
      eq_C_of_toLaurent_eq_invLaurent ha
    -- Use hrel_eval on (e1_2, 0): (X - 1) divides (eqA0 (z0 * (X - 2))).a = (eqA0 z0).a * (X - 2)!
    have hr := congrArg (fun z => (eqA0 z.1.1).b) (hrel_eval (e1_2, 0))
    change (eqA0 (AdjoinRoot.root _ * (φ0 e1_2).1)).b =
      (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) * (ν0_g2 (e1_2, 0)).1.1)).b at hr
    rw [hz0 e1_2] at hr
    change (eqA0 (AdjoinRoot.root _ *
        (z0 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2)))).b =
      (eqA0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) * (ν0_g2 (e1_2, 0)).1.1)).b at hr
    rw [map_mul, map_mul, map_mul, adjoinRootEquivQuad_root, adjoinRootEquivQuad_of,
      adjoinRootEquivQuad_of] at hr
    change 0 * _ + 1 * ((eqA0 z0).a * (Polynomial.X - Polynomial.C 2) + P2 * (eqA0 z0).b * 0) =
      (Polynomial.X - Polynomial.C 1) * (eqA0 (ν0_g2 (e1_2, 0)).1.1).b + 0 * _ at hr
    have hev := congrArg (Polynomial.eval 1) hr
    simp only [zero_mul, zero_add, one_mul, mul_zero, add_zero, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self] at hev
    rw [haC, Polynomial.eval_C] at hev
    have hc0 : (eqA0 z0).a.coeff 0 = 0 := (mul_eq_zero.mp hev).resolve_right (by norm_num)
    have hz0z : z0 = 0 := by
      apply eqA0.injective; rw [map_zero]
      exact QuadAlg.ext (by change (eqA0 z0).a = 0; rw [haC, hc0, map_zero]) hb0
    apply Subtype.ext
    change (φ0 e1_2).1 = 0
    rw [hz0 e1_2, hz0z, zero_mul]
  exact ⟨h10_fst, h10_snd⟩

/-- An endomorphism of `F2.bundle.M0` vanishing on `(0, 1)` and `(e1_2, 0)` is zero. -/
lemma end_F2_eq_zero_of_basis (ν0_g1 : Module.End C2.A0 F2.bundle.M0)
    (h01_fst : (ν0_g1 (0, 1)).1 = 0) (h01_snd : (ν0_g1 (0, 1)).2 = 0)
    (h10_fst : (ν0_g1 ((quadIdealE1 P2_eq_div2 : lineM0 2 P2_div2 P2_eq_div2), 0)).1 = 0)
    (h10_snd : (ν0_g1 ((quadIdealE1 P2_eq_div2 : lineM0 2 P2_div2 P2_eq_div2), 0)).2 = 0) :
    ν0_g1 = 0 := by
  let e1_2 : lineM0 2 P2_div2 P2_eq_div2 := quadIdealE1 P2_eq_div2
  apply LinearMap.ext
  intro y
  let y1 : lineM0 2 P2_div2 P2_eq_div2 := y.1
  let y2 : C2.A0 := y.2
  let p1 : F2.bundle.M0 := (y1, (0 : C2.A0))
  let p2 : F2.bundle.M0 := ((0 : lineM0 2 P2_div2 P2_eq_div2), (1 : C2.A0))
  let pe : F2.bundle.M0 := (e1_2, (0 : C2.A0))
  have hy : y = p1 + y2 • p2 := by
    apply Prod.ext
    · change y1 = y1 + y2 • 0; rw [smul_zero, add_zero]
    · change y2 = 0 + y2 * 1; ring
  have hνy : ν0_g1 y = ν0_g1 p1 + y2 • ν0_g1 p2 :=
    (congrArg ν0_g1 hy).trans
      ((ν0_g1.map_add p1 (y2 • p2)).trans
        (congrArg (fun z => ν0_g1 p1 + z) (ν0_g1.map_smul y2 p2)))
  have h1 : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) : C2.A0) • p1 = y1.1 • pe := by
    apply Prod.ext
    · apply Subtype.ext
      change AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) * y1.1 =
        y1.1 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2); ring
    · change AdjoinRoot.of _ (Polynomial.X - Polynomial.C 2) * 0 = y1.1 * 0; ring
  have hν1 : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) : C2.A0) • ν0_g1 p1 = y1.1 • ν0_g1 pe :=
    (ν0_g1.map_smul _ p1).symm.trans ((congrArg ν0_g1 h1).trans (ν0_g1.map_smul y1.1 pe))
  have hne : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
      (Polynomial.X - Polynomial.C 2) : C2.A0) ≠ 0 := by
    intro h0
    have := congrArg (fun z => (eqA0 z).a) h0
    rw [adjoinRootEquivQuad_of, map_zero] at this
    exact Polynomial.X_sub_C_ne_zero 2 this
  apply Prod.ext
  · -- First component (ν0_g1 y).1 = 0
    have hfst : (ν0_g1 y).1 = (ν0_g1 p1).1 + y2 • (ν0_g1 p2).1 := congrArg Prod.fst hνy
    change (ν0_g1 y).1 = 0
    dsimp only [p2] at hfst
    rw [hfst, h01_fst, smul_zero, add_zero]
    apply Subtype.ext
    have h2 : (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
          (Polynomial.X - Polynomial.C 2) : C2.A0) • (ν0_g1 p1).1 = y1.1 • (ν0_g1 pe).1 :=
      congrArg Prod.fst hν1
    dsimp only [pe] at h2
    rw [h10_fst, smul_zero] at h2
    have hmul' : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) * (ν0_g1 p1).1.1 = 0 :=
      congrArg Subtype.val h2
    exact (mul_eq_zero.mp hmul').resolve_left hne
  · -- Second component (ν0_g1 y).2 = 0
    have hsnd : (ν0_g1 y).2 = (ν0_g1 p1).2 + y2 • (ν0_g1 p2).2 := congrArg Prod.snd hνy
    change (ν0_g1 y).2 = 0
    dsimp only [p2] at hsnd
    rw [hsnd, h01_snd, smul_zero, add_zero]
    have h2 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 2) * (ν0_g1 p1).2 = y1.1 * (ν0_g1 pe).2 :=
      congrArg Prod.snd hν1
    dsimp only [pe] at h2
    rw [h10_snd, mul_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hne

/-- Main refutation: `End(F1)` and `End(F2)` are NOT isomorphic as `𝒪_X`-modules. -/
theorem not_endModuleIso_F1_F2 : ¬ EndModuleIso F1.bundle F2.bundle := by
  rintro ⟨e0, eInf, e0Inf, hcomm0, hcommInf⟩
  -- Explicit nonzero map μ : L_1 → End(F1) sending m ↦ (fun (_, z2) => (z2 • m, 0))
  let μ0 : lineM0 1 P2_div1 P2_eq_div1 →ₗ[C2.A0] Module.End C2.A0 F1.bundle.M0 :=
    { toFun := fun m =>
        { toFun := fun x => (x.2 • m, 0)
          map_add' := fun x y => Prod.ext (add_smul x.2 y.2 m) (add_zero 0).symm
          map_smul' := fun r x => Prod.ext (mul_smul r x.2 m) (smul_zero r).symm }
      map_add' := fun m n => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · exact smul_add x.2 m n
        · exact (add_zero 0).symm
      map_smul' := fun r m => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · apply Subtype.ext
          change x.2 * (r * m.1) = r * (x.2 * m.1); ring
        · exact (smul_zero r).symm }
  let μInf : lineMInf 1 Q2_div1 Q2_eq_div1' →ₗ[C2.AInf] Module.End C2.AInf F1.bundle.MInf :=
    { toFun := fun m =>
        { toFun := fun x => (x.2 • m, 0)
          map_add' := fun x y => Prod.ext (add_smul x.2 y.2 m) (add_zero 0).symm
          map_smul' := fun r x => Prod.ext (mul_smul r x.2 m) (smul_zero r).symm }
      map_add' := fun m n => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · exact smul_add x.2 m n
        · exact (add_zero 0).symm
      map_smul' := fun r m => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · apply Subtype.ext
          change x.2 * (r * m.1) = r * (x.2 * m.1); ring
        · exact (smul_zero r).symm }
  let μ0Inf : lineM0Inf 1 P2_div1 P2_eq_div1 →ₗ[C2.A0Inf] Module.End C2.A0Inf F1.bundle.M0Inf :=
    { toFun := fun m =>
        { toFun := fun x => (x.2 • m, 0)
          map_add' := fun x y => Prod.ext (add_smul x.2 y.2 m) (add_zero 0).symm
          map_smul' := fun r x => Prod.ext (mul_smul r x.2 m) (smul_zero r).symm }
      map_add' := fun m n => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · exact smul_add x.2 m n
        · exact (add_zero 0).symm
      map_smul' := fun r m => by
        apply LinearMap.ext; intro x; apply Prod.ext
        · apply Subtype.ext
          change x.2 * (r * m.1) = r * (x.2 * m.1); ring
        · exact (smul_zero r).symm }
  -- Generators g1 = (X - 1, 0), g2 = (0, 1) of L_1 on U_0, and g1' = (X - 1, 0) on U_Inf
  let g1 : lineM0 1 P2_div1 P2_eq_div1 := quadIdealE1 P2_eq_div1
  let g2 : lineM0 1 P2_div1 P2_eq_div1 := quadIdealE2 P2_eq_div1
  let g1' : lineMInf 1 Q2_div1 Q2_eq_div1' := quadIdealE1 Q2_eq_div1'
  let g1_0Inf : lineM0Inf 1 P2_div1 P2_eq_div1 :=
    ⟨AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1), by
      change (LaurentPolynomial.T 1 - LaurentPolynomial.C (1 : ℂ)) ∣
        (eqA0Inf (AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1))).a
      rw [adjoinRootEquivQuad_of]
      refine ⟨-LaurentPolynomial.T (-1), ?_⟩
      rw [mul_neg, sub_mul, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by ring,
        LaurentPolynomial.T_zero, map_one, one_mul]; ring⟩
  have hloc0_g1 : (F1.bundle.loc0 (g1, 0)).1 = g1_0Inf := by
    apply Subtype.ext
    change AdjoinRoot.of _ (-LaurentPolynomial.C (1 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
        C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1)) =
      AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1)
    have h1 : C2.iota0 (AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1)) =
        AdjoinRoot.of _ (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) := by
      rw [C2_iota0_of]; congr 1; unfold toLaurentHom; simp
    rw [h1, ← map_mul]; congr 1
    have h := Tneg1_sub_C_inv_eq 1 one_ne_zero
    simpa [inv_one] using h.symm
  have hlocInf_g1 : (F1.bundle.locInf (g1', 0)).1 = g1_0Inf := by
    apply Subtype.ext
    change C2.iotaInf (AdjoinRoot.of _ (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹)) =
      AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1)
    rw [C2_iotaInf_of]; congr 1; unfold invLaurentHom; simp
  -- Commutativity of μ with F1.loc0 and F1.locInf at g1 and g1'
  have hμ0_g1 : ∀ x : F1.bundle.M0,
      μ0Inf g1_0Inf (F1.bundle.loc0 x) = F1.bundle.loc0 (μ0 g1 x) := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change C2.iota0 x.2 *
          AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1) =
        AdjoinRoot.of _ (-LaurentPolynomial.C (1 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
          C2.iota0 (x.2 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1))
      rw [C2.iota0.map_mul, C2_iota0_of]
      have h1 : toLaurentHom (Polynomial.X - Polynomial.C (1 : ℂ)) =
          LaurentPolynomial.T 1 - LaurentPolynomial.C 1 := by unfold toLaurentHom; simp
      rw [h1]
      have h2 : AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (toLaurentHom C2.poly))
            (-LaurentPolynomial.C (1 : ℂ)⁻¹ * LaurentPolynomial.T (-1)) *
          AdjoinRoot.of _ (LaurentPolynomial.T 1 - LaurentPolynomial.C 1) =
          AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1) := by
        rw [← map_mul]; congr 1
        have h := Tneg1_sub_C_inv_eq 1 one_ne_zero
        simpa [inv_one] using h.symm
      linear_combination -C2.iota0 x.2 * h2
    · change (0 : C2.A0Inf) = C2.iota0 0; simp
  have hμInf_g1 : ∀ x : F1.bundle.MInf,
      μ0Inf g1_0Inf (F1.bundle.locInf x) = F1.bundle.locInf (μInf g1' x) := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change C2.iotaInf x.2 *
          AdjoinRoot.of _ (LaurentPolynomial.T (-1) - LaurentPolynomial.C 1) =
        C2.iotaInf (x.2 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹))
      rw [C2.iotaInf.map_mul, C2_iotaInf_of]
      have h1 : invLaurentHom (Polynomial.X - Polynomial.C (1 : ℂ)⁻¹) =
          LaurentPolynomial.T (-1) - LaurentPolynomial.C 1 := by unfold invLaurentHom; simp
      rw [h1]
    · change (0 : C2.A0Inf) = C2.iotaInf 0; simp
  -- Push forward through (e0, eInf, e0Inf) to endomorphisms of F2!
  let ν0_g1 : Module.End C2.A0 F2.bundle.M0 := e0 (μ0 g1)
  let ν0_g2 : Module.End C2.A0 F2.bundle.M0 := e0 (μ0 g2)
  let νInf_g1 : Module.End C2.AInf F2.bundle.MInf := eInf (μInf g1')
  let ν0Inf_g1 : Module.End C2.A0Inf F2.bundle.M0Inf := e0Inf (μ0Inf g1_0Inf)
  have hν0 : ∀ y : F2.bundle.M0, ν0Inf_g1 (F2.bundle.loc0 y) = F2.bundle.loc0 (ν0_g1 y) :=
    hcomm0 (μ0 g1) (μ0Inf g1_0Inf) hμ0_g1
  have hνInf : ∀ y : F2.bundle.MInf, ν0Inf_g1 (F2.bundle.locInf y) = F2.bundle.locInf (νInf_g1 y) :=
    hcommInf (μInf g1') (μ0Inf g1_0Inf) hμInf_g1
  -- Fundamental relation on U_0: root • ν0_g1 = (X - 1) • ν0_g2
  have hrel_ν : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • ν0_g1 =
      (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
        (Polynomial.X - Polynomial.C 1) : C2.A0) • ν0_g2 := by
    have hg : (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • g1 =
        (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
          (Polynomial.X - Polynomial.C 1) : C2.A0) • g2 := by
      apply Subtype.ext
      change AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) *
          AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) =
        AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly)
      ring
    dsimp only [ν0_g1, ν0_g2]
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, hg]
  -- Helper: evaluate relation on any y : F2.bundle.M0
  have hrel_eval : ∀ y : F2.bundle.M0,
      (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C C2.poly) : C2.A0) • ν0_g1 y =
        (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C2.poly)
          (Polynomial.X - Polynomial.C 1) : C2.A0) • ν0_g2 y :=
    fun y => congrArg (fun f : Module.End C2.A0 F2.bundle.M0 => f y) hrel_ν
  -- Now prove ν0_g1 = 0 by checking all 4 matrix entries on F2.bundle.M0 = lineM0 2 × C2.A0!
  obtain ⟨h01_fst, h01_snd⟩ := nu_vanish_01 ν0_g1 ν0_g2 νInf_g1 ν0Inf_g1 hν0 hνInf hrel_eval
  obtain ⟨h10_fst, h10_snd⟩ := nu_vanish_e12 ν0_g1 ν0_g2 νInf_g1 ν0Inf_g1 hν0 hνInf hrel_eval
  have hν0_g1_zero : ν0_g1 = 0 := end_F2_eq_zero_of_basis ν0_g1 h01_fst h01_snd h10_fst h10_snd
  -- Contradiction: e0 (μ0 g1) = 0 implies μ0 g1 = 0, impossible since (μ0 g1 (0, 1)).1 = g1 ≠ 0!
  have hμ0_zero : μ0 g1 = 0 := e0.injective (hν0_g1_zero.trans (map_zero e0).symm)
  have hval := congrArg (fun f : Module.End C2.A0 F1.bundle.M0 => (eqA0 (f (0, 1)).1.1).a) hμ0_zero
  change (eqA0 (1 * AdjoinRoot.of _ (Polynomial.X - Polynomial.C 1))).a = (eqA0 0).a at hval
  rw [one_mul, adjoinRootEquivQuad_of, map_zero] at hval
  change Polynomial.X - Polynomial.C (1 : ℂ) = 0 at hval
  exact Polynomial.X_sub_C_ne_zero 1 hval

end MO299682Proof

/-- Complete disproof of MO 299682: there exist a smooth projective genus-2 complex hyperelliptic
curve `C2` (`y² = (x-1)(x-2)(x-3)(x-4)(x-5)(x-6)`), parabolic bundles `parE 1, parE 2` on `ℙ¹`,
and rank-2 involution-invariant bundles `F1, F2` on `C2` fitting in the required short exact
sequences such that both `End(E) ≃ End(E')` (as `𝒪_{ℙ¹}`-algebras) and `ParEnd(E) ≃ ParEnd(E')`
(as `𝒪_{ℙ¹}`-modules), yet `End(F) ≄ End(G)` (even as `𝒪_X`-modules). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299682.main) := by
  intro h
  exact MO299682Proof.not_endModuleIso_F1_F2
    (h MO299682Proof.C2 (MO299682Proof.parE 1) (MO299682Proof.parE 2)
      MO299682Proof.F1 MO299682Proof.F2
      (MO299682Proof.fitsInExactSeq_mkInvF 1 MO299682Proof.w1_mem
        MO299682Proof.P2_div1 MO299682Proof.Q2_div1
        MO299682Proof.P2_eq_div1 MO299682Proof.P2_div1_eval1
        MO299682Proof.Q2_eq_div1' MO299682Proof.Q2_div1_eval1')
      (MO299682Proof.fitsInExactSeq_mkInvF 2 MO299682Proof.w2_mem
        MO299682Proof.P2_div2 MO299682Proof.Q2_div2
        MO299682Proof.P2_eq_div2 MO299682Proof.P2_div2_eval2
        MO299682Proof.Q2_eq_div2 MO299682Proof.Q2_div2_eval2)
      MO299682Proof.endAlgIso_parE1_parE2
      MO299682Proof.parEndModuleIso_parE1_parE2)
