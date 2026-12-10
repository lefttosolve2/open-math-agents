import OMAStatements.S_mo_293131
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Proof of Regular Functions on a Line Bundle Minus the Zero Section (MO-293131)

1. General graded ring isomorphism: for any finite affine trivializing atlas `atlas`,
   we construct a ring isomorphism `Φ : RegularFunctionOnZ atlas ≃+* SectionRing atlas`
   matching Laurent degree `d` on `Z = L \ {0}` with global sections in `H⁰(X, L^{-d})`,
   and prove that `𝔾_m`-weight-`d` homogeneous functions correspond precisely to
   `DirectSum.of _ (-d) s`.
2. Concrete geometric instantiation on `ℙ¹_R` with `L = O_{ℙ¹}(-1)`:
   we prove `H⁰(ℙ¹_R, O(-m)) = 0` for `m > 0` and construct an explicit ring isomorphism
   `RegularFunctionOnZ (p1TautologicalAtlas R) ≃+* MvPolynomial (Fin 2) R`.
-/

namespace OMA.P_mo_293131

open OMA.S_mo_293131

/-! ## Section 1: General Graded Ring Isomorphism `Γ(Z, O_Z) ≃+* ⨁_k H⁰(X, L^k)` -/

private lemma laurent_coeff_finset_sum {A : Type} [CommRing A] {α : Type*} (s : Finset α)
    (F : α → LaurentPolynomial A) (n : ℤ) :
    (∑ a ∈ s, F a).coeff n = ∑ a ∈ s, (F a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

/-- The `d`-th Laurent coefficient of a regular function on `Z` is a global section of `L^{-d}`. -/
private def coeffSection (atlas : LineBundleAtlas) (f : RegularFunctionOnZ atlas) (d : ℤ) :
    GlobalSection atlas (-d) :=
  ⟨fun i => (f.1 i).coeff d, fun i j => by
    have h := f.2 i j d
    calc atlas.resL i j ((f.1 i).coeff d)
        = (1 : atlas.Aij i j) * atlas.resL i j ((f.1 i).coeff d) := (one_mul _).symm
      _ = (((atlas.g i j ^ (-d) * atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j)) *
            atlas.resL i j ((f.1 i).coeff d) := by
            rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      _ = ((atlas.g i j ^ (-d) : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
            (((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
              atlas.resL i j ((f.1 i).coeff d)) := by
            rw [Units.val_mul, mul_assoc]
      _ = ((atlas.g i j ^ (-d) : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
            atlas.resR i j ((f.1 j).coeff d) := by rw [h]⟩

/-- Finite union of Laurent supports across all charts of the finite atlas. -/
private noncomputable def supportUnion (atlas : LineBundleAtlas)
    (f : RegularFunctionOnZ atlas) : Finset ℤ :=
  Finset.univ.biUnion fun i : atlas.ι => (f.1 i).coeff.support

/-- Forward map `Γ(Z, O_Z) → ⨁_k H⁰(X, L^k)` sending Laurent degree `d` to degree `-d`. -/
private noncomputable def toSectionRing (atlas : LineBundleAtlas)
    (f : RegularFunctionOnZ atlas) : SectionRing atlas :=
  ∑ d ∈ supportUnion atlas f,
    DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) (coeffSection atlas f d)

private lemma sectionRing_finset_sum_apply (atlas : LineBundleAtlas) {α : Type*} (s : Finset α)
    (F : α → SectionRing atlas) (k : ℤ) :
    (∑ a ∈ s, F a) k = ∑ a ∈ s, (F a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

private lemma toSectionRing_apply (atlas : LineBundleAtlas) (f : RegularFunctionOnZ atlas)
    (d : ℤ) (i : atlas.ι) :
    ((toSectionRing atlas f) (-d)).1 i = (f.1 i).coeff d := by
  classical
  unfold toSectionRing
  rw [sectionRing_finset_sum_apply]
  by_cases hd : d ∈ supportUnion atlas f
  · rw [Finset.sum_eq_single d]
    · rw [DirectSum.of_eq_same]
      rfl
    · intro m _ hmd
      rw [DirectSum.of_eq_of_ne]
      intro hneg
      exact hmd (neg_inj.mp hneg.symm)
    · intro hnot
      exact (hnot hd).elim
  · have hzero : (∑ m ∈ supportUnion atlas f,
        (DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-m) (coeffSection atlas f m)) (-d)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [DirectSum.of_eq_of_ne]
      intro hneg
      exact hd (neg_inj.mp hneg ▸ hm)
    rw [hzero]
    have hnoti : d ∉ (f.1 i).coeff.support := fun hi =>
      hd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    exact (Finsupp.notMem_support_iff.mp hnoti).symm

/-- Embedding of `H⁰(X, L^k)` into `Γ(Z, O_Z)` at Laurent degree `-k`. -/
private noncomputable def embedSection (atlas : LineBundleAtlas) (k : ℤ) :
    GlobalSection atlas k →+ RegularFunctionOnZ atlas where
  toFun s :=
    ⟨fun i => AddMonoidAlgebra.single (-k) (s.1 i), fun i j d => by
      change ((atlas.g i j ^ d : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
          atlas.resL i j ((AddMonoidAlgebra.single (-k) (s.1 i)).coeff d) =
        atlas.resR i j ((AddMonoidAlgebra.single (-k) (s.1 j)).coeff d)
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hd : -k = d
      · subst hd
        simp only [Finsupp.single_eq_same]
        rw [s.2 i j]
        calc ((atlas.g i j ^ (-k) : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
              (((atlas.g i j ^ k : (atlas.Aij i j)ˣ) : atlas.Aij i j) *
                atlas.resR i j (s.1 j))
            = (((atlas.g i j ^ (-k) * atlas.g i j ^ k : (atlas.Aij i j)ˣ) : atlas.Aij i j)) *
                atlas.resR i j (s.1 j) := by rw [Units.val_mul, mul_assoc]
          _ = atlas.resR i j (s.1 j) := by
                rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
      · simp [hd]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    change AddMonoidAlgebra.single (-k) (0 : atlas.A i) = 0
    rw [AddMonoidAlgebra.single_zero]
  map_add' s t := by
    apply Subtype.ext
    funext i
    rw [Subring.coe_add, Pi.add_apply]
    change AddMonoidAlgebra.single (-k) (s.1 i + t.1 i) =
      AddMonoidAlgebra.single (-k) (s.1 i) + AddMonoidAlgebra.single (-k) (t.1 i)
    rw [AddMonoidAlgebra.single_add]

/-- Inverse ring homomorphism `⨁_k H⁰(X, L^k) →+* Γ(Z, O_Z)`. -/
private noncomputable def fromSectionRing (atlas : LineBundleAtlas) :
    SectionRing atlas →+* RegularFunctionOnZ atlas :=
  DirectSum.toSemiring (embedSection atlas)
    (by
      apply Subtype.ext
      funext i
      change AddMonoidAlgebra.single (-0 : ℤ) (1 : atlas.A i) = 1
      rw [neg_zero, AddMonoidAlgebra.one_def])
    (fun {k m} s t => by
      apply Subtype.ext
      funext i
      rw [Subring.coe_mul, Pi.mul_apply]
      change AddMonoidAlgebra.single (-(k + m)) (s.1 i * t.1 i) =
        AddMonoidAlgebra.single (-k) (s.1 i) * AddMonoidAlgebra.single (-m) (t.1 i)
      rw [AddMonoidAlgebra.single_mul_single, neg_add])

private lemma fromSectionRing_coeff (atlas : LineBundleAtlas) (x : SectionRing atlas)
    (k : ℤ) (i : atlas.ι) :
    ((fromSectionRing atlas x).1 i).coeff (-k) = (x k).1 i := by
  induction x using DirectSum.induction_on with
  | zero =>
    simp
  | of m s =>
    rw [fromSectionRing, DirectSum.toSemiring_of]
    change ((embedSection atlas m s).1 i).coeff (-k) =
      ((DirectSum.of (fun k : ℤ => GlobalSection atlas k) m s) k).1 i
    change (AddMonoidAlgebra.single (-m) (s.1 i)).coeff (-k) = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hmk : m = k
    · subst hmk
      simp [DirectSum.of_eq_same]
    · have hneg : -m ≠ -k := fun h => hmk (neg_inj.mp h)
      rw [if_neg hneg, DirectSum.of_eq_of_ne m k _ (Ne.symm hmk)]
      rfl
  | add x y hx hy =>
    rw [map_add]
    change (((fromSectionRing atlas x).1 i + (fromSectionRing atlas y).1 i).coeff (-k)) =
      (x k).1 i + (y k).1 i
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]

private lemma toSectionRing_fromSectionRing (atlas : LineBundleAtlas) (x : SectionRing atlas) :
    toSectionRing atlas (fromSectionRing atlas x) = x := by
  ext k i
  have h := toSectionRing_apply atlas (fromSectionRing atlas x) (-k) i
  rw [neg_neg] at h
  rw [h, fromSectionRing_coeff]

private lemma fromSectionRing_toSectionRing (atlas : LineBundleAtlas)
    (f : RegularFunctionOnZ atlas) :
    fromSectionRing atlas (toSectionRing atlas f) = f := by
  classical
  ext i m
  unfold toSectionRing
  rw [map_sum]
  have hsum : ((∑ d ∈ supportUnion atlas f,
      fromSectionRing atlas
        (DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) (coeffSection atlas f d))).1 i).coeff m =
      ∑ d ∈ supportUnion atlas f,
        (AddMonoidAlgebra.single d ((f.1 i).coeff d)).coeff m := by
    have hval : (∑ d ∈ supportUnion atlas f,
        fromSectionRing atlas
          (DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) (coeffSection atlas f d))).1 i =
        ∑ d ∈ supportUnion atlas f, AddMonoidAlgebra.single d ((f.1 i).coeff d) := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [fromSectionRing, DirectSum.toSemiring_of]
      change AddMonoidAlgebra.single (-(-d)) ((f.1 i).coeff d) = _
      rw [neg_neg]
    rw [hval, laurent_coeff_finset_sum]
  rw [hsum]
  by_cases hm : m ∈ supportUnion atlas f
  · rw [Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro d _ hdm
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hdm]
    · intro hnot
      exact (hnot hm).elim
  · have hzero : (∑ d ∈ supportUnion atlas f,
        (AddMonoidAlgebra.single d ((f.1 i).coeff d)).coeff m) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro hdm
      exact hm (hdm ▸ hd)
    rw [hzero]
    have hnoti : m ∉ (f.1 i).coeff.support := fun hi =>
      hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
    exact (Finsupp.notMem_support_iff.mp hnoti).symm

/-- Part 1 of `main`: canonical graded ring isomorphism `Γ(Z, O_Z) ≃+* ⨁_k H⁰(X, L^k)`. -/
private theorem regularFunctionOnZ_equiv_sectionRing (atlas : LineBundleAtlas) :
    ∃ Φ : RegularFunctionOnZ atlas ≃+* SectionRing atlas,
      (∀ (f : RegularFunctionOnZ atlas) (d : ℤ) (i : atlas.ι),
        ((Φ f) (-d)).1 i = (f.1 i).coeff d) ∧
      (∀ (d : ℤ) (f : RegularFunctionOnZ atlas),
        IsHomogeneousOnZ atlas d f ↔
          ∃ s : GlobalSection atlas (-d),
            Φ f = DirectSum.of (fun k : ℤ => GlobalSection atlas k) (-d) s) := by
  let Ψ : SectionRing atlas ≃+* RegularFunctionOnZ atlas :=
    { fromSectionRing atlas with
      invFun := toSectionRing atlas
      left_inv := toSectionRing_fromSectionRing atlas
      right_inv := fromSectionRing_toSectionRing atlas }
  refine ⟨Ψ.symm, fun f d i => toSectionRing_apply atlas f d i, fun d f => ?_⟩
  constructor
  · intro hhom
    refine ⟨coeffSection atlas f d, ?_⟩
    ext k i
    have h := toSectionRing_apply atlas f (-k) i
    rw [neg_neg] at h
    change ((toSectionRing atlas f) k).1 i =
      ((DirectSum.of (fun m : ℤ => GlobalSection atlas m) (-d) (coeffSection atlas f d)) k).1 i
    rw [h]
    by_cases hkd : k = -d
    · subst hkd
      rw [neg_neg, DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne (-d) k _ hkd]
      have hne : -k ≠ d := fun heq => hkd (by linarith)
      exact hhom i (-k) hne
  · rintro ⟨s, hs⟩ i m hmd
    have h := toSectionRing_apply atlas f m i
    change ((Ψ.symm f) (-m)).1 i = (f.1 i).coeff m at h
    rw [← h, hs, DirectSum.of_eq_of_ne]
    · rfl
    · intro hneg
      exact hmd (neg_inj.mp hneg)

/-! ## Section 2: Concrete Geometric Instantiation on `ℙ¹_R` with `L = O_{ℙ¹}(-1)` -/

section P1Instantiation

variable {R : Type} [CommRing R]

private noncomputable local instance instCommRingP1A (b : Bool) : CommRing ((p1TautologicalAtlas R).A b) :=
  (p1TautologicalAtlas R).commRingA b

private noncomputable local instance instCommRingP1Aij (i j : Bool) :
    CommRing ((p1TautologicalAtlas R).Aij i j) :=
  (p1TautologicalAtlas R).commRingAij i j

/-- Chart-`false` projection of a regular function on `O_{ℙ¹_R}(-1) \ {0}` with explicit type
`LaurentPolynomial (Polynomial R)`. -/
private def p1Chart0 (f : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    LaurentPolynomial (Polynomial R) := f.1 false

/-- Chart-`true` projection of a regular function on `O_{ℙ¹_R}(-1) \ {0}` with explicit type
`LaurentPolynomial (Polynomial R)`. -/
private def p1Chart1 (f : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    LaurentPolynomial (Polynomial R) := f.1 true

private lemma p1Chart0_add (f g : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart0 (f + g) = p1Chart0 f + p1Chart0 g := rfl

private lemma p1Chart0_sum {α : Type*} (s : Finset α)
    (F : α → RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart0 (∑ a ∈ s, F a) = ∑ a ∈ s, p1Chart0 (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p1Chart0_add, ih]

private lemma p1Chart1_add (f g : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart1 (f + g) = p1Chart1 f + p1Chart1 g := rfl

private lemma p1Chart1_sum {α : Type*} (s : Finset α)
    (F : α → RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart1 (∑ a ∈ s, F a) = ∑ a ∈ s, p1Chart1 (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, p1Chart1_add, ih]

private lemma p1Chart0_mul (f g : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart0 (f * g) = p1Chart0 f * p1Chart0 g := rfl

private lemma p1Chart0_pow (f : RegularFunctionOnZ (p1TautologicalAtlas R)) (k : ℕ) :
    p1Chart0 (f ^ k) = (p1Chart0 f) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, p1Chart0_mul, ih]

private lemma p1Chart1_mul (f g : RegularFunctionOnZ (p1TautologicalAtlas R)) :
    p1Chart1 (f * g) = p1Chart1 f * p1Chart1 g := rfl

private lemma p1Chart1_pow (f : RegularFunctionOnZ (p1TautologicalAtlas R)) (k : ℕ) :
    p1Chart1 (f ^ k) = (p1Chart1 f) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, p1Chart1_mul, ih]



private lemma laurent_T_eq_single (m : ℤ) :
    (LaurentPolynomial.T (R := R) m) = AddMonoidAlgebra.single m (1 : R) := rfl

private lemma coeff_T_mul (m : ℤ) (L : LaurentPolynomial R) (n : ℤ) :
    (LaurentPolynomial.T m * L).coeff n = L.coeff (n - m) := by
  classical
  rw [laurent_T_eq_single, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_insert (n - m) _) _ (fun _ _ => by simp)]
  rw [Finset.sum_eq_single (n - m)]
  · simp [add_sub_cancel]
  · intro b _ hb
    have hne : m + b ≠ n := fun h => hb (by linarith)
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_insert_self _ _)).elim

private lemma coeff_aeval_T_one_ofNat (P : Polynomial R) (k : ℕ) :
    (Polynomial.aeval (LaurentPolynomial.T (R := R) 1) P).coeff (k : ℤ) = P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (R := R) 1 ^ n).coeff (k : ℤ) = _
    rw [LaurentPolynomial.T_pow, mul_one]
    have hCT : LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (n : ℤ) =
        AddMonoidAlgebra.single (n : ℤ) a := by
      change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (n : ℤ) 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hCT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hne : (n : ℤ) ≠ (k : ℤ) := by omega
      simp [hnk, hne]

private lemma coeff_aeval_T_one_neg (P : Polynomial R) {n : ℤ} (hn : n < 0) :
    (Polynomial.aeval (LaurentPolynomial.T (R := R) 1) P).coeff n = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (R := R) 1 ^ k).coeff n = 0
    rw [LaurentPolynomial.T_pow, mul_one]
    have hCT : LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (k : ℤ) =
        AddMonoidAlgebra.single (k : ℤ) a := by
      change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (k : ℤ) 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hCT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    omega

private lemma coeff_aeval_T_neg_one_negNat (Q : Polynomial R) (k : ℕ) :
    (Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) Q).coeff (-(k : ℤ)) = Q.coeff k := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (-1) ^ n).coeff (-(k : ℤ)) = _
    rw [LaurentPolynomial.T_pow, mul_neg_one]
    have hCT : LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (-(n : ℤ)) =
        AddMonoidAlgebra.single (-(n : ℤ)) a := by
      change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (-(n : ℤ)) 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hCT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hne : -(n : ℤ) ≠ -(k : ℤ) := by omega
      simp [hnk, hne]

private lemma coeff_aeval_T_neg_one_pos (Q : Polynomial R) {n : ℤ} (hn : 0 < n) :
    (Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) Q).coeff n = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (-1) ^ k).coeff n = 0
    rw [LaurentPolynomial.T_pow, mul_neg_one]
    have hCT : LaurentPolynomial.C a * LaurentPolynomial.T (R := R) (-(k : ℤ)) =
        AddMonoidAlgebra.single (-(k : ℤ)) a := by
      change AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single (-(k : ℤ)) 1 = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [hCT, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    omega

private noncomputable def p1G01 (R : Type) [CommRing R] : (LaurentPolynomial R)ˣ :=
  (p1TautologicalAtlas R).g false true

private noncomputable def p1G10 (R : Type) [CommRing R] : (LaurentPolynomial R)ˣ :=
  (p1TautologicalAtlas R).g true false

private lemma p1_g_false_true_zpow (m : ℤ) :
    ((p1G01 R ^ m : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) =
      LaurentPolynomial.T (-m) := by
  induction m using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1) = _
    rw [← LaurentPolynomial.T_add]
    congr 1
    omega
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(-(k : ℤ))) * LaurentPolynomial.T 1 = _
    rw [← LaurentPolynomial.T_add]
    congr 1
    omega

/-- Part 2a of `main`: `H⁰(ℙ¹_R, O(-m)) = 0` for all `m > 0`. -/
private theorem p1_vanishing (m : ℤ) (hm : 0 < m)
    (s : GlobalSection (p1TautologicalAtlas R) m) : s = 0 := by
  let P : Polynomial R := s.1 false
  let Q : Polynomial R := s.1 true
  have hov : Polynomial.aeval (LaurentPolynomial.T (R := R) 1) P =
      LaurentPolynomial.T (-m) *
        Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) Q := by
    have h : Polynomial.aeval (LaurentPolynomial.T (R := R) 1) P =
        ((p1G01 R ^ m : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) Q := s.2 false true
    rw [p1_g_false_true_zpow] at h
    exact h
  ext i
  cases i
  · change P = 0
    ext k
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff (k : ℤ)) hov
    rw [coeff_aeval_T_one_ofNat, coeff_T_mul, sub_neg_eq_add,
      coeff_aeval_T_neg_one_pos _ (by omega)] at hc
    simpa using hc
  · change Q = 0
    ext k
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff (-(k : ℤ) - m)) hov
    rw [coeff_aeval_T_one_neg _ (by omega), coeff_T_mul] at hc
    have hsub : -(k : ℤ) - m - -m = -(k : ℤ) := by ring
    rw [hsub, coeff_aeval_T_neg_one_negNat] at hc
    simpa using hc.symm

/-- Constant ring hom `R →+* Γ(O_{ℙ¹}(-1) \ {0}, O)`. -/
private noncomputable def p1ConstHom (R : Type) [CommRing R] :
    R →+* RegularFunctionOnZ (p1TautologicalAtlas R) where
  toFun r :=
    ⟨fun _ => AddMonoidAlgebra.single 0 (Polynomial.C r), fun i j d => by
      cases i <;> cases j
      · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
            (AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d =
          (AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d
        simp
      · change ((p1G01 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
            Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
              ((AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d) =
          Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
            ((AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d)
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hd : d = 0
        · subst hd; simp
        · simp [Ne.symm hd]
      · change ((p1G10 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
            Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
              ((AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d) =
          Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
            ((AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d)
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hd : d = 0
        · subst hd; simp
        · simp [Ne.symm hd]
      · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
            (AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d =
          (AddMonoidAlgebra.single 0 (Polynomial.C r)).coeff d
        simp⟩
  map_one' := by
    apply Subtype.ext
    funext i
    change AddMonoidAlgebra.single 0 (Polynomial.C (1 : R)) = 1
    rw [map_one, AddMonoidAlgebra.one_def]
  map_mul' r s := by
    apply Subtype.ext
    funext i
    rw [Subring.coe_mul, Pi.mul_apply]
    exact (by rw [AddMonoidAlgebra.single_mul_single, add_zero, map_mul] :
      AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C (r * s)) =
        AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C r) *
          AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C s))
  map_zero' := by
    apply Subtype.ext
    funext i
    change AddMonoidAlgebra.single 0 (Polynomial.C (0 : R)) = 0
    rw [map_zero, AddMonoidAlgebra.single_zero]
  map_add' r s := by
    apply Subtype.ext
    funext i
    rw [Subring.coe_add, Pi.add_apply]
    exact (by rw [map_add, AddMonoidAlgebra.single_add] :
      AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C (r + s)) =
        AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C r) +
          AddMonoidAlgebra.single (0 : ℤ) (Polynomial.C s))

/-- Generator `X₀` on `O_{ℙ¹}(-1) \ {0}`: `T` on chart `false`, `y · T` on chart `true`. -/
private noncomputable def p1Gen0 (R : Type) [CommRing R] :
    RegularFunctionOnZ (p1TautologicalAtlas R) :=
  ⟨fun b => match b with
    | false => AddMonoidAlgebra.single 1 (1 : Polynomial R)
    | true => AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R),
   fun i j d => by
    cases i <;> cases j
    · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
          (AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d =
        (AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d
      simp
    · change ((p1G01 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
            ((AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
          ((AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d)
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hd : d = 1
      · subst hd
        simp only [Finsupp.single_eq_same, zpow_one, map_one, Polynomial.aeval_X, mul_one]
        rfl
      · simp [Ne.symm hd]
    · change ((p1G10 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
            ((AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
          ((AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d)
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hd : d = 1
      · subst hd
        simp only [Finsupp.single_eq_same, zpow_one, map_one, Polynomial.aeval_X]
        change LaurentPolynomial.T (R := R) 1 * LaurentPolynomial.T (-1) = 1
        rw [← LaurentPolynomial.T_add]
        simp
      · simp [Ne.symm hd]
    · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
          (AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d =
        (AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d
      simp⟩

/-- Generator `X₁` on `O_{ℙ¹}(-1) \ {0}`: `x · T` on chart `false`, `T` on chart `true`. -/
private noncomputable def p1Gen1 (R : Type) [CommRing R] :
    RegularFunctionOnZ (p1TautologicalAtlas R) :=
  ⟨fun b => match b with
    | false => AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)
    | true => AddMonoidAlgebra.single 1 (1 : Polynomial R),
   fun i j d => by
    cases i <;> cases j
    · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
          (AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d =
        (AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d
      simp
    · change ((p1G01 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
            ((AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
          ((AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d)
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hd : d = 1
      · subst hd
        simp only [Finsupp.single_eq_same, zpow_one, map_one, Polynomial.aeval_X]
        change LaurentPolynomial.T (R := R) (-1) * LaurentPolynomial.T 1 = 1
        rw [← LaurentPolynomial.T_add]
        simp
      · simp [Ne.symm hd]
    · change ((p1G10 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) (-1))
            ((AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) 1)
          ((AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)).coeff d)
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hd : d = 1
      · subst hd
        simp only [Finsupp.single_eq_same, zpow_one, map_one, Polynomial.aeval_X, mul_one]
        rfl
      · simp [Ne.symm hd]
    · change (((1 : (Polynomial R)ˣ) ^ d : (Polynomial R)ˣ) : Polynomial R) *
          (AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d =
        (AddMonoidAlgebra.single 1 (1 : Polynomial R)).coeff d
      simp⟩

/-- Ring homomorphism `R[X₀, X₁] →+* Γ(O_{ℙ¹}(-1) \ {0}, O)`. -/
private noncomputable def mvPolyToP1 (R : Type) [CommRing R] :
    MvPolynomial (Fin 2) R →+* RegularFunctionOnZ (p1TautologicalAtlas R) :=
  MvPolynomial.eval₂Hom (p1ConstHom R) (fun i => if i = 0 then p1Gen0 R else p1Gen1 R)

private lemma single_pow_eq (n : ℤ) (a : Polynomial R) (k : ℕ) :
    (AddMonoidAlgebra.single n a) ^ k = AddMonoidAlgebra.single ((k : ℤ) * n) (a ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, pow_succ]
    congr 1
    push_cast
    ring

private lemma mvPolyToP1_monomial_false (e : Fin 2 →₀ ℕ) (a : R) :
    p1Chart0 (mvPolyToP1 R (MvPolynomial.monomial e a)) =
      AddMonoidAlgebra.single ((e 0 + e 1 : ℕ) : ℤ) (Polynomial.monomial (e 1) a) := by
  unfold mvPolyToP1
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : (e.prod fun i k => (if i = 0 then p1Gen0 R else p1Gen1 R) ^ k) =
      (p1Gen0 R) ^ (e 0) * (p1Gen1 R) ^ (e 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    rw [Fin.prod_univ_two]
    simp
  rw [hprod, p1Chart0_mul, p1Chart0_mul, p1Chart0_pow, p1Chart0_pow]
  change (AddMonoidAlgebra.single 0 (Polynomial.C a)) *
      ((AddMonoidAlgebra.single 1 (1 : Polynomial R)) ^ (e 0) *
        (AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)) ^ (e 1)) = _
  rw [single_pow_eq, single_pow_eq, one_pow, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, one_mul, zero_add, mul_one, mul_one,
    Polynomial.C_mul_X_pow_eq_monomial]
  congr 1

private lemma mvPolyToP1_monomial_true (e : Fin 2 →₀ ℕ) (a : R) :
    p1Chart1 (mvPolyToP1 R (MvPolynomial.monomial e a)) =
      AddMonoidAlgebra.single ((e 0 + e 1 : ℕ) : ℤ) (Polynomial.monomial (e 0) a) := by
  unfold mvPolyToP1
  rw [MvPolynomial.eval₂Hom_monomial]
  have hprod : (e.prod fun i k => (if i = 0 then p1Gen0 R else p1Gen1 R) ^ k) =
      (p1Gen0 R) ^ (e 0) * (p1Gen1 R) ^ (e 1) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    rw [Fin.prod_univ_two]
    simp
  rw [hprod, p1Chart1_mul, p1Chart1_mul, p1Chart1_pow, p1Chart1_pow]
  change (AddMonoidAlgebra.single 0 (Polynomial.C a)) *
      ((AddMonoidAlgebra.single 1 (Polynomial.X : Polynomial R)) ^ (e 0) *
        (AddMonoidAlgebra.single 1 (1 : Polynomial R)) ^ (e 1)) = _
  rw [single_pow_eq, single_pow_eq, one_pow, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, mul_one, zero_add, mul_one, mul_one,
    Polynomial.C_mul_X_pow_eq_monomial]
  congr 1

private lemma mvPolyToP1_coeff_false (p : MvPolynomial (Fin 2) R) (e : Fin 2 →₀ ℕ) :
    ((p1Chart0 (mvPolyToP1 R p)).coeff ((e 0 + e 1 : ℕ) : ℤ)).coeff (e 1) = p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | monomial e' a =>
    rw [mvPolyToP1_monomial_false, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      MvPolynomial.coeff_monomial]
    by_cases hsum : ((e' 0 + e' 1 : ℕ) : ℤ) = ((e 0 + e 1 : ℕ) : ℤ)
    · rw [if_pos hsum, Polynomial.coeff_monomial]
      by_cases h1 : e' 1 = e 1
      · have he : e' = e := by
          ext i
          fin_cases i
          · change e' 0 = e 0
            omega
          · exact h1
        simp [he]
      · have hne : e' ≠ e := fun h => h1 (congrArg (fun g => g 1) h)
        simp [h1, hne]
    · rw [if_neg hsum, Polynomial.coeff_zero]
      have hne : e' ≠ e := fun h => hsum (by subst h; rfl)
      rw [if_neg hne]
  | add p q hp hq =>
    rw [map_add, p1Chart0_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private lemma mvPolyToP1_injective : Function.Injective (mvPolyToP1 R) := by
  intro p q hpq
  ext e
  rw [← mvPolyToP1_coeff_false p e, ← mvPolyToP1_coeff_false q e, hpq]

private lemma p1_reg_coeff_neg (f : RegularFunctionOnZ (p1TautologicalAtlas R))
    {d : ℤ} (hd : d < 0) :
    (p1Chart0 f).coeff d = 0 ∧ (p1Chart1 f).coeff d = 0 := by
  have hov : LaurentPolynomial.T (-d) *
        Polynomial.aeval (LaurentPolynomial.T (R := R) 1) ((p1Chart0 f).coeff d) =
      Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) ((p1Chart1 f).coeff d) := by
    have h : ((p1G01 R ^ d : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) 1) ((p1Chart0 f).coeff d) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) ((p1Chart1 f).coeff d) := f.2 false true d
    rw [p1_g_false_true_zpow] at h
    exact h
  constructor
  · ext k
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff ((k : ℤ) - d)) hov
    rw [coeff_T_mul, sub_neg_eq_add] at hc
    have hsub : (k : ℤ) - d + d = (k : ℤ) := by ring
    rw [hsub, coeff_aeval_T_one_ofNat, coeff_aeval_T_neg_one_pos _ (by omega)] at hc
    simpa using hc
  · ext k
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff (-(k : ℤ))) hov
    rw [coeff_T_mul, sub_neg_eq_add, coeff_aeval_T_one_neg _ (by omega),
      coeff_aeval_T_neg_one_negNat] at hc
    simpa using hc.symm

private lemma p1_reg_coeff_nat (f : RegularFunctionOnZ (p1TautologicalAtlas R)) (d : ℕ) :
    (∀ r : ℕ, d < r → ((p1Chart0 f).coeff (d : ℤ)).coeff r = 0) ∧
    (∀ r : ℕ, d < r → ((p1Chart1 f).coeff (d : ℤ)).coeff r = 0) ∧
    (∀ r : ℕ, r ≤ d →
      ((p1Chart0 f).coeff (d : ℤ)).coeff r = ((p1Chart1 f).coeff (d : ℤ)).coeff (d - r)) := by
  have hov : LaurentPolynomial.T (-(d : ℤ)) *
        Polynomial.aeval (LaurentPolynomial.T (R := R) 1) ((p1Chart0 f).coeff (d : ℤ)) =
      Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) ((p1Chart1 f).coeff (d : ℤ)) := by
    have h : ((p1G01 R ^ (d : ℤ) : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) *
          Polynomial.aeval (LaurentPolynomial.T (R := R) 1) ((p1Chart0 f).coeff (d : ℤ)) =
        Polynomial.aeval (LaurentPolynomial.T (R := R) (-1)) ((p1Chart1 f).coeff (d : ℤ)) :=
      f.2 false true (d : ℤ)
    rw [p1_g_false_true_zpow] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff ((r : ℤ) - (d : ℤ))) hov
    rw [coeff_T_mul, sub_neg_eq_add] at hc
    have hsub : (r : ℤ) - (d : ℤ) + (d : ℤ) = (r : ℤ) := by ring
    rw [hsub, coeff_aeval_T_one_ofNat, coeff_aeval_T_neg_one_pos _ (by omega)] at hc
    exact hc
  · intro r hr
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff (-(r : ℤ))) hov
    rw [coeff_T_mul, sub_neg_eq_add, coeff_aeval_T_one_neg _ (by omega),
      coeff_aeval_T_neg_one_negNat] at hc
    exact hc.symm
  · intro r hr
    have hc := congrArg (fun L : LaurentPolynomial R => L.coeff (-((d - r : ℕ) : ℤ))) hov
    rw [coeff_T_mul, sub_neg_eq_add, coeff_aeval_T_neg_one_negNat] at hc
    have hsub : -((d - r : ℕ) : ℤ) + (d : ℤ) = (r : ℤ) := by omega
    rw [hsub, coeff_aeval_T_one_ofNat] at hc
    exact hc

private lemma mvPolyToP1_surjective : Function.Surjective (mvPolyToP1 R) := by
  classical
  intro f
  let S : Finset ℕ := (p1Chart0 f).coeff.support.image Int.toNat
  let p : MvPolynomial (Fin 2) R :=
    ∑ d ∈ S, ∑ r ∈ Finset.range (d + 1),
      MvPolynomial.monomial (Finsupp.single 0 (d - r) + Finsupp.single 1 r)
        (((p1Chart0 f).coeff (d : ℤ)).coeff r)
  refine ⟨p, ?_⟩
  ext i n
  cases i
  · -- Chart `false`
    change (p1Chart0 (mvPolyToP1 R p)).coeff n = (p1Chart0 f).coeff n
    cases n with
    | negSucc k =>
      have hneg : (Int.negSucc k) < 0 := Int.negSucc_lt_zero k
      rw [(p1_reg_coeff_neg f hneg).1]
      simp only [p, map_sum, p1Chart0_sum]
      rw [laurent_coeff_finset_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [laurent_coeff_finset_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [mvPolyToP1_monomial_false, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      omega
    | ofNat d =>
      have hnat := p1_reg_coeff_nat f d
      ext r
      change ((p1Chart0 (mvPolyToP1 R p)).coeff (d : ℤ)).coeff r = ((p1Chart0 f).coeff (d : ℤ)).coeff r
      simp only [p, map_sum, p1Chart0_sum]
      simp_rw [laurent_coeff_finset_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ d' ∈ S, ∀ r' ∈ Finset.range (d' + 1),
          ((p1Chart0 (mvPolyToP1 R (MvPolynomial.monomial
              (Finsupp.single 0 (d' - r') + Finsupp.single 1 r')
              (((p1Chart0 f).coeff (d' : ℤ)).coeff r')))).coeff (d : ℤ)).coeff r =
            if d' = d ∧ r' = r then ((p1Chart0 f).coeff (d : ℤ)).coeff r else 0 := by
        intro d' _ r' hr'
        have hrle : r' ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
        rw [mvPolyToP1_monomial_false, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have he0 : ((Finsupp.single (0 : Fin 2) (d' - r') + Finsupp.single 1 r' : Fin 2 →₀ ℕ)) 0 = d' - r' := by
          simp
        have he1 : ((Finsupp.single (0 : Fin 2) (d' - r') + Finsupp.single 1 r' : Fin 2 →₀ ℕ)) 1 = r' := by
          simp
        rw [he0, he1, Nat.sub_add_cancel hrle]
        by_cases hd' : d' = d
        · subst hd'
          simp only [↓reduceIte, Polynomial.coeff_monomial, true_and]
          split_ifs with hr'r
          · subst hr'r; rfl
          · rfl
        · have hne : (d' : ℤ) ≠ (d : ℤ) := by omega
          simp [hd', hne]
      calc ∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
              ((p1Chart0 (mvPolyToP1 R (MvPolynomial.monomial
                  (Finsupp.single 0 (d' - r') + Finsupp.single 1 r')
                  (((p1Chart0 f).coeff (d' : ℤ)).coeff r')))).coeff (d : ℤ)).coeff r
          = ∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
              if d' = d ∧ r' = r then ((p1Chart0 f).coeff (d : ℤ)).coeff r else 0 := by
              refine Finset.sum_congr rfl fun d' hd' => Finset.sum_congr rfl fun r' hr' => ?_
              exact hterm d' hd' r' hr'
        _ = ((p1Chart0 f).coeff (d : ℤ)).coeff r := by
              by_cases hdS : d ∈ S
              · rw [Finset.sum_eq_single d]
                · by_cases hrd : r ≤ d
                  · rw [Finset.sum_eq_single r]
                    · simp
                    · intro r' _ hr'r; simp [hr'r]
                    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hrd))).elim
                  · have hzero : (∑ r' ∈ Finset.range (d + 1),
                        if d = d ∧ r' = r then ((p1Chart0 f).coeff (d : ℤ)).coeff r else 0) = 0 := by
                      refine Finset.sum_eq_zero fun r' hr' => ?_
                      have hlt : r' < d + 1 := Finset.mem_range.mp hr'
                      have hne : r' ≠ r := by omega
                      simp [hne]
                    rw [hzero, hnat.1 r (by omega)]
                · intro d' _ hd'd
                  exact Finset.sum_eq_zero fun r' _ => by simp [hd'd]
                · intro hnot; exact (hnot hdS).elim
              · have hzero : (∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
                    if d' = d ∧ r' = r then ((p1Chart0 f).coeff (d : ℤ)).coeff r else 0) = 0 := by
                  refine Finset.sum_eq_zero fun d' hd' => Finset.sum_eq_zero fun r' _ => ?_
                  have hne : d' ≠ d := fun h => hdS (h ▸ hd')
                  simp [hne]
                rw [hzero]
                have hnot : (d : ℤ) ∉ (p1Chart0 f).coeff.support := fun hmem =>
                  hdS (Finset.mem_image.mpr ⟨(d : ℤ), hmem, rfl⟩)
                have h0 : (p1Chart0 f).coeff (d : ℤ) = 0 := Finsupp.notMem_support_iff.mp hnot
                rw [h0, Polynomial.coeff_zero]
  · -- Chart `true`
    change (p1Chart1 (mvPolyToP1 R p)).coeff n = (p1Chart1 f).coeff n
    cases n with
    | negSucc k =>
      have hneg : (Int.negSucc k) < 0 := Int.negSucc_lt_zero k
      rw [(p1_reg_coeff_neg f hneg).2]
      simp only [p, map_sum, p1Chart1_sum]
      rw [laurent_coeff_finset_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [laurent_coeff_finset_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [mvPolyToP1_monomial_true, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      omega
    | ofNat d =>
      have hnat := p1_reg_coeff_nat f d
      ext s
      change ((p1Chart1 (mvPolyToP1 R p)).coeff (d : ℤ)).coeff s = ((p1Chart1 f).coeff (d : ℤ)).coeff s
      simp only [p, map_sum, p1Chart1_sum]
      simp_rw [laurent_coeff_finset_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ d' ∈ S, ∀ r' ∈ Finset.range (d' + 1),
          ((p1Chart1 (mvPolyToP1 R (MvPolynomial.monomial
              (Finsupp.single 0 (d' - r') + Finsupp.single 1 r')
              (((p1Chart0 f).coeff (d' : ℤ)).coeff r')))).coeff (d : ℤ)).coeff s =
            if d' = d ∧ d' - r' = s then ((p1Chart0 f).coeff (d : ℤ)).coeff r' else 0 := by
        intro d' _ r' hr'
        have hrle : r' ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
        rw [mvPolyToP1_monomial_true, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have he0 : ((Finsupp.single (0 : Fin 2) (d' - r') + Finsupp.single 1 r' : Fin 2 →₀ ℕ)) 0 = d' - r' := by
          simp
        have he1 : ((Finsupp.single (0 : Fin 2) (d' - r') + Finsupp.single 1 r' : Fin 2 →₀ ℕ)) 1 = r' := by
          simp
        rw [he0, he1, Nat.sub_add_cancel hrle]
        by_cases hd' : d' = d
        · subst hd'
          simp only [↓reduceIte, Polynomial.coeff_monomial, true_and]
        · have hne : (d' : ℤ) ≠ (d : ℤ) := by omega
          simp [hd', hne]
      calc ∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
              ((p1Chart1 (mvPolyToP1 R (MvPolynomial.monomial
                  (Finsupp.single 0 (d' - r') + Finsupp.single 1 r')
                  (((p1Chart0 f).coeff (d' : ℤ)).coeff r')))).coeff (d : ℤ)).coeff s
          = ∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
              if d' = d ∧ d' - r' = s then ((p1Chart0 f).coeff (d : ℤ)).coeff r' else 0 := by
              refine Finset.sum_congr rfl fun d' hd' => Finset.sum_congr rfl fun r' hr' => ?_
              exact hterm d' hd' r' hr'
        _ = ((p1Chart1 f).coeff (d : ℤ)).coeff s := by
              by_cases hdS : d ∈ S
              · rw [Finset.sum_eq_single d]
                · by_cases hsd : s ≤ d
                  · rw [Finset.sum_eq_single (d - s)]
                    · have hds : d - (d - s) = s := Nat.sub_sub_self hsd
                      simp only [true_and, hds, ↓reduceIte]
                      have heq := hnat.2.2 (d - s) (Nat.sub_le d s)
                      rw [hds] at heq
                      exact heq
                    · intro r' hr' hrne
                      have hrle : r' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
                      have hne : d - r' ≠ s := by omega
                      simp [hne]
                    · intro hnot
                      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le d s)))).elim
                  · have hzero : (∑ r' ∈ Finset.range (d + 1),
                        if d = d ∧ d - r' = s then ((p1Chart0 f).coeff (d : ℤ)).coeff r' else 0) = 0 := by
                      refine Finset.sum_eq_zero fun r' _ => ?_
                      have hne : d - r' ≠ s := by omega
                      simp [hne]
                    rw [hzero, hnat.2.1 s (by omega)]
                · intro d' _ hd'd
                  exact Finset.sum_eq_zero fun r' _ => by simp [hd'd]
                · intro hnot; exact (hnot hdS).elim
              · have hzero : (∑ d' ∈ S, ∑ r' ∈ Finset.range (d' + 1),
                    if d' = d ∧ d' - r' = s then ((p1Chart0 f).coeff (d : ℤ)).coeff r' else 0) = 0 := by
                  refine Finset.sum_eq_zero fun d' hd' => Finset.sum_eq_zero fun r' _ => ?_
                  have hne : d' ≠ d := fun h => hdS (h ▸ hd')
                  simp [hne]
                rw [hzero]
                have hnot : (d : ℤ) ∉ (p1Chart0 f).coeff.support := fun hmem =>
                  hdS (Finset.mem_image.mpr ⟨(d : ℤ), hmem, rfl⟩)
                have h0 : (p1Chart0 f).coeff (d : ℤ) = 0 := Finsupp.notMem_support_iff.mp hnot
                by_cases hsd : s ≤ d
                · have heq := hnat.2.2 (d - s) (Nat.sub_le d s)
                  rw [Nat.sub_sub_self hsd, h0, Polynomial.coeff_zero] at heq
                  exact heq
                · exact (hnat.2.1 s (by omega)).symm

/-- Part 2b of `main`: `Γ(O_{ℙ¹_R}(-1) \ {0}, O) ≃+* R[X₀, X₁]`. -/
private theorem p1_regular_equiv_mvPoly (R : Type) [CommRing R] :
    Nonempty (RegularFunctionOnZ (p1TautologicalAtlas R) ≃+* MvPolynomial (Fin 2) R) :=
  ⟨(RingEquiv.ofBijective (mvPolyToP1 R) ⟨mvPolyToP1_injective, mvPolyToP1_surjective⟩).symm⟩

end P1Instantiation

end OMA.P_mo_293131

theorem OMA.solution : type_of% @OMA.S_mo_293131.main :=
  ⟨OMA.P_mo_293131.regularFunctionOnZ_equiv_sectionRing,
   fun R _ => ⟨OMA.P_mo_293131.p1_vanishing, OMA.P_mo_293131.p1_regular_equiv_mvPoly R⟩⟩
