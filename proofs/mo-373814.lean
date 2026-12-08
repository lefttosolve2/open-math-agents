import OMAStatements.S_mo_373814
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

namespace OMA.P_mo_373814

open OMA.S_mo_373814
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped DirectSum

universe u

/-! ### Section 1. Matrix-polynomial presentation of the Beilinson algebra `A_n` -/

private abbrev Poly (k : Type u) [Field k] (n : ℕ) : Type u :=
  MvPolynomial (Fin n) k

private abbrev Homog (k : Type u) [Field k] (n : ℕ) (d : ℕ) : Submodule k (Poly k n) :=
  MvPolynomial.homogeneousSubmodule (Fin n) k d

private lemma one_mem_homog (k : Type u) [Field k] (n : ℕ) : (1 : Poly k n) ∈ Homog k n 0 :=
  MvPolynomial.isHomogeneous_one (Fin n) k

private lemma X_mem_homog (k : Type u) [Field k] {n : ℕ} (a : Fin n) :
    MvPolynomial.X a ∈ Homog k n 1 :=
  MvPolynomial.isHomogeneous_X k a

private lemma mul_mem_homog {k : Type u} [Field k] {n d₁ d₂ : ℕ} {p q : Poly k n}
    (hp : p ∈ Homog k n d₁) (hq : q ∈ Homog k n d₂) :
    p * q ∈ Homog k n (d₁ + d₂) :=
  MvPolynomial.IsHomogeneous.mul hp hq

/-- Lower-triangular homogeneous polynomial matrix realization of `A_n`:
the `(j, i)`-entry is homogeneous of degree `j - i` for `i ≤ j`, and `0` for `j < i`. -/
private def triSubalgebra (k : Type u) [Field k] (n : ℕ) :
    Subalgebra k (Matrix (Fin n) (Fin n) (Poly k n)) where
  carrier := { M | ∀ i j : Fin n,
    (i ≤ j → M j i ∈ Homog k n (j.1 - i.1)) ∧ (¬ i ≤ j → M j i = 0) }
  mul_mem' {M N} hM hN i j := by
    constructor
    · intro hij
      change (∑ l : Fin n, M j l * N l i) ∈ Homog k n (j.1 - i.1)
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hil : i ≤ l
      · by_cases hlj : l ≤ j
        · have hsub : (j.1 - l.1) + (l.1 - i.1) = j.1 - i.1 := by
            have : i.1 ≤ l.1 := hil; have : l.1 ≤ j.1 := hlj; omega
          rw [← hsub]
          exact mul_mem_homog ((hM l j).1 hlj) ((hN i l).1 hil)
        · rw [(hM l j).2 hlj, zero_mul]; exact Submodule.zero_mem _
      · rw [(hN i l).2 hil, mul_zero]; exact Submodule.zero_mem _
    · intro hij
      change (∑ l : Fin n, M j l * N l i) = 0
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hil : i ≤ l
      · rw [(hM l j).2 (fun h => hij (le_trans hil h)), zero_mul]
      · rw [(hN i l).2 hil, mul_zero]
  one_mem' i j := by
    constructor
    · intro _
      by_cases heq : j = i
      · subst heq; simpa using one_mem_homog k n
      · simp [heq]
    · intro hij
      have heq : j ≠ i := fun h => hij (h ▸ le_refl j)
      simp [heq]
  add_mem' {M N} hM hN i j :=
    ⟨fun hij => Submodule.add_mem _ ((hM i j).1 hij) ((hN i j).1 hij),
     fun hij => by simp [(hM i j).2 hij, (hN i j).2 hij]⟩
  zero_mem' _ _ := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  algebraMap_mem' c i j := by
    constructor
    · intro _
      by_cases heq : j = i
      · subst heq
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
          Nat.sub_self]
        exact Submodule.smul_mem _ c (one_mem_homog k n)
      · simp [Algebra.algebraMap_eq_smul_one, heq]
    · intro hij
      have heq : j ≠ i := fun h => hij (h ▸ le_refl j)
      simp [Algebra.algebraMap_eq_smul_one, heq]

private abbrev TriSym (k : Type u) [Field k] (n : ℕ) : Type u :=
  triSubalgebra k n

private def triIdem (k : Type u) [Field k] {n : ℕ} (i : Fin n) : TriSym k n :=
  ⟨Matrix.single i i 1, fun r s => by
    simp only [Matrix.single_apply]
    constructor
    · intro _; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; simpa using one_mem_homog k n
      · exact Submodule.zero_mem _
    · intro hrs; exact if_neg fun ⟨hs, hr⟩ => hrs (hs ▸ hr ▸ le_refl i)⟩

private def triArrow (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) : TriSym k n :=
  ⟨Matrix.single ⟨i.1.1 + 1, i.2⟩ i.1 (MvPolynomial.X a), fun r s => by
    simp only [Matrix.single_apply]
    constructor
    · intro _; split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        have hsub : i.1.1 + 1 - i.1.1 = 1 := Nat.add_sub_cancel_left _ _
        rw [hsub]; exact X_mem_homog k a
      · exact Submodule.zero_mem _
    · intro hrs; exact if_neg fun ⟨hs, hr⟩ => by
        subst hs; subst hr; exact hrs (Nat.le_succ i.1.1)⟩

private def bIdem (k : Type u) [Field k] {n : ℕ} (i : Fin n) : BeilinsonAlgebra k n :=
  RingQuot.mkAlgHom k (BeilinsonRel k n) (freeIdem k i)

private def bArrow (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) : BeilinsonAlgebra k n :=
  RingQuot.mkAlgHom k (BeilinsonRel k n) (freeArrow k i a)

private lemma bIdem_mul_self (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    bIdem k i * bIdem k i = bIdem k i := by
  rw [bIdem, ← map_mul]; exact RingQuot.mkAlgHom_rel k (BeilinsonRel.idem i)

private lemma bIdem_mul_ne (k : Type u) [Field k] {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    bIdem k i * bIdem k j = 0 := by
  rw [bIdem, bIdem, ← map_mul, ← map_zero (RingQuot.mkAlgHom k (BeilinsonRel k n))]
  exact RingQuot.mkAlgHom_rel k (BeilinsonRel.orth i j h)

private lemma bIdem_sum (k : Type u) [Field k] (n : ℕ) :
    (∑ i : Fin n, bIdem k i) = 1 := by
  simp only [bIdem, ← map_sum]
  rw [← map_one (RingQuot.mkAlgHom k (BeilinsonRel k n))]
  exact RingQuot.mkAlgHom_rel k BeilinsonRel.complete

private lemma bArrow_mul_src (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
    bArrow k i a * bIdem k i.1 = bArrow k i a := by
  rw [bArrow, bIdem, ← map_mul]; exact RingQuot.mkAlgHom_rel k (BeilinsonRel.arrow_src i a)

private lemma bIdem_mul_arrow (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
    bIdem k ⟨i.1.1 + 1, i.2⟩ * bArrow k i a = bArrow k i a := by
  rw [bIdem, bArrow, ← map_mul]; exact RingQuot.mkAlgHom_rel k (BeilinsonRel.arrow_tgt i a)

private lemma bIdem_mul_arrow_ne (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) {j : Fin n}
    (h : j ≠ ⟨i.1.1 + 1, i.2⟩) :
    bIdem k j * bArrow k i a = 0 := by
  rw [← bIdem_mul_arrow k i a, ← mul_assoc, bIdem_mul_ne k h, zero_mul]

private lemma bArrow_comm (k : Type u) [Field k] {n : ℕ}
    (i : Fin n) (hi : i.1 + 2 < n) (a b : Fin n) :
    bArrow k ⟨⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩, hi⟩ a *
      bArrow k ⟨i, Nat.lt_of_succ_lt hi⟩ b =
    bArrow k ⟨⟨i.1 + 1, Nat.lt_of_succ_lt hi⟩, hi⟩ b *
      bArrow k ⟨i, Nat.lt_of_succ_lt hi⟩ a := by
  simp only [bArrow, ← map_mul]; exact RingQuot.mkAlgHom_rel k (BeilinsonRel.comm i hi a b)

/-- Well-defined path element in `A_n` attached to a multiset of variables `M`. -/
private def bMultiset (k : Type u) [Field k] {n : ℕ} (s : ℕ) :
    (M : Multiset (Fin n)) → s + M.card < n → BeilinsonAlgebra k n :=
  @Multiset.rec (Fin n) (fun M => s + M.card < n → BeilinsonAlgebra k n)
    (fun hs => bIdem k ⟨s, by omega⟩)
    (fun a M' ih hs =>
      have h1 : s + M'.card + 1 < n := by rw [Multiset.card_cons] at hs; omega
      bArrow k ⟨⟨s + M'.card, Nat.lt_of_succ_lt h1⟩, h1⟩ a * ih (Nat.lt_of_succ_lt h1))
    (fun a b M' ih => by
      apply Function.hfunext (by simp only [Multiset.card_cons])
      intro hs₁ hs₂ _
      apply heq_of_eq
      have h2 : s + M'.card + 2 < n := by
        rw [Multiset.card_cons, Multiset.card_cons] at hs₁; omega
      dsimp only
      have hL : ∀ h : s + (b ::ₘ M').card + 1 < n,
          (⟨⟨s + (b ::ₘ M').card, Nat.lt_of_succ_lt h⟩, h⟩ : { i : Fin n // i.1 + 1 < n }) =
          ⟨⟨s + M'.card + 1, Nat.lt_of_succ_lt h2⟩, h2⟩ := fun _ => by
        ext; dsimp only; rw [Multiset.card_cons]; omega
      have hR : ∀ h : s + (a ::ₘ M').card + 1 < n,
          (⟨⟨s + (a ::ₘ M').card, Nat.lt_of_succ_lt h⟩, h⟩ : { i : Fin n // i.1 + 1 < n }) =
          ⟨⟨s + M'.card + 1, Nat.lt_of_succ_lt h2⟩, h2⟩ := fun _ => by
        ext; dsimp only; rw [Multiset.card_cons]; omega
      rw [hL, hR, ← mul_assoc, ← mul_assoc]
      exact congrArg (· * ih (by omega))
        (bArrow_comm k ⟨s + M'.card, by omega⟩ h2 a b))

private lemma bMultiset_zero (k : Type u) [Field k] {n : ℕ} (s : ℕ)
    (hs : s + (0 : Multiset (Fin n)).card < n) :
    bMultiset k s 0 hs = bIdem k ⟨s, by rw [Multiset.card_zero] at hs; omega⟩ := rfl

private lemma bMultiset_cons (k : Type u) [Field k] {n : ℕ} (s : ℕ) (a : Fin n)
    (M : Multiset (Fin n)) (hs : s + (a ::ₘ M).card < n) :
    bMultiset k s (a ::ₘ M) hs =
      bArrow k ⟨⟨s + M.card, Nat.lt_of_succ_lt (by rw [Multiset.card_cons] at hs; omega)⟩,
        by rw [Multiset.card_cons] at hs; omega⟩ a *
        bMultiset k s M (Nat.lt_of_succ_lt (by rw [Multiset.card_cons] at hs; omega)) := by
  exact @Quot.ind _ _ (fun M' : Multiset (Fin n) => ∀ hs' : s + (a ::ₘ M').card < n,
    bMultiset k s (a ::ₘ M') hs' =
      bArrow k ⟨⟨s + M'.card, Nat.lt_of_succ_lt (by rw [Multiset.card_cons] at hs'; omega)⟩,
        by rw [Multiset.card_cons] at hs'; omega⟩ a *
        bMultiset k s M' (Nat.lt_of_succ_lt (by rw [Multiset.card_cons] at hs'; omega)))
    (fun _ _ => rfl) M hs

/-- Canonical `k`-algebra map `A_n →ₐ[k] TriSym k n`. -/
private def toTri (k : Type u) [Field k] (n : ℕ) :
    BeilinsonAlgebra k n →ₐ[k] TriSym k n :=
  let φ : FreeAlgebra k (BeilinsonGen n) →ₐ[k] TriSym k n :=
    FreeAlgebra.lift k fun g =>
      match g with
      | Sum.inl i => triIdem k i
      | Sum.inr (idx, a) => triArrow k idx a
  RingQuot.liftAlgHom k ⟨φ, fun {_ _} h => by
    rcases h with i | ⟨i, j, hne⟩ | _ | ⟨idx, a⟩ | ⟨idx, a⟩ | ⟨idx, hi, a, b⟩
    · exact Subtype.ext (by simp [φ, freeIdem, triIdem])
    · exact Subtype.ext (by simp [φ, freeIdem, triIdem, Matrix.single_mul_single_of_ne, hne])
    · apply Subtype.ext; ext r s
      simp only [φ, freeIdem, map_sum, FreeAlgebra.lift_ι_apply, AddSubmonoidClass.coe_finsetSum,
        Matrix.sum_apply, triIdem, Matrix.single_apply, map_one, OneMemClass.coe_one,
        Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · have hno : ∀ i : Fin n, ¬ (i = r ∧ i = s) := fun i h => hrs (h.1.symm.trans h.2)
        simp [hrs, hno]
    · exact Subtype.ext (by simp [φ, freeArrow, freeIdem, triArrow, triIdem])
    · exact Subtype.ext (by simp [φ, freeArrow, freeIdem, triArrow, triIdem])
    · exact Subtype.ext (by simp [φ, freeArrow, triArrow, mul_comm])⟩

private lemma toTri_bIdem (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    toTri k n (bIdem k i) = triIdem k i := by
  change (RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (freeIdem k i))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]; exact FreeAlgebra.lift_ι_apply _ _

private lemma toTri_bArrow (k : Type u) [Field k] {n : ℕ}
    (i : { i : Fin n // i.1 + 1 < n }) (a : Fin n) :
    toTri k n (bArrow k i a) = triArrow k i a := by
  change (RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (freeArrow k i a))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]; exact FreeAlgebra.lift_ι_apply _ _

private lemma toTri_bMultiset (k : Type u) [Field k] {n : ℕ} (s : ℕ)
    (M : Multiset (Fin n)) (hs : s + M.card < n) :
    (toTri k n (bMultiset k s M hs)).1 =
      Matrix.single ⟨s + M.card, hs⟩ ⟨s, by omega⟩
        (MvPolynomial.monomial (Multiset.toFinsupp M) 1) := by
  induction M using Multiset.induction_on with
  | empty =>
      rw [bMultiset_zero, toTri_bIdem]; rfl
  | cons a M ih =>
      rw [bMultiset_cons, map_mul, Subalgebra.coe_mul, toTri_bArrow, triArrow,
        ih (by simp at hs; omega), Matrix.single_mul_single_same]
      have hfin : (⟨s + M.card + 1, by simp at hs; omega⟩ : Fin n) =
          ⟨s + (a ::ₘ M).card, hs⟩ := by ext; simp [Nat.add_assoc]
      have hpoly : MvPolynomial.X a * MvPolynomial.monomial M.toFinsupp (1 : k) =
          MvPolynomial.monomial (a ::ₘ M).toFinsupp 1 := by
        have htf : (a ::ₘ M).toFinsupp = Finsupp.single a 1 + M.toFinsupp := by
          ext x; simp [Multiset.toFinsupp_apply, Multiset.count_cons, Finsupp.single_apply,
            eq_comm, add_comm]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, htf]
      rw [hfin, hpoly]

/-- Explicit `k`-linear inverse `TriSym k n →ₗ[k] A_n`. -/
private def polyLift (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    Poly k n →ₗ[k] BeilinsonAlgebra k n where
  toFun p := ∑ e ∈ p.support, MvPolynomial.coeff e p •
    (if he : i.1 + (Finsupp.toMultiset e).card < n then
      bMultiset k i.1 (Finsupp.toMultiset e) he else 0)
  map_add' p q := by
    have hsup : ∀ r : Poly k n, r.support ⊆ p.support ∪ q.support →
        (∑ e ∈ r.support, MvPolynomial.coeff e r •
          (if he : i.1 + (Finsupp.toMultiset e).card < n then
            bMultiset k i.1 (Finsupp.toMultiset e) he else 0)) =
        (∑ e ∈ p.support ∪ q.support, MvPolynomial.coeff e r •
          (if he : i.1 + (Finsupp.toMultiset e).card < n then
            bMultiset k i.1 (Finsupp.toMultiset e) he else 0)) := fun r hr =>
      Finset.sum_subset hr fun e _ her => by
        rw [MvPolynomial.notMem_support_iff.mp her, zero_smul]
    rw [hsup (p + q) MvPolynomial.support_add, hsup p Finset.subset_union_left,
      hsup q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine (Finset.sum_subset MvPolynomial.support_smul fun e _ her => by
      rw [MvPolynomial.notMem_support_iff.mp her, zero_smul]).trans ?_
    exact Finset.sum_congr rfl fun e _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma polyLift_monomial (k : Type u) [Field k] {n : ℕ} (i : Fin n)
    (e : Fin n →₀ ℕ) (c : k) :
    polyLift k i (MvPolynomial.monomial e c) =
      c • (if he : i.1 + (Finsupp.toMultiset e).card < n then
        bMultiset k i.1 (Finsupp.toMultiset e) he else 0) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyLift]
  · change (∑ e' ∈ (MvPolynomial.monomial e c).support, _) = _
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private def fromTri (k : Type u) [Field k] (n : ℕ) :
    TriSym k n →ₗ[k] BeilinsonAlgebra k n where
  toFun M := ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then polyLift k i (M.1 j i) else 0
  map_add' M₁ M₂ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_add]
  map_smul' r M := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [map_smul]

private lemma toTri_fromTri (k : Type u) [Field k] (n : ℕ) :
    Function.RightInverse (fromTri k n) (toTri k n) := fun M => by
  apply Subtype.ext
  simp only [fromTri, LinearMap.coe_mk, AddHom.coe_mk, map_sum, AddSubmonoidClass.coe_finsetSum]
  have hentry : ∀ i j : Fin n,
      (toTri k n (if i ≤ j then polyLift k i (M.1 j i) else 0)).1 =
        Matrix.single j i (M.1 j i) := fun i j => by
    by_cases hij : i ≤ j
    · rw [if_pos hij]
      have hhom : (M.1 j i).IsHomogeneous (j.1 - i.1) := (M.2 i j).1 hij
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (M.1 j i)]
      simp only [map_sum, AddSubmonoidClass.coe_finsetSum]
      have hterm : ∀ e ∈ (M.1 j i).support,
          (toTri k n (polyLift k i
            (MvPolynomial.monomial e (MvPolynomial.coeff e (M.1 j i))))).1 =
          Matrix.single j i (MvPolynomial.monomial e (MvPolynomial.coeff e (M.1 j i))) := by
        intro e he_supp
        have hdeg : (Finsupp.toMultiset e).card = j.1 - i.1 := by
          have hw : (e.sum fun _ m => m) = j.1 - i.1 := by
            simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
              hhom (MvPolynomial.mem_support_iff.mp he_supp)
          exact (Finsupp.card_toMultiset e).trans hw
        have hij' : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
        have he : i.1 + (Finsupp.toMultiset e).card < n := by rw [hdeg, hij']; exact j.2
        rw [polyLift_monomial, dif_pos he, map_smul, SetLike.val_smul, toTri_bMultiset,
          Finsupp.toMultiset_toFinsupp e]
        have hj : (⟨i.1 + (Finsupp.toMultiset e).card, he⟩ : Fin n) = j :=
          Fin.ext (by dsimp only; rw [hdeg, hij'])
        rw [hj]
        ext r s
        simp only [Matrix.smul_apply, Matrix.single_apply, smul_ite, smul_zero,
          MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm]
      ext r s
      simp only [Matrix.sum_apply, Matrix.single_apply]
      by_cases hrs : j = r ∧ i = s
      · rcases hrs with ⟨rfl, rfl⟩
        simp only [and_self, if_true]
        exact congrArg (MvPolynomial.coeff _)
          (MvPolynomial.support_sum_monomial_coeff (M.1 j i))
      · simp only [hrs, if_false, Finset.sum_const_zero]
    · rw [if_neg hij, map_zero, ZeroMemClass.coe_zero, (M.2 i j).2 hij]; ext; simp [Matrix.single_apply]
  simp_rw [hentry]
  refine Matrix.ext fun r s => ?_
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single r]
  · simp
  · intro j _ hjr; exact if_neg fun h => hjr h.1
  · intro h; exact absurd (Finset.mem_univ r) h
  · intro i _ his; exact Finset.sum_eq_zero fun j _ => if_neg fun h => his h.2
  · intro h; exact absurd (Finset.mem_univ s) h

private lemma fromTri_toTri_bMultiset (k : Type u) [Field k] {n : ℕ} (s : ℕ)
    (M : Multiset (Fin n)) (hs : s + M.card < n) :
    fromTri k n (toTri k n (bMultiset k s M hs)) = bMultiset k s M hs := by
  change (∑ i : Fin n, ∑ j : Fin n,
    if i ≤ j then polyLift k i ((toTri k n (bMultiset k s M hs)).1 j i) else 0) = _
  simp only [toTri_bMultiset]
  rw [Finset.sum_eq_single ⟨s, by omega⟩, Finset.sum_eq_single ⟨s + M.card, hs⟩]
  · have hij : (⟨s, by omega⟩ : Fin n) ≤ ⟨s + M.card, hs⟩ := Nat.le_add_right _ _
    rw [if_pos hij]
    simp only [Matrix.single_apply, and_self, if_true]
    rw [polyLift_monomial, one_smul]
    have hmeq : Finsupp.toMultiset (Multiset.toFinsupp M) = M :=
      Multiset.toFinsupp_toMultiset M
    have h1 : (if he : s + (Finsupp.toMultiset (Multiset.toFinsupp M)).card < n then
        bMultiset k s (Finsupp.toMultiset (Multiset.toFinsupp M)) he else 0) =
        bMultiset k s M hs := by
      clear hij; revert hs; rw [hmeq]; intro hs; exact dif_pos hs
    exact h1
  · intro j _ hj; split_ifs
    · have hval : Matrix.single (⟨s + M.card, hs⟩ : Fin n) (⟨s, by omega⟩ : Fin n)
          (MvPolynomial.monomial M.toFinsupp (1 : k)) j (⟨s, by omega⟩ : Fin n) = 0 := by
        rw [Matrix.single_apply]
        exact if_neg fun h : (⟨s + M.card, hs⟩ : Fin n) = j ∧ _ => hj h.1.symm
      rw [hval, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_; split_ifs
    · have hval : Matrix.single (⟨s + M.card, hs⟩ : Fin n) (⟨s, by omega⟩ : Fin n)
          (MvPolynomial.monomial M.toFinsupp (1 : k)) j i = 0 := by
        rw [Matrix.single_apply]
        exact if_neg fun h : _ ∧ (⟨s, by omega⟩ : Fin n) = i => hi h.2.symm
      rw [hval, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fromTri_toTri (k : Type u) [Field k] (n : ℕ) :
    Function.LeftInverse (fromTri k n) (toTri k n) := by
  let S : Subalgebra k (BeilinsonAlgebra k n) :=
    { carrier := { x | ∀ s : ℕ, ∀ (M : Multiset (Fin n)) (hs : s + M.card < n),
        fromTri k n (toTri k n (x * bMultiset k s M hs)) = x * bMultiset k s M hs }
      mul_mem' := fun {x y} hx hy s M hs => by
        rw [mul_assoc, ← hy s M hs]
        set N := toTri k n (y * bMultiset k s M hs)
        change fromTri k n (toTri k n (x * ∑ i : Fin n, ∑ j : Fin n,
            if i ≤ j then polyLift k i (N.1 j i) else 0)) =
          x * ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then polyLift k i (N.1 j i) else 0
        simp only [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (N.1 j i)]
          conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff (N.1 j i)]
          simp only [map_sum, Finset.mul_sum, polyLift_monomial]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs with he
          · rw [Algebra.mul_smul_comm, map_smul, map_smul, hx i.1 _ he]
          · simp
        · simp
      one_mem' := fun s M hs => by rw [one_mul]; exact fromTri_toTri_bMultiset k s M hs
      add_mem' := fun hx hy s M hs => by rw [add_mul, map_add, map_add, hx, hy]
      zero_mem' := fun _ _ _ => by simp
      algebraMap_mem' := fun c s M hs => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
          fromTri_toTri_bMultiset] }
  have hgen : ∀ g : BeilinsonGen n,
      RingQuot.mkAlgHom k (BeilinsonRel k n) (FreeAlgebra.ι k g) ∈ S := by
    intro g s M hs
    have hleft : ∀ j : Fin n,
        bIdem k j * bMultiset k s M hs =
          if j = ⟨s + M.card, hs⟩ then bMultiset k s M hs else 0 := fun j => by
      cases M using Multiset.induction_on with
      | empty =>
          rw [bMultiset_zero]
          by_cases h : j = ⟨s + (0 : Multiset (Fin n)).card, hs⟩
          · rw [if_pos h]; subst h; exact bIdem_mul_self k _
          · rw [if_neg h]; exact bIdem_mul_ne k h
      | cons a M' =>
          rw [bMultiset_cons, ← mul_assoc]
          have hfin : (⟨s + M'.card + 1, by simp at hs; omega⟩ : Fin n) =
              ⟨s + (a ::ₘ M').card, hs⟩ := by ext; simp [Nat.add_assoc]
          by_cases h : j = ⟨s + (a ::ₘ M').card, hs⟩
          · rw [if_pos h]
            have hs1 : s + M'.card + 1 < n := by rw [Multiset.card_cons] at hs; omega
            have hj : j = ⟨s + M'.card + 1, hs1⟩ := h.trans hfin.symm
            rw [hj, bIdem_mul_arrow k ⟨⟨s + M'.card, Nat.lt_of_succ_lt hs1⟩, hs1⟩ a]
          · rw [if_neg h, bIdem_mul_arrow_ne k _ a (fun h' => h (h'.trans hfin)), zero_mul]
    rcases g with j | ⟨idx, a⟩
    · change fromTri k n (toTri k n (bIdem k j * bMultiset k s M hs)) =
        bIdem k j * bMultiset k s M hs
      rw [hleft j]; split_ifs <;> simp [fromTri_toTri_bMultiset]
    · change fromTri k n (toTri k n (bArrow k idx a * bMultiset k s M hs)) =
        bArrow k idx a * bMultiset k s M hs
      by_cases h : idx.1 = ⟨s + M.card, hs⟩
      · have hs' : s + (a ::ₘ M).card < n := by
          have := idx.2; have hv : idx.1.1 = s + M.card := congrArg Fin.val h
          simp; omega
        have hidx : idx = ⟨⟨s + M.card, by simp at hs'; omega⟩, by simp at hs'; omega⟩ := by
          ext; exact congrArg Fin.val h
        rw [hidx, ← bMultiset_cons k s a M hs', fromTri_toTri_bMultiset]
      · rw [← bArrow_mul_src k idx a, mul_assoc, hleft idx.1, if_neg h, mul_zero]
        simp only [map_zero]
  have hall : ∀ x : BeilinsonAlgebra k n, x ∈ S := fun x => by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (BeilinsonRel k n) x
    induction y using FreeAlgebra.induction with
    | grade0 c => simpa only [AlgHom.commutes] using S.algebraMap_mem c
    | grade1 g => exact hgen g
    | mul y₁ y₂ h₁ h₂ => rw [map_mul]; exact S.mul_mem h₁ h₂
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
  intro x
  have h0i : ∀ i : Fin n, i.1 + (0 : Multiset (Fin n)).card < n :=
    fun i => by rw [Multiset.card_zero, add_zero]; exact i.2
  have hsum : x = ∑ i : Fin n, x * bMultiset k i.1 0 (h0i i) := by
    have hz : ∀ i : Fin n, bMultiset k i.1 0 (h0i i) = bIdem k i := fun _ => rfl
    simp_rw [hz]; rw [← Finset.mul_sum, bIdem_sum, mul_one]
  have hx : (∑ i : Fin n, fromTri k n (toTri k n (x * bMultiset k i.1 0 (h0i i)))) =
      ∑ i : Fin n, x * bMultiset k i.1 0 (h0i i) :=
    Finset.sum_congr rfl fun i _ => hall x i.1 0 (h0i i)
  rw [← map_sum, ← map_sum, ← hsum] at hx
  exact hx

/-- The canonical `k`-algebra isomorphism `BeilinsonAlgebra k n ≃ₐ[k] TriSym k n`. -/
private def beilinsonEquiv (k : Type u) [Field k] (n : ℕ) :
    BeilinsonAlgebra k n ≃ₐ[k] TriSym k n :=
  AlgEquiv.ofBijective (toTri k n)
    ⟨(fromTri_toTri k n).injective, (toTri_fromTri k n).surjective⟩

private lemma vertexAug_eq (k : Type u) [Field k] (n : ℕ) (i : Fin n)
    (x : BeilinsonAlgebra k n) :
    vertexAug k n i x = MvPolynomial.constantCoeff ((beilinsonEquiv k n x).1 i i) := by
  let ψ : BeilinsonAlgebra k n →ₐ[k] k :=
    { toFun := fun y => MvPolynomial.constantCoeff ((toTri k n y).1 i i)
      map_one' := by simp
      map_mul' := fun y₁ y₂ => by
        have hmat : ((toTri k n (y₁ * y₂)).1 i i) =
            ∑ l : Fin n, (toTri k n y₁).1 i l * (toTri k n y₂).1 l i := by
          simp [Matrix.mul_apply]
        rw [hmat, map_sum, Finset.sum_eq_single i]
        · exact map_mul _ _ _
        · intro l _ hli
          by_cases hil : i ≤ l
          · have hli' : ¬ l ≤ i := fun h => hli (le_antisymm h hil)
            rw [((toTri k n y₁).2 l i).2 hli', zero_mul, map_zero]
          · rw [((toTri k n y₂).2 i l).2 hil, mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_zero' := by simp
      map_add' := fun _ _ => by simp
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }
  change vertexAug k n i x = ψ x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (BeilinsonRel k n) x
  induction y using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]
  | grade1 g =>
      rcases g with j | ⟨idx, a⟩
      · have hL : vertexAug k n i (bIdem k j) = if j = i then 1 else 0 := by
          unfold vertexAug bIdem freeIdem
          rw [RingQuot.liftAlgHom_mkAlgHom_apply]; exact FreeAlgebra.lift_ι_apply _ _
        have hR : ψ (bIdem k j) = if j = i then 1 else 0 := by
          change MvPolynomial.constantCoeff ((toTri k n (bIdem k j)).1 i i) = _
          rw [toTri_bIdem]
          change MvPolynomial.constantCoeff (Matrix.single j j (1 : Poly k n) i i) = _
          rw [Matrix.single_apply]
          by_cases h : j = i
          · subst h; simp
          · rw [if_neg (fun hc : j = i ∧ j = i => h hc.1), if_neg h, map_zero]
        exact hL.trans hR.symm
      · have hL : vertexAug k n i (bArrow k idx a) = 0 := by
          unfold vertexAug bArrow freeArrow
          rw [RingQuot.liftAlgHom_mkAlgHom_apply]; exact FreeAlgebra.lift_ι_apply _ _
        have hR : ψ (bArrow k idx a) = 0 := by
          change MvPolynomial.constantCoeff ((toTri k n (bArrow k idx a)).1 i i) = 0
          rw [toTri_bArrow]
          change MvPolynomial.constantCoeff
            (Matrix.single ⟨idx.1.1 + 1, idx.2⟩ idx.1 (MvPolynomial.X a) i i) = 0
          rw [Matrix.single_apply, if_neg, map_zero]
          rintro ⟨h1, h2⟩
          have v1 : idx.1.1 + 1 = i.1 := congrArg Fin.val h1
          have v2 : idx.1.1 = i.1 := congrArg Fin.val h2
          omega
        exact hL.trans hR.symm
  | mul y₁ y₂ h₁ h₂ => simp only [map_mul, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-! ### Section 2. All-characteristic polynomial Koszul complex and Hodge-complement duality -/

private abbrev ExtIdx (n r : ℕ) : Type :=
  { s : Finset (Fin n) // s.card = r }

private def ksgn (k : Type u) [Field k] {n : ℕ} (a : Fin n) (s : Finset (Fin n)) : k :=
  (-1 : k) ^ (s.filter (· < a)).card

private lemma ksgn_mul_self (k : Type u) [Field k] {n : ℕ} (a : Fin n) (s : Finset (Fin n)) :
    ksgn k a s * ksgn k a s = 1 := by
  simp only [ksgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma ksgn_insert_of_lt (k : Type u) [Field k] {n : ℕ} {a b : Fin n} (hab : a < b)
    (s : Finset (Fin n)) (ha : a ∉ s) :
    ksgn k b (insert a s) = -ksgn k b s := by
  simp only [ksgn, Finset.filter_insert, if_pos hab,
    Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1), pow_succ, mul_neg_one]

private lemma ksgn_insert_of_gt (k : Type u) [Field k] {n : ℕ} {a b : Fin n} (hab : b < a)
    (s : Finset (Fin n)) :
    ksgn k b (insert a s) = ksgn k b s := by
  simp only [ksgn, Finset.filter_insert, if_neg (not_lt.mpr hab.le)]

private lemma ksgn_anticomm (k : Type u) [Field k] {n : ℕ} {a b : Fin n} (hne : a ≠ b)
    (s : Finset (Fin n)) (ha : a ∉ s) (hb : b ∉ s) :
    ksgn k a s * ksgn k b (insert a s) + ksgn k b s * ksgn k a (insert b s) = 0 := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [ksgn_insert_of_lt k hab s ha, ksgn_insert_of_gt k hab s]; ring
  · rw [ksgn_insert_of_lt k hba s hb, ksgn_insert_of_gt k hba s]; ring

private def koszulDel (k : Type u) [Field k] (n r : ℕ) :
    (ExtIdx n (r + 1) → Poly k n) →ₗ[k] (ExtIdx n r → Poly k n) where
  toFun f J :=
    ∑ a : Fin n,
      if ha : a ∉ J.1 then
        ksgn k a J.1 • (MvPolynomial.X a *
          f ⟨insert a J.1, (Finset.card_insert_of_notMem ha).trans (congrArg (· + 1) J.2)⟩)
      else 0
  map_add' f g := funext fun J => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [mul_add, smul_add]
  map_smul' c f := funext fun J => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∉ J.1
    · rw [dif_pos ha, dif_pos ha, smul_comm c, Algebra.mul_smul_comm]
    · rw [dif_neg ha, dif_neg ha, smul_zero]

private lemma koszulDel_comp_zero (k : Type u) [Field k] (n r : ℕ)
    (f : ExtIdx n (r + 2) → Poly k n) :
    koszulDel k n r (koszulDel k n (r + 1) f) = 0 := by
  funext J
  let term : Fin n → Fin n → Poly k n := fun a b =>
    if h : a ∉ J.1 ∧ b ∉ J.1 ∧ a ≠ b then
      have hcard : (insert b (insert a J.1)).card = r + 2 := by
        have hb' : b ∉ insert a J.1 := by simp [h.2.1, h.2.2.symm]
        rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem h.1, J.2]
      (ksgn k a J.1 * ksgn k b (insert a J.1)) •
        (MvPolynomial.X a * MvPolynomial.X b * f ⟨insert b (insert a J.1), hcard⟩)
    else 0
  have hexp : koszulDel k n r (koszulDel k n (r + 1) f) J =
      ∑ a : Fin n, ∑ b : Fin n, term a b := by
    simp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∉ J.1
    · rw [dif_pos ha, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∉ insert a J.1
      · have hne : a ≠ b := fun h => hb (h ▸ Finset.mem_insert_self a J.1)
        have hbJ : b ∉ J.1 := fun h => hb (Finset.mem_insert_of_mem h)
        dsimp only [term]
        rw [dif_pos hb, dif_pos ⟨ha, hbJ, hne⟩, Algebra.mul_smul_comm, smul_smul, mul_assoc]
      · have hnot : ¬ (a ∉ J.1 ∧ b ∉ J.1 ∧ a ≠ b) := fun ⟨_, hbJ, hne⟩ =>
          hb (by simp [hbJ, hne.symm])
        dsimp only [term]; rw [dif_neg hb, dif_neg hnot, mul_zero, smul_zero]
    · rw [dif_neg ha]; symm
      exact Finset.sum_eq_zero fun b _ => dif_neg fun h => ha h.1
  have hanti : ∀ a b : Fin n, term a b + term b a = 0 := fun a b => by
    by_cases h : a ∉ J.1 ∧ b ∉ J.1 ∧ a ≠ b
    · have h' : b ∉ J.1 ∧ a ∉ J.1 ∧ b ≠ a := ⟨h.2.1, h.1, h.2.2.symm⟩
      dsimp only [term]; rw [dif_pos h, dif_pos h']
      have hc1 : (insert a (insert b J.1)).card = r + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.2]),
          Finset.card_insert_of_notMem h.2.1, J.2]
      have hc2 : (insert b (insert a J.1)).card = r + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
          Finset.card_insert_of_notMem h.1, J.2]
      have hset : (⟨insert a (insert b J.1), hc1⟩ : ExtIdx n (r + 2)) =
          ⟨insert b (insert a J.1), hc2⟩ := Subtype.ext (Finset.insert_comm a b J.1)
      rw [hset, mul_comm (MvPolynomial.X b) (MvPolynomial.X a), ← add_smul,
        ksgn_anticomm k h.2.2 J.1 h.1 h.2.1, zero_smul]
    · have h' : ¬ (b ∉ J.1 ∧ a ∉ J.1 ∧ b ≠ a) := fun ⟨hb, ha, hne⟩ => h ⟨ha, hb, hne.symm⟩
      dsimp only [term]; rw [dif_neg h, dif_neg h', add_zero]
  have hsplit : ∀ a b : Fin n, term a b =
      (if a < b then term a b else 0) + (if b < a then term a b else 0) := fun a b => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [if_pos hab, if_neg (asymm hab), add_zero]
    · rw [if_neg (lt_irrefl a), add_zero]; exact dif_neg fun h => h.2.2 rfl
    · rw [if_neg (asymm hba), if_pos hba, zero_add]
  let tL : Fin n → Fin n → Poly k n := fun a b => if a < b then term a b else 0
  let tR : Fin n → Fin n → Poly k n := fun a b => if b < a then term a b else 0
  have h1 : (∑ a : Fin n, ∑ b : Fin n, term a b) =
      (∑ a : Fin n, ∑ b : Fin n, tL a b) + (∑ a : Fin n, ∑ b : Fin n, tR a b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => hsplit a b
  have h2 : (∑ a : Fin n, ∑ b : Fin n, tR a b) = ∑ a : Fin n, ∑ b : Fin n, tR b a :=
    Finset.sum_comm
  rw [hexp, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  dsimp only [tL, tR]
  by_cases hab : a < b
  · rw [if_pos hab, if_pos hab]; exact hanti a b
  · rw [if_neg hab, if_neg hab, add_zero]

private lemma koszulDel_homog (k : Type u) [Field k] {n r d : ℕ}
    {f : ExtIdx n (r + 1) → Poly k n} (hf : ∀ I, f I ∈ Homog k n d) (J : ExtIdx n r) :
    koszulDel k n r f J ∈ Homog k n (d + 1) := by
  change (∑ a : Fin n, _) ∈ Homog k n (d + 1)
  refine Submodule.sum_mem (Homog k n (d + 1)) fun a _ => ?_
  by_cases ha : a ∉ J.1
  · rw [dif_pos ha]
    refine Submodule.smul_mem (Homog k n (d + 1)) _ ?_
    have h1 := mul_mem_homog (X_mem_homog k a)
      (hf ⟨insert a J.1, by rw [Finset.card_insert_of_notMem ha, J.2]⟩)
    rwa [add_comm 1 d] at h1
  · rw [dif_neg ha]; exact Submodule.zero_mem _

/-- Exactness of the homological Koszul complex in every positive total degree `r + d > 0`,
over any field `k` of arbitrary characteristic (zero-division lexicographic homotopy). -/
private lemma koszulDel_exact_homog (k : Type u) [Field k] (n r d : ℕ) (hpos : 0 < r + d)
    (g : ExtIdx n r → Poly k n) (hg : ∀ J, g J ∈ Homog k n d)
    (hcycle : ∀ (r' : ℕ) (hr : r = r' + 1),
      koszulDel k n r' (fun I => g ⟨I.1, I.2.trans hr.symm⟩) = 0) :
    (d = 0 → g = 0) ∧
    (0 < d → ∃ f : ExtIdx n (r + 1) → Poly k n,
      (∀ I, f I ∈ Homog k n (d - 1)) ∧ koszulDel k n r f = g) := by
  classical
  have hneI : ∀ (I : ExtIdx n (r + 1)) (m : Fin n →₀ ℕ), (m.support ∪ I.1).Nonempty :=
    fun I m => by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [I.2]; omega : 0 < I.1.card)
      exact ⟨x, Finset.mem_union_right _ hx⟩
  let f : ExtIdx n (r + 1) → Poly k n := fun I =>
    ∑ a : Fin n,
      if ha : a ∈ I.1 then
        let Ja : ExtIdx n r := ⟨I.1.erase a, by
          rw [Finset.card_erase_of_mem ha, I.2]; omega⟩
        ∑ p ∈ (g Ja).support,
          if p a ≥ 1 ∧ ((p - Finsupp.single a 1).support ∪ I.1).min' (hneI I _) = a then
            ksgn k a Ja.1 • MvPolynomial.monomial (p - Finsupp.single a 1)
              (MvPolynomial.coeff p (g Ja))
          else 0
      else 0
  have hcoeff_f : ∀ (I : ExtIdx n (r + 1)) (m : Fin n →₀ ℕ),
      MvPolynomial.coeff m (f I) =
        if ha : (m.support ∪ I.1).min' (hneI I m) ∈ I.1 then
          let a₀ := (m.support ∪ I.1).min' (hneI I m)
          ksgn k a₀ (I.1.erase a₀) *
            MvPolynomial.coeff (m + Finsupp.single a₀ 1)
              (g ⟨I.1.erase a₀, by
                rw [Finset.card_erase_of_mem ha, I.2]; omega⟩)
        else 0 := fun I m => by
    let a₀ := (m.support ∪ I.1).min' (hneI I m)
    change MvPolynomial.coeff m (f I) = if ha : a₀ ∈ I.1 then _ else 0
    dsimp only [f]; rw [MvPolynomial.coeff_sum]
    have hsub : ∀ (a : Fin n) (p : Fin n →₀ ℕ), p a ≥ 1 →
        (p - Finsupp.single a 1 = m ↔ p = m + Finsupp.single a 1) := fun a p hp => by
      refine ⟨fun heq => ?_, fun h => h ▸ add_tsub_cancel_right m _⟩
      ext x; have hx := DFunLike.congr_fun heq x
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
      by_cases hax : a = x
      · subst hax; simp only [if_true] at hx ⊢; omega
      · simp only [if_neg hax] at hx ⊢; omega
    have hterm : ∀ a : Fin n,
        MvPolynomial.coeff m (if ha : a ∈ I.1 then
          let Ja : ExtIdx n r := ⟨I.1.erase a, by
            rw [Finset.card_erase_of_mem ha, I.2]; omega⟩
          ∑ p ∈ (g Ja).support,
            if p a ≥ 1 ∧ ((p - Finsupp.single a 1).support ∪ I.1).min' (hneI I _) = a then
              ksgn k a Ja.1 • MvPolynomial.monomial (p - Finsupp.single a 1)
                (MvPolynomial.coeff p (g Ja))
            else 0
          else 0) =
        if ha : a ∈ I.1 then
          if a₀ = a then
            ksgn k a (I.1.erase a) *
              MvPolynomial.coeff (m + Finsupp.single a 1)
                (g ⟨I.1.erase a, by
                  rw [Finset.card_erase_of_mem ha, I.2]; omega⟩)
          else 0
        else 0 := fun a => by
      by_cases ha : a ∈ I.1
      · rw [dif_pos ha, dif_pos ha, MvPolynomial.coeff_sum]
        set Ja : ExtIdx n r := ⟨I.1.erase a, by
          rw [Finset.card_erase_of_mem ha, I.2]; omega⟩
        let p₀ := m + Finsupp.single a 1
        have heach : ∀ p ∈ (g Ja).support,
            MvPolynomial.coeff m
              (if p a ≥ 1 ∧ ((p - Finsupp.single a 1).support ∪ I.1).min' (hneI I _) = a then
                ksgn k a Ja.1 • MvPolynomial.monomial (p - Finsupp.single a 1)
                  (MvPolynomial.coeff p (g Ja))
               else 0) =
            if p = p₀ ∧ a₀ = a then ksgn k a Ja.1 * MvPolynomial.coeff p₀ (g Ja) else 0 := by
          intro p _
          by_cases hpa : p a ≥ 1
          · by_cases hpm : p = p₀
            · subst hpm
              have hts : p₀ - Finsupp.single a 1 = m := add_tsub_cancel_right m _
              have hmin_eq : ((p₀ - Finsupp.single a 1).support ∪ I.1).min' (hneI I _) = a₀ := by
                simp only [hts, a₀]
              by_cases haa : a₀ = a
              · rw [if_pos ⟨hpa, hmin_eq.trans haa⟩, if_pos ⟨rfl, haa⟩, hts,
                  MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul]
              · rw [if_neg (fun h => haa (hmin_eq.symm.trans h.2)),
                  if_neg (fun h => haa h.2), MvPolynomial.coeff_zero]
            · rw [if_neg (fun h : p = p₀ ∧ a₀ = a => hpm h.1)]
              have hneq : p - Finsupp.single a 1 ≠ m := fun h => hpm ((hsub a p hpa).mp h)
              split_ifs
              · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg hneq,
                  smul_zero]
              · exact MvPolynomial.coeff_zero m
          · have hne_p₀ : p ≠ p₀ := fun h => hpa (by simp [h, p₀])
            rw [if_neg (fun h => hpa h.1), if_neg (fun h => hne_p₀ h.1), MvPolynomial.coeff_zero]
        rw [Finset.sum_congr rfl heach]
        by_cases haa : a₀ = a
        · by_cases hp₀ : p₀ ∈ (g Ja).support
          · rw [Finset.sum_eq_single p₀]
            · rw [if_pos ⟨rfl, haa⟩, if_pos haa]
            · intro p _ hne_p; exact if_neg fun h => hne_p h.1
            · intro h; exact absurd hp₀ h
          · rw [if_pos haa, MvPolynomial.notMem_support_iff.mp hp₀, mul_zero]
            exact Finset.sum_eq_zero fun p hp => if_neg fun h : p = p₀ ∧ a₀ = a => hp₀ (h.1 ▸ hp)
        · rw [if_neg haa]; exact Finset.sum_eq_zero fun _ _ => if_neg fun h => haa h.2
      · rw [dif_neg ha, dif_neg ha, MvPolynomial.coeff_zero]
    simp_rw [hterm]
    rw [Finset.sum_eq_single a₀]
    · by_cases ha : a₀ ∈ I.1
      · rw [dif_pos ha, if_pos rfl, dif_pos ha]
      · rw [dif_neg ha, dif_neg ha]
    · intro a _ hne_a; split_ifs with ha h2
      · exact absurd h2.symm hne_a
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hf_homog : ∀ I : ExtIdx n (r + 1), 0 < d → f I ∈ Homog k n (d - 1) := by
    intro I _ m hm
    rw [hcoeff_f] at hm
    split_ifs at hm with ha
    · have hdeg := hg _ (right_ne_zero_of_mul hm)
      have hadd : (Finsupp.weight (1 : Fin n → ℕ))
          (m + Finsupp.single ((m.support ∪ I.1).min' (hneI I m)) 1) =
          (Finsupp.weight (1 : Fin n → ℕ)) m + 1 := by
        rw [map_add]; simp [Finsupp.weight_apply]
      rw [hadd] at hdeg
      change (Finsupp.weight (1 : Fin n → ℕ)) m = d - 1; omega
    · exact absurd rfl hm
  have hmain : ∀ (J : ExtIdx n r) (m : Fin n →₀ ℕ) (hne : (m.support ∪ J.1).Nonempty),
      MvPolynomial.coeff m (koszulDel k n r f J) = MvPolynomial.coeff m (g J) := by
    intro J m hne
    let a₀ := (m.support ∪ J.1).min' hne
    have ha₀_mem : a₀ ∈ m.support ∪ J.1 := Finset.min'_mem _ hne
    have hsupp_eq : ∀ a : Fin n, a ∉ J.1 → Finsupp.single a 1 ≤ m →
        (m - Finsupp.single a 1).support ∪ insert a J.1 = m.support ∪ J.1 := fun a _ hle => by
      ext x
      simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.tsub_apply,
        Finsupp.single_apply, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa
        have h1 : 1 ≤ m x := by simpa only [Finsupp.single_eq_same] using hle x
        have hma : m x ≠ 0 := by omega
        simp [hma]
      · have hax : a ≠ x := fun h => hxa h.symm
        simp [hax, hxa]
    simp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk]; rw [MvPolynomial.coeff_sum]
    have hterm : ∀ a : Fin n,
        MvPolynomial.coeff m (if ha : a ∉ J.1 then
          ksgn k a J.1 • (MvPolynomial.X a *
            f ⟨insert a J.1, (Finset.card_insert_of_notMem ha).trans (congrArg (· + 1) J.2)⟩)
          else 0) =
        if ha : a ∉ J.1 then
          if hle : Finsupp.single a 1 ≤ m then
            if ha₀ : a₀ ∈ insert a J.1 then
              ksgn k a J.1 * ksgn k a₀ ((insert a J.1).erase a₀) *
                MvPolynomial.coeff (m - Finsupp.single a 1 + Finsupp.single a₀ 1)
                  (g ⟨(insert a J.1).erase a₀, by
                    rw [Finset.card_erase_of_mem ha₀, Finset.card_insert_of_notMem ha, J.2]; omega⟩)
            else 0
          else 0
        else 0 := fun a => by
      by_cases ha : a ∉ J.1
      · rw [dif_pos ha, dif_pos ha, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X,
          MvPolynomial.coeff_monomial_mul']
        by_cases hle : Finsupp.single a 1 ≤ m
        · rw [if_pos hle, dif_pos hle, one_mul, hcoeff_f]
          set Ia : ExtIdx n (r + 1) :=
            ⟨insert a J.1, (Finset.card_insert_of_notMem ha).trans (congrArg (· + 1) J.2)⟩
          have hmin : ((m - Finsupp.single a 1).support ∪ Ia.1).min'
              (hneI Ia (m - Finsupp.single a 1)) = a₀ := by
            have heq := hsupp_eq a ha hle
            exact le_antisymm (Finset.min'_le _ _ (heq.symm ▸ ha₀_mem)) (Finset.min'_le _ _ (heq ▸ Finset.min'_mem _ _))
          have hrhs : (if ha' : ((m - Finsupp.single a 1).support ∪ Ia.1).min'
                (hneI Ia (m - Finsupp.single a 1)) ∈ Ia.1 then
              ksgn k (((m - Finsupp.single a 1).support ∪ Ia.1).min'
                  (hneI Ia (m - Finsupp.single a 1)))
                (Ia.1.erase (((m - Finsupp.single a 1).support ∪ Ia.1).min'
                  (hneI Ia (m - Finsupp.single a 1)))) *
                MvPolynomial.coeff (m - Finsupp.single a 1 +
                  Finsupp.single (((m - Finsupp.single a 1).support ∪ Ia.1).min'
                    (hneI Ia (m - Finsupp.single a 1))) 1)
                  (g ⟨Ia.1.erase _, by
                    rw [Finset.card_erase_of_mem ha', Ia.2]; omega⟩)
              else 0) =
              if ha₀ : a₀ ∈ Ia.1 then
                ksgn k a₀ (Ia.1.erase a₀) *
                  MvPolynomial.coeff (m - Finsupp.single a 1 + Finsupp.single a₀ 1)
                    (g ⟨Ia.1.erase a₀, by
                      rw [Finset.card_erase_of_mem ha₀, Ia.2]; omega⟩)
              else 0 := by
            set b := ((m - Finsupp.single a 1).support ∪ Ia.1).min'
              (hneI Ia (m - Finsupp.single a 1))
            rw [hmin]
          rw [hrhs]
          split_ifs
          · rw [mul_assoc]
          · exact mul_zero _
        · rw [if_neg hle, dif_neg hle, mul_zero]
      · rw [dif_neg ha, dif_neg ha, MvPolynomial.coeff_zero]
    simp_rw [hterm]
    by_cases ha₀J : a₀ ∈ J.1
    · cases r with
      | zero =>
          have hJ0 : J.1 = ∅ := Finset.card_eq_zero.mp J.2
          rw [hJ0] at ha₀J; exact absurd ha₀J (Finset.notMem_empty _)
      | succ r' =>
          let J₀ : ExtIdx n r' := ⟨J.1.erase a₀, by
            rw [Finset.card_erase_of_mem ha₀J, J.2]; omega⟩
          have hcyc0 : MvPolynomial.coeff (m + Finsupp.single a₀ 1)
              (koszulDel k n r' g J₀) = 0 := by
            rw [hcycle r' rfl]; rfl
          simp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk] at hcyc0
          rw [MvPolynomial.coeff_sum] at hcyc0
          rw [(Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm] at hcyc0
          have ha0 : a₀ ∉ J₀.1 := Finset.notMem_erase a₀ J.1
          have hJeq : (⟨insert a₀ J₀.1,
              (Finset.card_insert_of_notMem ha0).trans (congrArg (· + 1) J₀.2)⟩ :
              ExtIdx n (r' + 1)) = J := Subtype.ext (Finset.insert_erase ha₀J)
          rw [dif_pos ha0, hJeq, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.coeff_monomial_mul',
            if_pos (le_add_self), one_mul, add_tsub_cancel_right] at hcyc0
          have hmul0 := congrArg (ksgn k a₀ J₀.1 * ·) hcyc0
          rw [mul_zero, mul_add, ← mul_assoc, ksgn_mul_self, one_mul, Finset.mul_sum] at hmul0
          have hsum_neg : ∀ a ∈ Finset.univ.erase a₀,
              (if ha : a ∉ J.1 then
                if hle : Finsupp.single a 1 ≤ m then
                  if ha₀ : a₀ ∈ insert a J.1 then
                    ksgn k a J.1 * ksgn k a₀ ((insert a J.1).erase a₀) *
                      MvPolynomial.coeff (m - Finsupp.single a 1 + Finsupp.single a₀ 1)
                        (g ⟨(insert a J.1).erase a₀, by
                          have := Finset.card_erase_add_one ha₀
                          rw [Finset.card_insert_of_notMem ha, J.2] at this; omega⟩)
                  else 0
                else 0
               else 0) +
              ksgn k a₀ J₀.1 * MvPolynomial.coeff (m + Finsupp.single a₀ 1)
                (if ha' : a ∉ J₀.1 then
                  ksgn k a J₀.1 • (MvPolynomial.X a *
                    g ⟨insert a J₀.1,
                      (Finset.card_insert_of_notMem ha').trans (congrArg (· + 1) J₀.2)⟩)
                 else 0) = 0 := by
            intro a ha_diff
            have hne_a : a ≠ a₀ := by simpa using ha_diff
            have ha_iff : a ∉ J₀.1 ↔ a ∉ J.1 := by simp [J₀, hne_a]
            by_cases ha : a ∉ J.1
            · have ha' : a ∉ J₀.1 := ha_iff.mpr ha
              have hle_iff : Finsupp.single a 1 ≤ m + Finsupp.single a₀ 1 ↔
                  Finsupp.single a 1 ≤ m := by
                refine ⟨fun h x => ?_, fun h => le_trans h (le_self_add)⟩
                have hx := h x
                simp only [Finsupp.single_apply, Finsupp.add_apply] at hx ⊢
                by_cases hax : a = x
                · subst hax; simp only [if_true, if_neg hne_a.symm, add_zero] at hx ⊢; exact hx
                · simp [hax]
              rw [dif_pos ha, dif_pos ha', MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.X,
                MvPolynomial.coeff_monomial_mul']
              by_cases hle : Finsupp.single a 1 ≤ m
              · have ha₀_ins : a₀ ∈ insert a J.1 := Finset.mem_insert_of_mem ha₀J
                rw [dif_pos hle, dif_pos ha₀_ins, if_pos (hle_iff.mpr hle), one_mul]
                have hlt : a₀ < a := by
                  have hma : m a ≠ 0 := by have h1 : 1 ≤ m a := by simpa using hle a
                                           omega
                  exact lt_of_le_of_ne (Finset.min'_le _ a
                    (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hma))) hne_a.symm
                have hset : (insert a J.1).erase a₀ = insert a J₀.1 :=
                  Finset.erase_insert_of_ne hne_a
                have hexp : m + Finsupp.single a₀ 1 - Finsupp.single a 1 =
                    m - Finsupp.single a 1 + Finsupp.single a₀ 1 := by
                  ext x; have hx := hle x
                  simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
                  by_cases hax : a = x
                  · subst hax; simp only [if_true, if_neg hne_a.symm] at hx ⊢; omega
                  · simp only [if_neg hax]; omega
                have hs1 : ksgn k a J.1 = -ksgn k a J₀.1 := by
                  conv_lhs => rw [← Finset.insert_erase ha₀J]
                  exact ksgn_insert_of_lt k hlt J₀.1 ha0
                have hs2 : ksgn k a₀ ((insert a J.1).erase a₀) = ksgn k a₀ J₀.1 := by
                  rw [hset]; exact ksgn_insert_of_gt k hlt J₀.1
                have hcJ0 : (insert a J₀.1).card = r' + 1 := by
                  rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_of_mem_erase h)), J₀.2]
                have hsubt : (⟨(insert a J.1).erase a₀, by rw [hset]; exact hcJ0⟩ :
                    ExtIdx n (r' + 1)) = ⟨insert a J₀.1, hcJ0⟩ := Subtype.ext hset
                rw [hsubt, hexp, hs1, hs2]; ring
              · rw [dif_neg hle, if_neg (mt hle_iff.mp hle)]; ring
            · rw [dif_neg ha, dif_neg (mt ha_iff.mp ha), MvPolynomial.coeff_zero, mul_zero, add_zero]
          rw [(Finset.add_sum_erase _ _ (Finset.mem_univ a₀)).symm,
            dif_neg (not_not.mpr ha₀J), zero_add]
          have htot := Finset.sum_eq_zero hsum_neg
          rw [Finset.sum_add_distrib] at htot
          linear_combination htot - hmul0
    · have hma₀ : Finsupp.single a₀ 1 ≤ m := by
        have hm0 : a₀ ∈ m.support := (Finset.mem_union.mp ha₀_mem).resolve_right ha₀J
        have hpos0 : 1 ≤ m a₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm0)
        intro x; simp only [Finsupp.single_apply]
        split_ifs with h
        · subst h; exact hpos0
        · exact Nat.zero_le _
      rw [Finset.sum_eq_single a₀]
      · have ha₀_ins : a₀ ∈ insert a₀ J.1 := Finset.mem_insert_self a₀ J.1
        rw [dif_pos ha₀J, dif_pos hma₀, dif_pos ha₀_ins]
        have herase : (insert a₀ J.1).erase a₀ = J.1 := Finset.erase_insert ha₀J
        have hsubt : (⟨(insert a₀ J.1).erase a₀, by rw [herase]; exact J.2⟩ : ExtIdx n r) = J :=
          Subtype.ext herase
        rw [hsubt, herase, tsub_add_cancel_of_le hma₀, ksgn_mul_self, one_mul]
      · intro a _ hne_a
        by_cases ha : a ∉ J.1
        · rw [dif_pos ha]
          by_cases hle : Finsupp.single a 1 ≤ m
          · rw [dif_pos hle, dif_neg]
            intro ha₀_ins
            exact ha₀J ((Finset.mem_insert.mp ha₀_ins).resolve_left hne_a.symm)
          · rw [dif_neg hle]
        · rw [dif_neg ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
  refine ⟨fun hd0 => ?_, fun hdpos => ⟨f, fun I => hf_homog I hdpos, ?_⟩⟩
  · subst hd0
    have hr : 0 < r := by omega
    have hf0 : f = 0 := funext fun I => MvPolynomial.ext _ _ fun m' => by
      rw [hcoeff_f, Pi.zero_apply, MvPolynomial.coeff_zero]
      split_ifs with ha
      · let a₀ := (m'.support ∪ I.1).min' (hneI I m')
        have hcard : (I.1.erase a₀).card = r := by rw [Finset.card_erase_of_mem ha, I.2]; omega
        have hcz : MvPolynomial.coeff (m' + Finsupp.single a₀ 1) (g ⟨I.1.erase a₀, hcard⟩) = 0 := by
          by_contra h0; have hh := hg ⟨I.1.erase a₀, hcard⟩ h0
          simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hh
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl] at hh
          omega
        dsimp only; rw [hcz, mul_zero]
      · rfl
    funext J; ext m
    have hne : (m.support ∪ J.1).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [J.2]; exact hr)
      exact ⟨x, Finset.mem_union_right _ hx⟩
    rw [← hmain J m hne, hf0, map_zero]
  · funext J; ext m
    by_cases hne : (m.support ∪ J.1).Nonempty
    · exact hmain J m hne
    · have hm0 : m = 0 := by
        ext a; by_contra ha
        exact hne ⟨a, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ha)⟩
      subst hm0
      have hL : MvPolynomial.coeff 0 (koszulDel k n r f J) = 0 := by
        have hhom : (koszulDel k n r f J).IsHomogeneous d := by
          have h1 : d - 1 + 1 = d := by omega
          rw [← h1]; exact koszulDel_homog k (fun I => hf_homog I hdpos) J
        by_contra h0; have := hhom h0; simp at this; omega
      have hR : MvPolynomial.coeff 0 (g J) = 0 := by
        by_contra h0; have := hg J h0; simp at this; omega
      rw [hL, hR]

/-- Cohomological (dual) Koszul differential
`δ : (ExtIdx n r → Poly) →ₗ[k] (ExtIdx n (r+1) → Poly)`. -/
private def koszulCodel (k : Type u) [Field k] (n r : ℕ) :
    (ExtIdx n r → Poly k n) →ₗ[k] (ExtIdx n (r + 1) → Poly k n) where
  toFun f I :=
    ∑ a : Fin n,
      if ha : a ∈ I.1 then
        ksgn k a (I.1.erase a) • (MvPolynomial.X a *
          f ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; omega⟩)
      else 0
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [mul_add, smul_add]
  map_smul' c f := funext fun I => by
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [Algebra.mul_smul_comm, smul_comm c]
    · exact (smul_zero c).symm

private lemma koszulCodel_homog (k : Type u) [Field k] {n r d : ℕ}
    {f : ExtIdx n r → Poly k n} (hf : ∀ J, f J ∈ Homog k n d) (I : ExtIdx n (r + 1)) :
    koszulCodel k n r f I ∈ Homog k n (d + 1) := by
  refine Submodule.sum_mem (Homog k n (d + 1)) fun a _ => ?_
  by_cases ha : a ∈ I.1
  · rw [dif_pos ha]
    refine Submodule.smul_mem (Homog k n (d + 1)) _ ?_
    have h1 := mul_mem_homog (X_mem_homog k a)
      (hf ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩)
    rwa [add_comm 1 d] at h1
  · rw [dif_neg ha]; exact Submodule.zero_mem _

private def altSgn (k : Type u) [Field k] {n : ℕ} (s : Finset (Fin n)) : k :=
  (-1 : k) ^ (∑ x ∈ s, x.1)

private lemma altSgn_mul_self (k : Type u) [Field k] {n : ℕ} (s : Finset (Fin n)) :
    altSgn k s * altSgn k s = 1 := by
  simp only [altSgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma altSgn_insert (k : Type u) [Field k] {n : ℕ} (a : Fin n) (s : Finset (Fin n))
    (ha : a ∉ s) :
    altSgn k (insert a s) = altSgn k s * ksgn k a s * ksgn k a (insert a s)ᶜ := by
  have hcard : (s.filter (· < a)).card + ((insert a s)ᶜ.filter (· < a)).card = a.1 := by
    have hdisj : Disjoint (s.filter (· < a)) ((insert a s)ᶜ.filter (· < a)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_compl.mp (Finset.mem_filter.mp hx2).1)
          (Finset.mem_insert_of_mem (Finset.mem_filter.mp hx1).1)
    have hunion : s.filter (· < a) ∪ (insert a s)ᶜ.filter (· < a) = Finset.Iio a := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
        Finset.mem_insert, not_or, Finset.mem_Iio]
      refine ⟨fun h => h.elim And.right And.right, fun hxa => ?_⟩
      by_cases hxs : x ∈ s
      · exact Or.inl ⟨hxs, hxa⟩
      · exact Or.inr ⟨⟨ne_of_lt hxa, hxs⟩, hxa⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iio]
  simp only [altSgn, ksgn, Finset.sum_insert ha, ← pow_add]
  rw [add_assoc, hcard, add_comm a.1]

private def hodgeDual (k : Type u) [Field k] {n r : ℕ} (hr : r ≤ n) :
    (ExtIdx n r → Poly k n) ≃ₗ[k] (ExtIdx n (n - r) → Poly k n) where
  toFun f K := altSgn k K.1ᶜ • f ⟨K.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, K.2]; omega⟩
  invFun g I := altSgn k I.1 • g ⟨I.1ᶜ, by
    rw [Finset.card_compl, Fintype.card_fin, I.2]⟩
  left_inv f := funext fun _ => by simp only [compl_compl, smul_smul, altSgn_mul_self, one_smul]
  right_inv g := funext fun _ => by simp only [compl_compl, smul_smul, altSgn_mul_self, one_smul]
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c f := funext fun K => smul_comm (altSgn k K.1ᶜ) c _

private lemma hodgeDual_codel (k : Type u) [Field k] {n r : ℕ} (hr : r + 1 ≤ n)
    (f : ExtIdx n r → Poly k n) :
    hodgeDual k hr (koszulCodel k n r f) =
      koszulDel k n (n - (r + 1))
        (fun K => hodgeDual k (Nat.le_of_succ_le hr) f ⟨K.1, by rw [K.2]; omega⟩) := by
  funext K
  simp only [hodgeDual, koszulCodel, koszulDel, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ K.1ᶜ
  · have haK : a ∉ K.1 := Finset.mem_compl.mp ha
    rw [dif_pos ha, dif_pos haK, smul_smul]
    have hKc : (insert a K.1)ᶜ.card = r := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem haK, K.2]; omega
    have hrhs : ksgn k a K.1 • (MvPolynomial.X a * (altSgn k (insert a K.1)ᶜ • f ⟨(insert a K.1)ᶜ, hKc⟩)) =
        (ksgn k a K.1 * altSgn k (insert a K.1)ᶜ) • (MvPolynomial.X a * f ⟨(insert a K.1)ᶜ, hKc⟩) := by
      rw [Algebra.mul_smul_comm, smul_smul]
    rw [hrhs]
    have hcompl : (insert a K.1)ᶜ = K.1ᶜ.erase a := by
      ext x; simp [Finset.mem_erase]
    have halt := altSgn_insert k a (K.1ᶜ.erase a) (Finset.notMem_erase a _)
    rw [Finset.insert_erase ha, ← hcompl, compl_compl] at halt
    have hsubt : (⟨(insert a K.1)ᶜ, hKc⟩ : ExtIdx n r) =
        ⟨K.1ᶜ.erase a, by rw [← hcompl]; exact hKc⟩ := Subtype.ext hcompl
    rw [hsubt, halt]
    have hks : ksgn k a (K.1ᶜ.erase a) = ksgn k a (insert a K.1)ᶜ := by rw [hcompl]
    rw [hks]; congr 1
    calc altSgn k (insert a K.1)ᶜ * ksgn k a (insert a K.1)ᶜ * ksgn k a K.1 *
            ksgn k a (insert a K.1)ᶜ
        = altSgn k (insert a K.1)ᶜ *
            (ksgn k a (insert a K.1)ᶜ * ksgn k a (insert a K.1)ᶜ) * ksgn k a K.1 := by ring
      _ = ksgn k a K.1 * altSgn k (insert a K.1)ᶜ := by rw [ksgn_mul_self, mul_one, mul_comm]
  · have haK : ¬ a ∉ K.1 := fun h => ha (Finset.mem_compl.mpr h)
    rw [dif_neg ha, dif_neg haK, smul_zero]

private lemma koszulCodel_comp_zero (k : Type u) [Field k] (n r : ℕ)
    (f : ExtIdx n r → Poly k n) :
    koszulCodel k n (r + 1) (koszulCodel k n r f) = 0 := by
  by_cases hr : r + 2 ≤ n
  · apply (hodgeDual k hr).injective
    rw [map_zero, hodgeDual_codel k hr]
    have hinner : (fun K : ExtIdx n (n - (r + 2) + 1) =>
        hodgeDual k (Nat.le_of_succ_le hr) (koszulCodel k n r f) ⟨K.1, by rw [K.2]; omega⟩) =
        koszulDel k n (n - (r + 2) + 1)
          (fun L => hodgeDual k (by omega : r ≤ n) f ⟨L.1, by rw [L.2]; omega⟩) := by
      funext K
      have h1 := congrFun (hodgeDual_codel k (Nat.le_of_succ_le hr) f) ⟨K.1, by rw [K.2]; omega⟩
      exact h1
    rw [hinner]; exact koszulDel_comp_zero k n (n - (r + 2)) _
  · funext I
    have hcard : I.1.card ≤ n := (Finset.card_le_univ I.1).trans_eq (Fintype.card_fin n)
    have := I.2; omega

/-- Exactness of the cohomological Koszul complex for all `r < n` and `d ≥ 0`, over every field. -/
private lemma koszulCodel_exact_homog (k : Type u) [Field k] {n r : ℕ} (hr : r < n) (d : ℕ)
    (g : ExtIdx n r → Poly k n) (hg : ∀ I, g I ∈ Homog k n d)
    (hcycle : koszulCodel k n r g = 0) :
    (r = 0 → g = 0) ∧
    ∀ (r' : ℕ) (hrr' : r = r' + 1),
      (d = 0 → g = 0) ∧
      (0 < d → ∃ f : ExtIdx n r' → Poly k n,
        (∀ J, f J ∈ Homog k n (d - 1)) ∧
          koszulCodel k n r' f = fun I => g ⟨I.1, I.2.trans hrr'.symm⟩) := by
  let g' : ExtIdx n (n - r) → Poly k n := hodgeDual k hr.le g
  have hg' : ∀ K, g' K ∈ Homog k n d := fun K => Submodule.smul_mem _ (altSgn k K.1ᶜ) (hg _)
  have hcyc' : ∀ (m : ℕ) (hm : n - r = m + 1),
      koszulDel k n m (fun I => g' ⟨I.1, I.2.trans hm.symm⟩) = 0 := fun m hm => by
    have h1 := hodgeDual_codel k hr g
    rw [hcycle, map_zero] at h1
    funext K
    have hK := congrFun h1 ⟨K.1, by rw [K.2]; omega⟩
    exact hK.symm
  obtain ⟨hf'zero, hf'pos⟩ :=
    koszulDel_exact_homog k n (n - r) d (by omega) g' hg' hcyc'
  refine ⟨fun hr0 => ?_, fun r' hrr' => ⟨fun hd0 => ?_, fun hdpos => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · exact (hodgeDual k hr.le).injective ((hf'zero hd0).trans (map_zero _).symm)
    · obtain ⟨f', _, hf'eq⟩ := hf'pos hdpos
      have hf'0 : f' = 0 := funext fun I => by
        have h1 := (Finset.card_le_univ I.1).trans_eq (Fintype.card_fin n)
        have h2 := I.2; omega
      rw [hf'0, map_zero] at hf'eq
      exact (hodgeDual k hr.le).injective (hf'eq.symm.trans (map_zero _).symm)
  · exact (hodgeDual k hr.le).injective ((hf'zero hd0).trans (map_zero _).symm)
  · obtain ⟨f', hf'hom, hf'eq⟩ := hf'pos hdpos
    subst hrr'
    have hr' : r' + 1 ≤ n := Nat.le_of_lt hr
    let f : ExtIdx n r' → Poly k n := (hodgeDual k (Nat.le_of_succ_le hr')).symm
      (fun K => f' ⟨K.1, by rw [K.2]; omega⟩)
    refine ⟨f, fun J => Submodule.smul_mem _ (altSgn k J.1) (hf'hom _), ?_⟩
    funext I
    have h1 := congrFun (hodgeDual_codel k hr' f) ⟨I.1ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin, I.2]⟩
    have hinv : (fun K : ExtIdx n (n - (r' + 1) + 1) =>
        hodgeDual k (Nat.le_of_succ_le hr') f ⟨K.1, by rw [K.2]; omega⟩) =
        fun K => f' ⟨K.1, by rw [K.2]⟩ := funext fun K =>
      congrFun ((hodgeDual k (Nat.le_of_succ_le hr')).apply_symm_apply
        (fun L : ExtIdx n (n - r') => f' ⟨L.1, by rw [L.2]; omega⟩)) ⟨K.1, by rw [K.2]; omega⟩
    have h2 : koszulDel k n (n - (r' + 1)) (fun K => f' ⟨K.1, by rw [K.2]⟩)
        ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]⟩ =
        g' ⟨I.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, I.2]⟩ := by
      rw [← hf'eq]
    rw [hinv, h2] at h1
    change altSgn k I.1ᶜᶜ • koszulCodel k n r' f ⟨I.1ᶜᶜ, _⟩ = altSgn k I.1ᶜᶜ • g ⟨I.1ᶜᶜ, _⟩ at h1
    have h3 := congrArg (altSgn k I.1 • ·) h1
    have hcc : I.1ᶜᶜ.card = r' + 1 := by rw [compl_compl]; exact I.2
    have hsubG : (⟨I.1ᶜᶜ, hcc⟩ : ExtIdx n (r' + 1)) = ⟨I.1, I.2⟩ :=
      Subtype.ext (compl_compl I.1)
    have hsubI : (⟨I.1ᶜᶜ, hcc⟩ : ExtIdx n (r' + 1)) = I :=
      Subtype.ext (compl_compl I.1)
    simpa only [hsubI, hsubG, compl_compl, smul_smul, altSgn_mul_self, one_smul] using h3

/-! ### Section 3. General `ProjectiveResolution` / `Ext` helpers, exterior algebra, and
projective/dual Koszul resolutions for `A_n` -/

/-- Construct a `ProjectiveResolution M` in `ModuleCat.{u} R` from an explicit exact projective
`ℕ`-chain complex and surjective augmentation `π₀ : C.X 0 ⟶ M` with `ker π₀ = im (C.d 1 0)`. -/
private def mkModProjRes {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (hproj : ∀ r : ℕ, Projective (C.X r))
    (hex : ∀ (r : ℕ) (x : C.X (r + 1)), C.d (r + 1) r x = 0 →
      ∃ y : C.X (r + 2), C.d (r + 2) (r + 1) y = x)
    (π₀ : C.X 0 ⟶ M) (hπ₀ : C.d 1 0 ≫ π₀ = 0)
    (hsurj : Function.Surjective π₀)
    (hker : ∀ x : C.X 0, π₀ x = 0 → ∃ y : C.X 1, C.d 1 0 y = x) :
    ProjectiveResolution M where
  complex := C
  projective := hproj
  π := (ChainComplex.toSingle₀Equiv C M).symm ⟨π₀, hπ₀⟩
  quasiIso := ⟨fun r => by
    cases r with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · have hsc : (ShortComplex.mk (C.d 1 0) π₀ hπ₀).Exact ∧ Epi π₀ :=
            ⟨(ShortComplex.moduleCat_exact_iff _).mpr hker,
             (ModuleCat.epi_iff_surjective π₀).mpr hsurj⟩
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).mpr hsc
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
            (HomologicalComplex.singleObjXSelf (.down ℕ) 0 M).symm (by simp; rfl) (by simp; rfl)
        · exact C.shape 0 0 (by simp)
        · rfl
        · rfl
    | succ r =>
        rw [quasiIsoAt_iff_exactAt' _ (r + 1)
          (ChainComplex.exactAt_succ_single_obj _ _)]
        rw [HomologicalComplex.exactAt_iff' C (r + 2) (r + 1) r (by simp) (by simp)]
        rw [ShortComplex.moduleCat_exact_iff]
        exact hex r⟩

private lemma eqToHom_sandwich {C : Type*} [Category C] {A B X Y : C}
    (hA : X = A) (hA' : X = A) (f : A ⟶ B) (hB' : Y = B) (hB : Y = B) :
    eqToHom hA.symm ≫ (eqToHom hA' ≫ f ≫ eqToHom hB'.symm) ≫ eqToHom hB = f := by
  subst hA; subst hB; simp

private lemma sum_comm₃ {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

private lemma sum_flip₃ {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

private lemma isZero_cochainComplex_of_pos {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) {q : ℤ} (hq : 0 < q) :
    IsZero (P.cochainComplex.X q) :=
  CochainComplex.isZero_of_isStrictlyLE P.cochainComplex 0 q hq

private lemma extMk_zero_eq_zero {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (f : P.complex.X 0 ⟶ N) (hf : P.complex.d 1 0 ≫ f = 0)
    (h : P.extMk f 1 rfl hf = 0) : f = 0 := by
  have h1 := (congrArg P.extEquivCohomologyClass h).trans (P.extEquivCohomologyClass_zero M 0)
  rw [ProjectiveResolution.extEquivCohomologyClass_extMk,
    CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by omega)] at h1
  obtain ⟨ψ, hψ⟩ := h1
  rw [(isZero_cochainComplex_of_pos P (by omega : (0 : ℤ) < 1)).eq_of_src ψ 0,
    comp_zero] at hψ
  exact (cancel_epi (P.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom).mp
    (by simpa using hψ.symm)

/-- Yoneda product `Ext.comp` computed via a chain-map lift between projective resolutions. -/
private lemma extMk_comp_extMk {R : Type u} [Ring R]
    {X Y Z : ModuleCat.{u} R}
    (R₁ : ProjectiveResolution X) (R₂ : ProjectiveResolution Y)
    (a b : ℕ)
    (f : R₁.complex.X a ⟶ Y) (hf : R₁.complex.d (a + 1) a ≫ f = 0)
    (g : R₂.complex.X b ⟶ Z) (hg : R₂.complex.d (b + 1) b ≫ g = 0)
    (φ : ∀ t : ℕ, R₁.complex.X (t + a) ⟶ R₂.complex.X t)
    (hφ₀ : eqToHom (congrArg R₁.complex.X (zero_add a).symm) ≫ φ 0 ≫
      (ChainComplex.toSingle₀Equiv R₂.complex Y R₂.π).1 = f)
    (hφd : ∀ t : ℕ, R₁.complex.d (t + 1 + a) (t + a) ≫ φ t =
      (a : ℤ).negOnePow • (φ (t + 1) ≫ R₂.complex.d (t + 1) t)) :
    (R₁.extMk f (a + 1) rfl hf).comp (R₂.extMk g (b + 1) rfl hg) rfl =
      R₁.extMk (eqToHom (congrArg R₁.complex.X (add_comm a b)) ≫ φ b ≫ g) (a + b + 1) rfl (by
        have h1 : R₁.complex.d (b + 1 + a) (b + a) ≫ φ b ≫ g = 0 := by
          rw [← Category.assoc, hφd b, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
            hg, comp_zero, smul_zero]
        have hd : ∀ (u1 u2 v1 v2 : ℕ) (h1' : u1 = u2) (h2' : v1 = v2),
            R₁.complex.d u1 v1 ≫ eqToHom (congrArg R₁.complex.X h2') =
              eqToHom (congrArg R₁.complex.X h1') ≫ R₁.complex.d u2 v2 := by
          rintro _ _ _ _ rfl rfl; simp
        rw [← Category.assoc, hd (a + b + 1) (b + 1 + a) (a + b) (b + a) (by omega) (add_comm a b),
          Category.assoc, h1, comp_zero]) := by
  have := HasDerivedCategory.standard (ModuleCat.{u} R)
  let Φf : ∀ p : ℤ, R₁.cochainComplex.X p ⟶ (R₂.cochainComplex⟦(a : ℤ)⟧).X p := fun p =>
    if hp : p + (a : ℤ) ≤ 0 then
      let t : ℕ := (-(p + (a : ℤ))).toNat
      (R₁.cochainComplexXIso p (t + a) (by omega)).hom ≫ φ t ≫
        (R₂.cochainComplexXIso (p + (a : ℤ)) t (by omega)).inv
    else 0
  have hΦf : ∀ (t : ℕ) (p : ℤ) (hp : p = -((t + a : ℕ) : ℤ)),
      Φf p = (R₁.cochainComplexXIso p (t + a) (by omega)).hom ≫ φ t ≫
        (R₂.cochainComplexXIso (p + (a : ℤ)) t (by omega)).inv := fun t p hp => by
    have hle : p + (a : ℤ) ≤ 0 := by omega
    have ht : (-(p + (a : ℤ))).toNat = t := by omega
    dsimp only [Φf]; rw [dif_pos hle]
    have haux : ∀ (t' : ℕ) (ht' : t' = t),
        (R₁.cochainComplexXIso p (t' + a) (by omega)).hom ≫ φ t' ≫
          (R₂.cochainComplexXIso (p + (a : ℤ)) t' (by omega)).inv =
        (R₁.cochainComplexXIso p (t + a) (by omega)).hom ≫ φ t ≫
          (R₂.cochainComplexXIso (p + (a : ℤ)) t (by omega)).inv := by rintro _ rfl; rfl
    exact haux _ ht
  let Φ : R₁.cochainComplex ⟶ R₂.cochainComplex⟦(a : ℤ)⟧ :=
    { f := Φf
      comm' := fun p q hpq => by
        change p + 1 = q at hpq
        by_cases hq : q + (a : ℤ) ≤ 0
        · set t : ℕ := (-(q + (a : ℤ))).toNat
          rw [hΦf (t + 1) p (by omega), hΦf t q (by omega)]
          symm
          change R₁.cochainComplex.d p q ≫ _ =
            _ ≫ ((a : ℤ).negOnePow • R₂.cochainComplex.d (p + (a : ℤ)) (q + (a : ℤ)))
          rw [R₁.cochainComplex_d p q (t + 1 + a) (t + a) (by omega) (by omega),
            R₂.cochainComplex_d (p + (a : ℤ)) (q + (a : ℤ)) (t + 1) t (by omega) (by omega)]
          simp only [Units.smul_def, Preadditive.comp_zsmul, Category.assoc,
            Iso.inv_hom_id_assoc]
          have h1 := hφd t
          rw [Units.smul_def] at h1
          rw [← Preadditive.zsmul_comp, ← Category.assoc (R₁.complex.d _ _), h1]
          simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
        · exact (isZero_cochainComplex_of_pos R₂ (by omega : 0 < q + (a : ℤ))).eq_of_tgt _ _ }
  let fg : R₁.complex.X (a + b) ⟶ Z :=
    eqToHom (congrArg R₁.complex.X (add_comm a b)) ≫ φ b ≫ g
  have hfg : R₁.complex.d (a + b + 1) (a + b) ≫ fg = 0 := by
    have h1 : R₁.complex.d (b + 1 + a) (b + a) ≫ φ b ≫ g = 0 := by
      rw [← Category.assoc, hφd b, Units.smul_def, Preadditive.zsmul_comp, Category.assoc,
        hg, comp_zero, smul_zero]
    have hd : ∀ (u1 u2 v1 v2 : ℕ) (h1' : u1 = u2) (h2' : v1 = v2),
        R₁.complex.d u1 v1 ≫ eqToHom (congrArg R₁.complex.X h2') =
          eqToHom (congrArg R₁.complex.X h1') ≫ R₁.complex.d u2 v2 := by
      rintro _ _ _ _ rfl rfl; simp
    dsimp [fg]; rw [← Category.assoc, hd (a + b + 1) (b + 1 + a) (a + b) (b + a) (by omega) (add_comm a b),
      Category.assoc, h1, comp_zero]
  let cf := CochainComplex.HomComplex.Cocycle.toSingleMk
    ((R₁.cochainComplexXIso (-(a : ℤ)) a rfl).hom ≫ f) (neg_add_cancel (a : ℤ))
    (-((a + 1 : ℕ) : ℤ)) (by push_cast; omega)
    (by rw [R₁.cochainComplex_d _ _ (a + 1) a rfl rfl]; simp [Category.assoc, hf])
  let cg := CochainComplex.HomComplex.Cocycle.toSingleMk
    ((R₂.cochainComplexXIso (-(b : ℤ)) b rfl).hom ≫ g) (neg_add_cancel (b : ℤ))
    (-((b + 1 : ℕ) : ℤ)) (by push_cast; omega)
    (by rw [R₂.cochainComplex_d _ _ (b + 1) b rfl rfl]; simp [Category.assoc, hg])
  let cfg := CochainComplex.HomComplex.Cocycle.toSingleMk
    ((R₁.cochainComplexXIso (-((a + b : ℕ) : ℤ)) (a + b) rfl).hom ≫ fg)
    (neg_add_cancel ((a + b : ℕ) : ℤ)) (-((a + b + 1 : ℕ) : ℤ)) (by push_cast; omega)
    (by rw [R₁.cochainComplex_d _ _ (a + b + 1) (a + b) rfl rfl]; simp [Category.assoc, hfg])
  have hΦπ : Φ ≫ R₂.π'⟦(a : ℤ)⟧' = CochainComplex.HomComplex.Cocycle.equivHomShift.symm cf := by
    refine HomologicalComplex.hom_ext _ _ fun p => ?_
    by_cases hp : p + (a : ℤ) = 0
    · have hpa : p = -(a : ℤ) := by omega
      subst hpa
      change Φf (-(a : ℤ)) ≫ R₂.π'.f (-(a : ℤ) + (a : ℤ)) =
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cf).f (-(a : ℤ))
      rw [hΦf 0 (-(a : ℤ)) (by simp)]
      have hπ0 : ∀ (z : ℤ) (hz : z = 0),
          (R₂.cochainComplexXIso z 0 (by omega)).inv ≫ R₂.π'.f z =
            (ChainComplex.toSingle₀Equiv R₂.complex Y R₂.π).1 ≫
              (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv ≫
              (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y).XIsoOfEq hz.symm).hom := by
        rintro _ rfl
        dsimp only [ProjectiveResolution.π', ProjectiveResolution.cochainComplexXIso,
          ChainComplex.toSingle₀Equiv, Equiv.coe_fn_mk]
        have h0eq : ComplexShape.embeddingDownNat.f 0 = (0 : ℤ) := by simp
        have hmap := HomologicalComplex.extendMap_f R₂.π ComplexShape.embeddingDownNat h0eq
        have h1 : (HomologicalComplex.extendXIso R₂.complex ComplexShape.embeddingDownNat h0eq).inv ≫
            (HomologicalComplex.extendMap R₂.π ComplexShape.embeddingDownNat).f 0 =
            R₂.π.f 0 ≫
              (HomologicalComplex.extendXIso ((ChainComplex.single₀ (ModuleCat.{u} R)).obj Y)
                ComplexShape.embeddingDownNat h0eq).inv := by
          rw [hmap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        refine (Category.assoc
          (HomologicalComplex.extendXIso R₂.complex ComplexShape.embeddingDownNat h0eq).inv
          ((HomologicalComplex.extendMap R₂.π ComplexShape.embeddingDownNat).f 0)
          ((HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat Y 0 0
            (by simp)).hom.f 0)).symm.trans ?_
        refine (congrArg (· ≫ (HomologicalComplex.extendSingleIso
          ComplexShape.embeddingDownNat Y 0 0 (by simp)).hom.f 0) h1).trans ?_
        rw [Category.assoc]
        congr 1
        rw [HomologicalComplex.extendSingleIso_hom_f]
        change (((HomologicalComplex.single (ModuleCat.{u} R) (.down ℕ) 0).obj Y).extendXIso
            ComplexShape.embeddingDownNat h0eq).inv ≫
          (((HomologicalComplex.single (ModuleCat.{u} R) (.down ℕ) 0).obj Y).extendXIso
            ComplexShape.embeddingDownNat h0eq).hom ≫
          (HomologicalComplex.singleObjXSelf (.down ℕ) 0 Y).hom ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv = _
        rw [Iso.inv_hom_id_assoc, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      have hx0_gen : ∀ (u v : ℕ) (huv : u = v) (hu : (-(a : ℤ)) + (u : ℤ) = 0)
          (hv : (-(a : ℤ)) + (v : ℤ) = 0),
          (R₁.cochainComplexXIso (-(a : ℤ)) v (by omega)).hom =
            (R₁.cochainComplexXIso (-(a : ℤ)) u (by omega)).hom ≫
              eqToHom (congrArg R₁.complex.X huv) := by
        rintro u _ rfl _ _; simp
      have hx0 := hx0_gen a (0 + a) (zero_add a).symm (by omega) (by omega)
      have hassoc1 :
          ((R₁.cochainComplexXIso (-(a : ℤ)) (0 + a) (by omega)).hom ≫
            φ 0 ≫ (R₂.cochainComplexXIso (-(a : ℤ) + (a : ℤ)) 0 (by omega)).inv) ≫
            R₂.π'.f (-(a : ℤ) + (a : ℤ)) =
          (R₁.cochainComplexXIso (-(a : ℤ)) (0 + a) (by omega)).hom ≫
            φ 0 ≫ ((R₂.cochainComplexXIso (-(a : ℤ) + (a : ℤ)) 0 (by omega)).inv ≫
              R₂.π'.f (-(a : ℤ) + (a : ℤ))) := by
        simp only [Category.assoc]
      refine hassoc1.trans ?_
      rw [hπ0 (-(a : ℤ) + (a : ℤ)) (by omega), hx0]
      have hassoc2 :
          ((R₁.cochainComplexXIso (-(a : ℤ)) a (by omega)).hom ≫
            eqToHom (congrArg R₁.complex.X (zero_add a).symm)) ≫
            φ 0 ≫ ((ChainComplex.toSingle₀Equiv R₂.complex Y R₂.π).1 ≫
              (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv ≫
              (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y).XIsoOfEq
                (by omega : 0 = -(a : ℤ) + (a : ℤ))).hom) =
          (R₁.cochainComplexXIso (-(a : ℤ)) a (by omega)).hom ≫
            (eqToHom (congrArg R₁.complex.X (zero_add a).symm) ≫ φ 0 ≫
              (ChainComplex.toSingle₀Equiv R₂.complex Y R₂.π).1) ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv ≫
            (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Y).XIsoOfEq
              (by omega : 0 = -(a : ℤ) + (a : ℤ))).hom := by
        simp only [Category.assoc]
      refine hassoc2.trans ?_
      rw [hφ₀]
      simp only [cf, CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
        CochainComplex.HomComplex.Cocycle.homOf_f,
        CochainComplex.HomComplex.Cocycle.rightShift_coe]
      rw [CochainComplex.HomComplex.Cochain.rightShift_v _ (a : ℤ) (0 : ℤ) (zero_add _)
        (-(a : ℤ)) (-(a : ℤ)) (add_zero _) (0 : ℤ) (by omega : -(a : ℤ) + (a : ℤ) = 0),
        CochainComplex.HomComplex.Cocycle.toSingleMk_coe,
        CochainComplex.HomComplex.Cochain.toSingleMk_v]
      simp [HomologicalComplex.XIsoOfEq]
      have hass : ∀ {A1 A2 A3 A4 A5 : ModuleCat.{u} R}
          (f1 : A1 ⟶ A2) (f2 : A2 ⟶ A3) (f3 : A3 ⟶ A4) (f4 : A4 ⟶ A5),
          f1 ≫ f2 ≫ f3 ≫ f4 = (f1 ≫ f2 ≫ f3) ≫ f4 := by
        intros; simp only [Category.assoc]
      exact hass _ _ _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y (p + (a : ℤ)) hp).eq_of_tgt _ _
  have hΦcg : ShiftedHom.comp Φ (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cg)
      (show (b : ℤ) + (a : ℤ) = ((a + b : ℕ) : ℤ) by omega) =
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm cfg := by
    refine HomologicalComplex.hom_ext _ _ fun p => ?_
    by_cases hp : p + ((a + b : ℕ) : ℤ) = 0
    · have hpab : p = -((a + b : ℕ) : ℤ) := by omega
      subst hpab
      change Φf (-((a + b : ℕ) : ℤ)) ≫
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cg).f (-((a + b : ℕ) : ℤ) + (a : ℤ)) ≫
        ((CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
          (b : ℤ) (a : ℤ) ((a + b : ℕ) : ℤ) (by omega)).inv.app
            ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Z)).f (-((a + b : ℕ) : ℤ)) =
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cfg).f (-((a + b : ℕ) : ℤ))
      rw [hΦf b (-((a + b : ℕ) : ℤ)) (by omega)]
      have hcg_f : ∀ (q : ℤ) (hq : q = -(b : ℤ)),
          (R₂.cochainComplexXIso q b (by omega)).inv ≫
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cg).f q =
            g ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z).inv ≫
              (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj Z).XIsoOfEq
                (show 0 = q + (b : ℤ) by omega)).hom := by
        rintro _ rfl
        simp only [cg, CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
          CochainComplex.HomComplex.Cocycle.homOf_f,
          CochainComplex.HomComplex.Cocycle.rightShift_coe]
        rw [CochainComplex.HomComplex.Cochain.rightShift_v _ (b : ℤ) (0 : ℤ) (zero_add _)
          (-(b : ℤ)) (-(b : ℤ)) (add_zero _) (0 : ℤ) (by omega : -(b : ℤ) + (b : ℤ) = 0),
          CochainComplex.HomComplex.Cocycle.toSingleMk_coe,
          CochainComplex.HomComplex.Cochain.toSingleMk_v]
        simp [HomologicalComplex.XIsoOfEq]
        have hcanc : ∀ {A1 A2 A3 A4 A5 : ModuleCat.{u} R}
            (e : A1 ≅ A2) (f1 : A2 ⟶ A3) (f2 : A3 ⟶ A4) (f3 : A4 ⟶ A5),
            e.inv ≫ (e.hom ≫ f1 ≫ f2) ≫ f3 = f1 ≫ f2 ≫ f3 := by
          intros; simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact hcanc (R₂.cochainComplexXIso (-(b : ℤ)) b (by omega)) g _ _
      have hxiso_gen : ∀ (u v : ℕ) (huv : u = v) (hu : -((a + b : ℕ) : ℤ) + (u : ℤ) = 0)
          (hv : -((a + b : ℕ) : ℤ) + (v : ℤ) = 0),
          (R₁.cochainComplexXIso (-((a + b : ℕ) : ℤ)) v (by omega)).hom =
            (R₁.cochainComplexXIso (-((a + b : ℕ) : ℤ)) u (by omega)).hom ≫
              eqToHom (congrArg R₁.complex.X huv) := by
        rintro u _ rfl _ _; simp
      have hxiso := hxiso_gen (a + b) (b + a) (add_comm a b) (by omega) (by omega)
      have hass5 : ∀ {A1 A2 A3 A4 A5 A6 : ModuleCat.{u} R}
          (f1 : A1 ⟶ A2) (f2 : A2 ⟶ A3) (f3 : A3 ⟶ A4) (f4 : A4 ⟶ A5) (f5 : A5 ⟶ A6),
          (f1 ≫ f2 ≫ f3) ≫ f4 ≫ f5 = f1 ≫ f2 ≫ (f3 ≫ f4) ≫ f5 := by
        intros; simp only [Category.assoc]
      refine (hass5 _ _ _ _ _).trans ?_
      refine (congrArg (fun u =>
        (R₁.cochainComplexXIso (-((a + b : ℕ) : ℤ)) (b + a) (by omega)).hom ≫ φ b ≫ u ≫ _)
        (hcg_f (-((a + b : ℕ) : ℤ) + (a : ℤ)) (by omega))).trans ?_
      simp only [cfg, CochainComplex.HomComplex.Cocycle.equivHomShift_symm_apply,
        CochainComplex.HomComplex.Cocycle.homOf_f,
        CochainComplex.HomComplex.Cocycle.rightShift_coe]
      rw [CochainComplex.HomComplex.Cochain.rightShift_v _ ((a + b : ℕ) : ℤ) (0 : ℤ) (zero_add _)
        (-((a + b : ℕ) : ℤ)) (-((a + b : ℕ) : ℤ)) (add_zero _) (0 : ℤ)
        (by omega : -((a + b : ℕ) : ℤ) + ((a + b : ℕ) : ℤ) = 0),
        CochainComplex.HomComplex.Cocycle.toSingleMk_coe,
        CochainComplex.HomComplex.Cochain.toSingleMk_v]
      rw [CochainComplex.shiftFunctorAdd'_inv_app_f']
      simp [fg, HomologicalComplex.XIsoOfEq]
      have hfin_eq : ∀ {A1 A2 A3 A4 A5 A6 A7 A8 : ModuleCat.{u} R}
          (u1 : A1 ⟶ A3) (u1' : A1 ⟶ A2) (u2 : A2 ⟶ A3) (hu : u1 = u1' ≫ u2)
          (f1 : A3 ⟶ A4) (f2 : A4 ⟶ A5) (f3 : A5 ⟶ A6)
          (h67 : A6 = A7) (h78 : A7 = A8),
          u1 ≫ f1 ≫ f2 ≫ (f3 ≫ eqToHom h67) ≫ eqToHom h78 =
            (u1' ≫ u2 ≫ f1 ≫ f2 ≫ f3) ≫ eqToHom (h67.trans h78) := by
        rintro _ _ _ _ _ _ _ _ _ u1' u2 rfl f1 f2 f3 rfl rfl
        simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      exact hfin_eq _ _ _ hxiso (φ b) g _ _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Z
        (p + ((a + b : ℕ) : ℤ)) hp).eq_of_tgt _ _
  ext
  simp only [Ext.comp_hom, ProjectiveResolution.extMk_hom]
  let uX := ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).hom.app X ≫
      inv (DerivedCategory.Q.map R₁.π'))
  let vY := ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).inv.app Y)
  let uY := ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).hom.app Y ≫
      inv (DerivedCategory.Q.map R₂.π'))
  let vZ := ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).inv.app Z)
  change (uX.comp ((ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cf)
      DerivedCategory.Q).comp vY (zero_add _)) (add_zero _)).comp
    (uY.comp ((ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cg)
      DerivedCategory.Q).comp vZ (zero_add _)) (add_zero _))
    (show (b : ℤ) + (a : ℤ) = ((a + b : ℕ) : ℤ) by omega) =
    uX.comp ((ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm cfg)
      DerivedCategory.Q).comp vZ (zero_add _)) (add_zero _)
  rw [← hΦπ, ← ShiftedHom.comp_mk₀ Φ 0 rfl R₂.π', ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ← hΦcg, ShiftedHom.map_comp]
  have hvYuY : (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map R₂.π')).comp
      (vY.comp uY (zero_add 0)) (zero_add 0) = ShiftedHom.mk₀ 0 rfl (𝟙 _) := by
    dsimp [vY, uY]
    rw [ShiftedHom.mk₀_comp_mk₀, Iso.inv_hom_id_app_assoc, ShiftedHom.mk₀_comp_mk₀,
      IsIso.hom_inv_id]
  rw [ShiftedHom.comp_assoc uX _ _ (add_zero _)
    (show (b : ℤ) + (a : ℤ) = ((a + b : ℕ) : ℤ) by omega)
    (show (b : ℤ) + (a : ℤ) + 0 = ((a + b : ℕ) : ℤ) by omega)]
  congr 1
  have hba : (b : ℤ) + (a : ℤ) = ((a + b : ℕ) : ℤ) := by omega
  have hba0 : (b : ℤ) + 0 = (b : ℤ) := add_zero _
  rw [ShiftedHom.comp_assoc _ vY _ (zero_add (a : ℤ)) hba0 hba,
    ← ShiftedHom.comp_assoc vY uY _ (zero_add 0) hba0 hba0,
    ShiftedHom.comp_assoc (ShiftedHom.map Φ DerivedCategory.Q) _ _ (zero_add (a : ℤ)) hba0 hba,
    ← ShiftedHom.comp_assoc (ShiftedHom.mk₀ 0 rfl (DerivedCategory.Q.map R₂.π'))
      (vY.comp uY (zero_add 0)) _ (zero_add 0) (add_zero (b : ℤ)) hba0,
    hvYuY, ShiftedHom.mk₀_id_comp,
    ← ShiftedHom.comp_assoc (ShiftedHom.map Φ DerivedCategory.Q) _ vZ hba
      (zero_add (b : ℤ)) (by omega : (0 : ℤ) + (b : ℤ) + (a : ℤ) = ((a + b : ℕ) : ℤ))]

/-- Bounded projective dimension from a projective resolution vanishing above degree `d`. -/
private lemma hasProjDimLE_of_res {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (d : ℕ) (hz : ∀ q : ℕ, d < q → IsZero (P.complex.X q)) :
    HasProjectiveDimensionLE M d :=
  HasProjectiveDimensionLT.mk fun q hq Y α => by
    obtain ⟨f, _, rfl⟩ := P.extMk_surjective α (q + 1) rfl
    have hf0 : f = 0 := (hz q (by omega)).eq_of_src f 0
    subst hf0
    exact P.extMk_zero (q + 1) rfl

/-- `HasGrade R M g` plus `HasProjectiveDimensionLE M g` implies `IsPerfectModule R M g`. -/
private lemma perfect_of_grade_le {R : Type u} [Ring R] {M : ModuleCat.{u} R} {g : ℕ}
    (hgr : HasGrade R M g) (hle : HasProjectiveDimensionLE M g) :
    IsPerfectModule R M g := by
  refine ⟨hgr, le_antisymm ((projectiveDimension_le_iff M g).mpr hle) ?_⟩
  refine (projectiveDimension_ge_iff M g).mpr fun hlt => ?_
  exact @false_of_nontrivial_of_subsingleton _ hgr.2
    (HasProjectiveDimensionLT.subsingleton M g g le_rfl (ModuleCat.of R R))

/-- Uniqueness of grade. -/
private lemma hasGrade_unique {R : Type u} [Ring R] {M : ModuleCat.{u} R} {g₁ g₂ : ℕ}
    (h₁ : HasGrade R M g₁) (h₂ : HasGrade R M g₂) : g₁ = g₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact @false_of_nontrivial_of_subsingleton _ (h₁.2) (h₂.1 g₁ h)
  · exact @false_of_nontrivial_of_subsingleton _ (h₂.2) (h₁.1 g₂ h)

/-- Coordinate projection and inclusion for a finite product of `R`-modules. -/
private def piProj {R : Type u} [Ring R] {ι : Type} (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    ModuleCat.of R (∀ j, M j) ⟶ ModuleCat.of R (M i) :=
  ModuleCat.ofHom (LinearMap.proj (R := R) (φ := M) i)

private def piIncl {R : Type u} [Ring R] {ι : Type} [DecidableEq ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    ModuleCat.of R (M i) ⟶ ModuleCat.of R (∀ j, M j) :=
  ModuleCat.ofHom (LinearMap.single R M i)

private lemma piIncl_comp_piProj_self {R : Type u} [Ring R] {ι : Type} [DecidableEq ι]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    piIncl (R := R) M i ≫ piProj (R := R) M i = 𝟙 (ModuleCat.of R (M i)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun x => Pi.single_eq_same i x

private lemma piIncl_comp_piProj_ne {R : Type u} [Ring R] {ι : Type} [DecidableEq ι]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {i j : ι} (h : i ≠ j) :
    piIncl (R := R) M i ≫ piProj (R := R) M j = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun x => Pi.single_eq_of_ne (Ne.symm h) x

private lemma projective_of_split {R : Type u} [Ring R] {X P : ModuleCat.{u} R}
    [Projective P] (ι : X ⟶ P) (π : P ⟶ X) (h : ι ≫ π = 𝟙 X) : Projective X :=
  ⟨fun f e _ => ⟨ι ≫ Projective.factorThru (π ≫ f) e,
    by rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, h, Category.id_comp]⟩⟩

private lemma sum_piProj_comp_piIncl {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (∑ i : ι, piProj (R := R) M i ≫ piIncl (R := R) M i) = 𝟙 (ModuleCat.of R (∀ j, M j)) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun f => funext fun j => ?_
  simp [piProj, piIncl]

private lemma mod_eqToHom_symm {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (h : M = N) (x : N) : (eqToHom h).hom ((eqToHom h.symm).hom x) = x := by
  cases h; rfl

private lemma mod_eqToHom_symm' {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (h : M = N) (x : M) : (eqToHom h.symm).hom ((eqToHom h).hom x) = x := by
  cases h; rfl

/-- Projectivity of a finite product of projective modules in `ModuleCat.{u} R`. -/
private lemma projective_pi {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Projective (ModuleCat.of R (M i))) :
    Projective (ModuleCat.of R (∀ i, M i)) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hlift : ∀ i, ∃ g : ModuleCat.of R (M i) ⟶ E, g ≫ e = piIncl M i ≫ f := fun i =>
    letI := hM i
    ⟨Projective.factorThru (piIncl M i ≫ f) e,
      Projective.factorThru_comp (piIncl M i ≫ f) e⟩
  choose g hg using hlift
  refine ⟨∑ i : ι, piProj M i ≫ g i, ?_⟩
  have h1 : (∑ i : ι, piProj (R := R) M i ≫ g i) ≫ e =
      (∑ i : ι, piProj (R := R) M i ≫ piIncl (R := R) M i) ≫ f := by
    simp only [Preadditive.sum_comp, Category.assoc, hg]
  rw [h1, sum_piProj_comp_piIncl, Category.id_comp]

private lemma projective_punit (R : Type u) [Ring R] :
    Projective (ModuleCat.of R PUnit.{u + 1}) :=
  ⟨fun _ _ _ => ⟨0, (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _⟩⟩

private lemma ext_zero_of_pi_left {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {Y : ModuleCat.{u} R} {q : ℕ}
    (h : ∀ i, Subsingleton (Ext.{u} (ModuleCat.of R (M i)) Y q)) :
    Subsingleton (Ext.{u} (ModuleCat.of R (∀ i, M i)) Y q) := by
  refine Subsingleton.intro fun α β => ?_
  suffices ∀ γ : Ext.{u} (ModuleCat.of R (∀ i, M i)) Y q, γ = 0 by rw [this α, this β]
  intro γ
  calc γ = (Ext.mk₀ (𝟙 _)).comp γ (zero_add q) := (Ext.mk₀_id_comp γ).symm
    _ = (Ext.mk₀ (∑ i : ι, piProj M i ≫ piIncl M i)).comp γ (zero_add q) := by
        rw [sum_piProj_comp_piIncl]
    _ = ∑ i : ι, (Ext.mk₀ (piProj M i)).comp
          ((Ext.mk₀ (piIncl M i)).comp γ (zero_add q)) (zero_add q) := by
        rw [Ext.mk₀_sum, Ext.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q)]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [(h i).elim ((Ext.mk₀ (piIncl M i)).comp γ (zero_add q)) 0, Ext.comp_zero]

private lemma ext_zero_of_pi_right {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] {X : ModuleCat.{u} R} (N : ι → Type u)
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] {q : ℕ}
    (h : ∀ j, Subsingleton (Ext.{u} X (ModuleCat.of R (N j)) q)) :
    Subsingleton (Ext.{u} X (ModuleCat.of R (∀ j, N j)) q) := by
  refine Subsingleton.intro fun α β => ?_
  suffices ∀ γ : Ext.{u} X (ModuleCat.of R (∀ j, N j)) q, γ = 0 by rw [this α, this β]
  intro γ
  calc γ = γ.comp (Ext.mk₀ (𝟙 _)) (add_zero q) := (Ext.comp_mk₀_id γ).symm
    _ = γ.comp (Ext.mk₀ (∑ j : ι, piProj N j ≫ piIncl N j)) (add_zero q) := by
        rw [sum_piProj_comp_piIncl]
    _ = ∑ j : ι, (γ.comp (Ext.mk₀ (piProj N j)) (add_zero q)).comp
          (Ext.mk₀ (piIncl N j)) (add_zero q) := by
        rw [Ext.mk₀_sum, Ext.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (add_zero q) (zero_add 0) (add_zero q)]
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [(h j).elim (γ.comp (Ext.mk₀ (piProj N j)) (add_zero q)) 0, Ext.zero_comp]

private lemma hasProjDimLE_pi {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (d : ℕ)
    (h : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (M i)) d) :
    HasProjectiveDimensionLE (ModuleCat.of R (∀ i, M i)) d :=
  HasProjectiveDimensionLT.mk fun q hq Y α =>
    (ext_zero_of_pi_left M fun i =>
      letI := h i
      HasProjectiveDimensionLT.subsingleton _ (d + 1) q hq Y).elim α 0

/-! #### 3B. Exterior wedge product and reversal in arbitrary characteristic -/

private abbrev ExtVec (k : Type u) [Field k] (n d : ℕ) : Type u :=
  ExtIdx n d → k

private lemma card_extIdx (n d : ℕ) : Fintype.card (ExtIdx n d) = n.choose d := by
  let e : ExtIdx n d ≃ (Finset.univ : Finset (Fin n)).powersetCard d :=
    { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
      invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma nonempty_extIdx {n d : ℕ} (hd : d ≤ n) : Nonempty (ExtIdx n d) := by
  refine ⟨⟨Finset.univ.filter (fun x : Fin n => x.1 < d), ?_⟩⟩
  let e : Fin d ≃ { x : Fin n // x ∈ Finset.univ.filter (fun x : Fin n => x.1 < d) } :=
    { toFun := fun i => ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩, by simp [i.2]⟩
      invFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin d)

/-- Inversion sign `(-1)^{|{(x, y) ∈ A × B : y < x}|}` for exterior multiplication. -/
private def wsgn (k : Type u) [Field k] {n : ℕ} (A B : Finset (Fin n)) : k :=
  (-1 : k) ^ ((A ×ˢ B).filter (fun p : Fin n × Fin n => p.2 < p.1)).card

private lemma wsgn_ne_zero (k : Type u) [Field k] {n : ℕ} (A B : Finset (Fin n)) :
    wsgn k A B ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private lemma wsgn_empty_left (k : Type u) [Field k] {n : ℕ} (B : Finset (Fin n)) :
    wsgn k ∅ B = 1 := by simp [wsgn]

private lemma wsgn_empty_right (k : Type u) [Field k] {n : ℕ} (A : Finset (Fin n)) :
    wsgn k A ∅ = 1 := by simp [wsgn]

private lemma inv_union_left {n : ℕ} {A₁ A₂ : Finset (Fin n)} (B : Finset (Fin n))
    (h : Disjoint A₁ A₂) :
    (((A₁ ∪ A₂) ×ˢ B).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      ((A₁ ×ˢ B).filter (fun p : Fin n × Fin n => p.2 < p.1)).card +
        ((A₂ ×ˢ B).filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
  exact Finset.disjoint_left.mp h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1

private lemma inv_union_right {n : ℕ} (A : Finset (Fin n)) {B₁ B₂ : Finset (Fin n)}
    (h : Disjoint B₁ B₂) :
    ((A ×ˢ (B₁ ∪ B₂)).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      ((A ×ˢ B₁).filter (fun p : Fin n × Fin n => p.2 < p.1)).card +
        ((A ×ˢ B₂).filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
  rw [Finset.product_union, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
  exact Finset.disjoint_left.mp h
    (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2

private lemma wsgn_assoc (k : Type u) [Field k] {n : ℕ} {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hBC : Disjoint B C) :
    wsgn k A B * wsgn k (A ∪ B) C = wsgn k A (B ∪ C) * wsgn k B C := by
  simp only [wsgn, ← pow_add, inv_union_left C hAB, inv_union_right A hBC]
  congr 1; omega

private lemma wsgn_singleton_left (k : Type u) [Field k] {n : ℕ} (a : Fin n)
    (B : Finset (Fin n)) : wsgn k {a} B = ksgn k a B := by
  simp only [wsgn, ksgn]
  congr 1
  refine Finset.card_bij (fun p _ => p.2)
    (fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hp1 with ⟨ha, hb⟩
      rw [Finset.mem_singleton.mp ha] at hp2
      exact Finset.mem_filter.mpr ⟨hb, hp2⟩)
    (fun p₁ hp₁ p₂ hp₂ h => by
      have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
      exact Prod.ext (h1.trans h2.symm) h)
    (fun b hb => ⟨(a, b), by
      rcases Finset.mem_filter.mp hb with ⟨hb1, hb2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, hb1⟩, hb2⟩, rfl⟩)

private lemma wsgn_singleton_right (k : Type u) [Field k] {n : ℕ} (A : Finset (Fin n))
    (a : Fin n) (ha : a ∉ A) :
    wsgn k A {a} = (-1 : k) ^ A.card * ksgn k a A := by
  have hgt : ((A ×ˢ ({a} : Finset (Fin n))).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      (A.filter (a < ·)).card :=
    Finset.card_bij (fun p _ => p.1)
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hp1 with ⟨hx, hy⟩
        rw [Finset.mem_singleton.mp hy] at hp2
        exact Finset.mem_filter.mpr ⟨hx, hp2⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
        have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
        exact Prod.ext h (h1.trans h2.symm))
      (fun x hx => ⟨(x, a), by
        rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx1, Finset.mem_singleton_self a⟩, hx2⟩, rfl⟩)
  have hpart : A.card = (A.filter (· < a)).card + (A.filter (a < ·)).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    congr 1; ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx => ?_, fun h => h.elim And.left And.left⟩
    have hne : x ≠ a := fun h => ha (h ▸ hx)
    exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  simp only [wsgn, ksgn, hgt, hpart, pow_add]
  rw [mul_comm ((-1 : k) ^ (A.filter (· < a)).card) ((-1 : k) ^ (A.filter (a < ·)).card),
    mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma wsgn_insert_right (k : Type u) [Field k] {n : ℕ} (A B : Finset (Fin n))
    (x : Fin n) (hxA : x ∉ A) (hxB : x ∉ B) :
    (-1 : k) ^ A.card * wsgn k A (insert x B) = wsgn k A B * ksgn k x A := by
  have heq : insert x B = ({x} : Finset (Fin n)) ∪ B := by ext y; simp
  rw [heq, wsgn, inv_union_right A (Finset.disjoint_singleton_left.mpr hxB), pow_add]
  change (-1 : k) ^ A.card * (wsgn k A {x} * wsgn k A B) = _
  rw [wsgn_singleton_right k A x hxA, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]

private lemma ksgn_union (k : Type u) [Field k] {n : ℕ} (x : Fin n) {A B : Finset (Fin n)}
    (h : Disjoint A B) :
    ksgn k x (A ∪ B) = ksgn k x A * ksgn k x B := by
  simp only [ksgn, Finset.filter_union, ← pow_add]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

private lemma wsgn_swap (k : Type u) [Field k] {n : ℕ} {A B : Finset (Fin n)}
    (h : Disjoint A B) :
    wsgn k B A = (-1 : k) ^ (A.card * B.card) * wsgn k A B := by
  have hbij : ((B ×ˢ A).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p : Fin n × Fin n => p.1 < p.2)).card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hp1 with ⟨hb, ha⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hp2⟩)
      (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun p hp => ⟨(p.2, p.1), by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_product.mp hp1 with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hp2⟩, rfl⟩)
  have hsum : A.card * B.card =
      ((A ×ˢ B).filter (fun p : Fin n × Fin n => p.2 < p.1)).card +
        ((A ×ˢ B).filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    rw [← Finset.card_product, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨hx, hy⟩ => ?_, fun h' => h'.elim And.left And.left⟩
    have hne : x ≠ y := fun heq => Finset.disjoint_left.mp h hx (heq ▸ hy)
    exact (lt_or_gt_of_ne hne).elim (fun hlt => Or.inr ⟨⟨hx, hy⟩, hlt⟩)
      (fun hgt => Or.inl ⟨⟨hx, hy⟩, hgt⟩)
  simp only [wsgn, hbij, hsum, pow_add]
  rw [mul_comm ((-1 : k) ^ _) ((-1 : k) ^ _), mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, mul_one]

/-- Exterior wedge product `ExtVec k n a → ExtVec k n b → ExtVec k n (a + b)`. -/
private def extWedge {k : Type u} [Field k] {n a b : ℕ}
    (α : ExtVec k n a) (β : ExtVec k n b) : ExtVec k n (a + b) := fun L =>
  ∑ J : ExtIdx n a, ∑ K : ExtIdx n b,
    if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then wsgn k J.1 K.1 * α J * β K else 0

private def extUnit (k : Type u) [Field k] (n : ℕ) : ExtVec k n 0 := fun _ => 1

private def extBasis (k : Type u) [Field k] {n d : ℕ} (I : ExtIdx n d) : ExtVec k n d :=
  fun I' => if I' = I then 1 else 0

private def extSingle (k : Type u) [Field k] {n : ℕ} (a : Fin n) : ExtVec k n 1 :=
  extBasis k ⟨{a}, Finset.card_singleton a⟩

private def extCast {k : Type u} [Field k] {n d₁ d₂ : ℕ} (h : d₁ = d₂)
    (α : ExtVec k n d₁) : ExtVec k n d₂ :=
  fun I => α ⟨I.1, I.2.trans h.symm⟩

private lemma extWedge_add_left {k : Type u} [Field k] {n a b : ℕ}
    (α₁ α₂ : ExtVec k n a) (β : ExtVec k n b) :
    extWedge (α₁ + α₂) β = extWedge α₁ β + extWedge α₂ β := by
  funext L; simp only [extWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

private lemma extWedge_add_right {k : Type u} [Field k] {n a b : ℕ}
    (α : ExtVec k n a) (β₁ β₂ : ExtVec k n b) :
    extWedge α (β₁ + β₂) = extWedge α β₁ + extWedge α β₂ := by
  funext L; simp only [extWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

private lemma extWedge_zero_left {k : Type u} [Field k] {n a b : ℕ} (β : ExtVec k n b) :
    extWedge (0 : ExtVec k n a) β = 0 := by funext L; simp [extWedge]

private lemma extWedge_zero_right {k : Type u} [Field k] {n a b : ℕ} (α : ExtVec k n a) :
    extWedge α (0 : ExtVec k n b) = 0 := by funext L; simp [extWedge]

private lemma extWedge_smul_left {k : Type u} [Field k] {n a b : ℕ}
    (c : k) (α : ExtVec k n a) (β : ExtVec k n b) :
    extWedge (c • α) β = c • extWedge α β := by
  funext L; simp only [extWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

private lemma extWedge_smul_right {k : Type u} [Field k] {n a b : ℕ}
    (c : k) (α : ExtVec k n a) (β : ExtVec k n b) :
    extWedge α (c • β) = c • extWedge α β := by
  funext L; simp only [extWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> ring

private lemma extWedge_unit_left {k : Type u} [Field k] {n b : ℕ} (β : ExtVec k n b) :
    extWedge (extUnit k n) β = extCast (zero_add b).symm β := by
  funext L; dsimp [extWedge, extUnit, extCast]
  rw [Finset.sum_eq_single ⟨∅, Finset.card_empty⟩,
    Finset.sum_eq_single ⟨L.1, L.2.trans (zero_add b)⟩]
  · simp [wsgn_empty_left]
  · intro K _ hK; refine if_neg fun h => hK (Subtype.ext ?_)
    change K.1 = L.1; rw [← h.2, Finset.empty_union]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro J _ hJ; exact absurd (Subtype.ext (Finset.card_eq_zero.mp J.2)) hJ
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma extWedge_unit_right {k : Type u} [Field k] {n a : ℕ} (α : ExtVec k n a) :
    extWedge α (extUnit k n) = extCast rfl α := by
  funext L; dsimp [extWedge, extUnit, extCast]
  refine (Finset.sum_eq_single ⟨L.1, L.2⟩ ?_ ?_).trans ?_
  · intro I _ hI; refine Finset.sum_eq_zero fun J _ => ?_
    exact if_neg fun h => hI (Subtype.ext (by
      change I.1 = L.1; rw [← h.2, Finset.card_eq_zero.mp J.2, Finset.union_empty]))
  · intro h; exact absurd (Finset.mem_univ _) h
  · refine (Finset.sum_eq_single ⟨∅, Finset.card_empty⟩ ?_ ?_).trans ?_
    · intro J _ hJ; exact absurd (Subtype.ext (Finset.card_eq_zero.mp J.2)) hJ
    · intro h; exact absurd (Finset.mem_univ _) h
    · change (if Disjoint L.1 ∅ ∧ L.1 ∪ ∅ = L.1 then wsgn k L.1 ∅ * α ⟨L.1, L.2⟩ * 1 else 0) =
        α ⟨L.1, L.2⟩
      simp [wsgn_empty_right]

private lemma extWedge_assoc {k : Type u} [Field k] {n a b c : ℕ}
    (α : ExtVec k n a) (β : ExtVec k n b) (γ : ExtVec k n c) :
    extWedge (extWedge α β) γ = extCast (add_assoc a b c).symm (extWedge α (extWedge β γ)) := by
  funext M
  let term : ExtIdx n a → ExtIdx n b → ExtIdx n c → k := fun I J K =>
    if Disjoint I.1 J.1 ∧ Disjoint I.1 K.1 ∧ Disjoint J.1 K.1 ∧ I.1 ∪ J.1 ∪ K.1 = M.1 then
      wsgn k I.1 J.1 * wsgn k (I.1 ∪ J.1) K.1 * α I * β J * γ K
    else 0
  have hL : extWedge (extWedge α β) γ M =
      ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, term I J K := by
    have hsw1 : ∀ K : ExtIdx n c,
        (∑ L : ExtIdx n (a + b), ∑ I : ExtIdx n a, ∑ J : ExtIdx n b,
          (if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
          (if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then wsgn k L.1 K.1 * γ K else 0)) =
        ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ L : ExtIdx n (a + b),
          (if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
          (if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then wsgn k L.1 K.1 * γ K else 0) := fun K => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    have hpull : (∑ L : ExtIdx n (a + b), ∑ K : ExtIdx n c,
        if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then
          ∑ I : ExtIdx n a, (∑ J : ExtIdx n b,
            if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
            (wsgn k L.1 K.1 * γ K) else 0) =
        ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, ∑ L : ExtIdx n (a + b),
          (if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
          (if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then wsgn k L.1 K.1 * γ K else 0) := by
      rw [Finset.sum_comm]
      have hstep : ∀ K : ExtIdx n c,
          (∑ L : ExtIdx n (a + b), if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then
            ∑ I : ExtIdx n a, (∑ J : ExtIdx n b,
              if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
              (wsgn k L.1 K.1 * γ K) else 0) =
          ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ L : ExtIdx n (a + b),
            (if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
            (if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then wsgn k L.1 K.1 * γ K else 0) := fun K => by
        rw [← hsw1 K]
        refine Finset.sum_congr rfl fun L _ => ?_
        by_cases hLK : Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1
        · simp only [hLK, and_self, if_true, Finset.sum_mul]
        · simp [hLK]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    have hL0 : (∑ L : ExtIdx n (a + b), ∑ K : ExtIdx n c,
        if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then
          wsgn k L.1 K.1 * (∑ I : ExtIdx n a, ∑ J : ExtIdx n b,
            if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) * γ K
        else 0) =
        ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, ∑ L : ExtIdx n (a + b),
          (if Disjoint I.1 J.1 ∧ I.1 ∪ J.1 = L.1 then wsgn k I.1 J.1 * α I * β J else 0) *
          (if Disjoint L.1 K.1 ∧ L.1 ∪ K.1 = M.1 then wsgn k L.1 K.1 * γ K else 0) := by
      rw [← hpull]
      refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun K _ => ?_
      split_ifs
      · simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      · rfl
    change (∑ L : ExtIdx n (a + b), ∑ K : ExtIdx n c, _) = _
    dsimp only [extWedge]; rw [hL0]
    refine Finset.sum_congr rfl fun I _ => ?_
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
    by_cases hIJ : Disjoint I.1 J.1
    · rw [Finset.sum_eq_single ⟨I.1 ∪ J.1, by rw [Finset.card_union_of_disjoint hIJ, I.2, J.2]⟩]
      · by_cases hK : Disjoint I.1 K.1 ∧ Disjoint J.1 K.1 ∧ I.1 ∪ J.1 ∪ K.1 = M.1
        · rcases hK with ⟨h1, h2, h3⟩
          have hu : Disjoint (I.1 ∪ J.1) K.1 := Finset.disjoint_union_left.mpr ⟨h1, h2⟩
          simp only [hIJ, h1, h2, h3, hu, and_self, if_true, term]; ring
        · dsimp only [term]
          have h1 : ¬ (Disjoint (I.1 ∪ J.1) K.1 ∧ (I.1 ∪ J.1) ∪ K.1 = M.1) := fun h =>
            hK ⟨(Finset.disjoint_union_left.mp h.1).1, (Finset.disjoint_union_left.mp h.1).2, h.2⟩
          have h2 : ¬ (Disjoint I.1 J.1 ∧ Disjoint I.1 K.1 ∧ Disjoint J.1 K.1 ∧
              I.1 ∪ J.1 ∪ K.1 = M.1) := fun h => hK h.2
          simp only [h1, h2, if_false, mul_zero]
      · intro L _ hL
        rw [if_neg (fun h => hL (Subtype.ext h.2.symm)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · dsimp only [term]
      rw [if_neg (fun h => hIJ h.1)]
      exact Finset.sum_eq_zero fun L _ => by
        rw [if_neg (fun h => hIJ h.1), zero_mul]
  have hR : extCast (add_assoc a b c).symm (extWedge α (extWedge β γ)) M =
      ∑ I : ExtIdx n a, ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, term I J K := by
    dsimp [extCast, extWedge]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp_rw [Finset.mul_sum]
    have hswR : (∑ L : ExtIdx n (b + c), if Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1 then
        ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, wsgn k I.1 L.1 * α I *
          (if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then wsgn k J.1 K.1 * β J * γ K else 0) else 0) =
        ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, ∑ L : ExtIdx n (b + c),
          if Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1 then wsgn k I.1 L.1 * α I *
            (if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then wsgn k J.1 K.1 * β J * γ K else 0)
          else 0 := by
      have hite : ∀ L : ExtIdx n (b + c),
          (if Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1 then
            ∑ J : ExtIdx n b, ∑ K : ExtIdx n c, wsgn k I.1 L.1 * α I *
              (if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then wsgn k J.1 K.1 * β J * γ K else 0)
          else 0) =
          ∑ J : ExtIdx n b, ∑ K : ExtIdx n c,
            if Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1 then wsgn k I.1 L.1 * α I *
              (if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then wsgn k J.1 K.1 * β J * γ K else 0)
            else 0 := fun L => by
        by_cases hIL : Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1
        · simp [hIL]
        · simp [hIL]
      simp_rw [hite]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => Finset.sum_comm
    rw [hswR]
    refine Finset.sum_congr rfl fun J _ => ?_
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hJK : Disjoint J.1 K.1
    · rw [Finset.sum_eq_single ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint hJK, J.2, K.2]⟩]
      · simp only [Finset.disjoint_union_right, ← Finset.union_assoc]
        by_cases hI : Disjoint I.1 J.1 ∧ Disjoint I.1 K.1 ∧ I.1 ∪ J.1 ∪ K.1 = M.1
        · rcases hI with ⟨h1, h2, h3⟩
          simp only [hJK, h1, h2, h3, and_self, if_true, term]
          have hw := wsgn_assoc k h1 hJK
          calc wsgn k I.1 (J.1 ∪ K.1) * α I * (wsgn k J.1 K.1 * β J * γ K)
              = (wsgn k I.1 (J.1 ∪ K.1) * wsgn k J.1 K.1) * α I * β J * γ K := by ring
            _ = wsgn k I.1 J.1 * wsgn k (I.1 ∪ J.1) K.1 * α I * β J * γ K := by rw [hw]
        · dsimp only [term]
          rw [if_neg (fun h => hI ⟨h.1.1, h.1.2, h.2⟩),
            if_neg (fun h => hI ⟨h.1, h.2.1, h.2.2.2⟩)]
      · intro L _ hL
        by_cases h1 : Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1
        · rw [if_pos h1, if_neg (fun hc => hL (Subtype.ext hc.2.symm)), mul_zero]
        · rw [if_neg h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · dsimp only [term]
      rw [if_neg (fun h => hJK h.2.2.1)]
      refine Finset.sum_eq_zero fun L _ => ?_
      by_cases h1 : Disjoint I.1 L.1 ∧ I.1 ∪ L.1 = M.1
      · rw [if_pos h1, if_neg (fun hc => hJK hc.1), mul_zero]
      · rw [if_neg h1]
  exact hL.trans hR.symm

private lemma extWedge_basis {k : Type u} [Field k] {n a b : ℕ}
    (J : ExtIdx n a) (K : ExtIdx n b) :
    extWedge (extBasis k J) (extBasis k K) =
      if h : Disjoint J.1 K.1 then
        wsgn k J.1 K.1 • extBasis k ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint h, J.2, K.2]⟩
      else 0 := by
  funext L; dsimp [extWedge, extBasis]
  rw [Finset.sum_eq_single J, Finset.sum_eq_single K]
  · by_cases h : Disjoint J.1 K.1
    · rw [dif_pos h]; simp only [Pi.smul_apply, smul_eq_mul, if_true, mul_one]
      by_cases hL : J.1 ∪ K.1 = L.1
      · have hsub : L = ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint h, J.2, K.2]⟩ :=
          Subtype.ext hL.symm
        rw [if_pos ⟨h, hL⟩]; change _ = _ * (if L = _ then 1 else 0); rw [if_pos hsub, mul_one]
      · have hsub : L ≠ ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint h, J.2, K.2]⟩ :=
          fun hc => hL (congrArg Subtype.val hc).symm
        rw [if_neg (fun hc => hL hc.2)]; change _ = _ * (if L = _ then 1 else 0)
        rw [if_neg hsub, mul_zero]
    · rw [dif_neg h]; simp [h]
  · intro K' _ hK'; simp [hK']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro J' _ hJ'; exact Finset.sum_eq_zero fun _ _ => by simp [hJ']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma extWedge_single_same (k : Type u) [Field k] {n : ℕ} (a : Fin n) :
    extWedge (extSingle k a) (extSingle k a) = 0 := by
  dsimp [extSingle]; rw [extWedge_basis, dif_neg (by simp)]

private lemma extWedge_single_anticomm (k : Type u) [Field k] {n : ℕ} (a b : Fin n) :
    extWedge (extSingle k a) (extSingle k b) = -extWedge (extSingle k b) (extSingle k a) := by
  by_cases hab : a = b
  · subst hab; rw [extWedge_single_same, neg_zero]
  · dsimp [extSingle]
    have hd1 : Disjoint ({a} : Finset (Fin n)) {b} := Finset.disjoint_singleton.mpr hab
    have hd2 : Disjoint ({b} : Finset (Fin n)) {a} := hd1.symm
    rw [extWedge_basis, extWedge_basis, dif_pos hd1, dif_pos hd2]
    have hsw := wsgn_swap k hd2
    simp only [Finset.card_singleton, mul_one, pow_one, neg_one_mul] at hsw
    have hsub : (⟨({a} : Finset (Fin n)) ∪ {b}, by
        rw [Finset.card_union_of_disjoint hd1]; rfl⟩ : ExtIdx n 2) =
      ⟨({b} : Finset (Fin n)) ∪ {a}, by rw [Finset.card_union_of_disjoint hd2]; rfl⟩ :=
      Subtype.ext (Finset.union_comm _ _)
    rw [hsw, hsub, neg_smul]

/-- Degree-dependent sign `(-1)^{d(d-1)/2}` making exterior multiplication anti-automorphic in
every characteristic (including `char k = 2`). -/
private def extRev {k : Type u} [Field k] {n d : ℕ} (α : ExtVec k n d) : ExtVec k n d :=
  ((-1 : k) ^ (d * (d - 1) / 2)) • α

private lemma choose2_add (a b : ℕ) :
    a * (a - 1) / 2 + b * (b - 1) / 2 + a * b = (a + b) * (a + b - 1) / 2 := by
  have hstep : ∀ m : ℕ, (m + 1) * m / 2 = m * (m - 1) / 2 + m := fun m => by
    cases m with
    | zero => simp
    | succ m =>
        have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; simp
  induction a with
  | zero => simp
  | succ a ih =>
      have h1 : a + 1 - 1 = a := rfl
      have h2 : a + 1 + b = (a + b) + 1 := by omega
      have h3 : (a + b) + 1 - 1 = a + b := rfl
      rw [h1, hstep a, h2, h3, hstep (a + b)]
      have h4 : (a + 1) * b = a * b + b := by ring
      omega

private lemma extRev_involutive {k : Type u} [Field k] {n d : ℕ} (α : ExtVec k n d) :
    extRev (extRev α) = α := by
  dsimp [extRev]; rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma extRev_unit (k : Type u) [Field k] (n : ℕ) :
    extRev (extUnit k n) = extUnit k n := by simp [extRev]

private lemma extRev_add {k : Type u} [Field k] {n d : ℕ} (α β : ExtVec k n d) :
    extRev (α + β) = extRev α + extRev β := smul_add _ α β

private lemma extRev_zero {k : Type u} [Field k] {n d : ℕ} :
    extRev (0 : ExtVec k n d) = 0 := smul_zero _

private lemma extRev_smul {k : Type u} [Field k] {n d : ℕ} (c : k) (α : ExtVec k n d) :
    extRev (c • α) = c • extRev α := smul_comm _ c α

private lemma extRev_wedge {k : Type u} [Field k] {n a b : ℕ}
    (α : ExtVec k n a) (β : ExtVec k n b) :
    extRev (extWedge α β) = extCast (add_comm b a) (extWedge (extRev β) (extRev α)) := by
  funext L; dsimp [extRev, extWedge, extCast]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases h : Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1
  · have h' : Disjoint K.1 J.1 ∧ K.1 ∪ J.1 = L.1 :=
      ⟨h.1.symm, (Finset.union_comm _ _).trans h.2⟩
    rw [if_pos h, if_pos h', wsgn_swap k h.1, J.2, K.2, ← choose2_add a b]
    simp only [pow_add]; ring
  · have h' : ¬ (Disjoint K.1 J.1 ∧ K.1 ∪ J.1 = L.1) :=
      fun hc => h ⟨hc.1.symm, (Finset.union_comm _ _).trans hc.2⟩
    rw [if_neg h, if_neg h', mul_zero]

/-- Right exterior multiplication of a polynomial cochain by a scalar exterior vector. -/
private def polyRwedge {k : Type u} [Field k] {n a b : ℕ}
    (f : ExtIdx n a → Poly k n) (ω : ExtVec k n b) : ExtIdx n (a + b) → Poly k n := fun L =>
  ∑ J : ExtIdx n a, ∑ K : ExtIdx n b,
    if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then (wsgn k J.1 K.1 * ω K) • f J else 0

private lemma polyRwedge_homog {k : Type u} [Field k] {n a b d : ℕ}
    {f : ExtIdx n a → Poly k n} (hf : ∀ J, f J ∈ Homog k n d) (ω : ExtVec k n b)
    (L : ExtIdx n (a + b)) :
    polyRwedge f ω L ∈ Homog k n d :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => by
    split_ifs
    · exact Submodule.smul_mem _ _ (hf _)
    · exact Submodule.zero_mem _

private lemma polyRwedge_unit {k : Type u} [Field k] {n a : ℕ}
    (f : ExtIdx n a → Poly k n) :
    polyRwedge f (extUnit k n) = f := by
  funext L
  refine (Finset.sum_eq_single L ?_ ?_).trans ?_
  · intro J _ hJ; refine Finset.sum_eq_zero fun K _ => ?_
    exact if_neg fun h => hJ (Subtype.ext (by
      change J.1 = L.1; rw [← h.2, Finset.card_eq_zero.mp K.2, Finset.union_empty]))
  · intro h; exact absurd (Finset.mem_univ L) h
  · refine (Finset.sum_eq_single ⟨∅, Finset.card_empty⟩ ?_ ?_).trans ?_
    · intro K _ hK; exact absurd (Subtype.ext (Finset.card_eq_zero.mp K.2)) hK
    · intro h; exact absurd (Finset.mem_univ _) h
    · change (if Disjoint L.1 ∅ ∧ L.1 ∪ ∅ = L.1 then (wsgn k L.1 ∅ * 1) • f L else 0) = f L
      simp [wsgn_empty_right]

private lemma polyRwedge_assoc {k : Type u} [Field k] {n a b c : ℕ}
    (f : ExtIdx n a → Poly k n) (ω₁ : ExtVec k n b) (ω₂ : ExtVec k n c)
    (L : ExtIdx n (a + b + c)) :
    polyRwedge (polyRwedge f ω₁) ω₂ L =
      polyRwedge f (extWedge ω₁ ω₂) ⟨L.1, by rw [L.2, add_assoc]⟩ := by
  ext m
  change MvPolynomial.coeff m (∑ IJ : ExtIdx n (a + b), ∑ K : ExtIdx n c, _) =
    MvPolynomial.coeff m (∑ I : ExtIdx n a, ∑ JK : ExtIdx n (b + c), _)
  simp_rw [MvPolynomial.coeff_sum]
  have h1 : (∑ IJ : ExtIdx n (a + b), ∑ K : ExtIdx n c,
      MvPolynomial.coeff m (if Disjoint IJ.1 K.1 ∧ IJ.1 ∪ K.1 = L.1 then
        (wsgn k IJ.1 K.1 * ω₂ K) • polyRwedge f ω₁ IJ else 0)) =
      extWedge (extWedge (fun I => MvPolynomial.coeff m (f I)) ω₁) ω₂ L := by
    dsimp [extWedge, polyRwedge]
    refine Finset.sum_congr rfl fun IJ _ => Finset.sum_congr rfl fun K _ => ?_
    split_ifs
    · simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp [mul_assoc, mul_comm, mul_left_comm]
    · simp
  have h2 : (∑ I : ExtIdx n a, ∑ JK : ExtIdx n (b + c),
      MvPolynomial.coeff m (if Disjoint I.1 JK.1 ∧ I.1 ∪ JK.1 = L.1 then
        (wsgn k I.1 JK.1 * extWedge ω₁ ω₂ JK) • f I else 0)) =
      extCast (add_assoc a b c).symm
        (extWedge (fun I => MvPolynomial.coeff m (f I)) (extWedge ω₁ ω₂)) L := by
    dsimp [extCast, extWedge]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs
    · simp [mul_assoc, mul_comm, mul_left_comm]
    · simp
  rw [h1, h2, extWedge_assoc]

/-- Left Koszul codifferential commutes with right exterior multiplication. -/
private lemma koszulCodel_polyRwedge {k : Type u} [Field k] {n a b : ℕ}
    (f : ExtIdx n a → Poly k n) (ω : ExtVec k n b) (L : ExtIdx n (a + b + 1)) :
    koszulCodel k n (a + b) (polyRwedge f ω) L =
      polyRwedge (koszulCodel k n a f) ω ⟨L.1, by rw [L.2]; omega⟩ := by
  ext m
  have hcodel : ∀ (r : ℕ) (g : ExtIdx n r → Poly k n) (M : ExtIdx n (r + 1)),
      MvPolynomial.coeff m (koszulCodel k n r g M) =
        ∑ x : Fin n, extWedge (extSingle k x)
          (fun J => MvPolynomial.coeff m (MvPolynomial.X x * g J))
          ⟨M.1, by rw [M.2, add_comm]⟩ := fun r g M => by
    dsimp [koszulCodel, extWedge, extSingle, extBasis]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ⟨{x}, Finset.card_singleton x⟩]
    · by_cases hx : x ∈ M.1
      · rw [dif_pos hx, Finset.sum_eq_single ⟨M.1.erase x, by
          rw [Finset.card_erase_of_mem hx, M.2]; rfl⟩]
        · have hdisj : Disjoint ({x} : Finset (Fin n)) (M.1.erase x) := by simp
          have hun : ({x} : Finset (Fin n)) ∪ M.1.erase x = M.1 := by
            ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
            exact ⟨fun h => h.elim (fun hy => hy ▸ hx) And.right,
              fun hy => by by_cases hyx : y = x; exact Or.inl hyx; exact Or.inr ⟨hyx, hy⟩⟩
          rw [if_pos ⟨hdisj, hun⟩, wsgn_singleton_left, if_pos rfl, mul_one,
            MvPolynomial.coeff_smul, smul_eq_mul]
        · intro J _ hJ; refine if_neg fun h => hJ (Subtype.ext ?_)
          change J.1 = M.1.erase x; rw [← h.2]; ext y
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun hy => ⟨fun hyx => Finset.disjoint_left.mp h.1
            (Finset.mem_singleton.mpr hyx) hy, Or.inr hy⟩,
            fun ⟨hyx, h'⟩ => h'.resolve_left hyx⟩
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hx, MvPolynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun J _ => ?_
        exact if_neg (fun h : Disjoint ({x} : Finset (Fin n)) J.1 ∧
            ({x} : Finset (Fin n)) ∪ J.1 = M.1 =>
          hx (h.2 ▸ Finset.mem_union_left J.1 (Finset.mem_singleton_self x)))
    · intro A _ hA; exact Finset.sum_eq_zero fun _ _ => by simp [hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprw : ∀ (r : ℕ) (g : ExtIdx n r → Poly k n) (x : Fin n) (M : ExtIdx n (r + b)),
      MvPolynomial.coeff m (MvPolynomial.X x * polyRwedge g ω M) =
        extWedge (fun J => MvPolynomial.coeff m (MvPolynomial.X x * g J)) ω M := fun r g x M => by
    dsimp [polyRwedge, extWedge]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hJK : Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = M.1
    · rw [if_pos hJK, if_pos hJK, mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]; ring
    · rw [if_neg hJK, if_neg hJK, mul_zero, MvPolynomial.coeff_zero]
  have hstep : MvPolynomial.coeff m (koszulCodel k n (a + b) (polyRwedge f ω) L) =
      ∑ x : Fin n, extWedge (extWedge (extSingle k x)
        (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J))) ω
        ⟨L.1, by rw [L.2]; omega⟩ := by
    rw [hcodel]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq : (fun J => MvPolynomial.coeff m (MvPolynomial.X x * polyRwedge f ω J)) =
        extWedge (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J)) ω :=
      funext fun J => hprw a f x J
    rw [heq]
    exact (congrFun (extWedge_assoc (extSingle k x)
      (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J)) ω)
      ⟨L.1, by rw [L.2]; omega⟩).symm
  rw [hstep]
  dsimp [polyRwedge]
  rw [MvPolynomial.coeff_sum]
  calc (∑ x : Fin n, extWedge (extWedge (extSingle k x)
        (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J))) ω
        ⟨L.1, by rw [L.2]; omega⟩)
      = extWedge (fun I : ExtIdx n (a + 1) =>
          MvPolynomial.coeff m (koszulCodel k n a f I)) ω ⟨L.1, by rw [L.2]; omega⟩ := by
        dsimp only [extWedge]
        let eIdx : ExtIdx n (1 + a) ≃ ExtIdx n (a + 1) :=
          { toFun := fun I => ⟨I.1, I.2.trans (add_comm 1 a)⟩
            invFun := fun I => ⟨I.1, I.2.trans (add_comm a 1)⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        refine (sum_comm₃ (α := Fin n) (β := ExtIdx n (1 + a)) (γ := ExtIdx n b) (M := k)
          (fun x I K => if Disjoint I.1 K.1 ∧ I.1 ∪ K.1 = L.1 then
            wsgn k I.1 K.1 * extWedge (extSingle k x)
              (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J)) I * ω K
            else 0)).trans ?_
        refine Fintype.sum_equiv eIdx _ _ fun I => Finset.sum_congr rfl fun K _ => ?_
        dsimp only [eIdx, Equiv.coe_fn_mk]
        split_ifs
        · have hcI := hcodel a f ⟨I.1, I.2.trans (add_comm 1 a)⟩
          have hcI' : MvPolynomial.coeff m (koszulCodel k n a f ⟨I.1, I.2.trans (add_comm 1 a)⟩) =
              ∑ x : Fin n, extWedge (extSingle k x)
                (fun J => MvPolynomial.coeff m (MvPolynomial.X x * f J)) I := hcI
          refine Eq.trans ?_
            (congrArg (fun z => wsgn k I.1 K.1 * z * ω K) hcI'.symm)
          rw [Finset.mul_sum, Finset.sum_mul]
        · exact Finset.sum_const_zero
    _ = ∑ I : ExtIdx n (a + 1), MvPolynomial.coeff m
          (∑ K : ExtIdx n b, if Disjoint I.1 K.1 ∧ I.1 ∪ K.1 = L.1 then
            (wsgn k I.1 K.1 * ω K) • koszulCodel k n a f I else 0) := by
        dsimp [extWedge]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        split_ifs
        · rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring
        · simp

/-! #### 3C. Indecomposable projective modules `P_i` (over `A_n`) and `Q_m` (over `A_nᵐᵒᵖ`) -/

private lemma homog_zero_eq_C {k : Type u} [Field k] {n : ℕ} {p : Poly k n}
    (hp : p ∈ Homog k n 0) : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  ext m
  by_cases hm : m = 0
  · subst hm; simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hd := hp hne
    have hd' : (m.sum fun _ v => v) = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hd
    exact hm (Finsupp.support_eq_empty.mp <| Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => Finsupp.mem_support_iff.mp hz <| by
        have hle : m z ≤ m.sum (fun _ v => v) :=
          Finset.single_le_sum (f := fun a => m a) (fun _ _ => Nat.zero_le _) hz
        rw [hd'] at hle; omega)

private def projLSub (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    Submodule k (Fin n → Poly k n) where
  carrier := { v | ∀ j : Fin n, (i ≤ j → v j ∈ Homog k n (j.1 - i.1)) ∧ (¬ i ≤ j → v j = 0) }
  add_mem' {_ _} h₁ h₂ j :=
    ⟨fun h => Submodule.add_mem _ ((h₁ j).1 h) ((h₂ j).1 h),
     fun h => by simp [(h₁ j).2 h, (h₂ j).2 h]⟩
  zero_mem' _ := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  smul_mem' c {_} hv j :=
    ⟨fun h => Submodule.smul_mem _ c ((hv j).1 h),
     fun h => by simp [(hv j).2 h]⟩

private abbrev ProjL (k : Type u) [Field k] (n : ℕ) (i : Fin n) : Type u :=
  projLSub k n i

private lemma triMulVec_mem {k : Type u} [Field k] {n : ℕ} {i : Fin n}
    (M : TriSym k n) (v : ProjL k n i) :
    (fun j : Fin n => ∑ l : Fin n, M.1 j l * v.1 l) ∈ projLSub k n i := fun j => by
  refine ⟨fun hij => Submodule.sum_mem _ fun l _ => ?_,
    fun hij => Finset.sum_eq_zero fun l _ => ?_⟩
  · by_cases hil : i ≤ l
    · by_cases hlj : l ≤ j
      · have h1 := mul_mem_homog ((M.2 l j).1 hlj) ((v.2 l).1 hil)
        rwa [show j.1 - l.1 + (l.1 - i.1) = j.1 - i.1 by
          change l.1 ≤ j.1 at hlj; change i.1 ≤ l.1 at hil; omega] at h1
      · rw [(M.2 l j).2 hlj, zero_mul]; exact Submodule.zero_mem _
    · rw [(v.2 l).2 hil, mul_zero]; exact Submodule.zero_mem _
  · by_cases hil : i ≤ l
    · rw [(M.2 l j).2 (fun h => hij (le_trans hil h)), zero_mul]
    · rw [(v.2 l).2 hil, mul_zero]

private instance instModuleProjL (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    Module (BeilinsonAlgebra k n) (ProjL k n i) where
  smul a v := ⟨fun j => ∑ l, (beilinsonEquiv k n a).1 j l * v.1 l,
    triMulVec_mem (beilinsonEquiv k n a) v⟩
  one_smul v := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n 1).1 j l * v.1 l) = v.1 j
    simp [map_one, Matrix.one_apply]
  mul_smul a b v := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n (a * b)).1 j l * v.1 l) =
      ∑ l, (beilinsonEquiv k n a).1 j l * (∑ t, (beilinsonEquiv k n b).1 l t * v.1 t)
    simp only [map_mul, MulMemClass.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  smul_zero a := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n a).1 j l * (0 : Poly k n)) = 0; simp
  smul_add a v₁ v₂ := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n a).1 j l * (v₁.1 l + v₂.1 l)) =
      (∑ l, (beilinsonEquiv k n a).1 j l * v₁.1 l) + (∑ l, (beilinsonEquiv k n a).1 j l * v₂.1 l)
    simp [mul_add, Finset.sum_add_distrib]
  add_smul a b v := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n (a + b)).1 j l * v.1 l) =
      (∑ l, (beilinsonEquiv k n a).1 j l * v.1 l) + (∑ l, (beilinsonEquiv k n b).1 j l * v.1 l)
    simp [map_add, add_mul, Finset.sum_add_distrib]
  zero_smul v := Subtype.ext <| funext fun j => by
    change (∑ l, (beilinsonEquiv k n 0).1 j l * v.1 l) = 0; simp

private def projLMod (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ModuleCat.{u} (BeilinsonAlgebra k n) :=
  ModuleCat.of (BeilinsonAlgebra k n) (ProjL k n i)

private def genL (k : Type u) [Field k] (n : ℕ) (i : Fin n) : ProjL k n i :=
  ⟨fun j => if j = i then 1 else 0, fun j =>
    ⟨fun _ => by
      dsimp only
      by_cases h : j = i
      · subst h; simpa using one_mem_homog k n
      · rw [if_neg h]; exact Submodule.zero_mem _,
     fun hij => if_neg fun h : j = i => hij (h ▸ le_rfl)⟩⟩

private lemma smul_genL {k : Type u} [Field k] {n : ℕ} (a : BeilinsonAlgebra k n) (i : Fin n) :
    (a • genL k n i).1 = fun j => (beilinsonEquiv k n a).1 j i := by
  funext j; change (∑ l, (beilinsonEquiv k n a).1 j l * (if l = i then 1 else 0)) = _; simp

private lemma bIdem_smul_genL (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    bIdem k i • genL k n i = genL k n i := by
  apply Subtype.ext; rw [smul_genL]; funext j
  change (toTri k n (bIdem k i)).1 j i = if j = i then 1 else 0
  rw [toTri_bIdem]; simp [triIdem, Matrix.single_apply, eq_comm]

private def colToAlg {k : Type u} [Field k] {n : ℕ} (i : Fin n) (v : ProjL k n i) :
    BeilinsonAlgebra k n :=
  (beilinsonEquiv k n).symm ⟨fun r s => if s = i then v.1 r else 0, fun s r =>
    ⟨fun hsr => by
      dsimp only; split_ifs with h
      · subst h; exact (v.2 r).1 hsr
      · exact Submodule.zero_mem _,
     fun hsr => by
      dsimp only; split_ifs with h
      · subst h; exact (v.2 r).2 hsr
      · rfl⟩⟩

private lemma colToAlg_smul_genL {k : Type u} [Field k] {n : ℕ} (i : Fin n) (v : ProjL k n i) :
    colToAlg i v • genL k n i = v := by
  apply Subtype.ext; rw [smul_genL]; funext j; simp [colToAlg]

private def projLIncl (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    projLMod k n i ⟶ ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n) :=
  ModuleCat.ofHom
    { toFun := colToAlg i
      map_add' := fun v₁ v₂ => (beilinsonEquiv k n).injective <| Subtype.ext <| Matrix.ext
        fun r s => by
          simp only [colToAlg, map_add, AlgEquiv.apply_symm_apply]
          change (if s = i then v₁.1 r + v₂.1 r else 0) =
            (if s = i then v₁.1 r else 0) + (if s = i then v₂.1 r else 0)
          split_ifs <;> simp
      map_smul' := fun a v => (beilinsonEquiv k n).injective <| Subtype.ext <| Matrix.ext
        fun r s => by
          simp only [colToAlg, RingHom.id_apply, smul_eq_mul, map_mul,
            AlgEquiv.apply_symm_apply, MulMemClass.coe_mul]
          change (if s = i then ∑ l, (beilinsonEquiv k n a).1 r l * v.1 l else 0) =
            ∑ l, (beilinsonEquiv k n a).1 r l * (if s = i then v.1 l else 0)
          split_ifs <;> simp }

private def projLProj (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n) ⟶ projLMod k n i :=
  ModuleCat.ofHom
    { toFun := fun a => a • genL k n i
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }

private lemma projective_projL (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    Projective (projLMod k n i) :=
  projective_of_split (projLIncl k n i) (projLProj k n i)
    (ModuleCat.hom_ext <| LinearMap.ext fun v => colToAlg_smul_genL i v)

private lemma projL_hom_ext {k : Type u} [Field k] {n : ℕ} {i : Fin n}
    {M : ModuleCat.{u} (BeilinsonAlgebra k n)} {f g : projLMod k n i ⟶ M}
    (h : f.hom (genL k n i) = g.hom (genL k n i)) : f = g :=
  ModuleCat.hom_ext <| LinearMap.ext fun v => by
    rw [← colToAlg_smul_genL i v]
    exact (f.hom.map_smul (colToAlg i v) (genL k n i)).trans
      ((congrArg _ h).trans (g.hom.map_smul (colToAlg i v) (genL k n i)).symm)

private def projLAug (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    projLMod k n i ⟶ simpleMod k n i :=
  ModuleCat.ofHom
    { toFun := fun v => ⟨MvPolynomial.constantCoeff (v.1 i)⟩
      map_add' := fun _ _ => congrArg SimpleCarrier.mk (map_add _ _ _)
      map_smul' := fun a v => congrArg SimpleCarrier.mk <| by
        change MvPolynomial.constantCoeff (∑ l, (beilinsonEquiv k n a).1 i l * v.1 l) =
          vertexAug k n i a * MvPolynomial.constantCoeff (v.1 i)
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_mul, vertexAug_eq]
        · intro l _ hli
          by_cases hil : i ≤ l
          · rw [((beilinsonEquiv k n a).2 l i).2 (fun h => hli (le_antisymm h hil)),
              zero_mul, map_zero]
          · rw [(v.2 l).2 hil, mul_zero, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h }

private lemma projL_to_simple_eq_zero {k : Type u} [Field k] {n : ℕ} {i j : Fin n}
    (hne : i ≠ j) (f : projLMod k n i ⟶ simpleMod k n j) : f = 0 :=
  projL_hom_ext <| by
    have h1 : f.hom (genL k n i) = bIdem k i • f.hom (genL k n i) :=
      (congrArg f.hom (bIdem_smul_genL k i).symm).trans (f.hom.map_smul _ _)
    have haug : vertexAug k n j (bIdem k i) = 0 := by
      rw [vertexAug_eq]; change MvPolynomial.constantCoeff ((toTri k n (bIdem k i)).1 j j) = 0
      rw [toTri_bIdem]; simp [triIdem, hne]
    exact h1.trans (congrArg SimpleCarrier.mk
      (show vertexAug k n j (bIdem k i) * (f (genL k n i)).val = 0 by simp [haug]))

private lemma projL_to_simple_eq {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (f : projLMod k n i ⟶ simpleMod k n i) :
    f = (f (genL k n i)).val • projLAug k n i :=
  projL_hom_ext <| by
    change f (genL k n i) = (algebraMap k (BeilinsonAlgebra k n) (f (genL k n i)).val) •
      (projLAug k n i (genL k n i))
    have h1 : (projLAug k n i (genL k n i)).val = 1 := by
      change MvPolynomial.constantCoeff (if i = i then (1 : Poly k n) else 0) = 1; simp
    have h2 : vertexAug k n i (algebraMap k (BeilinsonAlgebra k n) (f (genL k n i)).val) =
        (f (genL k n i)).val := AlgHom.commutes (vertexAug k n i) _
    refine congrArg SimpleCarrier.mk ?_
    change (f (genL k n i)).val =
      vertexAug k n i (algebraMap k (BeilinsonAlgebra k n) (f (genL k n i)).val) *
        (projLAug k n i (genL k n i)).val
    rw [h1, h2, mul_one]

/-- Indecomposable projective modules `Q_m` over `A_nᵐᵒᵖ` (rows of `TriSym k n`). -/
private def projRSub (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    Submodule k (Fin n → Poly k n) where
  carrier := { w | ∀ j : Fin n, (j ≤ m → w j ∈ Homog k n (m.1 - j.1)) ∧ (¬ j ≤ m → w j = 0) }
  add_mem' {_ _} h₁ h₂ j :=
    ⟨fun h => Submodule.add_mem _ ((h₁ j).1 h) ((h₂ j).1 h),
     fun h => by simp [(h₁ j).2 h, (h₂ j).2 h]⟩
  zero_mem' _ := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  smul_mem' c {_} hw j :=
    ⟨fun h => Submodule.smul_mem _ c ((hw j).1 h),
     fun h => by simp [(hw j).2 h]⟩

private abbrev ProjR (k : Type u) [Field k] (n : ℕ) (m : Fin n) : Type u :=
  projRSub k n m

private lemma vecMulTri_mem {k : Type u} [Field k] {n : ℕ} {m : Fin n}
    (w : ProjR k n m) (M : TriSym k n) :
    (fun j : Fin n => ∑ l : Fin n, w.1 l * M.1 l j) ∈ projRSub k n m := fun j => by
  refine ⟨fun _ => Submodule.sum_mem _ fun l _ => ?_,
    fun hjm => Finset.sum_eq_zero fun l _ => ?_⟩
  · by_cases hlm : l ≤ m
    · by_cases hjl : j ≤ l
      · have h1 := mul_mem_homog ((w.2 l).1 hlm) ((M.2 j l).1 hjl)
        rwa [show m.1 - l.1 + (l.1 - j.1) = m.1 - j.1 by
          change l.1 ≤ m.1 at hlm; change j.1 ≤ l.1 at hjl; omega] at h1
      · rw [(M.2 j l).2 hjl, mul_zero]; exact Submodule.zero_mem _
    · rw [(w.2 l).2 hlm, zero_mul]; exact Submodule.zero_mem _
  · by_cases hlm : l ≤ m
    · rw [(M.2 j l).2 (fun h => hjm (le_trans h hlm)), mul_zero]
    · rw [(w.2 l).2 hlm, zero_mul]

private instance instModuleProjR (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    Module (BeilinsonAlgebra k n)ᵐᵒᵖ (ProjR k n m) where
  smul r w := ⟨fun j => ∑ l, w.1 l * (beilinsonEquiv k n r.unop).1 l j,
    vecMulTri_mem w (beilinsonEquiv k n r.unop)⟩
  one_smul w := Subtype.ext <| funext fun j => by
    change (∑ l, w.1 l * (beilinsonEquiv k n 1).1 l j) = w.1 j
    simp [map_one, Matrix.one_apply]
  mul_smul r s w := Subtype.ext <| funext fun j => by
    change (∑ l, w.1 l * (beilinsonEquiv k n (s.unop * r.unop)).1 l j) =
      ∑ l, (∑ t, w.1 t * (beilinsonEquiv k n s.unop).1 t l) * (beilinsonEquiv k n r.unop).1 l j
    simp only [map_mul, MulMemClass.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  smul_zero r := Subtype.ext <| funext fun j => by
    change (∑ l, (0 : Poly k n) * (beilinsonEquiv k n r.unop).1 l j) = 0; simp
  smul_add r w₁ w₂ := Subtype.ext <| funext fun j => by
    change (∑ l, (w₁.1 l + w₂.1 l) * (beilinsonEquiv k n r.unop).1 l j) =
      (∑ l, w₁.1 l * (beilinsonEquiv k n r.unop).1 l j) +
      (∑ l, w₂.1 l * (beilinsonEquiv k n r.unop).1 l j)
    simp [add_mul, Finset.sum_add_distrib]
  add_smul r s w := Subtype.ext <| funext fun j => by
    change (∑ l, w.1 l * (beilinsonEquiv k n (r.unop + s.unop)).1 l j) =
      (∑ l, w.1 l * (beilinsonEquiv k n r.unop).1 l j) +
      (∑ l, w.1 l * (beilinsonEquiv k n s.unop).1 l j)
    simp [map_add, mul_add, Finset.sum_add_distrib]
  zero_smul w := Subtype.ext <| funext fun j => by
    change (∑ l, w.1 l * (beilinsonEquiv k n 0).1 l j) = 0; simp

private lemma projR_algebraMap_smul {k : Type u} [Field k] {n : ℕ} {m : Fin n}
    (c : k) (w : ProjR k n m) :
    (algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c) • w = c • w := by
  apply Subtype.ext; funext j
  change (∑ l, w.1 l * (beilinsonEquiv k n (algebraMap k (BeilinsonAlgebra k n) c)).1 l j) =
    c • w.1 j
  rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  change (∑ l, w.1 l * (c • (1 : Matrix (Fin n) (Fin n) (Poly k n))) l j) = c • w.1 j
  simp [Matrix.one_apply, Algebra.smul_def, mul_comm]

private instance instTowerProjR (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    IsScalarTower k (BeilinsonAlgebra k n)ᵐᵒᵖ (ProjR k n m) where
  smul_assoc c r w := by
    rw [Algebra.smul_def, mul_smul, projR_algebraMap_smul]

private instance instSMulCommProjR (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    SMulCommClass (BeilinsonAlgebra k n)ᵐᵒᵖ k (ProjR k n m) where
  smul_comm r c w := by
    rw [← projR_algebraMap_smul c (r • w), ← projR_algebraMap_smul c w,
      ← mul_smul, ← mul_smul, Algebra.commutes]

private def projRMod (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (ProjR k n m)

private def genR (k : Type u) [Field k] (n : ℕ) (m : Fin n) : ProjR k n m :=
  ⟨fun j => if j = m then 1 else 0, fun j =>
    ⟨fun _ => by
      dsimp only
      by_cases h : j = m
      · subst h; simpa using one_mem_homog k n
      · rw [if_neg h]; exact Submodule.zero_mem _,
     fun hjm => if_neg fun h : j = m => hjm (h ▸ le_rfl)⟩⟩

private lemma smul_genR {k : Type u} [Field k] {n : ℕ} (a : BeilinsonAlgebra k n) (m : Fin n) :
    (MulOpposite.op a • genR k n m).1 = fun j => (beilinsonEquiv k n a).1 m j := by
  funext j; change (∑ l, (if l = m then 1 else 0) * (beilinsonEquiv k n a).1 l j) = _; simp

private lemma bIdem_smul_genR (k : Type u) [Field k] {n : ℕ} (m : Fin n) :
    MulOpposite.op (bIdem k m) • genR k n m = genR k n m := by
  apply Subtype.ext; rw [smul_genR]; funext j
  change (toTri k n (bIdem k m)).1 m j = if j = m then 1 else 0
  rw [toTri_bIdem]; simp [triIdem, Matrix.single_apply, eq_comm]

private def rowToAlg {k : Type u} [Field k] {n : ℕ} (m : Fin n) (w : ProjR k n m) :
    BeilinsonAlgebra k n :=
  (beilinsonEquiv k n).symm ⟨fun r s => if r = m then w.1 s else 0, fun s r =>
    ⟨fun hsr => by
      dsimp only; split_ifs with h
      · subst h; exact (w.2 s).1 hsr
      · exact Submodule.zero_mem _,
     fun hsr => by
      dsimp only; split_ifs with h
      · subst h; exact (w.2 s).2 hsr
      · rfl⟩⟩

private lemma rowToAlg_smul_genR {k : Type u} [Field k] {n : ℕ} (m : Fin n) (w : ProjR k n m) :
    MulOpposite.op (rowToAlg m w) • genR k n m = w := by
  apply Subtype.ext; rw [smul_genR]; funext j; simp [rowToAlg]

/-- Decomposition `A_nᵐᵒᵖ ≃ₗ[A_nᵐᵒᵖ] ∀ m : Fin n, ProjR k n m` into rows. -/
private def opRegEquiv (k : Type u) [Field k] (n : ℕ) :
    (BeilinsonAlgebra k n)ᵐᵒᵖ ≃ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ] (∀ m : Fin n, ProjR k n m) where
  toFun r m := ⟨fun j => (beilinsonEquiv k n r.unop).1 m j,
    fun j => ⟨((beilinsonEquiv k n r.unop).2 j m).1,
              ((beilinsonEquiv k n r.unop).2 j m).2⟩⟩
  invFun w := MulOpposite.op ((beilinsonEquiv k n).symm
    ⟨fun m j => (w m).1 j, fun j m => ⟨((w m).2 j).1, ((w m).2 j).2⟩⟩)
  map_add' _ _ := funext fun _ => Subtype.ext <| funext fun _ => by simp
  map_smul' r s := funext fun m => Subtype.ext <| funext fun j => by
    change (beilinsonEquiv k n (s.unop * r.unop)).1 m j =
      ∑ l, (beilinsonEquiv k n s.unop).1 m l * (beilinsonEquiv k n r.unop).1 l j
    simp [map_mul, Matrix.mul_apply]
  left_inv r := by
    apply MulOpposite.unop_injective; apply (beilinsonEquiv k n).injective
    apply Subtype.ext; ext m j; simp
  right_inv _ := funext fun _ => Subtype.ext <| funext fun _ => by simp

private def opRegIso (k : Type u) [Field k] (n : ℕ) :
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (BeilinsonAlgebra k n)ᵐᵒᵖ ≅
      ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (∀ m : Fin n, ProjR k n m) :=
  (opRegEquiv k n).toModuleIso

private lemma projective_projR (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    Projective (projRMod k n m) :=
  projective_of_split
    (piIncl (ProjR k n) m ≫ (opRegIso k n).inv)
    ((opRegIso k n).hom ≫ piProj (ProjR k n) m)
    (by refine ModuleCat.hom_ext <| LinearMap.ext fun w => ?_
        have h2 : (opRegIso k n).hom.hom ((opRegIso k n).inv.hom
            ((piIncl (ProjR k n) m).hom w)) = (piIncl (ProjR k n) m).hom w :=
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (opRegIso k n).inv_hom_id) _
        change (piProj (ProjR k n) m).hom
          ((opRegIso k n).hom.hom ((opRegIso k n).inv.hom ((piIncl (ProjR k n) m).hom w))) = w
        rw [h2]; exact DFunLike.congr_fun
          (ModuleCat.hom_ext_iff.mp (piIncl_comp_piProj_self (ProjR k n) m)) w)

private instance instFiniteProjR (k : Type u) [Field k] (n : ℕ) (m : Fin n) :
    Module.Finite (BeilinsonAlgebra k n)ᵐᵒᵖ (ProjR k n m) :=
  ⟨⟨{genR k n m}, eq_top_iff.mpr fun w _ => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op (rowToAlg m w), rowToAlg_smul_genR m w⟩⟩⟩

private lemma projR_hom_ext {k : Type u} [Field k] {n : ℕ} {m : Fin n}
    {N : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ} {f g : projRMod k n m ⟶ N}
    (h : f.hom (genR k n m) = g.hom (genR k n m)) : f = g :=
  ModuleCat.hom_ext <| LinearMap.ext fun w => by
    rw [← rowToAlg_smul_genR m w]
    exact (f.hom.map_smul _ _).trans ((congrArg _ h).trans (g.hom.map_smul _ _).symm)

/-- Canonical identification `Hom_{A_n}(P_i, A_n) ≃+ ProjR k n i`. -/
private def homProjLToRegEquiv (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    (projLMod k n i ⟶ ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n)) ≃+
      ProjR k n i where
  toFun f := ⟨fun s => (beilinsonEquiv k n (f (genL k n i))).1 i s,
    fun s => ⟨((beilinsonEquiv k n (f (genL k n i))).2 s i).1,
              ((beilinsonEquiv k n (f (genL k n i))).2 s i).2⟩⟩
  invFun w := ModuleCat.ofHom
    { toFun := fun v => colToAlg i v * rowToAlg i w
      map_add' := fun v₁ v₂ => by
        rw [show colToAlg i (v₁ + v₂) = colToAlg i v₁ + colToAlg i v₂ from
          (projLIncl k n i).hom.map_add' v₁ v₂, add_mul]
      map_smul' := fun a v => by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [show colToAlg i (a • v) = a * colToAlg i v from
          (projLIncl k n i).hom.map_smul' a v, mul_assoc] }
  map_add' f₁ f₂ := Subtype.ext <| funext fun s => by
    change (beilinsonEquiv k n (f₁.hom (genL k n i) + f₂.hom (genL k n i))).1 i s =
      (beilinsonEquiv k n (f₁.hom (genL k n i))).1 i s +
      (beilinsonEquiv k n (f₂.hom (genL k n i))).1 i s
    rw [map_add]; rfl
  left_inv f := projL_hom_ext <| by
    change colToAlg i (genL k n i) * rowToAlg i _ = f (genL k n i)
    have hfix : bIdem k i * f.hom (genL k n i) = f.hom (genL k n i) := by
      exact (f.hom.map_smul (bIdem k i) (genL k n i)).symm.trans
        (congrArg f.hom (bIdem_smul_genL k i))
    apply (beilinsonEquiv k n).injective; apply Subtype.ext; refine Matrix.ext fun r s => ?_
    simp only [map_mul, colToAlg, rowToAlg, AlgEquiv.apply_symm_apply, MulMemClass.coe_mul]
    change (∑ l, (if l = i then (if r = i then (1 : Poly k n) else 0) else 0) *
      (if l = i then (beilinsonEquiv k n (f.hom (genL k n i))).1 i s else 0)) =
      (beilinsonEquiv k n (f.hom (genL k n i))).1 r s
    have hrow : ∀ r' ≠ i, (beilinsonEquiv k n (f.hom (genL k n i))).1 r' s = 0 := fun r' hr' => by
      have h1 : (beilinsonEquiv k n (f.hom (genL k n i))).1 r' s =
          ∑ l, (toTri k n (bIdem k i)).1 r' l *
            (beilinsonEquiv k n (f.hom (genL k n i))).1 l s := by
        exact (congrArg (fun a => (beilinsonEquiv k n a).1 r' s) hfix.symm).trans
          (by rw [map_mul]; rfl)
      rw [h1]; refine Finset.sum_eq_zero fun l _ => ?_
      rw [toTri_bIdem]; simp [triIdem, hr'.symm]
    rw [Finset.sum_eq_single i]
    · by_cases hri : r = i
      · subst hri; simp
      · simp [hri, hrow r hri]
    · intro l _ hli; simp [hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  right_inv w := Subtype.ext <| funext fun s => by
    change (beilinsonEquiv k n (colToAlg i (genL k n i) * rowToAlg i w)).1 i s = w.1 s
    simp only [map_mul, colToAlg, rowToAlg, AlgEquiv.apply_symm_apply, MulMemClass.coe_mul,
      genL]
    change (∑ l, (if l = i then if i = i then (1 : Poly k n) else 0 else 0) *
      (if l = i then w.1 s else 0)) = w.1 s
    rw [Finset.sum_eq_single i]; · simp
    · intro l _ hli; simp [hli]
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma homProjLToReg_rightMul {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (f : projLMod k n i ⟶ ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n))
    (r : (BeilinsonAlgebra k n)ᵐᵒᵖ) :
    homProjLToRegEquiv k n i (f ≫ rightMulHom (BeilinsonAlgebra k n) r.unop) =
      r • homProjLToRegEquiv k n i f := by
  apply Subtype.ext; funext s
  change (beilinsonEquiv k n (f (genL k n i) * r.unop)).1 i s =
    ∑ l, (beilinsonEquiv k n (f (genL k n i))).1 i l * (beilinsonEquiv k n r.unop).1 l s
  simp [map_mul, Matrix.mul_apply]

private lemma homProjLToReg_apply {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (f : projLMod k n i ⟶ ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n))
    (v : ProjL k n i) (r s : Fin n) :
    (beilinsonEquiv k n (f v)).1 r s = v.1 r * (homProjLToRegEquiv k n i f).1 s := by
  conv_lhs => rw [← (homProjLToRegEquiv k n i).left_inv f]
  change (beilinsonEquiv k n (colToAlg i v * rowToAlg i (homProjLToRegEquiv k n i f))).1 r s = _
  simp only [map_mul, colToAlg, rowToAlg, AlgEquiv.apply_symm_apply, MulMemClass.coe_mul]
  change (∑ l, (if l = i then v.1 r else 0) *
    (if l = i then (homProjLToRegEquiv k n i f).1 s else 0)) = _
  rw [Finset.sum_eq_single i]; · simp
  · intro l _ hli; simp [hli]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Morphisms `projRMod k n m ⟶ projRMod k n m'` via multiplication by `p ∈ Homog (m' - m)`. -/
private def projRMul {k : Type u} [Field k] {n : ℕ} {m m' : Fin n} (h : m ≤ m')
    (p : Poly k n) (hp : p ∈ Homog k n (m'.1 - m.1)) :
    projRMod k n m ⟶ projRMod k n m' :=
  ModuleCat.ofHom
    { toFun := fun w => ⟨fun j => p * w.1 j, fun j =>
        ⟨fun _ => by
          dsimp only
          by_cases hjm : j ≤ m
          · have h1 := mul_mem_homog hp ((w.2 j).1 hjm)
            rwa [show m'.1 - m.1 + (m.1 - j.1) = m'.1 - j.1 by
              change m.1 ≤ m'.1 at h; change j.1 ≤ m.1 at hjm; omega] at h1
          · rw [(w.2 j).2 hjm, mul_zero]; exact Submodule.zero_mem _,
         fun hjm' => by dsimp only; rw [(w.2 j).2 (fun hc => hjm' (le_trans hc h)), mul_zero]⟩⟩
      map_add' := fun _ _ => Subtype.ext <| funext fun _ => mul_add p _ _
      map_smul' := fun r w => Subtype.ext <| funext fun j => by
        change p * (∑ l, w.1 l * (beilinsonEquiv k n r.unop).1 l j) =
          ∑ l, (p * w.1 l) * (beilinsonEquiv k n r.unop).1 l j
        simp [Finset.mul_sum, mul_assoc] }

private lemma projR_hom_eq_zero {k : Type u} [Field k] {n : ℕ} {m m' : Fin n}
    (h : ¬ m ≤ m') (f : projRMod k n m ⟶ projRMod k n m') : f = 0 :=
  projR_hom_ext <| Subtype.ext <| funext fun j => by
    have h1 := congrArg (fun w : ProjR k n m' => w.1 j)
      (by exact (congrArg f.hom (bIdem_smul_genR k m).symm).trans (f.hom.map_smul _ _) :
        f.hom (genR k n m) = MulOpposite.op (bIdem k m) • f.hom (genR k n m))
    rw [h1]
    change (∑ l, (f (genR k n m)).1 l * (toTri k n (bIdem k m)).1 l j) = 0
    rw [toTri_bIdem]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hlm : l = m
    · subst hlm; rw [((f.hom (genR k n l)).2 l).2 h, zero_mul]
    · rw [show (triIdem k m).1 l j = 0 by
        dsimp [triIdem]; exact if_neg fun hc => hlm hc.1.symm, mul_zero]

private lemma projR_hom_eq_mul {k : Type u} [Field k] {n : ℕ} {m m' : Fin n}
    (h : m ≤ m') (f : projRMod k n m ⟶ projRMod k n m') :
    f = projRMul h ((f (genR k n m)).1 m) (((f (genR k n m)).2 m).1 h) :=
  projR_hom_ext <| Subtype.ext <| funext fun j => by
    have h1 := congrArg (fun w : ProjR k n m' => w.1 j)
      (by exact (congrArg f.hom (bIdem_smul_genR k m).symm).trans (f.hom.map_smul _ _) :
        f.hom (genR k n m) = MulOpposite.op (bIdem k m) • f.hom (genR k n m))
    rw [h1]
    change (∑ l, (f (genR k n m)).1 l * (toTri k n (bIdem k m)).1 l j) =
      (f (genR k n m)).1 m * (if j = m then 1 else 0)
    rw [toTri_bIdem, Finset.sum_eq_single m]
    · dsimp [triIdem]; simp [Matrix.single_apply, eq_comm]
    · intro l _ hlm; rw [show (triIdem k m).1 l j = 0 by
        dsimp [triIdem]; exact if_neg fun hc => hlm hc.1.symm, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-! #### 3D. Koszul resolution of `S_i`, perfection of `S_i`, and model `CokerCarrier` of `U_{S_i}` -/

private def gStd (n : ℕ) (i : Fin n) : ℕ := n - 1 - i.1

private def koszulLX (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ) :
    ModuleCat.{u} (BeilinsonAlgebra k n) :=
  if h : i.1 + r < n then
    ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n r → ProjL k n ⟨i.1 + r, h⟩)
  else
    ModuleCat.of (BeilinsonAlgebra k n) PUnit.{u + 1}

private lemma koszulLX_eq (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ) (h : i.1 + r < n) :
    koszulLX k n i r =
      ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n r → ProjL k n ⟨i.1 + r, h⟩) := dif_pos h

private def koszulDelL (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ)
    (h1 : i.1 + (r + 1) < n) :
    ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n (r + 1) → ProjL k n ⟨i.1 + (r + 1), h1⟩) ⟶
      ModuleCat.of (BeilinsonAlgebra k n)
        (ExtIdx n r → ProjL k n ⟨i.1 + r, by omega⟩) :=
  ModuleCat.ofHom
    { toFun := fun f J => ⟨fun j => koszulDel k n r (fun I => (f I).1 j) J, fun j =>
        ⟨fun hij => by
          dsimp only; change i.1 + r ≤ j.1 at hij
          by_cases hij1 : i.1 + (r + 1) ≤ j.1
          · have hh := koszulDel_homog k (fun I => ((f I).2 j).1 hij1) J
            rwa [show j.1 - (i.1 + (r + 1)) + 1 = j.1 - (i.1 + r) by omega] at hh
          · have h0 : (fun I => (f I).1 j) = 0 := funext fun I => ((f I).2 j).2 hij1
            rw [h0, map_zero]; exact Submodule.zero_mem _,
         fun hij => by
          dsimp only; change ¬ i.1 + r ≤ j.1 at hij
          have h0 : (fun I => (f I).1 j) = 0 := funext fun I =>
            ((f I).2 j).2 (show ¬ i.1 + (r + 1) ≤ j.1 by omega)
          rw [h0, map_zero]; rfl⟩⟩
      map_add' := fun f₁ f₂ => funext fun J => Subtype.ext <| funext fun j =>
        congrFun (map_add (koszulDel k n r) (fun I => (f₁ I).1 j) (fun I => (f₂ I).1 j)) J
      map_smul' := fun a f => funext fun J => Subtype.ext <| funext fun j => by
        dsimp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk]
        change (∑ x : Fin n, if hx : x ∉ J.1 then
          ksgn k x J.1 • (MvPolynomial.X x *
            ∑ l, (beilinsonEquiv k n a).1 j l * (f ⟨insert x J.1, _⟩).1 l) else 0) =
          ∑ l, (beilinsonEquiv k n a).1 j l *
            (∑ x : Fin n, if hx : x ∉ J.1 then
              ksgn k x J.1 • (MvPolynomial.X x * (f ⟨insert x J.1, _⟩).1 l) else 0)
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∉ J.1
        · simp only [dif_pos hx, Finset.smul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_comm (MvPolynomial.X x)]
        · simp [dif_neg hx] }

private def koszulLd (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ) :
    koszulLX k n i (r + 1) ⟶ koszulLX k n i r :=
  if h1 : i.1 + (r + 1) < n then
    eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 ≫ eqToHom (koszulLX_eq k n i r (by omega)).symm
  else 0

private lemma koszulLd_comp (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ) :
    koszulLd k n i (r + 1) ≫ koszulLd k n i r = 0 := by
  dsimp [koszulLd]
  by_cases h2 : i.1 + (r + 2) < n
  · have h1 : i.1 + (r + 1) < n := by omega
    rw [dif_pos h2, dif_pos h1]
    rw [Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom (koszulLX_eq k n i (r + 1) h1).symm),
      eqToHom_trans, eqToHom_refl, Category.id_comp]
    suffices koszulDelL k n i (r + 1) h2 ≫ koszulDelL k n i r h1 = 0 by
      rw [← Category.assoc (koszulDelL k n i (r + 1) h2), this, zero_comp, comp_zero]
    refine ModuleCat.hom_ext <| LinearMap.ext fun f => funext fun J =>
      Subtype.ext <| funext fun j =>
        congrFun (koszulDel_comp_zero k n r (fun I => (f I).1 j)) J
  · rw [dif_neg h2, zero_comp]

private def koszulLAug (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    koszulLX k n i 0 ⟶ simpleMod k n i :=
  have h0 : i.1 + 0 < n := by simp [i.2]
  have hfin : (⟨i.1 + 0, h0⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
  eqToHom (koszulLX_eq k n i 0 h0) ≫
    piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨i.1 + 0, h0⟩) ⟨∅, Finset.card_empty⟩ ≫
    eqToHom (congrArg (projLMod k n) hfin) ≫ projLAug k n i

private def koszulLComplex (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ChainComplex (ModuleCat.{u} (BeilinsonAlgebra k n)) ℕ :=
  ChainComplex.of (koszulLX k n i) (koszulLd k n i) (koszulLd_comp k n i)

private lemma koszulL_exact_succ (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ)
    (x : (koszulLComplex k n i).X (r + 1))
    (hx : (koszulLComplex k n i).d (r + 1) r x = 0) :
    ∃ y : (koszulLComplex k n i).X (r + 2), (koszulLComplex k n i).d (r + 2) (r + 1) y = x := by
  let C := koszulLComplex k n i
  have hd0 : C.d (r + 1) r = koszulLd k n i r := ChainComplex.of_d _ _ r
  have hd1 : C.d (r + 2) (r + 1) = koszulLd k n i (r + 1) := ChainComplex.of_d _ _ (r + 1)
  rw [hd0] at hx; rw [hd1]
  exact (by
    by_cases h1 : i.1 + (r + 1) < n
    · have h0 : i.1 + r < n := by omega
      have hxEq : C.X (r + 1) = ModuleCat.of (BeilinsonAlgebra k n)
          (ExtIdx n (r + 1) → ProjL k n ⟨i.1 + (r + 1), h1⟩) := dif_pos h1
      let g : ExtIdx n (r + 1) → ProjL k n ⟨i.1 + (r + 1), h1⟩ := (eqToHom hxEq).hom x
      have hg_cyc : ∀ j : Fin n, koszulDel k n r (fun I => (g I).1 j) = 0 := fun j => by
        funext J
        have hd : koszulLd k n i r x = 0 := hx
        dsimp [koszulLd] at hd; rw [dif_pos h1] at hd
        have h3 : (koszulDelL k n i r h1).hom g = 0 := by
          have h2 := (congrArg (eqToHom (koszulLX_eq k n i r h0)).hom hd).trans (map_zero _)
          have hcomp : (eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 ≫
              eqToHom (koszulLX_eq k n i r h0).symm) ≫ eqToHom (koszulLX_eq k n i r h0) =
              eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 := by
            rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          change ((eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 ≫
              eqToHom (koszulLX_eq k n i r h0).symm) ≫ eqToHom (koszulLX_eq k n i r h0)).hom x = 0 at h2
          rw [hcomp] at h2; exact h2
        exact congrArg (fun v : ProjL k n _ => v.1 j) (congrFun h3 J)
      have hex_j : ∀ j : Fin n,
          (j.1 ≤ i.1 + (r + 1) → ∀ I, (g I).1 j = 0) ∧
          (i.1 + (r + 2) ≤ j.1 → ∃ f : ExtIdx n (r + 2) → Poly k n,
            (∀ K, f K ∈ Homog k n (j.1 - (i.1 + (r + 2)))) ∧
            koszulDel k n (r + 1) f = fun I => (g I).1 j) := fun j => by
        refine ⟨fun _ => ?_, fun hge => ?_⟩
        · by_cases hge : i.1 + (r + 1) ≤ j.1
          · obtain ⟨hz, _⟩ := koszulDel_exact_homog k n (r + 1) (j.1 - (i.1 + (r + 1)))
              (by omega) (fun I => (g I).1 j) (fun I => ((g I).2 j).1 hge)
              (fun _ hr' => by cases Nat.succ.inj hr'; exact hg_cyc j)
            exact fun I => congrFun (hz (by omega)) I
          · exact fun I => ((g I).2 j).2 hge
        · have hge1 : i.1 + (r + 1) ≤ j.1 := by omega
          obtain ⟨_, hp⟩ := koszulDel_exact_homog k n (r + 1) (j.1 - (i.1 + (r + 1)))
            (by omega) (fun I => (g I).1 j) (fun I => ((g I).2 j).1 hge1)
            (fun _ hr' => by cases Nat.succ.inj hr'; exact hg_cyc j)
          obtain ⟨f, hf1, hf2⟩ := hp (by omega)
          exact ⟨f, fun K => by
            simpa [show j.1 - (i.1 + (r + 1)) - 1 = j.1 - (i.1 + (r + 2)) by omega] using hf1 K,
            hf2⟩
      by_cases h2 : i.1 + (r + 2) < n
      · choose fj hfj_hom hfj_eq using fun j : { j : Fin n // i.1 + (r + 2) ≤ j.1 } =>
          (hex_j j.1).2 j.2
        let y0 : ExtIdx n (r + 2) → ProjL k n ⟨i.1 + (r + 2), h2⟩ := fun K =>
          ⟨fun j => if hj : i.1 + (r + 2) ≤ j.1 then fj ⟨j, hj⟩ K else 0, fun j =>
            ⟨fun hj => by
              dsimp only; change i.1 + (r + 2) ≤ j.1 at hj; rw [dif_pos hj]; exact hfj_hom ⟨j, hj⟩ K,
             fun hj => dif_neg hj⟩⟩
        have hyEq : C.X (r + 2) = ModuleCat.of (BeilinsonAlgebra k n)
            (ExtIdx n (r + 2) → ProjL k n ⟨i.1 + (r + 2), h2⟩) := dif_pos h2
        refine ⟨eqToHom hyEq.symm y0, ?_⟩
        apply_fun eqToHom hxEq using (ModuleCat.mono_iff_injective _).mp inferInstance
        have hlhs : (eqToHom hxEq).hom ((koszulLd k n i (r + 1)).hom ((eqToHom hyEq.symm).hom y0)) =
            (koszulDelL k n i (r + 1) h2).hom y0 := by
          have hcomp : eqToHom hyEq.symm ≫ koszulLd k n i (r + 1) ≫ eqToHom hxEq =
              koszulDelL k n i (r + 1) h2 := by
            dsimp only [koszulLd]; rw [dif_pos h2]
            exact eqToHom_sandwich hyEq (koszulLX_eq k n i (r + 2) h2)
              (koszulDelL k n i (r + 1) h2) (koszulLX_eq k n i (r + 1) (by omega)) hxEq
          exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) y0
        refine hlhs.trans ?_; funext I; apply Subtype.ext; funext j
        change koszulDel k n (r + 1) (fun K => (y0 K).1 j) I = (g I).1 j
        by_cases hj : i.1 + (r + 2) ≤ j.1
        · rw [show (fun K => (y0 K).1 j) = fj ⟨j, hj⟩ from funext fun _ => dif_pos hj,
            hfj_eq ⟨j, hj⟩]
        · rw [show (fun K => (y0 K).1 j) = 0 from funext fun _ => dif_neg hj,
            map_zero, (hex_j j).1 (by omega) I]; rfl
      · refine ⟨0, ?_⟩
        rw [map_zero]; symm
        apply_fun eqToHom hxEq using (ModuleCat.mono_iff_injective _).mp inferInstance
        rw [map_zero]; funext I; apply Subtype.ext; funext j
        exact (hex_j j).1 (by omega) I
    · have hz : IsZero (C.X (r + 1)) := by
        change IsZero (koszulLX k n i (r + 1))
        dsimp only [koszulLX]; rw [dif_neg h1]; exact ModuleCat.isZero_of_subsingleton _
      refine ⟨0, ?_⟩; rw [map_zero]
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hz.eq_of_src 0 (𝟙 _))) x)

private lemma koszulL_d_aug (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    (koszulLComplex k n i).d 1 0 ≫ koszulLAug k n i = 0 := by
  have hd : (koszulLComplex k n i).d 1 0 = koszulLd k n i 0 :=
    ChainComplex.of_d (koszulLX k n i) (koszulLd k n i) 0
  rw [hd]
  change koszulLd k n i 0 ≫ koszulLAug k n i = (0 : koszulLX k n i 1 ⟶ simpleMod k n i)
  dsimp only [koszulLd, koszulLAug]
  by_cases h1 : i.1 + 1 < n
  · rw [dif_pos h1]
    have h0 : i.1 + 0 < n := by simp [i.2]
    have hfin : (⟨i.1 + 0, h0⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
    rw [← cancel_epi (eqToHom (koszulLX_eq k n i 1 h1).symm)]
    have hsimp : eqToHom (koszulLX_eq k n i 1 h1).symm ≫
        (eqToHom (koszulLX_eq k n i 1 h1) ≫ koszulDelL k n i 0 h1 ≫
          eqToHom (koszulLX_eq k n i 0 h0).symm) ≫
        eqToHom (koszulLX_eq k n i 0 h0) ≫
        piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨i.1 + 0, h0⟩) ⟨∅, Finset.card_empty⟩ ≫
        eqToHom (congrArg (projLMod k n) hfin) ≫ projLAug k n i =
        koszulDelL k n i 0 h1 ≫
          piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨i.1 + 0, h0⟩) ⟨∅, Finset.card_empty⟩ ≫
          eqToHom (congrArg (projLMod k n) hfin) ≫ projLAug k n i := by simp
    rw [hsimp, comp_zero]
    refine ModuleCat.hom_ext <| LinearMap.ext fun f => congrArg SimpleCarrier.mk ?_
    have hvi : ((koszulDelL k n i 0 h1).hom f ⟨∅, Finset.card_empty⟩).1 i = 0 := by
      change koszulDel k n 0 (fun I => (f I).1 i) ⟨∅, Finset.card_empty⟩ = 0
      rw [show (fun I => (f I).1 i) = 0 from
        funext fun I => ((f I).2 i).2 (show ¬ i.1 + 1 ≤ i.1 by omega), map_zero]; rfl
    have hsub : ∀ {p : Fin n} (hp : p = i) (v : ProjL k n p),
        ((eqToHom (congrArg (projLMod k n) hp)).hom v).1 i = v.1 i := by rintro _ rfl _; rfl
    change MvPolynomial.constantCoeff
      (((eqToHom (congrArg (projLMod k n) hfin)).hom
        ((koszulDelL k n i 0 h1).hom f ⟨∅, Finset.card_empty⟩)).1 i) = 0
    rw [hsub hfin, hvi, map_zero]
  · rw [dif_neg h1, zero_comp]

private def koszulRes (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    ProjectiveResolution (simpleMod k n i) :=
  let C := koszulLComplex k n i
  mkModProjRes (koszulLComplex k n i)
    (fun r => by
      dsimp [C, koszulLComplex, koszulLX]; split_ifs with h
      · exact projective_pi _ fun _ => projective_projL k n ⟨i.1 + r, h⟩
      · exact projective_punit _)
    (koszulL_exact_succ k n i) (koszulLAug k n i) (koszulL_d_aug k n i)
    (fun s => by
    have h0 : i.1 + 0 < n := by simp [i.2]
    have hfin : (⟨i.1 + 0, h0⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
    let v : ExtIdx n 0 → ProjL k n ⟨i.1 + 0, h0⟩ := fun _ => s.val • genL k n ⟨i.1 + 0, h0⟩
    refine ⟨eqToHom (koszulLX_eq k n i 0 h0).symm v, ?_⟩
    dsimp [koszulLAug]
    have hval : ((eqToHom (congrArg (projLMod k n) hfin)).hom
        (s.val • genL k n ⟨i.1 + 0, h0⟩)).1 i = MvPolynomial.C s.val := by
      cases hfin; change (s.val • genL k n i).1 i = MvPolynomial.C s.val
      simp [genL, Algebra.smul_def]
    have hcomp : eqToHom (koszulLX_eq k n i 0 h0).symm ≫ koszulLAug k n i =
        piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨i.1 + 0, h0⟩) ⟨∅, Finset.card_empty⟩ ≫
          eqToHom (congrArg (projLMod k n) hfin) ≫ projLAug k n i := by
      dsimp only [koszulLAug]
      rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
    change (eqToHom (koszulLX_eq k n i 0 h0).symm ≫ koszulLAug k n i).hom v = s
    rw [hcomp]
    obtain ⟨sv⟩ := s; refine congrArg SimpleCarrier.mk ?_
    exact (congrArg MvPolynomial.constantCoeff hval).trans
      (MvPolynomial.constantCoeff_C (σ := Fin n) sv))
    (fun x hx => by
    have hd : C.d 1 0 = koszulLd k n i 0 :=
      ChainComplex.of_d (koszulLX k n i) (koszulLd k n i) 0
    rw [hd]
    have h0 : i.1 + 0 < n := by simp [i.2]
    have hfin : (⟨i.1 + 0, h0⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
    have hxEq : C.X 0 = ModuleCat.of (BeilinsonAlgebra k n)
        (ExtIdx n 0 → ProjL k n ⟨i.1 + 0, h0⟩) := dif_pos h0
    let g : ExtIdx n 0 → ProjL k n ⟨i.1 + 0, h0⟩ := eqToHom hxEq x
    have hgi : (g ⟨∅, Finset.card_empty⟩).1 i = 0 := by
      have hhom : (g ⟨∅, Finset.card_empty⟩).1 i ∈ Homog k n 0 := by
        simpa using ((g ⟨∅, Finset.card_empty⟩).2 i).1 (show i.1 + 0 ≤ i.1 by omega)
      have hcc : MvPolynomial.constantCoeff ((g ⟨∅, Finset.card_empty⟩).1 i) = 0 := by
        have h1 : (projLAug k n i (eqToHom (congrArg (projLMod k n) hfin) (g ⟨∅, Finset.card_empty⟩))).val = 0 :=
          congrArg SimpleCarrier.val hx
        clear hx; revert h1; generalize g ⟨∅, Finset.card_empty⟩ = v
        cases hfin; intro h1; exact h1
      rw [homog_zero_eq_C hhom, hcc, map_zero]
    have hg_zero : ∀ (I : ExtIdx n 0) (j : Fin n), j.1 ≤ i.1 → (g I).1 j = 0 := fun I j _ => by
      have hI : I = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp I.2)
      subst hI
      by_cases hji : j = i
      · subst hji; exact hgi
      · exact ((g _).2 j).2 (show ¬ i.1 + 0 ≤ j.1 by have := Fin.val_ne_of_ne hji; omega)
    by_cases h1 : i.1 + 1 < n
    · have hex_j : ∀ j : { j : Fin n // i.1 + 1 ≤ j.1 },
          ∃ f : ExtIdx n 1 → Poly k n,
            (∀ K, f K ∈ Homog k n (j.1.1 - (i.1 + 1))) ∧
            koszulDel k n 0 f = fun I => (g I).1 j.1 := fun j => by
        obtain ⟨_, hp⟩ := koszulDel_exact_homog k n 0 (j.1.1 - i.1) (by omega)
          (fun I => (g I).1 j.1)
          (fun I => by simpa using ((g I).2 j.1).1 (show i.1 + 0 ≤ j.1.1 by omega))
          (fun _ hr => by omega)
        obtain ⟨f, hf1, hf2⟩ := hp (by omega)
        exact ⟨f, fun K => by
          simpa [show j.1.1 - i.1 - 1 = j.1.1 - (i.1 + 1) by omega] using hf1 K, hf2⟩
      choose fj hfj_hom hfj_eq using hex_j
      let y0 : ExtIdx n 1 → ProjL k n ⟨i.1 + 1, h1⟩ := fun K =>
        ⟨fun j => if hj : i.1 + 1 ≤ j.1 then fj ⟨j, hj⟩ K else 0, fun j =>
          ⟨fun hj => by
            dsimp only; change i.1 + 1 ≤ j.1 at hj; rw [dif_pos hj]; exact hfj_hom ⟨j, hj⟩ K,
           fun hj => dif_neg hj⟩⟩
      refine ⟨eqToHom (koszulLX_eq k n i _ h1).symm y0, ?_⟩
      apply_fun eqToHom hxEq using (ModuleCat.mono_iff_injective _).mp inferInstance
      change (eqToHom hxEq).hom ((koszulLd k n i 0).hom ((eqToHom (koszulLX_eq k n i 1 h1).symm).hom y0)) = g
      have hlhs : (eqToHom hxEq).hom ((koszulLd k n i 0).hom
          ((eqToHom (koszulLX_eq k n i 1 h1).symm).hom y0)) = (koszulDelL k n i 0 h1).hom y0 := by
        have hcomp : eqToHom (koszulLX_eq k n i 1 h1).symm ≫ koszulLd k n i 0 ≫ eqToHom hxEq =
            koszulDelL k n i 0 h1 := by
          dsimp only [koszulLd]; rw [dif_pos h1]
          exact eqToHom_sandwich (koszulLX_eq k n i 1 h1) (koszulLX_eq k n i 1 h1)
            (koszulDelL k n i 0 h1) (koszulLX_eq k n i 0 (by omega)) hxEq
        exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) y0
      rw [hlhs]; funext I; apply Subtype.ext; funext j
      change koszulDel k n 0 (fun K => (y0 K).1 j) I = (g I).1 j
      by_cases hj : i.1 + 1 ≤ j.1
      · rw [show (fun K => (y0 K).1 j) = fj ⟨j, hj⟩ from funext fun _ => dif_pos hj,
          hfj_eq ⟨j, hj⟩]
      · rw [show (fun K => (y0 K).1 j) = 0 from funext fun _ => dif_neg hj,
          map_zero, hg_zero I j (by omega)]; rfl
    · refine ⟨0, ?_⟩
      rw [map_zero]; symm
      apply_fun eqToHom hxEq using (ModuleCat.mono_iff_injective _).mp inferInstance
      rw [map_zero]; funext I; apply Subtype.ext; funext j
      exact hg_zero I j (by omega))

/-- Identification of `Hom_{A_n}((koszulRes i).X r, A_n)` with `ExtIdx n r → ProjR (i + r)`. -/
private lemma comp_piIncl_piProj_single {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (F : ι → Type u) [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    {N : ModuleCat.{u} R} (g : ∀ j, ModuleCat.of R (F j) ⟶ N) (j : ι) :
    piIncl F j ≫ (∑ j' : ι, piProj F j' ≫ g j') = g j := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g j) (piIncl_comp_piProj_self F j)).trans (Category.id_comp _))
  · intro j' _ hj'
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g j') (piIncl_comp_piProj_ne F hj'.symm)).trans zero_comp)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_piProj_piIncl_comp {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (F : ι → Type u) [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    {N : ModuleCat.{u} R} (ψ : ModuleCat.of R (∀ j, F j) ⟶ N)
    (g : ∀ j, ModuleCat.of R (F j) ⟶ N) (hg : ∀ j, g j = piIncl F j ≫ ψ) :
    (∑ j : ι, piProj F j ≫ g j) = ψ := by
  trans (∑ j : ι, piProj F j ≫ piIncl F j) ≫ ψ
  · rw [Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hg j, Category.assoc]
  · rw [sum_piProj_comp_piIncl, Category.id_comp]

private lemma eqToHom_cancel_mid {R : Type u} [Ring R] {X Y Z W : ModuleCat.{u} R}
    (f : X ⟶ Y) (h : Z = Y) (g : Y ⟶ W) :
    f ≫ eqToHom h.symm ≫ eqToHom h ≫ g = f ≫ g := by
  cases h; simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_cancel_left {R : Type u} [Ring R] {Y Z W : ModuleCat.{u} R}
    (h : Y = Z) (g : Y ⟶ W) :
    eqToHom h ≫ eqToHom h.symm ≫ g = g := by
  cases h; simp only [eqToHom_refl, Category.id_comp]

private lemma hom_zero_of_epi {R : Type u} [Ring R] {W X Y : ModuleCat.{u} R}
    (e : W ⟶ X) [Epi e] {f : X ⟶ Y} (h : e ≫ f = 0) : f = 0 := by
  rwa [← cancel_epi e, comp_zero]

private def castProjL {k : Type u} [Field k] {n : ℕ} {m₁ m₂ : Fin n} (h : m₁ = m₂) :
    ProjL k n m₁ →ₗ[BeilinsonAlgebra k n] ProjL k n m₂ where
  toFun v := ⟨v.1, h ▸ v.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def koszulCoEquiv (k : Type u) [Field k] (n : ℕ) (i : Fin n) (r : ℕ)
    (h : i.1 + r < n) :
    (koszulLX k n i r ⟶ ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n)) ≃+
      (ExtIdx n r → ProjR k n ⟨i.1 + r, h⟩) where
  toFun φ J := homProjLToRegEquiv k n ⟨i.1 + r, h⟩
    (piIncl (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h⟩) J ≫
      eqToHom (koszulLX_eq k n i r h).symm ≫ φ)
  invFun w := eqToHom (koszulLX_eq k n i r h) ≫
    ∑ J : ExtIdx n r, piProj (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h⟩) J ≫
      (homProjLToRegEquiv k n ⟨i.1 + r, h⟩).symm (w J)
  map_add' φ₁ φ₂ := funext fun J => by
    let F : ExtIdx n r → Type u := fun _ => ProjL k n ⟨i.1 + r, h⟩
    have ha : piIncl F J ≫ eqToHom (koszulLX_eq k n i r h).symm ≫ (φ₁ + φ₂) =
        (piIncl F J ≫ eqToHom (koszulLX_eq k n i r h).symm ≫ φ₁) +
        (piIncl F J ≫ eqToHom (koszulLX_eq k n i r h).symm ≫ φ₂) := by
      rw [Preadditive.comp_add, Preadditive.comp_add]
    exact (congrArg (homProjLToRegEquiv k n ⟨i.1 + r, h⟩) ha).trans (map_add _ _ _)
  left_inv φ :=
    (congrArg (eqToHom (koszulLX_eq k n i r h) ≫ ·)
      (sum_piProj_piIncl_comp (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h⟩)
        (eqToHom (koszulLX_eq k n i r h).symm ≫ φ) _
        fun _ => AddEquiv.symm_apply_apply _ _)).trans
      (eqToHom_cancel_left (koszulLX_eq k n i r h) φ)
  right_inv w := funext fun J => by
    let F : ExtIdx n r → Type u := fun _ => ProjL k n ⟨i.1 + r, h⟩
    have h1 := (eqToHom_cancel_mid (piIncl F J) (koszulLX_eq k n i r h)
      (∑ J' : ExtIdx n r, piProj F J' ≫ (homProjLToRegEquiv k n ⟨i.1 + r, h⟩).symm (w J'))).trans
      (comp_piIncl_piProj_single F (fun J' => (homProjLToRegEquiv k n ⟨i.1 + r, h⟩).symm (w J')) J)
    exact (congrArg (homProjLToRegEquiv k n ⟨i.1 + r, h⟩) h1).trans
      (AddEquiv.apply_symm_apply _ (w J))

private lemma koszulCoEquiv_rightMul {k : Type u} [Field k] {n : ℕ} (i : Fin n) (r : ℕ)
    (h : i.1 + r < n)
    (φ : (koszulRes k n i).complex.X r ⟶
      ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n))
    (a : (BeilinsonAlgebra k n)ᵐᵒᵖ) :
    koszulCoEquiv k n i r h (φ ≫ rightMulHom (BeilinsonAlgebra k n) a.unop) =
      a • koszulCoEquiv k n i r h φ :=
  funext fun J => by
    let e := homProjLToRegEquiv k n ⟨i.1 + r, h⟩
    let ι := piIncl (R := BeilinsonAlgebra k n)
      (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h⟩) J
    let ε := eqToHom (koszulLX_eq k n i r h).symm
    have hL : koszulCoEquiv k n i r h (φ ≫ rightMulHom (BeilinsonAlgebra k n) a.unop) J =
        e (ι ≫ ε ≫ (φ ≫ rightMulHom (BeilinsonAlgebra k n) a.unop)) := rfl
    have hR : (a • koszulCoEquiv k n i r h φ) J = a • e (ι ≫ ε ≫ φ) := rfl
    rw [hL, hR, ← homProjLToReg_rightMul]; congr 1

private def codelR (k : Type u) [Field k] (n r : ℕ) (m : ℕ) (hm1 : m + 1 < n) :
    (ExtIdx n r → ProjR k n ⟨m, by omega⟩) →ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ]
      (ExtIdx n (r + 1) → ProjR k n ⟨m + 1, hm1⟩) where
  toFun w I := ⟨fun s => koszulCodel k n r (fun J => (w J).1 s) I, fun s =>
    ⟨fun hs => by
      dsimp only; change s.1 ≤ m + 1 at hs
      by_cases hsm : s.1 ≤ m
      · have hh := koszulCodel_homog k (fun J => ((w J).2 s).1 hsm) I
        rwa [show m - s.1 + 1 = m + 1 - s.1 by omega] at hh
      · rw [show (fun J => (w J).1 s) = 0 from funext fun J => ((w J).2 s).2 hsm, map_zero]
        exact Submodule.zero_mem _,
     fun hs => by
      dsimp only; change ¬ s.1 ≤ m + 1 at hs
      rw [show (fun J => (w J).1 s) = 0 from
        funext fun J => ((w J).2 s).2 (show ¬ s.1 ≤ m by omega), map_zero]; rfl⟩⟩
  map_add' w₁ w₂ := funext fun I => Subtype.ext <| funext fun s =>
    congrFun (map_add (koszulCodel k n r) (fun J => (w₁ J).1 s) (fun J => (w₂ J).1 s)) I
  map_smul' a w := funext fun I => Subtype.ext <| funext fun s => by
    dsimp only [RingHom.id_apply, koszulCodel, LinearMap.coe_mk, AddHom.coe_mk]
    change (∑ x : Fin n, if hx : x ∈ I.1 then
      ksgn k x (I.1.erase x) • (MvPolynomial.X x *
        ∑ l, (w ⟨I.1.erase x, _⟩).1 l * (beilinsonEquiv k n a.unop).1 l s) else 0) =
      ∑ l, (∑ x : Fin n, if hx : x ∈ I.1 then
        ksgn k x (I.1.erase x) • (MvPolynomial.X x * (w ⟨I.1.erase x, _⟩).1 l) else 0) *
        (beilinsonEquiv k n a.unop).1 l s
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ I.1
    · simp only [dif_pos hx, Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc, mul_assoc]
    · simp [dif_neg hx]

private lemma koszulCoEquiv_precomp_d {k : Type u} [Field k] {n : ℕ} (i : Fin n) (r : ℕ)
    (h1 : i.1 + (r + 1) < n)
    (φ : (koszulRes k n i).complex.X r ⟶
      ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n)) :
    koszulCoEquiv k n i (r + 1) h1 ((koszulRes k n i).complex.d (r + 1) r ≫ φ) =
      codelR k n r (i.1 + r) h1 (koszulCoEquiv k n i r (by omega) φ) := by
  have h0 : i.1 + r < n := by omega
  set w := koszulCoEquiv k n i r h0 φ
  rw [show φ = (koszulCoEquiv k n i r h0).symm w from
    ((koszulCoEquiv k n i r h0).left_inv φ).symm]
  funext I; apply Subtype.ext; funext s
  have hd : (koszulRes k n i).complex.d (r + 1) r = koszulLd k n i r :=
    ChainComplex.of_d (koszulLX k n i) (koszulLd k n i) r
  have hred : piIncl (fun _ : ExtIdx n (r + 1) => ProjL k n ⟨i.1 + (r + 1), h1⟩) I ≫
      eqToHom (koszulLX_eq k n i (r + 1) h1).symm ≫ (koszulRes k n i).complex.d (r + 1) r ≫
      (koszulCoEquiv k n i r h0).symm w =
      ∑ J : ExtIdx n r, piIncl _ I ≫ koszulDelL k n i r h1 ≫ piProj _ J ≫
        (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J) := by
    rw [hd]; dsimp only [koszulCoEquiv, koszulLd]; rw [dif_pos h1]
    have h1' : eqToHom (koszulLX_eq k n i (r + 1) h1).symm ≫
        (eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 ≫
          eqToHom (koszulLX_eq k n i r h0).symm) ≫
        eqToHom (koszulLX_eq k n i r h0) ≫
        (∑ J : ExtIdx n r, piProj _ J ≫ (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J)) =
        koszulDelL k n i r h1 ≫
          (∑ J : ExtIdx n r, piProj _ J ≫ (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J)) := by
      rw [Category.assoc (eqToHom (koszulLX_eq k n i (r + 1) h1)),
        eqToHom_cancel_left (koszulLX_eq k n i (r + 1) h1).symm,
        Category.assoc (koszulDelL k n i r h1),
        eqToHom_cancel_left (koszulLX_eq k n i r h0).symm]
    have hass : piIncl (fun _ : ExtIdx n (r + 1) => ProjL k n ⟨i.1 + (r + 1), h1⟩) I ≫
        eqToHom (koszulLX_eq k n i (r + 1) h1).symm ≫
        (eqToHom (koszulLX_eq k n i (r + 1) h1) ≫ koszulDelL k n i r h1 ≫
          eqToHom (koszulLX_eq k n i r h0).symm) ≫
        eqToHom (koszulLX_eq k n i r h0) ≫
        (∑ J : ExtIdx n r, piProj _ J ≫ (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J)) =
        piIncl _ I ≫ koszulDelL k n i r h1 ≫
          (∑ J : ExtIdx n r, piProj _ J ≫ (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J)) :=
      congrArg (piIncl _ I ≫ ·) h1'
    refine hass.trans ?_
    rw [Preadditive.comp_sum, Preadditive.comp_sum]
  have hred' := congrArg (fun f => (homProjLToRegEquiv k n ⟨i.1 + (r + 1), h1⟩ f).1 s) hred
  refine hred'.trans ?_
  have hms := _root_.map_sum (homProjLToRegEquiv k n ⟨i.1 + (r + 1), h1⟩)
    (fun J : ExtIdx n r =>
      piIncl (fun _ : ExtIdx n (r + 1) => ProjL k n ⟨i.1 + (r + 1), h1⟩) I ≫
        koszulDelL k n i r h1 ≫
        piProj (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h0⟩) J ≫
        (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J)) Finset.univ
  refine (congrArg (fun q => q.1 s) hms).trans ?_
  have hval_s : ∀ (g : ExtIdx n r → ProjR k n ⟨i.1 + (r + 1), h1⟩),
      (∑ J, g J).1 s = ∑ J, (g J).1 s := fun g => by
    change ((Submodule.subtype _).toAddMonoidHom (∑ J, g J)) s = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hval_s]
  dsimp only [codelR, koszulCodel, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ J : ExtIdx n r,
      (homProjLToRegEquiv k n ⟨i.1 + (r + 1), h1⟩
        (piIncl (fun _ : ExtIdx n (r + 1) => ProjL k n ⟨i.1 + (r + 1), h1⟩) I ≫
          koszulDelL k n i r h1 ≫
          piProj (fun _ : ExtIdx n r => ProjL k n ⟨i.1 + r, h0⟩) J ≫
          (homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J))).1 s =
      (((koszulDelL k n i r h1).hom (Pi.single I (genL k n ⟨i.1 + (r + 1), h1⟩)) J).1
        ⟨i.1 + (r + 1), h1⟩) * (w J).1 s := fun J => by
    have ha := homProjLToReg_apply ⟨i.1 + r, h0⟩
      ((homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).symm (w J))
      ((koszulDelL k n i r h1).hom (Pi.single I (genL k n ⟨i.1 + (r + 1), h1⟩)) J)
      ⟨i.1 + (r + 1), h1⟩ s
    rw [(homProjLToRegEquiv k n ⟨i.1 + r, h0⟩).apply_symm_apply] at ha
    exact ha
  refine (Finset.sum_congr rfl fun J _ => hterm J).trans ?_
  change (∑ J : ExtIdx n r, (∑ x : Fin n, if hx : x ∉ J.1 then
    ksgn k x J.1 • (MvPolynomial.X x *
      ((Pi.single I (genL k n ⟨i.1 + (r + 1), h1⟩) :
        ExtIdx n (r + 1) → ProjL k n ⟨i.1 + (r + 1), h1⟩)
        ⟨insert x J.1, by rw [Finset.card_insert_of_notMem hx, J.2]⟩).1
        ⟨i.1 + (r + 1), h1⟩) else 0) * (w J).1 s) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ I.1
  · rw [dif_pos hx, Finset.sum_eq_single ⟨I.1.erase x, by
      rw [Finset.card_erase_of_mem hx, I.2]; rfl⟩]
    · have hnot : x ∉ I.1.erase x := Finset.notMem_erase x I.1
      rw [dif_pos hnot]
      have hins : (⟨insert x (I.1.erase x), by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hx, I.2]; rfl⟩ :
          ExtIdx n (r + 1)) = I := Subtype.ext (Finset.insert_erase hx)
      rw [hins, Pi.single_eq_same]
      have hg1 : (genL k n ⟨i.1 + (r + 1), h1⟩).1 ⟨i.1 + (r + 1), h1⟩ = 1 := if_pos rfl
      rw [hg1, mul_one, smul_mul_assoc]
    · intro J _ hJ
      by_cases hxJ : x ∉ J.1
      · rw [dif_pos hxJ]
        have hne : (⟨insert x J.1, by rw [Finset.card_insert_of_notMem hxJ, J.2]⟩ :
            ExtIdx n (r + 1)) ≠ I := fun hc => hJ <| Subtype.ext <| by
          have hcv : insert x J.1 = I.1 := congrArg Subtype.val hc
          change J.1 = I.1.erase x; rw [← hcv, Finset.erase_insert hxJ]
        rw [Pi.single_eq_of_ne hne]; simp
      · rw [dif_neg hxJ, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hx]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hxJ : x ∉ J.1
    · rw [dif_pos hxJ]
      have hne : (⟨insert x J.1, by rw [Finset.card_insert_of_notMem hxJ, J.2]⟩ :
          ExtIdx n (r + 1)) ≠ I := fun hc =>
        hx (congrArg Subtype.val hc ▸ Finset.mem_insert_self x J.1)
      rw [Pi.single_eq_of_ne hne]; simp
    · rw [dif_neg hxJ, zero_mul]

private lemma simple_ext_reg_zero_of_lt (k : Type u) [Field k] {n : ℕ} (i : Fin n)
    {q : ℕ} (hq : q < gStd n i) :
    Subsingleton (Ext.{u} (simpleMod k n i)
      (ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n)) q) := by
  have := i.2; dsimp [gStd] at hq
  have hq0 : i.1 + q < n := by omega
  have hq1 : i.1 + (q + 1) < n := by omega
  refine Subsingleton.intro fun α β => ?_
  suffices ∀ γ : Ext.{u} (simpleMod k n i)
      (ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n)) q, γ = 0 by
    rw [this α, this β]
  intro γ
  obtain ⟨φ, hφ, rfl⟩ := (koszulRes k n i).extMk_surjective γ (q + 1) rfl
  let w := koszulCoEquiv k n i q hq0 φ
  have hcyc : ∀ s : Fin n, koszulCodel k n q (fun J => (w J).1 s) = 0 := fun s => funext fun I => by
    have h1 := koszulCoEquiv_precomp_d i q hq1 φ
    exact congrArg (fun v : ProjR k n _ => v.1 s)
      (congrFun (h1.symm.trans ((congrArg (koszulCoEquiv k n i (q + 1) hq1) hφ).trans (map_zero _))) I)
  cases q with
  | zero =>
      have hw0 : w = 0 := funext fun J => Subtype.ext <| funext fun s => by
        by_cases hs : s.1 ≤ i.1 + 0
        · obtain ⟨hz, _⟩ := koszulCodel_exact_homog k (by omega : 0 < n) (i.1 + 0 - s.1)
            (fun J => (w J).1 s) (fun J => ((w J).2 s).1 hs) (hcyc s)
          exact congrFun (hz rfl) J
        · exact ((w J).2 s).2 hs
      have hφ0 : φ = 0 := (koszulCoEquiv k n i 0 hq0).injective (hw0.trans (map_zero _).symm)
      subst hφ0; exact (koszulRes k n i).extMk_zero 1 rfl
  | succ q' =>
      rw [(koszulRes k n i).extMk_eq_zero_iff φ (q' + 2) rfl hφ q' rfl]
      have hq' : i.1 + q' < n := by omega
      have hex_s : ∀ s : Fin n,
          (i.1 + q' < s.1 → ∀ I, (w I).1 s = 0) ∧
          (s.1 ≤ i.1 + q' → ∃ u : ExtIdx n q' → Poly k n,
            (∀ J, u J ∈ Homog k n (i.1 + q' - s.1)) ∧
            koszulCodel k n q' u = fun I => (w I).1 s) := fun s => by
        refine ⟨fun _ => ?_, fun hle => ?_⟩
        · by_cases hle1 : s.1 ≤ i.1 + (q' + 1)
          · obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k (by omega : q' + 1 < n)
              (i.1 + (q' + 1) - s.1) (fun I => (w I).1 s) (fun I => ((w I).2 s).1 hle1) (hcyc s)
            exact fun I => congrFun ((hsucc q' rfl).1 (by omega)) I
          · exact fun I => ((w I).2 s).2 hle1
        · have hle1 : s.1 ≤ i.1 + (q' + 1) := by omega
          obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k (by omega : q' + 1 < n)
            (i.1 + (q' + 1) - s.1) (fun I => (w I).1 s) (fun I => ((w I).2 s).1 hle1) (hcyc s)
          obtain ⟨u, hu1, hu2⟩ := (hsucc q' rfl).2 (by omega)
          exact ⟨u, fun J => by
            simpa [show i.1 + (q' + 1) - s.1 - 1 = i.1 + q' - s.1 by omega] using hu1 J, hu2⟩
      choose us hus_hom hus_eq using fun s : { s : Fin n // s.1 ≤ i.1 + q' } => (hex_s s.1).2 s.2
      let u0 : ExtIdx n q' → ProjR k n ⟨i.1 + q', hq'⟩ := fun J =>
        ⟨fun s => if hs : s.1 ≤ i.1 + q' then us ⟨s, hs⟩ J else 0, fun s =>
          ⟨fun hs => by
            dsimp only; change s.1 ≤ i.1 + q' at hs; rw [dif_pos hs]; exact hus_hom ⟨s, hs⟩ J,
           fun hs => dif_neg hs⟩⟩
      refine ⟨(koszulCoEquiv k n i q' hq').symm u0, ?_⟩
      apply (koszulCoEquiv k n i (q' + 1) hq0).injective
      refine (koszulCoEquiv_precomp_d i q' hq0 ((koszulCoEquiv k n i q' hq').symm u0)).trans ?_
      rw [AddEquiv.apply_symm_apply]
      funext I; apply Subtype.ext; funext s
      change koszulCodel k n q' (fun J => (u0 J).1 s) I = (w I).1 s
      by_cases hs : s.1 ≤ i.1 + q'
      · rw [show (fun J => (u0 J).1 s) = us ⟨s, hs⟩ from funext fun _ => dif_pos hs,
          hus_eq ⟨s, hs⟩]
      · rw [show (fun J => (u0 J).1 s) = 0 from funext fun _ => dif_neg hs,
          map_zero, (hex_s s).1 (by omega) I]; rfl

/-- Explicit cokernel model `CokerCarrier k n hn i` of `U_{S_i} = Ext_{A_n}^{g_i}(S_i, A_n)`. -/
private abbrev TopCo (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Type u :=
  ExtIdx n (gStd n i) → ProjR k n ⟨n - 1, by omega⟩

private def coboundSub (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    Submodule (BeilinsonAlgebra k n)ᵐᵒᵖ (TopCo k n hn i) where
  carrier := { w | (gStd n i = 0 → w = 0) ∧
    ∀ (g' : ℕ) (hg : gStd n i = g' + 1),
      ∃ u : ExtIdx n g' → ProjR k n ⟨n - 2, by omega⟩,
        ∀ (I : ExtIdx n (gStd n i)) (s : Fin n),
          koszulCodel k n g' (fun J => (u J).1 s) ⟨I.1, I.2.trans hg⟩ = (w I).1 s }
  zero_mem' := ⟨fun _ => rfl, fun g' _ => ⟨0, fun _ _ =>
    congrFun (map_zero (koszulCodel k n g')) _⟩⟩
  add_mem' {w₁ w₂} h₁ h₂ :=
    ⟨fun h0 => by rw [h₁.1 h0, h₂.1 h0, add_zero],
     fun g' hg => by
      obtain ⟨u₁, hu₁⟩ := h₁.2 g' hg
      obtain ⟨u₂, hu₂⟩ := h₂.2 g' hg
      exact ⟨u₁ + u₂, fun I s => by
        change koszulCodel k n g' ((fun J => (u₁ J).1 s) + (fun J => (u₂ J).1 s)) _ =
          (w₁ I).1 s + (w₂ I).1 s
        rw [map_add, Pi.add_apply, hu₁, hu₂]⟩⟩
  smul_mem' a {w} hw :=
    ⟨fun h0 => by rw [hw.1 h0, smul_zero],
     fun g' hg => by
      obtain ⟨u, hu⟩ := hw.2 g' hg
      refine ⟨a • u, fun I s => ?_⟩
      have h1 := congrArg (fun v : ProjR k n _ => v.1 s)
        (congrFun (map_smul (codelR k n g' (n - 2) (by omega)) a u) ⟨I.1, I.2.trans hg⟩)
      exact h1.trans (by
        change (∑ l, koszulCodel k n g' (fun J => (u J).1 l) _ * _) =
          ∑ l, (w I).1 l * _
        exact Finset.sum_congr rfl fun l _ => by rw [hu I l])⟩

private lemma mem_coboundSub_zero {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hg : gStd n i = 0) (w : TopCo k n hn i) :
    w ∈ coboundSub k n hn i ↔ w = 0 :=
  ⟨fun h => h.1 hg, fun h => h ▸ Submodule.zero_mem _⟩

private lemma mem_coboundSub_succ {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    {g' : ℕ} (hg : gStd n i = g' + 1) (w : TopCo k n hn i) :
    w ∈ coboundSub k n hn i ↔
      ∃ u : ExtIdx n g' → ProjR k n ⟨n - 2, by omega⟩,
        ∀ (I : ExtIdx n (gStd n i)) (s : Fin n),
          koszulCodel k n g' (fun J => (u J).1 s) ⟨I.1, I.2.trans hg⟩ = (w I).1 s :=
  ⟨fun h => h.2 g' hg, fun ⟨u, hu⟩ =>
    ⟨fun h0 => by omega, fun g'' hg'' => by
      have heq : g'' = g' := by omega
      subst heq; exact ⟨u, hu⟩⟩⟩

private abbrev CokerCarrier (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Type u :=
  TopCo k n hn i ⧸ coboundSub k n hn i

private def cokerMod (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (CokerCarrier k n hn i)

private instance instFiniteCoker (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    Module.Finite (BeilinsonAlgebra k n)ᵐᵒᵖ (CokerCarrier k n hn i) :=
  Module.Finite.quotient _ _

private lemma coker_algebraMap_smul {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (c : k) (w : TopCo k n hn i) :
    (algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c) •
      (Submodule.Quotient.mk w : CokerCarrier k n hn i) =
      Submodule.Quotient.mk (c • w) := by
  rw [← Submodule.Quotient.mk_smul]
  congr 1; funext I; exact projR_algebraMap_smul c (w I)

private def castProjR {k : Type u} [Field k] {n : ℕ} {m₁ m₂ : Fin n} (h : m₁ = m₂) :
    ProjR k n m₁ →ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ] ProjR k n m₂ where
  toFun v := ⟨v.1, h ▸ v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma castProjR_val {k : Type u} [Field k] {n : ℕ} {m₁ m₂ : Fin n} (h : m₁ = m₂)
    (v : ProjR k n m₁) (s : Fin n) : (castProjR h v).1 s = v.1 s := rfl

private lemma castProjR_symm {k : Type u} [Field k] {n : ℕ} {m₁ m₂ : Fin n} (h : m₁ = m₂)
    (v : ProjR k n m₁) : castProjR h.symm (castProjR h v) = v := rfl

/-- Explicit `A_nᵐᵒᵖ`-linear isomorphism `U_{S_i} ≃ₗ[A_nᵐᵒᵖ] CokerCarrier k n hn i`. -/
private def dualEquivCoker (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ExtDualCarrier (BeilinsonAlgebra k n) (simpleMod k n i) (gStd n i) ≃ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ]
      CokerCarrier k n hn i := by
  have := i.2
  have htop : i.1 + gStd n i < n := by dsimp [gStd]; omega
  have hfin : (⟨i.1 + gStd n i, htop⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp [gStd]; omega)
  have hzero_next : IsZero ((koszulRes k n i).complex.X (gStd n i + 1)) := by
    change IsZero (koszulLX k n i (gStd n i + 1))
    dsimp [koszulLX]; rw [dif_neg (by dsimp [gStd]; omega)]
    exact ModuleCat.isZero_of_subsingleton _
  let liftTop : TopCo k n hn i →ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ]
      ExtDualCarrier (BeilinsonAlgebra k n) (simpleMod k n i) (gStd n i) :=
    { toFun := fun w => ⟨(koszulRes k n i).extMk
        ((koszulCoEquiv k n i (gStd n i) htop).symm (fun I => castProjR hfin.symm (w I)))
        (gStd n i + 1) rfl (hzero_next.eq_of_src _ _)⟩
      map_add' := fun w₁ w₂ => congrArg ExtDualCarrier.mk <| by
        have hadd : (fun I => castProjR hfin.symm ((w₁ + w₂) I)) =
            (fun I => castProjR hfin.symm (w₁ I)) + (fun I => castProjR hfin.symm (w₂ I)) :=
          funext fun _ => map_add (castProjR hfin.symm) _ _
        rw [hadd, map_add]
        exact ((koszulRes k n i).add_extMk
          ((koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm (w₁ I))
          ((koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm (w₂ I))
          (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) (hzero_next.eq_of_src _ _)).symm
      map_smul' := fun a w => congrArg ExtDualCarrier.mk <| by
        let f1 := (koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm ((a • w) I)
        let f0 := (koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm (w I)
        have hsm : ((koszulRes k n i).extMk f0 (gStd n i + 1) rfl (hzero_next.eq_of_src _ _)).comp
            (Ext.mk₀ (rightMulHom (BeilinsonAlgebra k n) a.unop)) (add_zero (gStd n i)) =
            (koszulRes k n i).extMk (f0 ≫ rightMulHom (BeilinsonAlgebra k n) a.unop)
              (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) :=
          (koszulRes k n i).extMk_comp_mk₀ f0 (gStd n i + 1) rfl (hzero_next.eq_of_src _ _)
            (rightMulHom (BeilinsonAlgebra k n) a.unop)
        refine Eq.trans ?_ hsm.symm
        congr 1
        apply (koszulCoEquiv k n i (gStd n i) htop).injective
        rw [(koszulCoEquiv k n i (gStd n i) htop).apply_symm_apply]
        refine Eq.trans ?_ (koszulCoEquiv_rightMul i (gStd n i) htop f0 a).symm
        rw [(koszulCoEquiv k n i (gStd n i) htop).apply_symm_apply]
        funext I; exact Subtype.ext rfl }
  have hker : ∀ w : TopCo k n hn i, liftTop w = 0 ↔ w ∈ coboundSub k n hn i := fun w => by
    have hiff : liftTop w = 0 ↔
        (koszulRes k n i).extMk
          ((koszulCoEquiv k n i (gStd n i) htop).symm (fun I => castProjR hfin.symm (w I)))
          (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) = 0 :=
      ⟨fun h => congrArg ExtDualCarrier.val h, fun h => congrArg ExtDualCarrier.mk h⟩
    rw [hiff]
    rcases Nat.eq_zero_or_pos (gStd n i) with hg0 | hgpos
    · rw [mem_coboundSub_zero hn hg0]
      refine ⟨fun h => ?_, fun h => by
        subst h
        have h0 : (fun I : ExtIdx n (gStd n i) => castProjR hfin.symm ((0 : TopCo k n hn i) I)) = 0 :=
          funext fun _ => Subtype.ext rfl
        change (koszulRes k n i).extMk ((koszulCoEquiv k n i (gStd n i) htop).symm
          (fun I => castProjR hfin.symm ((0 : TopCo k n hn i) I))) (gStd n i + 1) rfl _ = 0
        rw [h0, map_zero]; exact (koszulRes k n i).extMk_zero (gStd n i + 1) rfl⟩
      have h0gen : ∀ (g : ℕ) (hg : g = 0)
          (f : (koszulRes k n i).complex.X g ⟶
            ModuleCat.of (BeilinsonAlgebra k n) (BeilinsonAlgebra k n))
          (hf : (koszulRes k n i).complex.d (g + 1) g ≫ f = 0),
          (koszulRes k n i).extMk f (g + 1) rfl hf = 0 → f = 0 := by
        rintro _ rfl f hf h0; exact extMk_zero_eq_zero (koszulRes k n i) f hf h0
      have hφ0 := h0gen (gStd n i) hg0 _ (hzero_next.eq_of_src _ _) h
      have hw' := congrArg (koszulCoEquiv k n i (gStd n i) htop) hφ0
      rw [(koszulCoEquiv k n i (gStd n i) htop).apply_symm_apply] at hw'
      have hw'' : (fun I => castProjR hfin.symm (w I)) = 0 :=
        hw'.trans (map_zero (koszulCoEquiv k n i (gStd n i) htop))
      clear hw'; have hw' := hw''
      funext I; apply Subtype.ext; funext s
      have hI : (castProjR hfin.symm (w I)).1 s = 0 :=
        congrArg (fun v : ProjR k n _ => v.1 s) (congrFun hw' I)
      exact hI
    · obtain ⟨g', hg'⟩ : ∃ g', gStd n i = g' + 1 := ⟨gStd n i - 1, by omega⟩
      rw [mem_coboundSub_succ hn hg']
      refine ((koszulRes k n i).extMk_eq_zero_iff
        ((koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm (w I))
        (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) g' (by omega)).trans ?_
      have hsub : i.1 + g' < n := by dsimp [gStd] at hg'; omega
      have hfin' : (⟨i.1 + g', hsub⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp [gStd] at hg' ⊢; omega)
      have hval1 : ∀ (m : ℕ) (ht : i.1 + m < n)
          (hf : (⟨i.1 + m, ht⟩ : Fin n) = ⟨n - 1, by omega⟩)
          (v : ProjR k n ⟨n - 1, by omega⟩) (s : Fin n),
          (castProjR hf.symm v).1 s = v.1 s := fun _ _ _ _ _ => rfl
      have hval2 : ∀ (v : ProjR k n ⟨i.1 + g', hsub⟩) (s : Fin n),
          (castProjR hfin' v).1 s = v.1 s := fun _ _ => rfl
      have hval2' : ∀ (v : ProjR k n ⟨n - 2, by omega⟩) (s : Fin n),
          (castProjR hfin'.symm v).1 s = v.1 s := fun _ _ => rfl
      refine ⟨fun ⟨ψ, hψ⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
      · refine ⟨fun J => castProjR hfin' (koszulCoEquiv k n i g' hsub ψ J), fun I s => ?_⟩
        rw [show (fun J => (castProjR hfin' (koszulCoEquiv k n i g' hsub ψ J)).1 s) =
            fun J => (koszulCoEquiv k n i g' hsub ψ J).1 s from funext fun _ => hval2 _ s]
        have htop' : i.1 + (g' + 1) < n := hg' ▸ htop
        have hcd := congrArg (fun v : ProjR k n _ => v.1 s)
          (congrFun (koszulCoEquiv_precomp_d i g' htop' ψ).symm ⟨I.1, I.2.trans hg'⟩)
        change koszulCodel k n g' _ _ = _ at hcd
        rw [hcd]
        have h1gen : ∀ (g : ℕ) (hg : g = g' + 1) (ht : i.1 + g < n)
            (ht' : i.1 + (g' + 1) < n)
            (hf : (⟨i.1 + g, ht⟩ : Fin n) = ⟨n - 1, by omega⟩)
            (w1 : ExtIdx n g → ProjR k n ⟨n - 1, by omega⟩) (I1 : ExtIdx n g),
            (koszulRes k n i).complex.d g g' ≫ ψ =
              (koszulCoEquiv k n i g ht).symm (fun K => castProjR hf.symm (w1 K)) →
            (koszulCoEquiv k n i (g' + 1) ht'
              ((koszulRes k n i).complex.d (g' + 1) g' ≫ ψ) ⟨I1.1, I1.2.trans hg⟩).1 s =
              (w1 I1).1 s := by
          rintro _ rfl ht _ hf w1 I1 hψ1
          have happ := (koszulCoEquiv k n i (g' + 1) ht).apply_symm_apply
            (fun K => castProjR hf.symm (w1 K))
          exact (congrArg (fun v : ProjR k n _ => v.1 s)
            (congrFun ((congrArg (koszulCoEquiv k n i (g' + 1) ht) hψ1).trans happ) I1)).trans
            (hval1 (g' + 1) ht hf (w1 I1) s)
        exact h1gen (gStd n i) hg' htop htop' hfin w I hψ
      · refine ⟨(koszulCoEquiv k n i g' hsub).symm (fun J => castProjR hfin'.symm (u J)), ?_⟩
        have h2gen : ∀ (g : ℕ) (hg : g = g' + 1) (ht : i.1 + g < n)
            (hf : (⟨i.1 + g, ht⟩ : Fin n) = ⟨n - 1, by omega⟩)
            (w1 : ExtIdx n g → ProjR k n ⟨n - 1, by omega⟩),
            (∀ (I1 : ExtIdx n g) (s : Fin n),
              koszulCodel k n g' (fun J => (u J).1 s) ⟨I1.1, I1.2.trans hg⟩ = (w1 I1).1 s) →
            (koszulRes k n i).complex.d g g' ≫
              (koszulCoEquiv k n i g' hsub).symm (fun J => castProjR hfin'.symm (u J)) =
              (koszulCoEquiv k n i g ht).symm (fun I1 => castProjR hf.symm (w1 I1)) := by
          rintro _ rfl ht hf w1 hu1
          apply (koszulCoEquiv k n i (g' + 1) ht).injective
          refine (koszulCoEquiv_precomp_d i g' ht _).trans
            (Eq.trans ?_ ((koszulCoEquiv k n i (g' + 1) ht).apply_symm_apply _).symm)
          rw [(koszulCoEquiv k n i g' hsub).apply_symm_apply]
          funext I1; apply Subtype.ext; funext s
          exact (hu1 I1 s).trans (hval1 (g' + 1) ht hf (w1 I1) s).symm
        exact h2gen (gStd n i) hg' htop hfin w hu
  refine (LinearEquiv.ofBijective
    ((coboundSub k n hn i).liftQ liftTop fun w hw => (hker w).mpr hw) ⟨?_, ?_⟩).symm
  · intro x y hxy
    obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ← hker, map_sub]
    exact sub_eq_zero.mpr hxy
  · rintro ⟨α⟩
    obtain ⟨φ, _, rfl⟩ := (koszulRes k n i).extMk_surjective α (gStd n i + 1) rfl
    let w : TopCo k n hn i := fun I => castProjR hfin (koszulCoEquiv k n i (gStd n i) htop φ I)
    refine ⟨Submodule.Quotient.mk w, congrArg ExtDualCarrier.mk ?_⟩
    have hw : (koszulCoEquiv k n i (gStd n i) htop).symm (fun I => castProjR hfin.symm (w I)) = φ := by
      have h1 : (fun I => castProjR hfin.symm (w I)) = koszulCoEquiv k n i (gStd n i) htop φ :=
        funext fun _ => Subtype.ext rfl
      rw [h1]; exact (koszulCoEquiv k n i (gStd n i) htop).left_inv φ
    change (koszulRes k n i).extMk
      ((koszulCoEquiv k n i (gStd n i) htop).symm fun I => castProjR hfin.symm (w I))
      (gStd n i + 1) rfl _ = _
    congr 1

/-- Evaluation at top vertex `n - 1` on `CokerCarrier k n hn i` (vanishes on coboundaries). -/
private def cokerTopEval (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (x : CokerCarrier k n hn i) : ExtVec k n (gStd n i) :=
  Quotient.liftOn' x
    (fun w I => MvPolynomial.constantCoeff ((w I).1 ⟨n - 1, by omega⟩))
    (fun w₁ w₂ h => by
      have hmem : w₁ - w₂ ∈ coboundSub k n hn i := (Submodule.quotientRel_def _).mp h
      have hzero : ∀ w ∈ coboundSub k n hn i, ∀ I,
          (w I).1 ⟨n - 1, by omega⟩ = 0 := fun w hw I => by
        rcases Nat.eq_zero_or_pos (gStd n i) with hg0 | hgpos
        · rw [(mem_coboundSub_zero hn hg0 w).mp hw]; rfl
        · obtain ⟨g', hg'⟩ : ∃ g', gStd n i = g' + 1 := ⟨gStd n i - 1, by omega⟩
          obtain ⟨u, hu⟩ := (mem_coboundSub_succ hn hg' w).mp hw
          rw [← hu I ⟨n - 1, by omega⟩,
            show (fun J => (u J).1 ⟨n - 1, by omega⟩) = 0 from funext fun J =>
              ((u J).2 ⟨n - 1, by omega⟩).2 (show ¬ n - 1 ≤ n - 2 by omega), map_zero]; rfl
      funext I
      have hd : (w₁ I).1 ⟨n - 1, by omega⟩ - (w₂ I).1 ⟨n - 1, by omega⟩ = 0 :=
        hzero (w₁ - w₂) hmem I
      rw [sub_eq_zero.mp hd])

/-- Every simple module `S_i` of `A_n` (`n ≥ 2`) is perfect of grade `gStd n i = n - 1 - i`. -/
private lemma simple_isPerfect (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsPerfectModule (BeilinsonAlgebra k n) (simpleMod k n i) (gStd n i) := by
  refine perfect_of_grade_le ⟨fun q hq => simple_ext_reg_zero_of_lt k i hq, ?_⟩
    (hasProjDimLE_of_res (koszulRes k n i) (gStd n i) fun q hq => by
      change IsZero (koszulLX k n i q); dsimp [koszulLX]
      rw [dif_neg (by have := i.2; dsimp [gStd] at hq; omega)]
      exact ModuleCat.isZero_of_subsingleton _)
  obtain ⟨I₀⟩ := nonempty_extIdx (show gStd n i ≤ n by dsimp [gStd]; omega)
  let x : CokerCarrier k n hn i := Submodule.Quotient.mk (fun _ => genR k n ⟨n - 1, by omega⟩)
  have hx : x ≠ 0 := fun h => by
    have h1 : cokerTopEval k n hn i x I₀ = cokerTopEval k n hn i 0 I₀ := by rw [h]
    change MvPolynomial.constantCoeff ((genR k n ⟨n - 1, by omega⟩).1 ⟨n - 1, by omega⟩) = 0 at h1
    simp [genR] at h1
  exact ⟨⟨((dualEquivCoker k n hn i).symm x).val, 0, fun h =>
    hx ((dualEquivCoker k n hn i).symm.injective
      ((congrArg ExtDualCarrier.mk h).trans (map_zero _).symm))⟩⟩

/-! #### 3E. Dual Koszul resolution of `CokerCarrier`, perfection of `U_{S_i}`, `U_{U_{S_i}} ≅ S_i`,
and `Ext_{A_nᵐᵒᵖ}^q(U_{S_i}, U_{S_j})` -/

private def dualRX (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (t : ℕ) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  if ht : t ≤ gStd n i then
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (ExtIdx n (gStd n i - t) → ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩)
  else
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ PUnit.{u + 1}

private lemma dualRX_eq (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (t : ℕ)
    (ht : t ≤ gStd n i) :
    dualRX k n hn i t = ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (ExtIdx n (gStd n i - t) → ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩) :=
  dif_pos ht

private def dualRd (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (t : ℕ) :
    dualRX k n hn i (t + 1) ⟶ dualRX k n hn i t :=
  if ht1 : t + 1 ≤ gStd n i then
    have hm1 : (n - 1 - (t + 1)) + 1 < n := by dsimp [gStd] at ht1; omega
    have hfin : (⟨(n - 1 - (t + 1)) + 1, hm1⟩ : Fin n) =
        ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩ :=
      Fin.ext (by dsimp [gStd] at ht1 ⊢; omega)
    eqToHom (dualRX_eq k n hn i (t + 1) ht1) ≫
      ModuleCat.ofHom
        ({ toFun := fun u I =>
             castProjR hfin (codelR k n (gStd n i - (t + 1)) (n - 1 - (t + 1)) hm1 u
               ⟨I.1, I.2.trans (by omega)⟩)
           map_add' := fun u₁ u₂ => funext fun I => by
             rw [map_add, Pi.add_apply, map_add]; rfl
           map_smul' := fun a u => funext fun I => by
             rw [map_smul, Pi.smul_apply, map_smul]; rfl } :
         (ExtIdx n (gStd n i - (t + 1)) → ProjR k n ⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩) →ₗ[_]
         (ExtIdx n (gStd n i - t) → ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩)) ≫
      eqToHom (dualRX_eq k n hn i t (by omega)).symm
  else 0

private lemma dualRd_val {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (t : ℕ)
    (ht1 : t + 1 ≤ gStd n i)
    (u : ExtIdx n (gStd n i - (t + 1)) →
      ProjR k n ⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩)
    (I : ExtIdx n (gStd n i - t)) (s : Fin n) :
    (((eqToHom (dualRX_eq k n hn i t (by omega))).hom
      ((dualRd k n hn i t).hom
        ((eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom u))) I).1 s =
      koszulCodel k n (gStd n i - (t + 1)) (fun J => (u J).1 s)
        ⟨I.1, I.2.trans (by omega)⟩ := by
  change (((eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm ≫ dualRd k n hn i t ≫
      eqToHom (dualRX_eq k n hn i t (by omega))).hom u) I).1 s = _
  have hcomp : eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm ≫ dualRd k n hn i t ≫
      eqToHom (dualRX_eq k n hn i t (by omega)) =
      ModuleCat.ofHom
        ({ toFun := fun u I =>
             castProjR (Fin.ext (by dsimp [gStd] at ht1 ⊢; omega) :
               (⟨(n - 1 - (t + 1)) + 1, by dsimp [gStd] at ht1; omega⟩ : Fin n) =
                 ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩)
               (codelR k n (gStd n i - (t + 1)) (n - 1 - (t + 1)) (by dsimp [gStd] at ht1; omega) u
                 ⟨I.1, I.2.trans (by omega)⟩)
           map_add' := fun u₁ u₂ => funext fun I => by rw [map_add, Pi.add_apply, map_add]; rfl
           map_smul' := fun a u => funext fun I => by rw [map_smul, Pi.smul_apply, map_smul]; rfl } :
         (ExtIdx n (gStd n i - (t + 1)) → ProjR k n ⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩) →ₗ[_]
         (ExtIdx n (gStd n i - t) → ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩)) := by
    dsimp only [dualRd]; rw [dif_pos ht1]
    rw [Category.assoc (eqToHom (dualRX_eq k n hn i (t + 1) ht1)),
      eqToHom_cancel_left (dualRX_eq k n hn i (t + 1) ht1).symm,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hcomp]; rfl

private lemma dualRd_comp (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (t : ℕ) :
    dualRd k n hn i (t + 1) ≫ dualRd k n hn i t = 0 := by
  by_cases ht2 : t + 2 ≤ gStd n i
  · have ht1 : t + 1 ≤ gStd n i := by omega
    have ht0 : t ≤ gStd n i := by omega
    rw [← cancel_epi (eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm), ← cancel_mono (eqToHom (dualRX_eq k n hn i t ht0))]
    refine ModuleCat.hom_ext <| LinearMap.ext fun u => funext fun I => Subtype.ext <| funext fun s => ?_
    let mid : ExtIdx n (gStd n i - (t + 1)) → ProjR k n ⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩ :=
      (eqToHom (dualRX_eq k n hn i (t + 1) ht1)).hom
        ((dualRd k n hn i (t + 1)).hom ((eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm).hom u))
    have hmid : (dualRd k n hn i (t + 1)).hom ((eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm).hom u) =
        (eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom mid :=
      (mod_eqToHom_symm' (dualRX_eq k n hn i (t + 1) ht1) _).symm
    change (((eqToHom (dualRX_eq k n hn i t ht0)).hom
      ((dualRd k n hn i t).hom
        ((dualRd k n hn i (t + 1)).hom
          ((eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm).hom u)))) I).1 s =
      (((eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm ≫ 0) ≫
        eqToHom (dualRX_eq k n hn i t ht0)).hom u I).1 s
    have hrhs : (((eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm ≫ 0) ≫
        eqToHom (dualRX_eq k n hn i t ht0)).hom u I).1 s = 0 := by
      rw [comp_zero, zero_comp]; rfl
    rw [hrhs]
    rw [hmid, dualRd_val hn i t ht1 mid I s,
      show (fun J => (mid J).1 s) = fun J => koszulCodel k n (gStd n i - (t + 2)) (fun K => (u K).1 s)
        ⟨J.1, J.2.trans (by omega)⟩ from funext fun J => dualRd_val hn i (t + 1) ht2 u J s]
    exact congrFun (koszulCodel_comp_zero k n (gStd n i - (t + 2)) (fun K => (u K).1 s))
      ⟨I.1, I.2.trans (by omega)⟩
  · rw [show dualRd k n hn i (t + 1) = 0 by dsimp [dualRd]; exact dif_neg ht2, zero_comp]

private def dualRAug (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    dualRX k n hn i 0 ⟶ cokerMod k n hn i :=
  eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _)) ≫ ModuleCat.ofHom (coboundSub k n hn i).mkQ

private def dualRComplex (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ChainComplex (ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ) ℕ :=
  ChainComplex.of (dualRX k n hn i) (dualRd k n hn i) (dualRd_comp k n hn i)

private def dualKoszulRes (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ProjectiveResolution (cokerMod k n hn i) :=
  let C := dualRComplex k n hn i
  mkModProjRes (dualRComplex k n hn i)
    (fun t => by
      dsimp [dualRComplex, dualRX]; split_ifs
      · exact projective_pi _ fun _ => projective_projR k n _
      · exact projective_punit _)
    (fun t x hx => by
    rw [show C.d (t + 1) t = dualRd k n hn i t from ChainComplex.of_d _ _ t] at hx
    rw [show C.d (t + 2) (t + 1) = dualRd k n hn i (t + 1) from ChainComplex.of_d _ _ (t + 1)]
    by_cases ht1 : t + 1 ≤ gStd n i
    · have hr_lt : gStd n i - (t + 1) < n := by dsimp [gStd]; omega
      let w := (eqToHom (dualRX_eq k n hn i (t + 1) ht1)).hom x
      have hw_eq : x = (eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom w :=
        (mod_eqToHom_symm' (dualRX_eq k n hn i (t + 1) ht1) x).symm
      have hcyc : ∀ s : Fin n, koszulCodel k n (gStd n i - (t + 1)) (fun J => (w J).1 s) = 0 :=
        fun s => funext fun I => by
          have h1 := dualRd_val hn i t ht1 w ⟨I.1, I.2.trans (by omega)⟩ s
          have hdx : (dualRd k n hn i t).hom ((eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom w) = 0 := by
            rw [← hw_eq]; exact hx
          rw [hdx, map_zero] at h1; exact h1.symm
      by_cases ht2 : t + 2 ≤ gStd n i
      · have hpos : gStd n i - (t + 1) = (gStd n i - (t + 2)) + 1 := by omega
        have hex_s : ∀ s : Fin n,
            (n - 1 - (t + 2) < s.1 → ∀ J, (w J).1 s = 0) ∧
            (s.1 ≤ n - 1 - (t + 2) → ∃ u : ExtIdx n (gStd n i - (t + 2)) → Poly k n,
              (∀ K, u K ∈ Homog k n (n - 1 - (t + 2) - s.1)) ∧
              koszulCodel k n (gStd n i - (t + 2)) u =
                fun J => (w ⟨J.1, J.2.trans hpos.symm⟩).1 s) := fun s => by
          refine ⟨fun _ => ?_, fun hle => ?_⟩
          · by_cases hle1 : s.1 ≤ n - 1 - (t + 1)
            · obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (t + 1) - s.1)
                (fun J => (w J).1 s) (fun J => ((w J).2 s).1 hle1) (hcyc s)
              exact fun J => congrFun ((hsucc _ hpos).1 (by omega)) J
            · exact fun J => ((w J).2 s).2 hle1
          · have hle1 : s.1 ≤ n - 1 - (t + 1) := by omega
            obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (t + 1) - s.1)
              (fun J => (w J).1 s) (fun J => ((w J).2 s).1 hle1) (hcyc s)
            obtain ⟨u, hu1, hu2⟩ := (hsucc _ hpos).2 (by dsimp [gStd] at ht2; omega)
            exact ⟨u, fun K => by
              simpa [show n - 1 - (t + 1) - s.1 - 1 = n - 1 - (t + 2) - s.1 by omega] using hu1 K,
              hu2⟩
        choose us hus_hom hus_eq using
          fun s : { s : Fin n // s.1 ≤ n - 1 - (t + 2) } => (hex_s s.1).2 s.2
        let u0 : ExtIdx n (gStd n i - (t + 2)) →
            ProjR k n ⟨n - 1 - (t + 2), by dsimp [gStd] at ht2; omega⟩ := fun K =>
          ⟨fun s => if hs : s.1 ≤ n - 1 - (t + 2) then us ⟨s, hs⟩ K else 0, fun s =>
            ⟨fun hs => by
              dsimp only; change s.1 ≤ n - 1 - (t + 2) at hs; rw [dif_pos hs]; exact hus_hom ⟨s, hs⟩ K,
             fun hs => dif_neg hs⟩⟩
        refine ⟨(eqToHom (dualRX_eq k n hn i (t + 2) ht2).symm).hom u0, ?_⟩
        rw [hw_eq]
        apply_fun (eqToHom (dualRX_eq k n hn i (t + 1) ht1)).hom using
          (ModuleCat.mono_iff_injective (eqToHom (dualRX_eq k n hn i (t + 1) ht1))).mp inferInstance
        rw [mod_eqToHom_symm]
        funext J; apply Subtype.ext; funext s
        refine (dualRd_val hn i (t + 1) ht2 u0 J s).trans ?_
        by_cases hs : s.1 ≤ n - 1 - (t + 2)
        · rw [show (fun K => (u0 K).1 s) = us ⟨s, hs⟩ from funext fun _ => dif_pos hs]
          exact congrFun (hus_eq ⟨s, hs⟩) ⟨J.1, J.2.trans hpos⟩
        · rw [show (fun K => (u0 K).1 s) = 0 from funext fun _ => dif_neg hs,
            map_zero, (hex_s s).1 (by omega) J]; rfl
      · refine ⟨0, ?_⟩
        rw [map_zero, hw_eq]; symm
        have hw0 : w = 0 := by
          funext J; apply Subtype.ext; funext s
          by_cases hs : s.1 ≤ n - 1 - (t + 1)
          · obtain ⟨hz, _⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (t + 1) - s.1)
              (fun J => (w J).1 s) (fun J => ((w J).2 s).1 hs) (hcyc s)
            exact congrFun (hz (by omega)) J
          · exact ((w J).2 s).2 hs
        rw [hw0, map_zero]; rfl
    · have hz : IsZero (C.X (t + 1)) := by
        dsimp [C, dualRComplex, dualRX]; rw [if_neg ht1]; exact ModuleCat.isZero_of_subsingleton _
      refine ⟨0, ?_⟩; rw [map_zero]
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hz.eq_of_src 0 (𝟙 _))) x)
    (dualRAug k n hn i)
    (by
    have hd : C.d 1 0 = dualRd k n hn i 0 :=
      ChainComplex.of_d (dualRX k n hn i) (dualRd k n hn i) 0
    rw [hd]
    change dualRd k n hn i 0 ≫ dualRAug k n hn i = (0 : dualRX k n hn i 1 ⟶ cokerMod k n hn i)
    by_cases ht1 : 1 ≤ gStd n i
    · rw [← cancel_epi (eqToHom (dualRX_eq k n hn i 1 ht1).symm)]
      refine ModuleCat.hom_ext <| LinearMap.ext fun u => ?_
      change Submodule.Quotient.mk
        ((eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _))).hom
          ((dualRd k n hn i 0).hom ((eqToHom (dualRX_eq k n hn i 1 ht1).symm).hom u))) = 0
      rw [Submodule.Quotient.mk_eq_zero,
        mem_coboundSub_succ hn (show gStd n i = (gStd n i - 1) + 1 by omega)]
      exact ⟨u, fun I s => (dualRd_val hn i 0 ht1 u I s).symm⟩
    · rw [show dualRd k n hn i 0 = 0 by dsimp [dualRd]; exact dif_neg ht1, zero_comp])
    (fun q => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨(eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _)).symm).hom w, ?_⟩
    change Submodule.Quotient.mk ((eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _))).hom
      ((eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _)).symm).hom w)) = Submodule.Quotient.mk w
    rw [mod_eqToHom_symm])
    (fun x hx => by
    have hd : C.d 1 0 = dualRd k n hn i 0 :=
      ChainComplex.of_d (dualRX k n hn i) (dualRd k n hn i) 0
    rw [hd]
    let w : TopCo k n hn i := (eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _))).hom x
    have hw_eq : x = (eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _)).symm).hom w :=
      (mod_eqToHom_symm' (dualRX_eq k n hn i 0 (Nat.zero_le _)) x).symm
    have hmem : w ∈ coboundSub k n hn i := (Submodule.Quotient.mk_eq_zero _).mp hx
    by_cases ht1 : 1 ≤ gStd n i
    · obtain ⟨u, hu⟩ := (mem_coboundSub_succ hn
        (show gStd n i = (gStd n i - 1) + 1 by omega) w).mp hmem
      refine ⟨(eqToHom (dualRX_eq k n hn i 1 ht1).symm).hom u, ?_⟩
      rw [hw_eq]
      apply_fun (eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _))).hom using
        (ModuleCat.mono_iff_injective (eqToHom (dualRX_eq k n hn i 0 (Nat.zero_le _)))).mp inferInstance
      rw [mod_eqToHom_symm]
      funext I; apply Subtype.ext; funext s
      exact (dualRd_val hn i 0 ht1 u I s).trans (hu I s)
    · rw [hw_eq, (mem_coboundSub_zero hn (by omega) w).mp hmem, map_zero]
      exact ⟨0, map_zero _⟩)

/-- Parameterization of `Hom_{A_nᵐᵒᵖ}((dualKoszulRes i).X t, Q_m)`. -/
private def dualHomToProjR (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n)
    (i m : Fin n) (t : ℕ) (ht : t ≤ gStd n i) (hm : n - 1 - t ≤ m.1) :
    (dualRX k n hn i t ⟶ projRMod k n m) ≃+
      (ExtIdx n (gStd n i - t) → Homog k n (m.1 - (n - 1 - t))) where
  toFun ψ I :=
    let mt : Fin n := ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩
    let F : ExtIdx n (gStd n i - t) → Type u := fun _ => ProjR k n mt
    let f : projRMod k n mt ⟶ projRMod k n m :=
      piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ
    ⟨(f.hom (genR k n mt)).1 mt, ((f.hom (genR k n mt)).2 mt).1 hm⟩
  invFun p :=
    let mt : Fin n := ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩
    let F : ExtIdx n (gStd n i - t) → Type u := fun _ => ProjR k n mt
    eqToHom (dualRX_eq k n hn i t ht) ≫
      ∑ I : ExtIdx n (gStd n i - t), piProj F I ≫ projRMul (m := mt) (m' := m) hm (p I).1 (p I).2
  map_add' ψ₁ ψ₂ := funext fun I => Subtype.ext <| by
    let mt : Fin n := ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩
    let F : ExtIdx n (gStd n i - t) → Type u := fun _ => ProjR k n mt
    have ha : piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ (ψ₁ + ψ₂) =
        (piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ₁) +
        (piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ₂) := by
      rw [Preadditive.comp_add, Preadditive.comp_add]
    exact congrArg (fun f : projRMod k n mt ⟶ projRMod k n m => (f.hom (genR k n mt)).1 mt) ha
  left_inv ψ :=
    let mt : Fin n := ⟨n - 1 - t,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos)⟩
    let F : ExtIdx n (gStd n i - t) → Type u := fun _ => ProjR k n mt
    (congrArg (eqToHom (dualRX_eq k n hn i t ht) ≫ ·)
      (sum_piProj_piIncl_comp F (eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ) _
        fun I => (projR_hom_eq_mul (m := mt) (m' := m) hm
          (piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ)).symm)).trans
      (eqToHom_cancel_left (dualRX_eq k n hn i t ht) ψ)
  right_inv p := funext fun I => Subtype.ext <| by
    let mt : Fin n := ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩
    let F : ExtIdx n (gStd n i - t) → Type u := fun _ => ProjR k n mt
    have h1 := (eqToHom_cancel_mid (piIncl F I) (dualRX_eq k n hn i t ht)
      (∑ I' : ExtIdx n (gStd n i - t),
        piProj F I' ≫ projRMul (m := mt) (m' := m) hm (p I').1 (p I').2)).trans
      (comp_piIncl_piProj_single F
        (fun I' => projRMul (m := mt) (m' := m) hm (p I').1 (p I').2) I)
    refine (congrArg (fun f : projRMod k n mt ⟶ projRMod k n m =>
      (f.hom (genR k n mt)).1 mt) h1).trans ?_
    change (p I).1 * (if mt = mt then (1 : Poly k n) else 0) = (p I).1
    rw [if_pos rfl, mul_one]

private lemma dualHomToProjR_zero_of_lt (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n)
    (i m : Fin n) (t : ℕ) (ht : t ≤ gStd n i) (hm : ¬ n - 1 - t ≤ m.1)
    (ψ : (dualKoszulRes k n hn i).complex.X t ⟶ projRMod k n m) : ψ = 0 := by
  let F := fun _ : ExtIdx n (gStd n i - t) => ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩
  have h1 : ∀ I, piIncl F I ≫ eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ = 0 :=
    fun _ => projR_hom_eq_zero (m := ⟨n - 1 - t, by omega⟩) (m' := m) hm _
  have hsum : (∑ I, piProj F I ≫ piIncl F I) ≫ (eqToHom (dualRX_eq k n hn i t ht).symm ≫ ψ) = 0 := by
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun I _ => by rw [Category.assoc, h1 I, comp_zero]
  rw [sum_piProj_comp_piIncl, Category.id_comp] at hsum
  exact hom_zero_of_epi (eqToHom (dualRX_eq k n hn i t ht).symm) hsum

private lemma dualHomToProjR_precomp_d {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (i m : Fin n) (t : ℕ) (ht1 : t + 1 ≤ gStd n i) (hm : n - 1 - t ≤ m.1)
    (ψ : (dualKoszulRes k n hn i).complex.X t ⟶ projRMod k n m)
    (J : ExtIdx n (gStd n i - (t + 1))) :
    (dualHomToProjR k n hn i m (t + 1) ht1 (by omega)
      ((dualKoszulRes k n hn i).complex.d (t + 1) t ≫ ψ) J).1 =
      koszulDel k n (gStd n i - (t + 1))
        (fun I => (dualHomToProjR k n hn i m t (by omega) hm ψ
          ⟨I.1, I.2.trans (by omega)⟩).1) J := by
  have ht0 : t ≤ gStd n i := by omega
  set p := dualHomToProjR k n hn i m t ht0 hm ψ
  rw [show ψ = (dualHomToProjR k n hn i m t ht0 hm).symm p from
    ((dualHomToProjR k n hn i m t ht0 hm).left_inv ψ).symm]
  have hd : (dualKoszulRes k n hn i).complex.d (t + 1) t = dualRd k n hn i t :=
    ChainComplex.of_d _ _ _
  rw [hd]
  let s₀ : Fin n := ⟨n - 1 - (t + 1), by omega⟩
  let uJ : ExtIdx n (gStd n i - (t + 1)) → ProjR k n s₀ := Pi.single J (genR k n s₀)
  have hlhs : (dualHomToProjR k n hn i m (t + 1) ht1 (by omega)
      (dualRd k n hn i t ≫ (dualHomToProjR k n hn i m t ht0 hm).symm p) J).1 =
      ∑ I : ExtIdx n (gStd n i - t), (p I).1 *
        (((eqToHom (dualRX_eq k n hn i t ht0)).hom
          ((dualRd k n hn i t).hom
            ((eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom uJ))) I).1 s₀ := by
    dsimp only [dualHomToProjR]
    let v0 := (eqToHom (dualRX_eq k n hn i t ht0)).hom
      ((dualRd k n hn i t).hom ((eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm).hom uJ))
    have hstep : ((piIncl (fun _ : ExtIdx n (gStd n i - (t + 1)) => ProjR k n s₀) J ≫
        eqToHom (dualRX_eq k n hn i (t + 1) ht1).symm ≫
        dualRd k n hn i t ≫ eqToHom (dualRX_eq k n hn i t ht0) ≫
        ∑ I, piProj _ I ≫ projRMul hm (p I).1 (p I).2).hom (genR k n s₀)) =
        ∑ I : ExtIdx n (gStd n i - t), (projRMul hm (p I).1 (p I).2).hom (v0 I) := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum,
        ModuleCat.hom_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => rfl
    refine (congrArg (fun v => v.1 s₀) hstep).trans ?_
    have hval : ∀ (g : ExtIdx n (gStd n i - t) → ProjR k n m),
        (∑ I, g I).1 s₀ = ∑ I, (g I).1 s₀ := fun g => by
      change ((Submodule.subtype _).toAddMonoidHom (∑ I, g I)) s₀ = _
      rw [map_sum, Finset.sum_apply]; rfl
    exact hval fun I => (projRMul hm (p I).1 (p I).2).hom (v0 I)
  refine hlhs.trans ?_
  simp_rw [dualRd_val hn i t ht1 uJ]
  dsimp [koszulCodel, koszulDel]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∉ J.1
  · rw [dif_pos hx, Finset.sum_eq_single ⟨insert x J.1, by
      rw [Finset.card_insert_of_notMem hx, J.2]; omega⟩]
    · have hmem : x ∈ insert x J.1 := Finset.mem_insert_self x J.1
      rw [dif_pos hmem]
      have her : (⟨(insert x J.1).erase x, by
          rw [Finset.card_erase_of_mem hmem, Finset.card_insert_of_notMem hx, J.2]; rfl⟩ :
          ExtIdx n (gStd n i - (t + 1))) = J := Subtype.ext (Finset.erase_insert hx)
      have hks : ksgn k x ((insert x J.1).erase x) = ksgn k x J.1 := by
        rw [Finset.erase_insert hx]
      rw [her, hks]
      have huJ : (uJ J).1 s₀ = 1 := by
        dsimp [uJ]; rw [Pi.single_eq_same]; exact if_pos rfl
      have hpapp : dualHomToProjR k n hn i m t ht0 hm
          ((dualHomToProjR k n hn i m t ht0 hm).symm p) = p :=
        (dualHomToProjR k n hn i m t ht0 hm).apply_symm_apply p
      rw [huJ, mul_one, hpapp, mul_smul_comm, mul_comm]
    · intro I _ hI
      by_cases hxI : x ∈ I.1
      · rw [dif_pos hxI]
        have hne : (⟨I.1.erase x, by rw [Finset.card_erase_of_mem hxI, I.2]; omega⟩ :
            ExtIdx n (gStd n i - (t + 1))) ≠ J := fun hc => hI <| Subtype.ext <| by
          have hcv : I.1.erase x = J.1 := congrArg (fun z : ExtIdx n _ => z.1) hc
          change I.1 = insert x J.1; rw [← hcv, Finset.insert_erase hxI]
        have hu0 : (uJ ⟨I.1.erase x, by rw [Finset.card_erase_of_mem hxI, I.2]; omega⟩).1 s₀ = 0 := by
          dsimp [uJ]; rw [Pi.single_eq_of_ne hne]; rfl
        rw [hu0, mul_zero, smul_zero, mul_zero]
      · rw [dif_neg hxI, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hx]
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hxI : x ∈ I.1
    · rw [dif_pos hxI]
      have hne : (⟨I.1.erase x, by rw [Finset.card_erase_of_mem hxI, I.2]; omega⟩ :
          ExtIdx n (gStd n i - (t + 1))) ≠ J := fun hc =>
        hx (congrArg Subtype.val hc ▸ Finset.notMem_erase x I.1)
      simp [uJ, Pi.single_eq_of_ne hne]
    · rw [dif_neg hxI, mul_zero]

/-- `Ext_{A_nᵐᵒᵖ}^p(cokerMod i, Q_m) = 0` whenever `(p, m) ≠ (gStd n i, i)`. -/
private lemma coker_ext_projR_zero (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (i m : Fin n) (p : ℕ) (hne : ¬ (p = gStd n i ∧ m = i)) :
    Subsingleton (Ext.{u} (cokerMod k n hn i) (projRMod k n m) p) := by
  refine Subsingleton.intro fun α β => ?_
  suffices ∀ γ : Ext.{u} (cokerMod k n hn i) (projRMod k n m) p, γ = 0 by rw [this α, this β]
  intro γ
  obtain ⟨ψ, hψ, rfl⟩ := (dualKoszulRes k n hn i).extMk_surjective γ (p + 1) rfl
  by_cases hp : p ≤ gStd n i
  · by_cases hm : n - 1 - p ≤ m.1
    · have hmi : i.1 < m.1 := by
        have := i.2; have := m.2
        have hne' : ¬ (p = n - 1 - i.1 ∧ m.1 = i.1) := fun ⟨h1, h2⟩ => hne ⟨h1, Fin.ext h2⟩
        dsimp [gStd] at hp hne'; omega
      let q := dualHomToProjR k n hn i m p hp hm ψ
      have hpos : 0 < (gStd n i - p) + (m.1 - (n - 1 - p)) := by
        have := i.2; dsimp [gStd] at hp ⊢; omega
      have hcyc : ∀ (r' : ℕ) (hr : gStd n i - p = r' + 1),
          koszulDel k n r' (fun I => (q ⟨I.1, I.2.trans hr.symm⟩).1) = 0 := fun r' hr => by
        have hp1 : p + 1 ≤ gStd n i := by omega
        have hr' : r' = gStd n i - (p + 1) := by omega
        subst hr'; funext J
        have h1 := dualHomToProjR_precomp_d hn i m p hp1 hm ψ J
        have h0 : (dualHomToProjR k n hn i m (p + 1) hp1 (by omega)
            ((dualKoszulRes k n hn i).complex.d (p + 1) p ≫ ψ) J).1 = 0 := by
          have h1' := (congrArg (dualHomToProjR k n hn i m (p + 1) hp1 (by omega)) hψ).trans
            (map_zero (dualHomToProjR k n hn i m (p + 1) hp1 (by omega)))
          exact congrArg Subtype.val (congrFun h1' J)
        exact h1.symm.trans h0
      obtain ⟨hz, hgt⟩ := koszulDel_exact_homog k n (gStd n i - p) (m.1 - (n - 1 - p)) hpos
        (fun I => (q I).1) (fun I => (q I).2) hcyc
      by_cases hd : m.1 - (n - 1 - p) = 0
      · have hq0 : q = 0 := funext fun I => Subtype.ext (congrFun (hz hd) I)
        have hψ0 := (dualHomToProjR k n hn i m p hp hm).injective (hq0.trans (map_zero _).symm)
        subst hψ0; exact (dualKoszulRes k n hn i).extMk_zero (p + 1) rfl
      · obtain ⟨f, hf_hom, hf_eq⟩ := hgt (by omega)
        have hp_pos : 0 < p := by have := m.2; omega
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        rw [(dualKoszulRes k n hn i).extMk_eq_zero_iff ψ (p' + 2) rfl hψ p' rfl]
        have hp' : p' ≤ gStd n i := by omega
        have hm' : n - 1 - p' ≤ m.1 := by omega
        let f0 : ExtIdx n (gStd n i - p') → Homog k n (m.1 - (n - 1 - p')) := fun K =>
          ⟨f ⟨K.1, K.2.trans (by omega)⟩, by
            have hdeg : m.1 - (n - 1 - (p' + 1)) - 1 = m.1 - (n - 1 - p') := by
              dsimp [gStd] at hp; omega
            rw [← hdeg]; exact hf_hom ⟨K.1, K.2.trans (by omega)⟩⟩
        refine ⟨(dualHomToProjR k n hn i m p' hp' hm').symm f0, ?_⟩
        apply (dualHomToProjR k n hn i m (p' + 1) hp hm).injective
        funext J; apply Subtype.ext
        refine (dualHomToProjR_precomp_d hn i m p' hp hm'
          ((dualHomToProjR k n hn i m p' hp' hm').symm f0) J).trans ?_
        have hf0 : (fun I : ExtIdx n (gStd n i - (p' + 1) + 1) =>
            (dualHomToProjR k n hn i m p' hp' hm'
              ((dualHomToProjR k n hn i m p' hp' hm').symm f0)
              ⟨I.1, I.2.trans (by omega)⟩).1) = f := by
          funext I; exact congrArg Subtype.val
            (congrFun ((dualHomToProjR k n hn i m p' hp' hm').apply_symm_apply f0) _)
        rw [hf0]
        exact congrFun hf_eq J
    · have hψ0 := dualHomToProjR_zero_of_lt k n hn i m p hp hm ψ
      subst hψ0; exact (dualKoszulRes k n hn i).extMk_zero (p + 1) rfl
  · have hz : IsZero ((dualKoszulRes k n hn i).complex.X p) := by
      have hXeq : ∀ q, (dualKoszulRes k n hn i).complex.X q = dualRX k n hn i q := fun _ => rfl; rw [hXeq]; change IsZero (dualRX k n hn i p); dsimp [dualRX]; rw [if_neg hp]
      exact ModuleCat.isZero_of_subsingleton _
    have hψ0 : ψ = 0 := hz.eq_of_src ψ 0
    subst hψ0; exact (dualKoszulRes k n hn i).extMk_zero (p + 1) rfl

private def opKSmulHom {k : Type u} [Field k] {n : ℕ} (c : k)
    (M : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ) : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun x => algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by
        change algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c • (r • x) =
          r • (algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c • x)
        rw [smul_smul, Algebra.commutes, smul_smul] }

private lemma opKSmulHom_nat {k : Type u} [Field k] {n : ℕ} (c : k)
    {M N : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ} (g : M ⟶ N) :
    opKSmulHom c M ≫ g = g ≫ opKSmulHom c N :=
  ModuleCat.hom_ext <| LinearMap.ext fun x => LinearMap.map_smul g.hom _ x

private def extOpSmul {k : Type u} [Field k] {n : ℕ}
    {M N : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ} {q : ℕ}
    (c : k) (α : Ext.{u} M N q) : Ext.{u} M N q :=
  (Ext.mk₀ (opKSmulHom c M)).comp α (zero_add q)

private instance extOpModule (k : Type u) [Field k] {n : ℕ}
    (M N : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ) (q : ℕ) :
    Module k (Ext.{u} M N q) where
  smul := extOpSmul
  one_smul α := by
    change (Ext.mk₀ (opKSmulHom 1 M)).comp α (zero_add q) = α
    have h1 : opKSmulHom 1 M = 𝟙 M :=
      ModuleCat.hom_ext <| LinearMap.ext fun x => by
        change algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ 1 • x = x; rw [map_one, one_smul]
    rw [h1, Ext.mk₀_id_comp]
  mul_smul c₁ c₂ α := by
    change (Ext.mk₀ (opKSmulHom (c₁ * c₂) M)).comp α (zero_add q) =
      (Ext.mk₀ (opKSmulHom c₁ M)).comp
        ((Ext.mk₀ (opKSmulHom c₂ M)).comp α (zero_add q)) (zero_add q)
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q), Ext.mk₀_comp_mk₀]
    congr 2; refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
    change algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ (c₁ * c₂) • x =
      algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c₂ •
        (algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c₁ • x)
    rw [map_mul, Algebra.commutes, mul_smul]
  smul_zero c := Ext.comp_zero (Ext.mk₀ (opKSmulHom c M)) N q q (zero_add q)
  smul_add c α β := Ext.comp_add (Ext.mk₀ (opKSmulHom c M)) α β (zero_add q)
  add_smul c₁ c₂ α := by
    change (Ext.mk₀ (opKSmulHom (c₁ + c₂) M)).comp α (zero_add q) =
      (Ext.mk₀ (opKSmulHom c₁ M)).comp α (zero_add q) +
        (Ext.mk₀ (opKSmulHom c₂ M)).comp α (zero_add q)
    have ha : opKSmulHom (c₁ + c₂) M = opKSmulHom c₁ M + opKSmulHom c₂ M :=
      ModuleCat.hom_ext <| LinearMap.ext fun x => by
        change algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ (c₁ + c₂) • x =
          algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c₁ • x +
            algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c₂ • x
        rw [map_add, add_smul]
    rw [ha, Ext.mk₀_add, Ext.add_comp]
  zero_smul α := by
    change (Ext.mk₀ (opKSmulHom 0 M)).comp α (zero_add q) = 0
    have hz : opKSmulHom 0 M = 0 :=
      ModuleCat.hom_ext <| LinearMap.ext fun x => by
        change algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ 0 • x = 0; rw [map_zero, zero_smul]
    rw [hz, Ext.mk₀_zero, Ext.zero_comp]

private lemma extOpPostcomp_smul {k : Type u} [Field k] {n : ℕ}
    {M N₁ N₂ : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ} {q r s : ℕ} (h : q + r = s)
    (β : Ext.{u} N₁ N₂ r) (c : k) (α : Ext.{u} M N₁ q) :
    (extOpSmul c α).comp β h = extOpSmul c (α.comp β h) :=
  Ext.comp_assoc _ _ _ (zero_add q) h (by omega)

private lemma extMk_opSmul {k : Type u} [Field k] {n : ℕ}
    {M N : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ} (P : ProjectiveResolution M)
    {q : ℕ} (f : P.complex.X q ⟶ N) (hf : P.complex.d (q + 1) q ≫ f = 0) (c : k) :
    extOpSmul c (P.extMk f (q + 1) rfl hf) =
      (P.extMk f (q + 1) rfl hf).comp (Ext.mk₀ (opKSmulHom c N)) (add_zero q) := by
  let φ : ProjectiveResolution.Hom P P (opKSmulHom c M) :=
    { hom :=
        { f := fun r => opKSmulHom c (P.complex.X r)
          comm' := fun _ _ _ => opKSmulHom_nat c _ }
      hom_f_zero_comp_π_f_zero := opKSmulHom_nat c _ }
  dsimp only [extOpSmul]
  rw [ProjectiveResolution.mk₀_comp_extMk f (q + 1) rfl hf φ, ProjectiveResolution.extMk_comp_mk₀]
  congr 1; exact opKSmulHom_nat c f

/-- `Ext_{A_nᵐᵒᵖ}^{g_i}(cokerMod i, Q_i) ≃+ k`. -/
private def cokerExtProjRSelf (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    Ext.{u} (cokerMod k n hn i) (projRMod k n i) (gStd n i) ≃+ k := by
  have := i.2
  have hmi : n - 1 - gStd n i ≤ i.1 := by dsimp [gStd]; omega
  have hdeg0 : i.1 - (n - 1 - gStd n i) = 0 := by dsimp [gStd]; omega
  have hCmem : ∀ c : k, MvPolynomial.C c ∈ Homog k n (i.1 - (n - 1 - gStd n i)) := fun c => by
    rw [hdeg0, MvPolynomial.C_eq_smul_one]
    exact Submodule.smul_mem (Homog k n 0) c (one_mem_homog k n)
  have hzero_next : IsZero ((dualKoszulRes k n hn i).complex.X (gStd n i + 1)) := by
    have hXeq : ∀ q, (dualKoszulRes k n hn i).complex.X q = dualRX k n hn i q := fun _ => rfl; rw [hXeq]; change IsZero (dualRX k n hn i (gStd n i + 1))
    dsimp [dualRX]; rw [if_neg (by dsimp [gStd]; omega)]; exact ModuleCat.isZero_of_subsingleton _
  let mkExt : k →+ Ext.{u} (cokerMod k n hn i) (projRMod k n i) (gStd n i) :=
    { toFun := fun c => (dualKoszulRes k n hn i).extMk
        ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm (fun _ => ⟨MvPolynomial.C c, hCmem c⟩))
        (gStd n i + 1) rfl (hzero_next.eq_of_src _ _)
      map_zero' := by
        have h0 : (fun _ : ExtIdx n (gStd n i - gStd n i) =>
            (⟨MvPolynomial.C (0 : k), hCmem 0⟩ : Homog k n (i.1 - (n - 1 - gStd n i)))) = 0 :=
          funext fun _ => Subtype.ext (map_zero _)
        rw [h0, map_zero]; exact (dualKoszulRes k n hn i).extMk_zero (gStd n i + 1) rfl
      map_add' := fun c₁ c₂ => by
        have hadd : (fun _ : ExtIdx n (gStd n i - gStd n i) =>
            (⟨MvPolynomial.C (c₁ + c₂), hCmem (c₁ + c₂)⟩ :
              Homog k n (i.1 - (n - 1 - gStd n i)))) =
            (fun _ => ⟨MvPolynomial.C c₁, hCmem c₁⟩) +
            (fun _ => ⟨MvPolynomial.C c₂, hCmem c₂⟩) :=
          funext fun _ => Subtype.ext (map_add _ c₁ c₂)
        rw [hadd, map_add]
        exact ((dualKoszulRes k n hn i).add_extMk
          ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm fun _ => ⟨MvPolynomial.C c₁, hCmem c₁⟩)
          ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm fun _ => ⟨MvPolynomial.C c₂, hCmem c₂⟩)
          (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) (hzero_next.eq_of_src _ _)).symm }
  refine (AddEquiv.ofBijective mkExt ⟨?_, ?_⟩).symm
  · intro c₁ c₂ h
    rw [← sub_eq_zero]
    have h0 : mkExt (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    set c := c₁ - c₂
    have hψ0 : (dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm
        (fun _ => ⟨MvPolynomial.C c, hCmem c⟩) = 0 := by
      rcases Nat.eq_zero_or_pos (gStd n i) with hg0 | hgpos
      · have h0gen : ∀ (g : ℕ) (hg : gStd n i = g)
            (f : (dualKoszulRes k n hn i).complex.X g ⟶ projRMod k n i)
            (hf : (dualKoszulRes k n hn i).complex.d (g + 1) g ≫ f = 0),
            g = 0 → (dualKoszulRes k n hn i).extMk f (g + 1) rfl hf = 0 → f = 0 := by
          rintro _ _ f hf rfl h; exact extMk_zero_eq_zero (dualKoszulRes k n hn i) f hf h
        exact h0gen (gStd n i) rfl _ (hzero_next.eq_of_src _ _) hg0 h0
      · obtain ⟨g', hg'⟩ : ∃ g', gStd n i = g' + 1 := ⟨gStd n i - 1, by omega⟩
        obtain ⟨χ, hχ⟩ := ((dualKoszulRes k n hn i).extMk_eq_zero_iff
          ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm fun _ => ⟨MvPolynomial.C c, hCmem c⟩)
          (gStd n i + 1) rfl (hzero_next.eq_of_src _ _) g' (by omega)).mp h0
        rw [← hχ, dualHomToProjR_zero_of_lt k n hn i i g' (by omega)
          (by dsimp [gStd] at hg'; omega) χ, comp_zero]; rfl
    have hp0 := congrArg (dualHomToProjR k n hn i i (gStd n i) le_rfl hmi) hψ0
    rw [AddEquiv.apply_symm_apply, map_zero] at hp0
    have hcc := congrArg (fun q => MvPolynomial.constantCoeff (q ⟨∅, by simp⟩).1) hp0
    change MvPolynomial.constantCoeff (MvPolynomial.C c) = MvPolynomial.constantCoeff 0 at hcc
    rwa [MvPolynomial.constantCoeff_C, map_zero] at hcc
  · intro α
    obtain ⟨ψ, _, rfl⟩ := (dualKoszulRes k n hn i).extMk_surjective α (gStd n i + 1) rfl
    let q := dualHomToProjR k n hn i i (gStd n i) le_rfl hmi ψ
    refine ⟨MvPolynomial.constantCoeff (q ⟨∅, by simp⟩).1, ?_⟩
    dsimp [mkExt]; congr 1
    apply (dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).injective
    rw [AddEquiv.apply_symm_apply]
    funext I; apply Subtype.ext
    have hI : I = ⟨∅, by simp⟩ := Subtype.ext <| Finset.card_eq_zero.mp (by have := I.2; omega)
    subst hI
    have hq0 : (q ⟨∅, by simp⟩).1 ∈ Homog k n 0 := by
      exact (congrArg (fun d => (q ⟨∅, by simp⟩).1 ∈ Homog k n d) hdeg0).mp (q ⟨∅, by simp⟩).2
    exact (homog_zero_eq_C hq0).symm

private lemma cokerExtProjRSelf_smul (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (c : k) (α : Ext.{u} (cokerMod k n hn i) (projRMod k n i) (gStd n i)) :
    cokerExtProjRSelf k n hn i (extOpSmul c α) = c * cokerExtProjRSelf k n hn i α := by
  obtain ⟨x, rfl⟩ := (cokerExtProjRSelf k n hn i).symm.surjective α
  rw [AddEquiv.apply_symm_apply]
  apply (cokerExtProjRSelf k n hn i).symm.injective
  rw [AddEquiv.symm_apply_apply]
  have := i.2
  have hmi : n - 1 - gStd n i ≤ i.1 := by dsimp [gStd]; omega
  have hdeg0 : i.1 - (n - 1 - gStd n i) = 0 := by dsimp [gStd]; omega
  have hCmem : ∀ y : k, MvPolynomial.C y ∈ Homog k n (i.1 - (n - 1 - gStd n i)) := fun y => by
    rw [hdeg0, MvPolynomial.C_eq_smul_one]
    exact Submodule.smul_mem (Homog k n 0) y (one_mem_homog k n)
  have hzn : IsZero ((dualKoszulRes k n hn i).complex.X (gStd n i + 1)) := by
    have hXeq : ∀ q, (dualKoszulRes k n hn i).complex.X q = dualRX k n hn i q := fun _ => rfl; rw [hXeq]; change IsZero (dualRX k n hn i (gStd n i + 1))
    dsimp [dualRX]; rw [if_neg (by dsimp [gStd]; omega)]
    exact ModuleCat.isZero_of_subsingleton _
  change extOpSmul c ((dualKoszulRes k n hn i).extMk
      ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm fun _ => ⟨MvPolynomial.C x, hCmem x⟩)
      (gStd n i + 1) rfl (hzn.eq_of_src _ _)) =
    (dualKoszulRes k n hn i).extMk
      ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm
        fun _ => ⟨MvPolynomial.C (c * x), hCmem (c * x)⟩)
      (gStd n i + 1) rfl (hzn.eq_of_src _ _)
  refine (extMk_opSmul (dualKoszulRes k n hn i)
    ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm fun _ => ⟨MvPolynomial.C x, hCmem x⟩)
    (hzn.eq_of_src _ _) c).trans ?_
  refine ((dualKoszulRes k n hn i).extMk_comp_mk₀ _ (gStd n i + 1) rfl (hzn.eq_of_src _ _)
    (opKSmulHom c (projRMod k n i))).trans ?_
  congr 1
  apply (dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).injective
  rw [AddEquiv.apply_symm_apply]
  funext I; apply Subtype.ext
  let F : ExtIdx n (gStd n i - gStd n i) → Type u := fun _ => ProjR k n ⟨n - 1 - gStd n i, by omega⟩
  have hred : piIncl F I ≫ eqToHom (dualRX_eq k n hn i (gStd n i) le_rfl).symm ≫
      ((dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm
        (fun _ => ⟨MvPolynomial.C x, hCmem x⟩) ≫ opKSmulHom c (projRMod k n i)) =
      projRMul hmi (MvPolynomial.C x) (hCmem x) ≫ opKSmulHom c (projRMod k n i) := by
    have hsym : (dualHomToProjR k n hn i i (gStd n i) le_rfl hmi).symm
        (fun _ => ⟨MvPolynomial.C x, hCmem x⟩) =
        eqToHom (dualRX_eq k n hn i (gStd n i) le_rfl) ≫
          ∑ I', piProj F I' ≫ projRMul hmi (MvPolynomial.C x) (hCmem x) := rfl
    have h1 := eqToHom_cancel_mid (piIncl F I) (dualRX_eq k n hn i (gStd n i) le_rfl)
      ((∑ I', piProj F I' ≫ projRMul hmi (MvPolynomial.C x) (hCmem x)) ≫
        opKSmulHom c (projRMod k n i))
    rw [hsym, Category.assoc (eqToHom (dualRX_eq k n hn i (gStd n i) le_rfl)), h1]
    exact (Category.assoc (piIncl F I) _ (opKSmulHom c (projRMod k n i))).symm.trans
      (congrArg (· ≫ opKSmulHom c (projRMod k n i))
        (comp_piIncl_piProj_single F (fun _ => projRMul hmi (MvPolynomial.C x) (hCmem x)) I))
  let mt : Fin n := ⟨n - 1 - gStd n i, by omega⟩
  refine (congrArg (fun f : projRMod k n mt ⟶ projRMod k n i =>
    (f.hom (genR k n mt)).1 mt) hred).trans ?_
  refine (congrArg (fun v : ProjR k n i => v.1 mt)
    (projR_algebraMap_smul (m := i) c
      ((projRMul hmi (MvPolynomial.C x) (hCmem x)).hom (genR k n mt)))).trans ?_
  change c • (MvPolynomial.C x * (if mt = mt then (1 : Poly k n) else 0)) =
    MvPolynomial.C (c * x)
  rw [if_pos rfl, mul_one, Algebra.smul_def, map_mul]; rfl

/-- Part (a): perfection of `U_{S_i}` over `A_nᵐᵒᵖ` and biduality `doubleOpMod (U_{U_{S_i}}) ≅ S_i`. -/
private lemma dual_perfect_and_bidual (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsPerfectModule (BeilinsonAlgebra k n)ᵐᵒᵖ
      (dualMod (BeilinsonAlgebra k n) (simpleMod k n i) (gStd n i)) (gStd n i) ∧
    Nonempty (doubleOpMod (dualMod (BeilinsonAlgebra k n)ᵐᵒᵖ
      (dualMod (BeilinsonAlgebra k n) (simpleMod k n i) (gStd n i)) (gStd n i)) ≅
        simpleMod k n i) := by
  let A := BeilinsonAlgebra k n
  let g := gStd n i
  let isoU : dualMod A (simpleMod k n i) g ≅ cokerMod k n hn i :=
    (dualEquivCoker k n hn i).toModuleIso
  have hle_coker : HasProjectiveDimensionLE (cokerMod k n hn i) g :=
    hasProjDimLE_of_res (dualKoszulRes k n hn i) g fun q hq => by
      have hXeq : (dualKoszulRes k n hn i).complex.X q = dualRX k n hn i q := rfl
      rw [hXeq]; dsimp [dualRX]; rw [if_neg (by dsimp [g, gStd] at hq ⊢; omega)]
      exact ModuleCat.isZero_of_subsingleton _
  have hle_U : HasProjectiveDimensionLE (dualMod A (simpleMod k n i) g) g :=
    HasProjectiveDimensionLT.mk fun q hq Y α => by
      have := hle_coker
      have h1 : (Ext.mk₀ isoU.inv).comp α (zero_add q) = 0 :=
        (HasProjectiveDimensionLT.subsingleton _ (g + 1) q hq Y).elim _ _
      calc α = (Ext.mk₀ (isoU.hom ≫ isoU.inv)).comp α (zero_add q) := by
            rw [Iso.hom_inv_id, Ext.mk₀_id_comp]
        _ = (Ext.mk₀ isoU.hom).comp ((Ext.mk₀ isoU.inv).comp α (zero_add q)) (zero_add q) := by
            rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q)]
        _ = 0 := by rw [h1, Ext.comp_zero]
  let toK : Ext.{u} (dualMod A (simpleMod k n i) g) (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) g ≃+ k :=
    { toFun := fun α => cokerExtProjRSelf k n hn i
        (((Ext.mk₀ isoU.inv).comp α (zero_add g)).comp
          (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i)) (add_zero g))
      invFun := fun c =>
        (Ext.mk₀ isoU.hom).comp
          (((cokerExtProjRSelf k n hn i).symm c).comp
            (Ext.mk₀ (piIncl (ProjR k n) i ≫ (opRegIso k n).inv)) (add_zero g))
          (zero_add g)
      map_add' := fun α₁ α₂ => by
        rw [Ext.comp_add, Ext.add_comp]
        exact map_add (cokerExtProjRSelf k n hn i) _ _
      left_inv := fun α => by
        have hdecomp : (opRegIso k n).hom ≫
            (∑ m : Fin n, piProj (ProjR k n) m ≫ piIncl (ProjR k n) m) ≫
            (opRegIso k n).inv = 𝟙 (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := by
          rw [sum_piProj_comp_piIncl, Category.id_comp, Iso.hom_inv_id]
        have hsum : (((Ext.mk₀ isoU.inv).comp α (zero_add g)).comp
            (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i)) (add_zero g)).comp
            (Ext.mk₀ (piIncl (ProjR k n) i ≫ (opRegIso k n).inv)) (add_zero g) =
            (Ext.mk₀ isoU.inv).comp α (zero_add g) := by
          set β := (Ext.mk₀ isoU.inv).comp α (zero_add g)
          conv_rhs => rw [← Ext.comp_mk₀_id β, ← hdecomp]
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Ext.mk₀_sum, Ext.comp_sum]
          rw [Finset.sum_eq_single i]
          · rw [Ext.comp_assoc _ _ _ (add_zero g) (zero_add 0) (add_zero g),
              Ext.mk₀_comp_mk₀]; simp [Category.assoc]
          · intro m _ hmi
            have hf : (opRegIso k n).hom ≫ (piProj (ProjR k n) m ≫ piIncl (ProjR k n) m) ≫
                (opRegIso k n).inv =
                ((opRegIso k n).hom ≫ piProj (ProjR k n) m) ≫
                (piIncl (ProjR k n) m ≫ (opRegIso k n).inv) := by simp [Category.assoc]
            rw [hf, ← Ext.mk₀_comp_mk₀,
              ← Ext.comp_assoc _ _ _ (add_zero g) (zero_add 0) (add_zero g),
              show ((Ext.mk₀ isoU.inv).comp α (zero_add g)).comp
                (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) m)) (add_zero g) = 0 from
                (coker_ext_projR_zero k hn i m g (fun h => hmi h.2)).elim _ 0,
              Ext.zero_comp]
          · intro h; exact absurd (Finset.mem_univ i) h
        let β0 : Ext.{u} (cokerMod k n hn i) (projRMod k n i) g :=
          ((Ext.mk₀ isoU.inv).comp α (zero_add g)).comp
            (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i)) (add_zero g)
        let ιi : projRMod k n i ⟶ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
          piIncl (ProjR k n) i ≫ (opRegIso k n).inv
        have hstep1 : ((cokerExtProjRSelf k n hn i).symm
            (cokerExtProjRSelf k n hn i β0)).comp (Ext.mk₀ ιi) (add_zero g) =
            (Ext.mk₀ isoU.inv).comp α (zero_add g) := by
          rw [AddEquiv.symm_apply_apply]; exact hsum
        refine (congrArg (fun w => (Ext.mk₀ isoU.hom).comp w (zero_add g)) hstep1).trans ?_
        rw [← Ext.comp_assoc (Ext.mk₀ isoU.hom) (Ext.mk₀ isoU.inv) α
            (zero_add 0) (zero_add g) (zero_add g),
          Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
      right_inv := fun c => by
        have hpi : (piIncl (ProjR k n) i ≫ (opRegIso k n).inv) ≫
            ((opRegIso k n).hom ≫ piProj (ProjR k n) i) = 𝟙 (projRMod k n i) := by
          refine ModuleCat.hom_ext <| LinearMap.ext fun w => ?_
          have h2 : (opRegIso k n).hom.hom ((opRegIso k n).inv.hom
              ((piIncl (ProjR k n) i).hom w)) = (piIncl (ProjR k n) i).hom w :=
            DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (opRegIso k n).inv_hom_id) _
          change (piProj (ProjR k n) i).hom
            ((opRegIso k n).hom.hom ((opRegIso k n).inv.hom ((piIncl (ProjR k n) i).hom w))) = w
          rw [h2]; exact DFunLike.congr_fun
            (ModuleCat.hom_ext_iff.mp (piIncl_comp_piProj_self (ProjR k n) i)) w
        change cokerExtProjRSelf k n hn i
          (((Ext.mk₀ isoU.inv).comp ((Ext.mk₀ isoU.hom).comp _ (zero_add g)) (zero_add g)).comp
            _ (add_zero g)) = c
        let β : Ext.{u} (cokerMod k n hn i) (projRMod k n i) g :=
          (cokerExtProjRSelf k n hn i).symm c
        let ιi : projRMod k n i ⟶ ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
          piIncl (ProjR k n) i ≫ (opRegIso k n).inv
        let πi : ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ ⟶ projRMod k n i :=
          (opRegIso k n).hom ≫ piProj (ProjR k n) i
        have hinner : ((Ext.mk₀ isoU.inv).comp
            ((Ext.mk₀ isoU.hom).comp (β.comp (Ext.mk₀ ιi) (add_zero g)) (zero_add g))
            (zero_add g)).comp (Ext.mk₀ πi) (add_zero g) = β := by
          rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add g) (zero_add g),
            Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp,
            Ext.comp_assoc β (Ext.mk₀ ιi) (Ext.mk₀ πi) (add_zero g) (zero_add 0) (add_zero g),
            Ext.mk₀_comp_mk₀, show ιi ≫ πi = 𝟙 (projRMod k n i) from hpi, Ext.comp_mk₀_id]
        exact (congrArg (cokerExtProjRSelf k n hn i) hinner).trans
          ((cokerExtProjRSelf k n hn i).apply_symm_apply c) }
  have hgr_U : HasGrade Aᵐᵒᵖ (dualMod A (simpleMod k n i) g) g := by
    refine ⟨fun q hq => Subsingleton.intro fun α β => ?_,
      ⟨⟨toK.symm 1, 0, fun h => one_ne_zero
        ((toK.apply_symm_apply 1).symm.trans (by rw [h, map_zero]))⟩⟩⟩
    suffices ∀ γ : Ext.{u} (dualMod A (simpleMod k n i) g) (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) q, γ = 0 by
      rw [this α, this β]
    intro γ
    have h1 : ((Ext.mk₀ isoU.inv).comp γ (zero_add q)).comp
        (Ext.mk₀ (opRegIso k n).hom) (add_zero q) = 0 :=
      (ext_zero_of_pi_right (ProjR k n) fun m =>
        coker_ext_projR_zero k hn i m q (fun h => by omega)).elim _ _
    have h2 : (Ext.mk₀ isoU.inv).comp γ (zero_add q) = 0 := by
      calc _ = (((Ext.mk₀ isoU.inv).comp γ (zero_add q)).comp
            (Ext.mk₀ (opRegIso k n).hom) (add_zero q)).comp
            (Ext.mk₀ (opRegIso k n).inv) (add_zero q) := by
            rw [Ext.comp_assoc _ _ _ (add_zero q) (zero_add 0) (add_zero q),
              Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
        _ = 0 := by rw [h1, Ext.zero_comp]
    calc γ = (Ext.mk₀ isoU.hom).comp ((Ext.mk₀ isoU.inv).comp γ (zero_add q)) (zero_add q) := by
          rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q),
            Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
      _ = 0 := by rw [h2, Ext.comp_zero]
  refine ⟨perfect_of_grade_le hgr_U hle_U, ⟨?_⟩⟩
  let Mdd : ModuleCat.{u} A := doubleOpMod (dualMod Aᵐᵒᵖ (dualMod A (simpleMod k n i) g) g)
  let eMdd : Mdd ≃ₗ[A] SimpleCarrier k n i :=
    { toFun := fun (x : ExtDualCarrier Aᵐᵒᵖ (dualMod A (simpleMod k n i) g) g) =>
        (⟨toK x.val⟩ : SimpleCarrier k n i)
      invFun := fun s => ⟨toK.symm s.val⟩
      left_inv := fun x => by cases x; dsimp only; rw [toK.symm_apply_apply]
      right_inv := fun s => by cases s; simp
      map_add' := fun x y => congrArg SimpleCarrier.mk (map_add toK x.val y.val)
      map_smul' := fun (a : A) x => congrArg SimpleCarrier.mk <| by
        change toK (x.val.comp (Ext.mk₀ (rightMulHom Aᵐᵒᵖ (MulOpposite.op a))) (add_zero g)) =
          vertexAug k n i a * toK x.val
        have htoK_app : ∀ γ : Ext.{u} (dualMod A (simpleMod k n i) g) (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) g,
            toK γ = cokerExtProjRSelf k n hn i
              (((Ext.mk₀ isoU.inv).comp γ (zero_add g)).comp
                (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i)) (add_zero g)) :=
          fun _ => rfl
        rw [htoK_app, htoK_app,
          ← Ext.comp_assoc (Ext.mk₀ isoU.inv) x.val
            (Ext.mk₀ (rightMulHom Aᵐᵒᵖ (MulOpposite.op a)))
            (zero_add g) (add_zero g) (zero_add g),
          Ext.comp_assoc ((Ext.mk₀ isoU.inv).comp x.val (zero_add g))
            (Ext.mk₀ (rightMulHom Aᵐᵒᵖ (MulOpposite.op a)))
            (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i))
            (add_zero g) (zero_add 0) (add_zero g),
          Ext.mk₀_comp_mk₀]
        set β := (Ext.mk₀ isoU.inv).comp x.val (zero_add g)
        have hrow : rightMulHom Aᵐᵒᵖ (MulOpposite.op a) ≫ (opRegIso k n).hom ≫
            piProj (ProjR k n) i =
            ∑ m : Fin n, ((opRegIso k n).hom ≫ piProj (ProjR k n) m) ≫
              (piIncl (ProjR k n) m ≫ (opRegIso k n).inv ≫
                rightMulHom Aᵐᵒᵖ (MulOpposite.op a) ≫ (opRegIso k n).hom ≫
                piProj (ProjR k n) i) := by
          have hid : (opRegIso k n).hom ≫
              (∑ m : Fin n, piProj (ProjR k n) m ≫ piIncl (ProjR k n) m) ≫
              (opRegIso k n).inv = 𝟙 _ := by
            rw [sum_piProj_comp_piIncl, Category.id_comp, Iso.hom_inv_id]
          conv_lhs => rw [← Category.id_comp (rightMulHom Aᵐᵒᵖ _), ← hid]
          simp [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        let Qi : ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
          ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ (ProjR k n i)
        have hdiag : piIncl (ProjR k n) i ≫ (opRegIso k n).inv ≫
            rightMulHom Aᵐᵒᵖ (MulOpposite.op a) ≫ (opRegIso k n).hom ≫ piProj (ProjR k n) i =
            opKSmulHom (vertexAug k n i a) Qi := by
          refine ModuleCat.hom_ext <| LinearMap.ext fun w => Subtype.ext <| funext fun s => ?_
          change (beilinsonEquiv k n (a * (beilinsonEquiv k n).symm
              ⟨fun r j => ((Pi.single i (w : ProjR k n i) : ∀ m, ProjR k n m) r).1 j, _⟩)).1 i s =
            ((algebraMap k Aᵐᵒᵖ (vertexAug k n i a)) • (w : ProjR k n i)).1 s
          rw [projR_algebraMap_smul, map_mul, AlgEquiv.apply_symm_apply]
          change (∑ l, (beilinsonEquiv k n a).1 i l *
            ((Pi.single i w : ∀ m, ProjR k n m) l).1 s) = vertexAug k n i a • w.1 s
          rw [Finset.sum_eq_single i]
          · rw [Pi.single_eq_same]
            have hhom : (beilinsonEquiv k n a).1 i i ∈ Homog k n 0 := by
              simpa using ((beilinsonEquiv k n a).2 i i).1 le_rfl
            rw [homog_zero_eq_C hhom, ← vertexAug_eq, Algebra.smul_def]; rfl
          · intro l _ hli; rw [Pi.single_eq_of_ne hli]; simp
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hrow, Ext.mk₀_sum, Ext.comp_sum]
        refine (_root_.map_sum (cokerExtProjRSelf k n hn i) _ Finset.univ).trans ?_
        rw [Finset.sum_eq_single i]
        · rw [hdiag]
          have h1 : β.comp (Ext.mk₀ (((opRegIso k n).hom ≫ piProj (ProjR k n) i) ≫
              opKSmulHom (vertexAug k n i a) Qi)) (add_zero g) =
              (β.comp (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i))
                (add_zero g)).comp
                (Ext.mk₀ (opKSmulHom (vertexAug k n i a) Qi)) (add_zero g) := by
            rw [Ext.comp_assoc _ _ _ (add_zero g) (zero_add 0) (add_zero g),
              Ext.mk₀_comp_mk₀]
          refine (congrArg (cokerExtProjRSelf k n hn i) h1).trans ?_
          set γ : Ext.{u} (cokerMod k n hn i) (projRMod k n i) (gStd n i) :=
            β.comp (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) i)) (add_zero g)
          obtain ⟨ψ, hψ, hψeq⟩ := (dualKoszulRes k n hn i).extMk_surjective
            γ (gStd n i + 1) rfl
          have hsm : γ.comp (Ext.mk₀ (opKSmulHom (vertexAug k n i a) (projRMod k n i)))
              (add_zero (gStd n i)) = extOpSmul (vertexAug k n i a) γ := by
            rw [← hψeq]
            exact (extMk_opSmul (dualKoszulRes k n hn i) ψ hψ (vertexAug k n i a)).symm
          exact (congrArg (cokerExtProjRSelf k n hn i) hsm).trans
            (cokerExtProjRSelf_smul k n hn i (vertexAug k n i a) γ)
        · intro m _ hmi
          have hm1 : β.comp (Ext.mk₀ (((opRegIso k n).hom ≫ piProj (ProjR k n) m) ≫
              (piIncl (ProjR k n) m ≫ (opRegIso k n).inv ≫
                rightMulHom Aᵐᵒᵖ (MulOpposite.op a) ≫ (opRegIso k n).hom ≫
                piProj (ProjR k n) i))) (add_zero g) =
              (β.comp (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) m))
                (add_zero g)).comp
                (Ext.mk₀ (piIncl (ProjR k n) m ≫ (opRegIso k n).inv ≫
                  rightMulHom Aᵐᵒᵖ (MulOpposite.op a) ≫ (opRegIso k n).hom ≫
                  piProj (ProjR k n) i)) (add_zero g) := by
            rw [Ext.comp_assoc _ _ _ (add_zero g) (zero_add 0) (add_zero g), Ext.mk₀_comp_mk₀]
          have hm0 : β.comp (Ext.mk₀ ((opRegIso k n).hom ≫ piProj (ProjR k n) m))
              (add_zero g) = 0 :=
            (coker_ext_projR_zero k hn i m g (fun h => hmi h.2)).elim _ 0
          rw [hm1, hm0, Ext.zero_comp]
          exact map_zero (cokerExtProjRSelf k n hn i)
        · intro h; exact absurd (Finset.mem_univ i) h }
  exact eMdd.toModuleIso

/-- Syzygy objects and short exact sequences of `dualKoszulRes k n hn j`. -/
private def dualSyz (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (t : ℕ) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  match t with
  | 0 => cokerMod k n hn j
  | t' + 1 =>
      ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
        (LinearMap.range ((dualKoszulRes k n hn j).complex.d (t' + 1) t').hom)

private lemma dualSyz_ses (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    {t : ℕ} (ht : t < gStd n j) :
    ∃ S : ShortComplex (ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ),
      S.ShortExact ∧
      S.X₁ = dualSyz k n hn j (t + 1) ∧
      S.X₂ = (dualKoszulRes k n hn j).complex.X t ∧
      S.X₃ = dualSyz k n hn j t := by
  let R := dualKoszulRes k n hn j
  cases t with
  | zero =>
      let f : dualSyz k n hn j 1 ⟶ R.complex.X 0 :=
        ModuleCat.ofHom (LinearMap.range (R.complex.d 1 0).hom).subtype
      let g : R.complex.X 0 ⟶ cokerMod k n hn j := dualRAug k n hn j
      have hfg : f ≫ g = 0 := by
        refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, y, hy⟩ => ?_
        have h1 : (R.complex.d 1 0 ≫ R.π.f 0).hom y = 0 := by
          rw [ProjectiveResolution.complex_d_comp_π_f_zero]; rfl
        change g.hom x = 0
        rw [← hy]; exact h1
      refine ⟨ShortComplex.mk f g hfg,
        { mono_f := (ModuleCat.mono_iff_injective f).mpr Subtype.val_injective
          epi_g := (ModuleCat.epi_iff_surjective g).mpr fun q => by
            obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
            exact ⟨(eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)).symm).hom w, by
              change Submodule.Quotient.mk ((eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _))).hom
                ((eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)).symm).hom w)) = _
              rw [mod_eqToHom_symm]⟩
          exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            have hmem : eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)) x ∈ coboundSub k n hn j :=
              (Submodule.Quotient.mk_eq_zero _).mp hx
            obtain ⟨u, hu⟩ := (mem_coboundSub_succ hn
              (show gStd n j = (gStd n j - 1) + 1 by omega) _).mp hmem
            have hy : R.complex.d 1 0 (eqToHom (dualRX_eq k n hn j 1 (by omega)).symm u) = x := by
              apply_fun eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)) using
                (ModuleCat.mono_iff_injective _).mp inferInstance
              funext I; apply Subtype.ext; funext s
              exact (dualRd_val hn j 0 (by omega) u I s).trans (hu I s)
            exact ⟨⟨x, _, hy⟩, rfl⟩ },
        rfl, rfl, rfl⟩
  | succ t' =>
      let f : dualSyz k n hn j (t' + 2) ⟶ R.complex.X (t' + 1) :=
        ModuleCat.ofHom (LinearMap.range (R.complex.d (t' + 2) (t' + 1)).hom).subtype
      let g : R.complex.X (t' + 1) ⟶ dualSyz k n hn j (t' + 1) :=
        ModuleCat.ofHom (R.complex.d (t' + 1) t').hom.rangeRestrict
      have hfg : f ≫ g = 0 := by
        refine ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, y, hy⟩ => Subtype.ext ?_
        have h1 : (R.complex.d (t' + 2) (t' + 1) ≫ R.complex.d (t' + 1) t').hom y = 0 := by
          rw [R.complex.d_comp_d]; rfl
        change (R.complex.d (t' + 1) t').hom x = 0
        rw [← hy]; exact h1
      have hex := R.exact_succ t'
      rw [ShortComplex.moduleCat_exact_iff] at hex
      refine ⟨ShortComplex.mk f g hfg,
        { mono_f := (ModuleCat.mono_iff_injective f).mpr Subtype.val_injective
          epi_g := (ModuleCat.epi_iff_surjective g).mpr fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
          exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            obtain ⟨y, hy⟩ := hex x (congrArg Subtype.val hx)
            exact ⟨⟨x, y, hy⟩, rfl⟩ },
        rfl, rfl, rfl⟩

private def dualSyzTopIso (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (dualKoszulRes k n hn j).complex.X (gStd n j) ≅ dualSyz k n hn j (gStd n j) := by
  let R := dualKoszulRes k n hn j
  rcases hg : gStd n j with _ | g'
  · let g0 : R.complex.X 0 ⟶ cokerMod k n hn j := dualRAug k n hn j
    have hsurj : Function.Surjective g0.hom := fun q => by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨(eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)).symm).hom w, by
        change Submodule.Quotient.mk ((eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _))).hom
          ((eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _)).symm).hom w)) = _
        rw [mod_eqToHom_symm]⟩
    have hinj : Function.Injective g0.hom := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hmem : (eqToHom (dualRX_eq k n hn j 0 (Nat.zero_le _))).hom x ∈ coboundSub k n hn j :=
        (Submodule.Quotient.mk_eq_zero _).mp hx
      have hw0 := (mem_coboundSub_zero hn hg _).mp hmem
      have hx0 : x = 0 := by
        rw [← mod_eqToHom_symm' (dualRX_eq k n hn j 0 (Nat.zero_le _)) x, hw0, map_zero]; rfl
      rw [hx0]; exact Submodule.zero_mem _
    exact (LinearEquiv.ofBijective g0.hom ⟨hinj, hsurj⟩).toModuleIso
  · let g : R.complex.X (g' + 1) ⟶ dualSyz k n hn j (g' + 1) :=
      ModuleCat.ofHom (R.complex.d (g' + 1) g').hom.rangeRestrict
    have hsurj : Function.Surjective g.hom := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    have hinj : Function.Injective g.hom := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hex := R.exact_succ g'
      rw [ShortComplex.moduleCat_exact_iff] at hex
      obtain ⟨y, rfl⟩ := hex x (congrArg Subtype.val hx)
      have hz : IsZero (R.complex.X (g' + 2)) := by
        have hX : R.complex.X (g' + 2) = dualRX k n hn j (g' + 2) := rfl
        rw [hX]; dsimp [dualRX]
        rw [if_neg (by omega)]; exact ModuleCat.isZero_of_subsingleton _
      have hy0 : y = 0 :=
        congrArg (fun f : R.complex.X (g' + 2) ⟶ R.complex.X (g' + 2) => f.hom y)
          (hz.eq_of_src (𝟙 _) 0)
      rw [hy0, map_zero]; exact Submodule.zero_mem _
    exact (LinearEquiv.ofBijective g.hom ⟨hinj, hsurj⟩).toModuleIso

private lemma coker_ext_dualX_zero (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (i j : Fin n) {t : ℕ} (ht : t ≤ gStd n j) (r : ℕ)
    (hne : ¬ (r = gStd n i ∧ t = gStd n i)) :
    Subsingleton (Ext.{u} (cokerMod k n hn i) ((dualKoszulRes k n hn j).complex.X t) r) := by
  have heq : (dualKoszulRes k n hn j).complex.X t =
      ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
        (ExtIdx n (gStd n j - t) → ProjR k n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩) :=
    dif_pos ht
  rw [heq]
  refine ext_zero_of_pi_right _ fun _ => coker_ext_projR_zero k hn i _ r ?_
  rintro ⟨hr, hm⟩
  have hmi : n - 1 - t = i.1 := congrArg Fin.val hm
  have := i.2; have := j.2; have ht' : t ≤ n - 1 - j.1 := ht
  exact hne ⟨hr, by unfold gStd at hr ⊢; omega⟩

/-- Self-orthogonality `Ext_{A_nᵐᵒᵖ}^q(cokerMod i, cokerMod j) = 0` for all `q > 0`. -/
private lemma coker_ext_coker_zero_of_pos (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (i j : Fin n) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Ext.{u} (cokerMod k n hn i) (cokerMod k n hn j) q) := by
  suffices ∀ t : ℕ, t ≤ gStd n j →
      Subsingleton (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j t) (q + t)) from
    this 0 (Nat.zero_le _)
  intro t ht
  obtain ⟨k', hk', hk'_le⟩ : ∃ k', t = gStd n j - k' ∧ k' ≤ gStd n j :=
    ⟨gStd n j - t, by omega, by omega⟩
  clear ht; subst hk'
  induction k' with
  | zero =>
      simp only [Nat.sub_zero]
      let iso := dualSyzTopIso k n hn j
      have := coker_ext_dualX_zero k hn i j le_rfl (q + gStd n j) (by omega)
      refine Subsingleton.intro fun α β => ?_
      suffices ∀ γ : Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (gStd n j))
          (q + gStd n j), γ = 0 by rw [this α, this β]
      intro γ
      have h0 : γ.comp (Ext.mk₀ iso.inv) (add_zero _) = 0 := Subsingleton.elim _ _
      calc γ = (γ.comp (Ext.mk₀ iso.inv) (add_zero _)).comp (Ext.mk₀ iso.hom) (add_zero _) := by
            rw [Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (add_zero _),
              Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
        _ = 0 := by rw [h0, Ext.zero_comp]
  | succ k' ih =>
      set t := gStd n j - (k' + 1)
      have ht : t < gStd n j := by omega
      have ht1 : t + 1 = gStd n j - k' := by omega
      have hih : Subsingleton (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (t + 1))
          (q + (t + 1))) := ht1 ▸ ih (by omega)
      obtain ⟨S, hS, hX1, hX2, hX3⟩ := dualSyz_ses k hn j ht
      refine Subsingleton.intro fun α β => ?_
      suffices ∀ γ : Ext.{u} (cokerMod k n hn i) S.X₃ (q + t), γ = 0 by
        rw [hX3] at this; rw [this α, this β]
      intro γ
      have hδ : γ.comp hS.extClass (show (q + t) + 1 = q + (t + 1) by omega) = 0 := by
        exact (hX1.symm ▸ hih).elim _ _
      obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ (cokerMod k n hn i) hS γ
        (show (q + t) + 1 = q + (t + 1) by omega) hδ
      have hx₂ : x₂ = 0 := by
        exact (hX2.symm ▸ coker_ext_dualX_zero k hn i j ht.le (q + t) (by omega)).elim _ _
      rw [hx₂, Ext.zero_comp]

/-- Dimension upper bound `finrank k (cokerMod i ⟶ cokerMod j) ≤ C(n, i - j)` for `j ≤ i`
(and `0` for `i < j`). -/
private lemma coker_hom_finrank_le (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    Module.Finite k (cokerMod k n hn i ⟶ cokerMod k n hn j) ∧
    Module.finrank k (cokerMod k n hn i ⟶ cokerMod k n hn j) ≤
      if j ≤ i then n.choose (i.1 - j.1) else 0 := by
  have hbound : ∀ t : ℕ, t ≤ gStd n j →
      let _ : Module k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j t) t) :=
        extOpModule k (cokerMod k n hn i) (dualSyz k n hn j t) t
      Module.Finite k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j t) t) ∧
      Module.finrank k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j t) t) ≤
        if t ≤ gStd n i ∧ gStd n i ≤ gStd n j then n.choose (i.1 - j.1) else 0 := by
    intro t ht
    obtain ⟨k', hk', hk'_le⟩ : ∃ k', t = gStd n j - k' ∧ k' ≤ gStd n j :=
      ⟨gStd n j - t, by omega, by omega⟩
    clear ht; subst hk'
    have hdualX_rank : ∀ (s : ℕ) (hs : s = gStd n i) (hsj : s ≤ gStd n j),
        Module.Finite k (Ext.{u} (cokerMod k n hn i)
          ((dualKoszulRes k n hn j).complex.X s) s) ∧
        Module.finrank k (Ext.{u} (cokerMod k n hn i)
          ((dualKoszulRes k n hn j).complex.X s) s) = n.choose (i.1 - j.1) := by
      intro s hs hsj
      subst hs
      have hfin : (⟨n - 1 - gStd n i, by dsimp [gStd] at hsj; omega⟩ : Fin n) = i :=
        Fin.ext (by have := i.2; dsimp [gStd]; omega)
      have heqX : (dualKoszulRes k n hn j).complex.X (gStd n i) =
          ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
            (ExtIdx n (gStd n j - gStd n i) → ProjR k n i) :=
        (dif_pos hsj).trans (by rw [hfin])
      let F := fun _ : ExtIdx n (gStd n j - gStd n i) => ProjR k n i
      let linEq : Ext.{u} (cokerMod k n hn i)
          ((dualKoszulRes k n hn j).complex.X (gStd n i)) (gStd n i) ≃ₗ[k]
          ExtVec k n (gStd n j - gStd n i) :=
        { toFun := fun α I => cokerExtProjRSelf k n hn i
            (α.comp (Ext.mk₀ (eqToHom heqX ≫ piProj F I)) (add_zero _))
          invFun := fun ω => ∑ I : ExtIdx n (gStd n j - gStd n i),
            ((cokerExtProjRSelf k n hn i).symm (ω I)).comp
              (Ext.mk₀ (piIncl F I ≫ eqToHom heqX.symm)) (add_zero _)
          map_add' := fun α₁ α₂ => funext fun I => by
            dsimp only [Pi.add_apply]
            rw [Ext.add_comp]; exact map_add (cokerExtProjRSelf k n hn i) _ _
          map_smul' := fun c α => funext fun I => by
            change cokerExtProjRSelf k n hn i
              ((extOpSmul c α).comp (Ext.mk₀ _) (add_zero _)) =
              c * cokerExtProjRSelf k n hn i (α.comp (Ext.mk₀ _) (add_zero _))
            rw [extOpPostcomp_smul, cokerExtProjRSelf_smul]
          left_inv := fun α => by
            dsimp only
            have hid : eqToHom heqX ≫ (∑ I, piProj F I ≫ piIncl F I) ≫ eqToHom heqX.symm = 𝟙 _ := by
              rw [sum_piProj_comp_piIncl, Category.id_comp, eqToHom_trans, eqToHom_refl]
            conv_rhs => rw [← Ext.comp_mk₀_id α, ← hid]
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Ext.mk₀_sum, Ext.comp_sum]
            refine Finset.sum_congr rfl fun I _ => ?_
            let pI : ((dualKoszulRes k n hn j).complex.X (gStd n i)) ⟶ projRMod k n i :=
              eqToHom heqX ≫ piProj F I
            let ιI : projRMod k n i ⟶ ((dualKoszulRes k n hn j).complex.X (gStd n i)) :=
              piIncl F I ≫ eqToHom heqX.symm
            change ((cokerExtProjRSelf k n hn i).symm
                (cokerExtProjRSelf k n hn i (α.comp (Ext.mk₀ pI) (add_zero _)))).comp
                (Ext.mk₀ ιI) (add_zero _) =
              α.comp (Ext.mk₀ (eqToHom heqX ≫ (piProj F I ≫ piIncl F I) ≫ eqToHom heqX.symm))
                (add_zero _)
            rw [AddEquiv.symm_apply_apply,
              Ext.comp_assoc α (Ext.mk₀ pI) (Ext.mk₀ ιI) (add_zero _) (zero_add 0) (add_zero _),
              Ext.mk₀_comp_mk₀]
            congr 2
          right_inv := fun ω => funext fun I => by
            let pI : ((dualKoszulRes k n hn j).complex.X (gStd n i)) ⟶ projRMod k n i :=
              eqToHom heqX ≫ piProj F I
            let ιF : ∀ K, projRMod k n i ⟶ ((dualKoszulRes k n hn j).complex.X (gStd n i)) :=
              fun K => piIncl F K ≫ eqToHom heqX.symm
            change cokerExtProjRSelf k n hn i
              ((∑ K, ((cokerExtProjRSelf k n hn i).symm (ω K)).comp (Ext.mk₀ (ιF K))
                (add_zero _)).comp (Ext.mk₀ pI) (add_zero _)) = ω I
            rw [Ext.sum_comp, map_sum, Finset.sum_eq_single I]
            · have h1 : ιF I ≫ pI = 𝟙 (projRMod k n i) :=
                (Category.assoc (piIncl F I) (eqToHom heqX.symm) pI).trans
                  ((congrArg (piIncl F I ≫ ·)
                    (eqToHom_cancel_left heqX.symm (piProj F I))).trans
                    (piIncl_comp_piProj_self F I))
              rw [Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (add_zero _),
                Ext.mk₀_comp_mk₀, h1, Ext.comp_mk₀_id, AddEquiv.apply_symm_apply]
            · intro I' _ hI'
              have h0 : ιF I' ≫ pI = 0 :=
                (Category.assoc (piIncl F I') (eqToHom heqX.symm) pI).trans
                  ((congrArg (piIncl F I' ≫ ·)
                    (eqToHom_cancel_left heqX.symm (piProj F I))).trans
                    (piIncl_comp_piProj_ne F hI'))
              rw [Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (add_zero _),
                Ext.mk₀_comp_mk₀, h0, Ext.mk₀_zero, Ext.comp_zero, map_zero]
            · intro h; exact absurd (Finset.mem_univ I) h }
      have hdeg : gStd n j - gStd n i = i.1 - j.1 := by
        have := i.2; have := j.2; dsimp [gStd] at hsj ⊢; omega
      exact ⟨Module.Finite.equiv linEq.symm,
        by rw [LinearEquiv.finrank_eq linEq, Module.finrank_pi, card_extIdx, hdeg]⟩
    induction k' with
    | zero =>
        simp only [Nat.sub_zero]
        let _ : Module k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (gStd n j)) (gStd n j)) :=
          extOpModule k _ _ _
        let iso := dualSyzTopIso k n hn j
        let e : Ext.{u} (cokerMod k n hn i) ((dualKoszulRes k n hn j).complex.X (gStd n j))
            (gStd n j) ≃ₗ[k]
            Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (gStd n j)) (gStd n j) :=
          { toFun := fun α => α.comp (Ext.mk₀ iso.hom) (add_zero _)
            invFun := fun β => β.comp (Ext.mk₀ iso.inv) (add_zero _)
            map_add' := fun _ _ => Ext.add_comp _ _ _ _
            map_smul' := fun c α => extOpPostcomp_smul _ _ c α
            left_inv := fun α => by
              dsimp only
              rw [Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (add_zero _),
                Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
            right_inv := fun β => by
              dsimp only
              rw [Ext.comp_assoc _ _ _ (add_zero _) (zero_add 0) (add_zero _),
                Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id] }
        by_cases hgi : gStd n j = gStd n i
        · obtain ⟨hfin, hrk⟩ := hdualX_rank (gStd n j) hgi le_rfl
          have := hfin
          exact ⟨Module.Finite.equiv e,
            by rw [if_pos ⟨hgi.le, hgi.symm.le⟩, ← LinearEquiv.finrank_eq e, hrk]⟩
        · have := coker_ext_dualX_zero k hn i j le_rfl (gStd n j) (fun h => hgi h.1)
          have : Subsingleton (Ext.{u} (cokerMod k n hn i)
              (dualSyz k n hn j (gStd n j)) (gStd n j)) := e.symm.injective.subsingleton
          exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _⟩
    | succ k' ih =>
        set t := gStd n j - (k' + 1)
        have ht : t < gStd n j := by omega
        have ht1 : t + 1 = gStd n j - k' := by omega
        obtain ⟨hfin1, hrk1⟩ :
          let _ : Module k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (t + 1)) (t + 1)) :=
            extOpModule k _ _ _
          Module.Finite k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (t + 1)) (t + 1)) ∧
          Module.finrank k (Ext.{u} (cokerMod k n hn i) (dualSyz k n hn j (t + 1)) (t + 1)) ≤
            if t + 1 ≤ gStd n i ∧ gStd n i ≤ gStd n j then n.choose (i.1 - j.1) else 0 := by
          rw [ht1]; exact ih (by omega)
        obtain ⟨S, hS, hX1, hX2, hX3⟩ := dualSyz_ses k hn j ht
        -- k-module structure provided by private instance extOpModule
        have hfin1' : Module.Finite k (Ext.{u} (cokerMod k n hn i) S.X₁ (t + 1)) := by
          rw [hX1]; exact hfin1
        by_cases hti : t = gStd n i
        · have hrk1_0 : Module.finrank k (Ext.{u} (cokerMod k n hn i) S.X₁ (t + 1)) = 0 := by
            rw [hX1]; rw [if_neg (by omega)] at hrk1; omega
          have hsub1 : Subsingleton (Ext.{u} (cokerMod k n hn i) S.X₁ (t + 1)) :=
            Module.finrank_zero_iff.mp hrk1_0
          let gMap : Ext.{u} (cokerMod k n hn i) S.X₂ t →ₗ[k]
              Ext.{u} (cokerMod k n hn i) S.X₃ t :=
            { toFun := fun x => x.comp (Ext.mk₀ S.g) (add_zero t)
              map_add' := fun _ _ => Ext.add_comp _ _ _ _
              map_smul' := fun c x => extOpPostcomp_smul _ _ c x }
          have hsurj : Function.Surjective gMap := fun y =>
            Ext.covariant_sequence_exact₃ (cokerMod k n hn i) hS y rfl (hsub1.elim _ _)
          obtain ⟨hfin2, hrk2⟩ :
              Module.Finite k (Ext.{u} (cokerMod k n hn i) S.X₂ t) ∧
              Module.finrank k (Ext.{u} (cokerMod k n hn i) S.X₂ t) = n.choose (i.1 - j.1) := by
            rw [hX2]; exact hdualX_rank t hti ht.le
          have := hfin2
          have hfin3 : Module.Finite k (Ext.{u} (cokerMod k n hn i) S.X₃ t) :=
            Module.Finite.of_surjective gMap hsurj
          have hle3 : Module.finrank k (Ext.{u} (cokerMod k n hn i) S.X₃ t) ≤
              n.choose (i.1 - j.1) :=
            (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq hrk2
          rw [← hX3]; exact ⟨hfin3, by rwa [if_pos ⟨hti.le, hti ▸ ht.le⟩]⟩
        · have hsub2 : Subsingleton (Ext.{u} (cokerMod k n hn i) S.X₂ t) := by
            rw [hX2]; exact coker_ext_dualX_zero k hn i j ht.le t (fun h => hti h.1)
          let δMap : Ext.{u} (cokerMod k n hn i) S.X₃ t →ₗ[k]
              Ext.{u} (cokerMod k n hn i) S.X₁ (t + 1) :=
            { toFun := fun y => y.comp hS.extClass rfl
              map_add' := fun _ _ => Ext.add_comp _ _ _ _
              map_smul' := fun c y => extOpPostcomp_smul _ _ c y }
          have hinj : Function.Injective δMap := by
            rw [← LinearMap.ker_eq_bot, eq_bot_iff]
            intro y hy
            obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ (cokerMod k n hn i) hS y rfl hy
            rw [hsub2.elim x₂ 0, Ext.zero_comp]; exact Submodule.zero_mem _
          have hfin3 : Module.Finite k (Ext.{u} (cokerMod k n hn i) S.X₃ t) :=
            Module.Finite.of_injective δMap hinj
          have hle3 : Module.finrank k (Ext.{u} (cokerMod k n hn i) S.X₃ t) ≤
              Module.finrank k (Ext.{u} (cokerMod k n hn i) S.X₁ (t + 1)) :=
            LinearMap.finrank_le_finrank_of_injective hinj
          rw [← hX3]; rw [hX1] at hle3
          have hiff : (t + 1 ≤ gStd n i ∧ gStd n i ≤ gStd n j) ↔
              (t ≤ gStd n i ∧ gStd n i ≤ gStd n j) := by omega
          exact ⟨hfin3, hle3.trans (by
            by_cases hc : t ≤ gStd n i ∧ gStd n i ≤ gStd n j
            · rw [if_pos (hiff.mpr hc)] at hrk1; rwa [if_pos hc]
            · rw [if_neg (mt hiff.mp hc)] at hrk1; rwa [if_neg hc])⟩
  obtain ⟨hf0, hr0⟩ := hbound 0 (Nat.zero_le _)
  -- k-module structure on Ext^0 provided by private instance extOpModule
  have : Module.Finite k (Ext.{u} (cokerMod k n hn i) (cokerMod k n hn j) 0) := hf0
  let homToExt0 : (cokerMod k n hn i ⟶ cokerMod k n hn j) ≃ₗ[k]
      Ext.{u} (cokerMod k n hn i) (cokerMod k n hn j) 0 :=
    { toAddEquiv := Ext.addEquiv₀.symm
      map_smul' := fun c f => by
        dsimp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingHom.id_apply]
        change Ext.mk₀ (c • f) =
          (Ext.mk₀ (opKSmulHom c (cokerMod k n hn i))).comp (Ext.mk₀ f) (zero_add 0)
        rw [Ext.mk₀_comp_mk₀]; congr 1
        exact ModuleCat.hom_ext <| LinearMap.ext fun x =>
          (f.hom.map_smul (algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c) x).symm }
  have hiff : (0 ≤ gStd n i ∧ gStd n i ≤ gStd n j) ↔ j ≤ i := by
    change _ ↔ j.1 ≤ i.1; have := i.2; have := j.2; dsimp [gStd]; omega
  exact ⟨Module.Finite.equiv homToExt0.symm,
    (LinearEquiv.finrank_eq homToExt0).trans_le
      (by by_cases hji : j ≤ i
          · rw [if_pos (hiff.mpr hji)] at hr0; rwa [if_pos hji]
          · rw [if_neg (mt hiff.mp hji)] at hr0; rwa [if_neg hji])⟩

/-! ### Section 4. Finite `add(W_A)`-coresolution of `A_nᵐᵒᵖ`, tilted algebra
`End_{A_nᵐᵒᵖ}(W_A) ≅ E(A_n)`, and main theorem `OMA.solution` -/

/-! #### 4A. Right-wedge morphisms `rwedgeHom : cokerMod i ⟶ cokerMod j` (`j ≤ i`) -/

private def topRwedge (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : j ≤ i)
    (ω : ExtVec k n (i.1 - j.1)) :
    TopCo k n hn i →ₗ[(BeilinsonAlgebra k n)ᵐᵒᵖ] TopCo k n hn j where
  toFun w L :=
    have hdeg : L.1.card = gStd n i + (i.1 - j.1) := by
      have := i.2; have := j.2; change j.1 ≤ i.1 at h; rw [L.2]; dsimp [gStd]; omega
    ⟨fun s => polyRwedge (fun J => (w J).1 s) ω ⟨L.1, hdeg⟩, fun s =>
      ⟨fun hs => polyRwedge_homog (fun J => ((w J).2 s).1 hs) ω ⟨L.1, hdeg⟩,
       fun hs => by
        dsimp [polyRwedge]
        exact Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun _ _ => by
          rw [((w J).2 s).2 hs, smul_zero, ite_self]⟩⟩
  map_add' _ _ := funext fun _ => Subtype.ext <| funext fun _ => by
    dsimp [polyRwedge]; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      split_ifs <;> simp [smul_add]
  map_smul' a w := funext fun L => Subtype.ext <| funext fun s => by
    dsimp only [RingHom.id_apply, polyRwedge]
    change (∑ J, ∑ K, if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then
      (wsgn k J.1 K.1 * ω K) • (∑ l, (w J).1 l * (beilinsonEquiv k n a.unop).1 l s) else 0) =
      ∑ l, (∑ J, ∑ K, if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then
        (wsgn k J.1 K.1 * ω K) • (w J).1 l else 0) * (beilinsonEquiv k n a.unop).1 l s
    simp_rw [Finset.sum_mul]
    symm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_))
    symm
    split_ifs
    · rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => (smul_mul_assoc _ _ _).symm
    · symm; exact Finset.sum_eq_zero fun _ _ => zero_mul _

private lemma topRwedge_mem_cobound (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h : j ≤ i) (ω : ExtVec k n (i.1 - j.1)) {w : TopCo k n hn i}
    (hw : w ∈ coboundSub k n hn i) :
    topRwedge k hn h ω w ∈ coboundSub k n hn j := by
  have := i.2; have := j.2; change j.1 ≤ i.1 at h
  rcases Nat.eq_zero_or_pos (gStd n i) with hg0 | hgpos
  · rw [(mem_coboundSub_zero hn hg0 w).mp hw, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨g', hg'⟩ : ∃ g', gStd n i = g' + 1 := ⟨gStd n i - 1, by omega⟩
    obtain ⟨u, hu⟩ := (mem_coboundSub_succ hn hg' w).mp hw
    have hgj : gStd n j = (g' + (i.1 - j.1)) + 1 := by dsimp [gStd] at hg' ⊢; omega
    rw [mem_coboundSub_succ hn hgj]
    let u' : ExtIdx n (g' + (i.1 - j.1)) → ProjR k n ⟨n - 2, by omega⟩ := fun M =>
      ⟨fun s => polyRwedge (fun J => (u J).1 s) ω M, fun s =>
        ⟨fun hs => polyRwedge_homog (fun J => ((u J).2 s).1 hs) ω M,
         fun hs => by
          dsimp [polyRwedge]
          exact Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun _ _ => by
            rw [((u J).2 s).2 hs, smul_zero, ite_self]⟩⟩
    refine ⟨u', fun L s => ?_⟩
    change koszulCodel k n (g' + (i.1 - j.1)) (polyRwedge (fun J => (u J).1 s) ω)
        ⟨L.1, L.2.trans hgj⟩ =
      polyRwedge (fun I => (w I).1 s) ω ⟨L.1, by rw [L.2]; dsimp [gStd]; omega⟩
    rw [koszulCodel_polyRwedge]
    have hfn : ∀ (gi : ℕ) (hgi : gi = g' + 1) (wf : ExtIdx n gi → Poly k n)
        (hwf : ∀ I : ExtIdx n (g' + 1),
          koszulCodel k n g' (fun J => (u J).1 s) I = wf ⟨I.1, I.2.trans hgi.symm⟩)
        (M : ExtIdx n (gi + (i.1 - j.1))),
        polyRwedge (koszulCodel k n g' (fun J => (u J).1 s)) ω
          ⟨M.1, by rw [M.2, hgi]⟩ = polyRwedge wf ω M := by
      rintro _ rfl wf hwf M
      exact congrFun (congrArg (fun f => polyRwedge f ω) (funext hwf)) M
    exact hfn (gStd n i) hg' (fun I => (w I).1 s)
      (fun I => hu ⟨I.1, I.2.trans hg'.symm⟩ s)
      ⟨L.1, by rw [L.2]; dsimp [gStd]; omega⟩

private def rwedgeHom (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : j ≤ i)
    (ω : ExtVec k n (i.1 - j.1)) :
    cokerMod k n hn i ⟶ cokerMod k n hn j :=
  ModuleCat.ofHom <| (coboundSub k n hn i).mapQ (coboundSub k n hn j) (topRwedge k hn h ω)
    fun _ hw => topRwedge_mem_cobound k hn h ω hw

private lemma rwedgeHom_add {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : j ≤ i)
    (ω₁ ω₂ : ExtVec k n (i.1 - j.1)) :
    rwedgeHom k hn h (ω₁ + ω₂) = rwedgeHom k hn h ω₁ + rwedgeHom k hn h ω₂ := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (coboundSub k n hn j).mkQ (topRwedge k hn h (ω₁ + ω₂) w) =
    (coboundSub k n hn j).mkQ (topRwedge k hn h ω₁ w) +
      (coboundSub k n hn j).mkQ (topRwedge k hn h ω₂ w)
  rw [← map_add]; congr 1
  funext L; apply Subtype.ext; funext s
  change polyRwedge (fun I => (w I).1 s) (ω₁ + ω₂) _ =
    polyRwedge (fun I => (w I).1 s) ω₁ _ + polyRwedge (fun I => (w I).1 s) ω₂ _
  dsimp only [polyRwedge]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · dsimp only [Pi.add_apply]; rw [mul_add, add_smul]
  · simp

private lemma rwedgeHom_zero {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h : j ≤ i) :
    rwedgeHom k hn h (0 : ExtVec k n (i.1 - j.1)) = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (topRwedge k hn h 0 w) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem (coboundSub k n hn j)
  funext L; apply Subtype.ext; funext s; simp [topRwedge, polyRwedge]

private lemma rwedgeHom_neg {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : j ≤ i)
    (ω : ExtVec k n (i.1 - j.1)) :
    rwedgeHom k hn h (-ω) = -rwedgeHom k hn h ω := by
  rw [eq_neg_iff_add_eq_zero, ← rwedgeHom_add, neg_add_cancel, rwedgeHom_zero]

private lemma rwedgeHom_smul {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (h : j ≤ i)
    (c : k) (ω : ExtVec k n (i.1 - j.1)) :
    rwedgeHom k hn h (c • ω) = c • rwedgeHom k hn h ω := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hL : (rwedgeHom k hn h (c • ω)).hom (Submodule.Quotient.mk w) =
      (Submodule.Quotient.mk (topRwedge k hn h (c • ω) w) : CokerCarrier k n hn j) := rfl
  have hR : (c • rwedgeHom k hn h ω).hom (Submodule.Quotient.mk w) =
      algebraMap k (BeilinsonAlgebra k n)ᵐᵒᵖ c •
        (Submodule.Quotient.mk (topRwedge k hn h ω w) : CokerCarrier k n hn j) :=
    rfl
  rw [hL, hR, coker_algebraMap_smul]
  refine congrArg (coboundSub k n hn j).mkQ ?_
  funext L; apply Subtype.ext; funext s
  change polyRwedge (fun I => (w I).1 s) (c • ω) _ =
    c • polyRwedge (fun I => (w I).1 s) ω _
  dsimp only [polyRwedge, Pi.smul_apply, smul_eq_mul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · rw [smul_smul]; congr 1; ring
  · simp

private lemma rwedgeHom_id (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    rwedgeHom k hn (le_refl i) (extCast (Nat.sub_self i.1).symm (extUnit k n)) =
      𝟙 (cokerMod k n hn i) := by
  ext x; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk w; congr 1
  funext L; apply Subtype.ext; funext s
  have hprw : ∀ (d : ℕ) (hd : d = 0) (M : ExtIdx n (gStd n i + d)),
      polyRwedge (fun J => (w J).1 s) (extCast hd.symm (extUnit k n)) M =
        (w ⟨M.1, M.2.trans (by omega)⟩).1 s := by
    rintro _ rfl M; exact congrFun (polyRwedge_unit (fun J => (w J).1 s)) M
  exact hprw (i.1 - i.1) (Nat.sub_self i.1) ⟨L.1, by rw [L.2]; omega⟩

private lemma topRwedge_comp {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i l j : Fin n}
    (h₁ : l ≤ i) (h₂ : j ≤ l)
    (ω₁ : ExtVec k n (i.1 - l.1)) (ω₂ : ExtVec k n (l.1 - j.1))
    (w : TopCo k n hn i) :
    topRwedge k hn h₂ ω₂ (topRwedge k hn h₁ ω₁ w) =
      topRwedge k hn (le_trans h₂ h₁)
        (extCast (show (i.1 - l.1) + (l.1 - j.1) = i.1 - j.1 by
          have : l.1 ≤ i.1 := h₁; have : j.1 ≤ l.1 := h₂; omega) (extWedge ω₁ ω₂)) w := by
  have := i.2; have := l.2; have := j.2
  have h1' : l.1 ≤ i.1 := h₁; have h2' : j.1 ≤ l.1 := h₂
  funext L; apply Subtype.ext; funext s
  have hLhs : ∀ (gl : ℕ) (hgl : gl = gStd n i + (i.1 - l.1))
      (M : ExtIdx n (gl + (l.1 - j.1))),
      polyRwedge (fun J : ExtIdx n gl =>
        polyRwedge (fun I => (w I).1 s) ω₁ ⟨J.1, J.2.trans hgl⟩) ω₂ M =
      polyRwedge (polyRwedge (fun I => (w I).1 s) ω₁) ω₂
        ⟨M.1, by rw [M.2, hgl]⟩ := by rintro _ rfl _; rfl
  have hRhs : ∀ (d : ℕ) (hd : (i.1 - l.1) + (l.1 - j.1) = d)
      (M : ExtIdx n (gStd n i + d)),
      polyRwedge (fun I => (w I).1 s) (extWedge ω₁ ω₂) ⟨M.1, by rw [M.2, hd]⟩ =
        polyRwedge (fun I => (w I).1 s) (extCast hd (extWedge ω₁ ω₂)) M := by
    rintro _ rfl _; rfl
  exact (hLhs (gStd n l) (by unfold gStd; omega)
    ⟨L.1, by rw [L.2]; unfold gStd; omega⟩).trans
    ((polyRwedge_assoc (fun I => (w I).1 s) ω₁ ω₂ _).trans
      (hRhs (i.1 - j.1) (by omega) ⟨L.1, by rw [L.2]; unfold gStd; omega⟩))

private lemma rwedgeHom_comp {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) {i l j : Fin n}
    (h₁ : l ≤ i) (h₂ : j ≤ l)
    (ω₁ : ExtVec k n (i.1 - l.1)) (ω₂ : ExtVec k n (l.1 - j.1)) :
    rwedgeHom k hn h₁ ω₁ ≫ rwedgeHom k hn h₂ ω₂ =
      rwedgeHom k hn (le_trans h₂ h₁)
        (extCast (show (i.1 - l.1) + (l.1 - j.1) = i.1 - j.1 by
          have : l.1 ≤ i.1 := h₁; have : j.1 ≤ l.1 := h₂; omega) (extWedge ω₁ ω₂)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun w =>
      congrArg (coboundSub k n hn j).mkQ (topRwedge_comp hn h₁ h₂ ω₁ ω₂ w)

private lemma rwedgeHom_injective (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (h : j ≤ i) {ω : ExtVec k n (i.1 - j.1)} (h0 : rwedgeHom k hn h ω = 0) : ω = 0 := by
  funext K
  have hcard_compl : gStd n i ≤ K.1ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, K.2]
    have := i.2; have := j.2; change j.1 ≤ i.1 at h; dsimp [gStd]; omega
  obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := Finset.exists_subset_card_eq hcard_compl
  let J : ExtIdx n (gStd n i) := ⟨J₀, hJ₀card⟩
  have hdisj : Disjoint J.1 K.1 := Finset.subset_compl_iff_disjoint_right.mp hJ₀sub
  let L : ExtIdx n (gStd n j) := ⟨J.1 ∪ K.1, by
    rw [Finset.card_union_of_disjoint hdisj, J.2, K.2]
    have := i.2; have := j.2; change j.1 ≤ i.1 at h; dsimp [gStd]; omega⟩
  let w : TopCo k n hn i := Pi.single J (genR k n ⟨n - 1, by omega⟩)
  have hev : cokerTopEval k n hn j (rwedgeHom k hn h ω (Submodule.Quotient.mk w)) L = 0 := by
    rw [h0]; rfl
  change MvPolynomial.constantCoeff
    (polyRwedge (fun J' => (w J').1 ⟨n - 1, by omega⟩) ω ⟨L.1, _⟩) = 0 at hev
  dsimp [polyRwedge] at hev
  rw [map_sum, Finset.sum_eq_single J] at hev
  · rw [map_sum, Finset.sum_eq_single K] at hev
    · rw [if_pos ⟨hdisj, rfl⟩] at hev
      have hwJ : (w J).1 ⟨n - 1, by omega⟩ = 1 := by simp [w, genR]
      rw [hwJ] at hev
      rw [Algebra.smul_def, mul_one] at hev
      change MvPolynomial.constantCoeff (MvPolynomial.C (wsgn k J.1 K.1 * ω K)) = 0 at hev
      rw [MvPolynomial.constantCoeff_C] at hev
      exact (mul_eq_zero.mp hev).resolve_left (wsgn_ne_zero k J.1 K.1)
    · intro K' _ hK'
      refine (congrArg MvPolynomial.constantCoeff
        (if_neg fun hc : Disjoint J.1 K'.1 ∧ J.1 ∪ K'.1 = L.1 => hK' (Subtype.ext ?_))).trans
        (map_zero _)
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have hu : x ∈ J.1 ∪ K.1 := by
          have : x ∈ L.1 := hc.2 ▸ Finset.mem_union_right J.1 hx; exact this
        exact (Finset.mem_union.mp hu).resolve_left fun hxJ => Finset.disjoint_left.mp hc.1 hxJ hx
      · have hu : x ∈ J.1 ∪ K'.1 := by
          have : x ∈ L.1 := Finset.mem_union_right J.1 hx; rwa [← hc.2] at this
        exact (Finset.mem_union.mp hu).resolve_left fun hxJ => Finset.disjoint_left.mp hdisj hxJ hx
    · intro h'; exact absurd (Finset.mem_univ K) h'
  · intro J' _ hJ'
    rw [map_sum]; exact Finset.sum_eq_zero fun _ _ => by simp [w, Pi.single_eq_of_ne hJ']
  · intro h'; exact absurd (Finset.mem_univ J) h'

/-! #### 4B. Dual row Koszul acyclicity and finite exact `add(W_A)`-coresolution of `A_nᵐᵒᵖ` -/

private def MonIdx (n d : ℕ) : Type :=
  { m : Fin n →₀ ℕ // (m.sum fun _ c => c) = d }

private instance instDecEqMonIdx (n d : ℕ) : DecidableEq (MonIdx n d) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

private instance instFintypeMonIdx (n d : ℕ) : Fintype (MonIdx n d) :=
  Fintype.ofEquiv { f : Fin n → Fin (d + 1) // (∑ a : Fin n, (f a).1) = d }
    { toFun := fun f =>
        let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => (f.1 a).1)
        ⟨m, (Finset.sum_subset (Finset.subset_univ m.support)
          (fun _ _ ha => Finsupp.notMem_support_iff.mp ha)).trans f.2⟩
      invFun := fun m =>
        ⟨fun a => ⟨m.1 a, by
          by_cases ha : a ∈ m.1.support
          · have hle : m.1 a ≤ m.1.sum (fun _ c => c) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
            rw [m.2] at hle; omega
          · rw [Finsupp.notMem_support_iff.mp ha]; omega⟩,
         (Finset.sum_subset (Finset.subset_univ m.1.support)
          (fun _ _ ha => Finsupp.notMem_support_iff.mp ha)).symm.trans m.2⟩
      left_inv := fun _ => Subtype.ext <| funext fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext <| Finsupp.ext fun _ => rfl }

private def monAdd {n d : ℕ} (m : MonIdx n d) (a : Fin n) : MonIdx n (d + 1) :=
  ⟨m.1 + Finsupp.single a 1, by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), m.2,
      Finsupp.sum_single_index]; rfl⟩

private def monSub {n d : ℕ} (m : MonIdx n (d + 1)) (a : Fin n) (ha : 1 ≤ m.1 a) : MonIdx n d :=
  ⟨m.1 - Finsupp.single a 1, by
    have hle : Finsupp.single a 1 ≤ m.1 := fun x => by
      by_cases hxa : x = a
      · subst hxa; simpa
      · rw [Finsupp.single_eq_of_ne hxa]; exact Nat.zero_le _
    have hsum : ((m.1 - Finsupp.single a 1 + Finsupp.single a 1).sum fun _ c => c) = d + 1 := by
      rw [tsub_add_cancel_of_le hle]; exact m.2
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index] at hsum
    · omega
    · rfl⟩

private lemma monSub_monAdd {n d : ℕ} (m : MonIdx n d) (a : Fin n) :
    monSub (monAdd m a) a (by simp [monAdd]) = m :=
  Subtype.ext <| Finsupp.ext fun x => by simp [monSub, monAdd]

private lemma monAdd_monSub {n d : ℕ} (m : MonIdx n (d + 1)) (a : Fin n) (ha : 1 ≤ m.1 a) :
    monAdd (monSub m a ha) a = m :=
  Subtype.ext <| Finsupp.ext fun x => by
    dsimp [monAdd, monSub]
    by_cases hxa : x = a
    · subst hxa
      change m.1 x - Finsupp.single x 1 x + Finsupp.single x 1 x = m.1 x
      rw [Finsupp.single_eq_same]; omega
    · change m.1 x - Finsupp.single a 1 x + Finsupp.single a 1 x = m.1 x
      rw [Finsupp.single_eq_of_ne hxa]; omega

private lemma monAdd_comm {n d : ℕ} (m : MonIdx n d) (a b : Fin n) :
    monAdd (monAdd m a) b = monAdd (monAdd m b) a :=
  Subtype.ext (by dsimp [monAdd]; rw [add_assoc, add_comm (Finsupp.single a 1), ← add_assoc])

private lemma monomial_mem_homog (k : Type u) [Field k] {n d : ℕ} (m : MonIdx n d) :
    MvPolynomial.monomial m.1 (1 : k) ∈ Homog k n d := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  intro p hp
  rw [MvPolynomial.coeff_monomial] at hp
  split_ifs at hp with hpm
  · subst hpm; simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using m.2
  · exact absurd rfl hp

/-- Finite-dimensional `k`-linear adjoint of `koszulDel` and its all-characteristic acyclicity. -/
private abbrev KSpace (k : Type u) [Field k] (n s d : ℕ) : Type u :=
  MonIdx n d → ExtIdx n s → k

private def kSpaceToPoly (k : Type u) [Field k] {n s d : ℕ} (f : KSpace k n s d) :
    ExtIdx n s → Poly k n :=
  fun J => ∑ m : MonIdx n d, MvPolynomial.monomial m.1 (f m J)

private lemma kSpaceToPoly_homog (k : Type u) [Field k] {n s d : ℕ} (f : KSpace k n s d)
    (J : ExtIdx n s) : kSpaceToPoly k f J ∈ Homog k n d :=
  Submodule.sum_mem _ fun m _ => by
    simpa [MvPolynomial.smul_monomial] using
      Submodule.smul_mem (Homog k n d) (f m J) (monomial_mem_homog k m)

private lemma coeff_kSpaceToPoly (k : Type u) [Field k] {n s d : ℕ} (f : KSpace k n s d)
    (m : MonIdx n d) (J : ExtIdx n s) :
    MvPolynomial.coeff m.1 (kSpaceToPoly k f J) = f m J := by
  dsimp [kSpaceToPoly]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'; rw [MvPolynomial.coeff_monomial]; exact if_neg (fun h => hm' (Subtype.ext h))
  · intro h; exact absurd (Finset.mem_univ m) h

private def kDel (k : Type u) [Field k] (n s d : ℕ) :
    KSpace k n (s + 1) d →ₗ[k] KSpace k n s (d + 1) where
  toFun f m J := MvPolynomial.coeff m.1 (koszulDel k n s (kSpaceToPoly k f) J)
  map_add' f₁ f₂ := funext fun m => funext fun J => by
    have hadd : kSpaceToPoly k (f₁ + f₂) = kSpaceToPoly k f₁ + kSpaceToPoly k f₂ :=
      funext fun _ => by simp [kSpaceToPoly, Finset.sum_add_distrib]
    rw [hadd, map_add]; simp
  map_smul' c f := funext fun m => funext fun J => by
    have hsm : kSpaceToPoly k (c • f) = c • kSpaceToPoly k f :=
      funext fun _ => by simp [kSpaceToPoly, Finset.smul_sum, MvPolynomial.smul_monomial]
    rw [hsm, map_smul]; simp

private def kAdj (k : Type u) [Field k] (n s d : ℕ) :
    KSpace k n s (d + 1) →ₗ[k] KSpace k n (s + 1) d where
  toFun v m' I := ∑ a : Fin n, if ha : a ∈ I.1 then
    ((-1 : k) ^ s * ksgn k a (I.1.erase a)) *
      v (monAdd m' a) ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
    else 0
  map_add' _ _ := funext fun _ => funext fun _ => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  map_smul' _ _ := funext fun _ => funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

private lemma kDel_kAdj_pair (k : Type u) [Field k] (n s d : ℕ)
    (f : KSpace k n (s + 1) d) (v : KSpace k n s (d + 1)) :
    (∑ m : MonIdx n (d + 1), ∑ J : ExtIdx n s, kDel k n s d f m J * v m J) =
      (-1 : k) ^ s * (∑ m' : MonIdx n d, ∑ I : ExtIdx n (s + 1),
        f m' I * kAdj k n s d v m' I) := by
  have hterm : ∀ (a : Fin n) (I : ExtIdx n (s + 1)),
      (∑ m : MonIdx n (d + 1),
        MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f I) *
          (ksgn k a (I.1.erase a) *
            if ha : a ∈ I.1 then
              v m ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
            else 0)) =
      ∑ m' : MonIdx n d, f m' I *
        (ksgn k a (I.1.erase a) *
          if ha : a ∈ I.1 then
            v (monAdd m' a) ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
          else 0) := fun a I => by
    dsimp [kSpaceToPoly]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single (monAdd m' a)]
    · have hmul : MvPolynomial.X a * MvPolynomial.monomial m'.1 (f m' I) =
          MvPolynomial.monomial (monAdd m' a).1 (f m' I) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        exact congrArg (MvPolynomial.monomial · (f m' I)) (add_comm _ _)
      rw [hmul, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro m _ hm
      have hmul : MvPolynomial.X a * MvPolynomial.monomial m'.1 (f m' I) =
          MvPolynomial.monomial (monAdd m' a).1 (f m' I) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        exact congrArg (MvPolynomial.monomial · (f m' I)) (add_comm _ _)
      rw [hmul, MvPolynomial.coeff_monomial, if_neg (fun hc => hm (Subtype.ext hc.symm)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Rewrite LHS as ∑ a, ∑ I, LHS(hterm a I)
  have hL : (∑ m : MonIdx n (d + 1), ∑ J : ExtIdx n s, kDel k n s d f m J * v m J) =
      ∑ a : Fin n, ∑ I : ExtIdx n (s + 1), ∑ m : MonIdx n (d + 1),
        MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f I) *
          (ksgn k a (I.1.erase a) *
            if ha : a ∈ I.1 then
              v m ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
            else 0) := by
    have hexp : ∀ (m : MonIdx n (d + 1)) (J : ExtIdx n s),
        kDel k n s d f m J * v m J =
          ∑ a : Fin n, MvPolynomial.coeff m.1
            (if ha : a ∉ J.1 then ksgn k a J.1 •
              (MvPolynomial.X a * kSpaceToPoly k f ⟨insert a J.1, by
                rw [Finset.card_insert_of_notMem ha, J.2]⟩) else 0) * v m J :=
      fun m J => by
        change MvPolynomial.coeff m.1 (∑ a : Fin n, _) * v m J = _
        rw [MvPolynomial.coeff_sum, Finset.sum_mul]
    simp_rw [hexp]
    refine ((Finset.sum_congr rfl fun m _ =>
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)).trans
        (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) Finset.sum_comm
    let S1 := (Finset.univ : Finset (ExtIdx n s)).filter (fun J => a ∉ J.1)
    let S2 := (Finset.univ : Finset (ExtIdx n (s + 1))).filter (fun I => a ∈ I.1)
    have h1 : (∑ J : ExtIdx n s,
        MvPolynomial.coeff m.1 (if ha : a ∉ J.1 then ksgn k a J.1 •
          (MvPolynomial.X a * kSpaceToPoly k f ⟨insert a J.1, by
            rw [Finset.card_insert_of_notMem ha, J.2]⟩) else 0) * v m J) =
        ∑ J ∈ S1, if ha : a ∉ J.1 then
          MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f
            ⟨insert a J.1, by rw [Finset.card_insert_of_notMem ha, J.2]⟩) *
            (ksgn k a J.1 * v m J) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : ExtIdx n s => a ∉ J.1)]
      have hz : (∑ J ∈ Finset.univ.filter (fun J : ExtIdx n s => ¬ a ∉ J.1),
          MvPolynomial.coeff m.1 (if ha : a ∉ J.1 then ksgn k a J.1 •
            (MvPolynomial.X a * kSpaceToPoly k f ⟨insert a J.1, by
              rw [Finset.card_insert_of_notMem ha, J.2]⟩) else 0) * v m J) = 0 :=
        Finset.sum_eq_zero fun J hJ => by simp [(Finset.mem_filter.mp hJ).2]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have ha := (Finset.mem_filter.mp hJ).2
      rw [dif_pos ha, dif_pos ha, MvPolynomial.coeff_smul, smul_eq_mul]; ring
    have h2 : (∑ I : ExtIdx n (s + 1),
        MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f I) *
          (ksgn k a (I.1.erase a) *
            if ha : a ∈ I.1 then
              v m ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
            else 0)) =
        ∑ I ∈ S2, MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f I) *
          (ksgn k a (I.1.erase a) *
            if ha : a ∈ I.1 then
              v m ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
            else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : ExtIdx n (s + 1) => a ∈ I.1)]
      have hz : (∑ I ∈ Finset.univ.filter (fun I : ExtIdx n (s + 1) => ¬ a ∈ I.1),
          MvPolynomial.coeff m.1 (MvPolynomial.X a * kSpaceToPoly k f I) *
            (ksgn k a (I.1.erase a) *
              if ha : a ∈ I.1 then
                v m ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
              else 0)) = 0 :=
        Finset.sum_eq_zero fun I hI => by simp [(Finset.mem_filter.mp hI).2]
      rw [hz, add_zero]
    rw [h1, h2]
    exact Finset.sum_bij
      (fun J hJ => ⟨insert a J.1, by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hJ).2, J.2]⟩)
      (fun J _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a J.1⟩)
      (fun J₁ hJ₁ J₂ hJ₂ heq => Subtype.ext <| by
        have h1' := (Finset.mem_filter.mp hJ₁).2
        have h2' := (Finset.mem_filter.mp hJ₂).2
        have hv : insert a J₁.1 = insert a J₂.1 := congrArg Subtype.val heq
        rw [← Finset.erase_insert h1', hv, Finset.erase_insert h2'])
      (fun I hI =>
        have ha := (Finset.mem_filter.mp hI).2
        ⟨⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase a I.1⟩,
         Subtype.ext (Finset.insert_erase ha)⟩)
      (fun J hJ => by
        have ha := (Finset.mem_filter.mp hJ).2
        have hmem : a ∈ insert a J.1 := Finset.mem_insert_self a J.1
        rw [dif_pos ha, dif_pos hmem]
        have her : (⟨(insert a J.1).erase a, by
            rw [Finset.card_erase_of_mem hmem, Finset.card_insert_of_notMem ha, J.2]; rfl⟩ :
            ExtIdx n s) = J := Subtype.ext (Finset.erase_insert ha)
        exact congrArg (_ * ·) (congrArg₂ (· * ·)
          (congrArg (ksgn k a) (Finset.erase_insert ha)).symm (congrArg (v m) her.symm)))
  rw [hL]
  simp_rw [hterm]
  dsimp [kAdj]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine (sum_flip₃ _).trans
    (Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun I _ =>
      Finset.sum_congr rfl fun a _ => ?_)
  by_cases ha : a ∈ I.1
  · rw [dif_pos ha, dif_pos ha]
    have hsq : (-1 : k) ^ s * (-1 : k) ^ s = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc f m' I * (ksgn k a (I.1.erase a) * v (monAdd m' a) _)
        = ((-1 : k) ^ s * (-1 : k) ^ s) * f m' I * ksgn k a (I.1.erase a) *
            v (monAdd m' a) _ := by rw [hsq, one_mul]; ring
      _ = (-1 : k) ^ s * (f m' I * (((-1 : k) ^ s * ksgn k a (I.1.erase a)) *
            v (monAdd m' a) _)) := by ring
  · simp [dif_neg ha]

private lemma kDel_exact (k : Type u) [Field k] (n r d : ℕ) (hpos : 0 < r + d)
    (f : KSpace k n r d)
    (hcyc : ∀ (r' : ℕ) (hr : r = r' + 1),
      kDel k n r' d (fun m I => f m ⟨I.1, I.2.trans hr.symm⟩) = 0) :
    (d = 0 → f = 0) ∧
    (∀ (d' : ℕ) (hd : d = d' + 1),
      ∃ q : KSpace k n (r + 1) d',
        ∀ m J, kDel k n r d' q m J = f ⟨m.1, m.2.trans hd.symm⟩ J) := by
  have hpcyc : ∀ (r' : ℕ) (hr : r = r' + 1),
      koszulDel k n r' (fun I => kSpaceToPoly k f ⟨I.1, I.2.trans hr.symm⟩) = 0 :=
    fun r' hr => funext fun J => by
      have hhom := koszulDel_homog k (fun I => kSpaceToPoly_homog k f ⟨I.1, I.2.trans hr.symm⟩) J
      rw [MvPolynomial.mem_homogeneousSubmodule] at hhom
      ext p
      by_cases hp : (p.sum fun _ c => c) = d + 1
      · exact congrFun (congrFun (hcyc r' hr) ⟨p, hp⟩) J
      · by_contra hne
        exact hp (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom hne)
  obtain ⟨hz, hgt⟩ := koszulDel_exact_homog k n r d hpos (kSpaceToPoly k f)
    (kSpaceToPoly_homog k f) hpcyc
  refine ⟨fun hd0 => funext fun m => funext fun J => by
      rw [← coeff_kSpaceToPoly k f m J, hz hd0]; rfl,
    fun d' hd => ?_⟩
  subst hd
  obtain ⟨g, hg_hom, hg_eq⟩ := hgt (by omega)
  let q : KSpace k n (r + 1) d' := fun m' I => MvPolynomial.coeff m'.1 (g I)
  have hqg : kSpaceToPoly k q = g := funext fun I => by
    have hh := hg_hom I; rw [MvPolynomial.mem_homogeneousSubmodule] at hh
    ext p
    by_cases hp : (p.sum fun _ c => c) = d'
    · exact coeff_kSpaceToPoly k q ⟨p, hp⟩ I
    · dsimp [kSpaceToPoly]; rw [MvPolynomial.coeff_sum]
      have hL : (∑ m : MonIdx n d', MvPolynomial.coeff p (MvPolynomial.monomial m.1 (q m I))) = 0 :=
        Finset.sum_eq_zero fun m _ => by
          rw [MvPolynomial.coeff_monomial]; exact if_neg (fun hc : m.1 = p => hp (hc ▸ m.2))
      have hR : MvPolynomial.coeff p (g I) = 0 := by
        by_contra hne
        exact hp (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hh hne)
      rw [hL, hR]
  exact ⟨q, fun m J => by dsimp [kDel]; rw [hqg, hg_eq, coeff_kSpaceToPoly]; rfl⟩

private lemma kAdj_exact (k : Type u) [Field k] (n r d : ℕ) (hpos : 0 < r + d)
    (h : KSpace k n r d)
    (hcyc : ∀ (d' : ℕ) (hd : d = d' + 1),
      kAdj k n r d' (fun m J => h ⟨m.1, m.2.trans hd.symm⟩ J) = 0) :
    (r = 0 → h = 0) ∧
    (∀ (r' : ℕ) (hr : r = r' + 1),
      ∃ u : KSpace k n r' (d + 1),
        kAdj k n r' d u = fun m I => h m ⟨I.1, I.2.trans hr.symm⟩) := by
  let Lh : KSpace k n r d →ₗ[k] k :=
    { toFun := fun f => ∑ m : MonIdx n d, ∑ J : ExtIdx n r, f m J * h m J
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hLh_range : ∀ (d' : ℕ) (hd : d = d' + 1) (q : KSpace k n (r + 1) d'),
      (∑ m : MonIdx n (d' + 1), ∑ J : ExtIdx n r,
        kDel k n r d' q m J * h ⟨m.1, m.2.trans hd.symm⟩ J) = 0 := fun d' hd q => by
    rw [kDel_kAdj_pair, hcyc d' hd]; simp
  refine ⟨fun hr0 => ?_, fun r' hr => ?_⟩
  · subst hr0
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    funext m J
    let f : KSpace k n 0 (d' + 1) := fun m' J' => if m' = m ∧ J' = J then 1 else 0
    obtain ⟨q, hq⟩ := (kDel_exact k n 0 (d' + 1) (by omega) f (fun _ hr => by omega)).2 d' rfl
    have h0 := hLh_range d' rfl q
    simp_rw [hq] at h0
    rw [Finset.sum_eq_single m, Finset.sum_eq_single J] at h0
    · change f m J * h m J = 0 at h0; simpa [f] using h0
    · intro J' _ hJ'; change f m J' * h m J' = 0; simp [f, hJ']
    · intro h'; exact absurd (Finset.mem_univ J) h'
    · intro m' _ hm'; exact Finset.sum_eq_zero fun J' _ => by
        change f m' J' * h m' J' = 0; simp [f, hm']
    · intro h'; exact absurd (Finset.mem_univ m) h'
  · subst hr
    let D := kDel k n r' d
    have hker : LinearMap.ker D ≤ LinearMap.ker Lh := fun f hf => by
      obtain ⟨hz, hgt⟩ := kDel_exact k n (r' + 1) d hpos f
        (fun r'' hr'' => by cases Nat.succ.inj hr''; exact hf)
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hz hd0]; exact map_zero Lh
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        obtain ⟨q, hq⟩ := hgt d' rfl
        refine Eq.trans ?_ (hLh_range d' rfl q)
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun J _ => by rw [hq m J]; rfl
    let Dbar : (KSpace k n (r' + 1) d ⧸ LinearMap.ker D) →ₗ[k] KSpace k n r' (d + 1) :=
      (LinearMap.ker D).liftQ D le_rfl
    have hDbar_inj : Function.Injective Dbar :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    obtain ⟨ret, hret⟩ := Dbar.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hDbar_inj)
    let lam : KSpace k n r' (d + 1) →ₗ[k] k :=
      ((-1 : k) ^ r') • (((LinearMap.ker D).liftQ Lh hker).comp ret)
    let u : KSpace k n r' (d + 1) := fun m J =>
      lam (fun m' J' => if m' = m ∧ J' = J then 1 else 0)
    have hlam_eq : ∀ g : KSpace k n r' (d + 1),
        (∑ m, ∑ J, g m J * u m J) = lam g := fun g => by
      have hg : g = ∑ m, ∑ J, g m J • (fun m' J' => if m' = m ∧ J' = J then (1 : k) else 0) := by
        funext m' J'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single m', Finset.sum_eq_single J']
        · simp
        · intro J _ hJ; exact if_neg fun hc => hJ hc.2.symm
        · intro hc; exact absurd (Finset.mem_univ J') hc
        · intro m _ hm; exact Finset.sum_eq_zero fun _ _ => if_neg fun hc => hm hc.1.symm
        · intro hc; exact absurd (Finset.mem_univ m') hc
      conv_rhs => rw [hg]
      simp [map_sum, map_smul, u]
    refine ⟨u, funext fun m => funext fun I => ?_⟩
    let f : KSpace k n (r' + 1) d := fun m' I' => if m' = m ∧ I' = I then 1 else 0
    have hpair := kDel_kAdj_pair k n r' d f u
    change (∑ m₁, ∑ J, D f m₁ J * u m₁ J) = _ at hpair
    rw [hlam_eq (D f)] at hpair
    have hlamD : lam (D f) = (-1 : k) ^ r' * Lh f := by
      have hDf : D f = Dbar (Submodule.Quotient.mk f) := rfl
      have hretD : ret (Dbar (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f :=
        LinearMap.congr_fun hret (Submodule.Quotient.mk f)
      simp [lam, hDf, hretD]
    rw [hlamD] at hpair
    have hcancel := mul_left_cancel₀
      (pow_ne_zero r' (neg_ne_zero.mpr (one_ne_zero' k))) hpair.symm
    have heval : ∀ w : KSpace k n (r' + 1) d,
        (∑ m', ∑ I', f m' I' * w m' I') = w m I := fun w => by
      rw [Finset.sum_eq_single m, Finset.sum_eq_single I]
      · simp [f]
      · intro I' _ hI'; simp [f, hI']
      · intro hc; exact absurd (Finset.mem_univ I) hc
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ => by simp [f, hm']
      · intro hc; exact absurd (Finset.mem_univ m) hc
    change (∑ m', ∑ I', f m' I' * kAdj k n r' d u m' I') =
      ∑ m', ∑ I', f m' I' * h m' I' at hcancel
    rwa [heval, heval] at hcancel

/-- Double complex term `DblTerm k n i t s := MonIdx n (g_i - t) → ExtIdx n (t - s) → ProjR (n-1-s)`
for the all-characteristic coresolution of `Q_i`. -/
private abbrev DblTerm (k : Type u) [Field k] (n : ℕ) (g t s : ℕ) (hg : g < n) : Type u :=
  MonIdx n (g - t) → ExtIdx n (t - s) → ProjR k n ⟨n - 1 - s, by omega⟩

private def dblHoriz (k : Type u) [Field k] {n g t s : ℕ} (hg : g < n)
    (hst : s ≤ t) (ht1 : t + 1 ≤ g)
    (φ : DblTerm k n g t s hg) : DblTerm k n g (t + 1) s hg := fun m' I =>
  ⟨fun l => ∑ a : Fin n,
    polyRwedge (fun J => (φ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ J).1 l)
      (extSingle k a) ⟨I.1, I.2.trans (by omega)⟩,
   fun l =>
    ⟨fun hl => Submodule.sum_mem _ fun _ _ =>
      polyRwedge_homog (fun J => ((φ _ J).2 l).1 hl) _ _,
     fun hl => Finset.sum_eq_zero fun a _ => by
      dsimp [polyRwedge]
      exact Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun _ _ => by
        split_ifs
        · have hz : (φ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ J).1 l = 0 :=
            ((φ _ J).2 l).2 hl
          rw [hz, smul_zero]
        · rfl⟩⟩

private def dblVert (k : Type u) [Field k] {n g t s : ℕ} (hg : g < n)
    (hs1 : s + 1 ≤ t) (ht : t ≤ g)
    (ψ : DblTerm k n g t (s + 1) hg) : DblTerm k n g t s hg := fun m I =>
  ⟨fun l => koszulCodel k n (t - (s + 1)) (fun J => (ψ m J).1 l)
    ⟨I.1, I.2.trans (by omega)⟩,
   fun l =>
    ⟨fun hl => by
      dsimp only; change l.1 ≤ n - 1 - s at hl
      by_cases hl1 : l.1 ≤ n - 1 - (s + 1)
      · have hh := koszulCodel_homog k (fun J => ((ψ m J).2 l).1 hl1)
          ⟨I.1, I.2.trans (by omega)⟩
        rwa [show n - 1 - (s + 1) - l.1 + 1 = n - 1 - s - l.1 by omega] at hh
      · rw [show (fun J => (ψ m J).1 l) = 0 from funext fun J => ((ψ m J).2 l).2 hl1, map_zero]
        exact Submodule.zero_mem _,
     fun hl => by
      dsimp only; change ¬ l.1 ≤ n - 1 - s at hl
      rw [show (fun J => (ψ m J).1 l) = 0 from
        funext fun J => ((ψ m J).2 l).2 (show ¬ l.1 ≤ n - 1 - (s + 1) by omega), map_zero]; rfl⟩⟩

private lemma dblHoriz_add {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hst : s ≤ t) (ht1 : t + 1 ≤ g) (φ₁ φ₂ : DblTerm k n g t s hg) :
    dblHoriz k hg hst ht1 (φ₁ + φ₂) = dblHoriz k hg hst ht1 φ₁ + dblHoriz k hg hst ht1 φ₂ := by
  funext m' I; apply Subtype.ext; funext l
  dsimp [dblHoriz, polyRwedge]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact smul_add _ _ _
  · exact (add_zero (0 : Poly k n)).symm

private lemma dblHoriz_sub {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hst : s ≤ t) (ht1 : t + 1 ≤ g) (φ₁ φ₂ : DblTerm k n g t s hg) :
    dblHoriz k hg hst ht1 (φ₁ - φ₂) = dblHoriz k hg hst ht1 φ₁ - dblHoriz k hg hst ht1 φ₂ := by
  funext m' I; apply Subtype.ext; funext l
  dsimp [dblHoriz, polyRwedge]; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact smul_sub _ _ _
  · exact (sub_zero (0 : Poly k n)).symm

private lemma dblVert_add {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hs1 : s + 1 ≤ t) (ht : t ≤ g) (ψ₁ ψ₂ : DblTerm k n g t (s + 1) hg) :
    dblVert k hg hs1 ht (ψ₁ + ψ₂) = dblVert k hg hs1 ht ψ₁ + dblVert k hg hs1 ht ψ₂ := by
  funext m I; apply Subtype.ext; funext l
  exact congrFun (map_add (koszulCodel k n (t - (s + 1)))
    (fun J => (ψ₁ m J).1 l) (fun J => (ψ₂ m J).1 l)) _

private lemma dblVert_zero {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hs1 : s + 1 ≤ t) (ht : t ≤ g) :
    dblVert k hg hs1 ht 0 = 0 := by
  funext m I; apply Subtype.ext; funext l
  exact congrFun (map_zero (koszulCodel k n (t - (s + 1)))) _

private lemma dblVert_comp {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hs2 : s + 2 ≤ t) (ht : t ≤ g) (ψ : DblTerm k n g t (s + 2) hg) :
    dblVert k hg (by omega : s + 1 ≤ t) ht (dblVert k hg hs2 ht ψ) = 0 := by
  funext m I; apply Subtype.ext; funext l
  exact congrFun (koszulCodel_comp_zero k n (t - (s + 2)) (fun K => (ψ m K).1 l))
    ⟨I.1, I.2.trans (by omega)⟩

private lemma dblHoriz_comp {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hst : s ≤ t) (ht2 : t + 2 ≤ g) (φ : DblTerm k n g t s hg) :
    dblHoriz k hg (by omega : s ≤ t + 1) ht2
      (dblHoriz k hg hst (by omega : t + 1 ≤ g) φ) = 0 := by
  funext m'' L; apply Subtype.ext; funext l
  let term : Fin n → Fin n → Poly k n := fun a b =>
    polyRwedge (fun J => (φ ⟨(monAdd (monAdd m'' b) a).1,
      (monAdd (monAdd m'' b) a).2.trans (by omega)⟩ J).1 l)
      (extWedge (extSingle k a) (extSingle k b)) ⟨L.1, L.2.trans (by omega)⟩
  have hexp : (dblHoriz k hg (by omega) ht2 (dblHoriz k hg hst (by omega) φ) m'' L).1 l =
      ∑ b : Fin n, ∑ a : Fin n, term a b := by
    dsimp [dblHoriz]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsum : ∀ (r : ℕ) (F : Fin n → ExtIdx n r → Poly k n) (ω : ExtVec k n 1)
        (M : ExtIdx n (r + 1)),
        polyRwedge (fun I => ∑ a : Fin n, F a I) ω M =
          ∑ a : Fin n, polyRwedge (F a) ω M := fun r F ω M => by
      dsimp [polyRwedge]
      symm
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun I _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun K _ => ?_))
      split_ifs
      · exact Finset.smul_sum.symm
      · exact Finset.sum_const_zero
    refine (hsum (t + 1 - s)
      (fun a I => polyRwedge (fun J => (φ ⟨(monAdd (monAdd m'' b) a).1,
        (monAdd (monAdd m'' b) a).2.trans (by omega)⟩ J).1 l) (extSingle k a)
        ⟨I.1, I.2.trans (by omega)⟩)
      (extSingle k b) ⟨L.1, L.2.trans (by omega)⟩).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcast : ∀ (r1 : ℕ) (hr1 : r1 = (t - s) + 1) (f : ExtIdx n (t - s) → Poly k n)
        (M : ExtIdx n (r1 + 1)),
        polyRwedge (fun I : ExtIdx n r1 => polyRwedge f (extSingle k a) ⟨I.1, I.2.trans hr1⟩)
          (extSingle k b) M =
        polyRwedge f (extWedge (extSingle k a) (extSingle k b))
          ⟨M.1, by rw [M.2, hr1, add_assoc]⟩ := by
      rintro _ rfl f M; exact polyRwedge_assoc f (extSingle k a) (extSingle k b) M
    exact hcast (t + 1 - s) (by omega)
      (fun J => (φ ⟨(monAdd (monAdd m'' b) a).1,
        (monAdd (monAdd m'' b) a).2.trans (by omega)⟩ J).1 l)
      ⟨L.1, L.2.trans (by omega)⟩
  have hanti : ∀ a b : Fin n, term a b = -term b a := fun a b => by
    dsimp [term]
    have hfn : (fun J => (φ ⟨(monAdd (monAdd m'' b) a).1,
          (monAdd (monAdd m'' b) a).2.trans (by omega)⟩ J).1 l) =
        (fun J => (φ ⟨(monAdd (monAdd m'' a) b).1,
          (monAdd (monAdd m'' a) b).2.trans (by omega)⟩ J).1 l) := funext fun J => by
      have hmc : (⟨(monAdd (monAdd m'' b) a).1,
          (monAdd (monAdd m'' b) a).2.trans (by omega)⟩ : MonIdx n (g - t)) =
        ⟨(monAdd (monAdd m'' a) b).1, (monAdd (monAdd m'' a) b).2.trans (by omega)⟩ :=
        Subtype.ext (show (monAdd (monAdd m'' b) a).1 = (monAdd (monAdd m'' a) b).1 from
          congrArg Subtype.val (monAdd_comm m'' b a))
      rw [hmc]
    rw [hfn, extWedge_single_anticomm k a b]
    dsimp [polyRwedge]; simp only [mul_neg, neg_smul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have hdiag : ∀ a : Fin n, term a a = 0 := fun a => by
    dsimp [term]; rw [extWedge_single_same]; simp [polyRwedge]
  rw [hexp]
  have hsplit : ∀ b : Fin n, (∑ a : Fin n, term a b) =
      (∑ a ∈ Finset.univ.filter (· < b), term a b) +
      (∑ a ∈ Finset.univ.filter (b < ·), term a b) := fun b => by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at ha
    rw [le_antisymm ha.1 ha.2, hdiag]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ b : Fin n, ∑ a ∈ Finset.univ.filter (b < ·), term a b) =
      -(∑ b : Fin n, ∑ a ∈ Finset.univ.filter (· < b), term a b) := by
    simp only [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        split_ifs
        · rw [hanti a b]
        · simp)
  rw [hswap, add_neg_cancel]; rfl

private lemma dbl_comm {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hs1 : s + 1 ≤ t) (ht1 : t + 1 ≤ g) (ψ : DblTerm k n g t (s + 1) hg) :
    dblHoriz k hg (by omega : s ≤ t) ht1 (dblVert k hg hs1 (by omega) ψ) =
      dblVert k hg (by omega : s + 1 ≤ t + 1) ht1 (dblHoriz k hg hs1 ht1 ψ) := by
  funext m' L; apply Subtype.ext; funext l
  dsimp [dblHoriz, dblVert]
  have hsum : koszulCodel k n (t + 1 - (s + 1))
      (fun J => ∑ a : Fin n,
        polyRwedge (fun K => (ψ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ K).1 l)
          (extSingle k a) ⟨J.1, J.2.trans (by omega)⟩)
      ⟨L.1, L.2.trans (by omega)⟩ =
      ∑ a : Fin n, koszulCodel k n (t + 1 - (s + 1))
        (fun J => polyRwedge
          (fun K => (ψ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ K).1 l)
          (extSingle k a) ⟨J.1, J.2.trans (by omega)⟩)
        ⟨L.1, L.2.trans (by omega)⟩ := by
    have hfn : (fun J : ExtIdx n (t + 1 - (s + 1)) => ∑ a : Fin n,
        polyRwedge (fun K => (ψ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ K).1 l)
          (extSingle k a) ⟨J.1, J.2.trans (by omega)⟩) =
        ∑ a : Fin n, fun J => polyRwedge
          (fun K => (ψ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ K).1 l)
          (extSingle k a) ⟨J.1, J.2.trans (by omega)⟩ := by ext J; simp
    rw [hfn, map_sum]; simp
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set f := fun K : ExtIdx n (t - (s + 1)) =>
    (ψ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ K).1 l
  have h1 : ∀ (u v : ℕ) (hu : u = t - (s + 1) + 1) (hv : v = t - (s + 1) + 1)
      (M : ExtIdx n (u + 1)),
      polyRwedge (fun I : ExtIdx n u => koszulCodel k n (t - (s + 1)) f ⟨I.1, I.2.trans hu⟩)
        (extSingle k a) M =
      koszulCodel k n v (fun J : ExtIdx n v => polyRwedge f (extSingle k a) ⟨J.1, J.2.trans hv⟩)
        ⟨M.1, by rw [M.2, hu, hv]⟩ := by
    rintro _ _ rfl rfl M; exact (koszulCodel_polyRwedge f (extSingle k a) M).symm
  exact h1 (t - s) (t + 1 - (s + 1)) (by omega) (by omega) _

/-- Vertical (column) exactness of `dblVert` at `s + 1` (`s + 1 ≤ t ≤ g`). -/
private lemma dblVert_exact {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hs1 : s + 1 ≤ t) (ht : t ≤ g) (ψ : DblTerm k n g t (s + 1) hg)
    (hcyc : dblVert k hg hs1 ht ψ = 0) :
    (s + 1 = t → ψ = 0) ∧
    (∀ hs2 : s + 2 ≤ t, ∃ χ : DblTerm k n g t (s + 2) hg, dblVert k hg hs2 ht χ = ψ) := by
  have hr_lt : t - (s + 1) < n := by omega
  have hcyc' : ∀ m l, koszulCodel k n (t - (s + 1)) (fun J => (ψ m J).1 l) = 0 :=
    fun m l => funext fun I =>
      congrArg (fun v : ProjR k n _ => v.1 l)
        (congrFun (congrFun hcyc m) ⟨I.1, I.2.trans (by omega)⟩)
  refine ⟨fun hst => funext fun m => funext fun J => Subtype.ext <| funext fun l => ?_,
    fun hs2 => ?_⟩
  · by_cases hl : l.1 ≤ n - 1 - (s + 1)
    · obtain ⟨hz, _⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (s + 1) - l.1)
        (fun J => (ψ m J).1 l) (fun J => ((ψ m J).2 l).1 hl) (hcyc' m l)
      exact congrFun (hz (by omega)) J
    · exact ((ψ m J).2 l).2 hl
  · have hpos : t - (s + 1) = (t - (s + 2)) + 1 := by omega
    have hex : ∀ (m : MonIdx n (g - t)) (l : Fin n),
        (n - 1 - (s + 2) < l.1 → ∀ J, (ψ m J).1 l = 0) ∧
        (l.1 ≤ n - 1 - (s + 2) → ∃ u : ExtIdx n (t - (s + 2)) → Poly k n,
          (∀ K, u K ∈ Homog k n (n - 1 - (s + 2) - l.1)) ∧
          koszulCodel k n (t - (s + 2)) u =
            fun J => (ψ m ⟨J.1, J.2.trans hpos.symm⟩).1 l) := fun m l => by
      refine ⟨fun _ => ?_, fun hle => ?_⟩
      · by_cases hle1 : l.1 ≤ n - 1 - (s + 1)
        · obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (s + 1) - l.1)
            (fun J => (ψ m J).1 l) (fun J => ((ψ m J).2 l).1 hle1) (hcyc' m l)
          exact fun J => congrFun ((hsucc _ hpos).1 (by omega)) J
        · exact fun J => ((ψ m J).2 l).2 hle1
      · have : s + 2 ≤ t := hs2
        have hle1 : l.1 ≤ n - 1 - (s + 1) := by omega
        obtain ⟨_, hsucc⟩ := koszulCodel_exact_homog k hr_lt (n - 1 - (s + 1) - l.1)
          (fun J => (ψ m J).1 l) (fun J => ((ψ m J).2 l).1 hle1) (hcyc' m l)
        obtain ⟨u, hu1, hu2⟩ := (hsucc _ hpos).2 (by omega)
        exact ⟨u, fun K => by
          simpa [show n - 1 - (s + 1) - l.1 - 1 = n - 1 - (s + 2) - l.1 by omega] using hu1 K,
          hu2⟩
    choose uml huml_hom huml_eq using
      fun (m : MonIdx n (g - t)) (l : { l : Fin n // l.1 ≤ n - 1 - (s + 2) }) => (hex m l.1).2 l.2
    let χ : DblTerm k n g t (s + 2) hg := fun m K =>
      ⟨fun l => if hl : l.1 ≤ n - 1 - (s + 2) then uml m ⟨l, hl⟩ K else 0, fun l =>
        ⟨fun hl => by
          dsimp only; change l.1 ≤ n - 1 - (s + 2) at hl; rw [dif_pos hl]; exact huml_hom m ⟨l, hl⟩ K,
         fun hl => dif_neg hl⟩⟩
    refine ⟨χ, funext fun m => funext fun J => Subtype.ext <| funext fun l => ?_⟩
    dsimp [dblVert]
    by_cases hl : l.1 ≤ n - 1 - (s + 2)
    · rw [show (fun K => (χ m K).1 l) = uml m ⟨l, hl⟩ from funext fun _ => dif_pos hl]
      exact congrFun (huml_eq m ⟨l, hl⟩) ⟨J.1, J.2.trans hpos⟩
    · rw [show (fun K => (χ m K).1 l) = 0 from funext fun _ => dif_neg hl,
        map_zero, (hex m l).1 (by omega) J]; rfl

/-- Horizontal (row) exactness of `dblHoriz` on every row `s < g` (`s ≤ t ≤ g`). -/
private lemma dblHoriz_exact {k : Type u} [Field k] {n g t s : ℕ} (hg : g < n)
    (hsg : s < g) (hst : s ≤ t) (ht : t ≤ g) (φ : DblTerm k n g t s hg)
    (hcyc : ∀ ht1 : t + 1 ≤ g, dblHoriz k hg hst ht1 φ = 0) :
    (t = s → φ = 0) ∧
    (∀ hs1 : s + 1 ≤ t, ∃ η : DblTerm k n g (t - 1) s hg,
      dblHoriz k hg (by omega) (by omega) η =
        fun m I => φ ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩) := by
  have hformula : ∀ {r d : ℕ} (f : MonIdx n (d + 1) → ExtIdx n r → Poly k n)
      (m : MonIdx n d) (I : ExtIdx n (r + 1)) (p : Fin n →₀ ℕ),
      MvPolynomial.coeff p (∑ a : Fin n, polyRwedge (f (monAdd m a)) (extSingle k a) I) =
        kAdj k n r d (fun m₁ J => MvPolynomial.coeff p (f m₁ J)) m I := fun {r d} f m I p => by
    dsimp [polyRwedge, extSingle, extBasis, kAdj]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ I.1
    · rw [dif_pos ha]
      let Ja : ExtIdx n r := ⟨I.1.erase a, by rw [Finset.card_erase_of_mem ha, I.2]; rfl⟩
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single Ja,
        MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨{a}, Finset.card_singleton a⟩]
      · have hdisj : Disjoint Ja.1 ({a} : Finset (Fin n)) :=
          Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a I.1)
        have hun : Ja.1 ∪ {a} = I.1 := by
          ext x; simp only [Ja, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun h => h.elim And.right fun hx => hx ▸ ha,
            fun hx => by by_cases hxa : x = a; exact Or.inr hxa; exact Or.inl ⟨hxa, hx⟩⟩
        rw [if_pos ⟨hdisj, hun⟩, if_pos rfl, mul_one,
          wsgn_singleton_right k Ja.1 a (Finset.notMem_erase a I.1), Ja.2,
          MvPolynomial.coeff_smul, smul_eq_mul]
      · intro K _ hK; simp [hK]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro J _ hJ
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨{a}, Finset.card_singleton a⟩]
        · refine (congrArg (MvPolynomial.coeff p) (if_neg fun hc => hJ (Subtype.ext ?_))).trans
            (MvPolynomial.coeff_zero p)
          dsimp [Ja]; rw [← hc.2]; ext x
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun hx => ⟨fun hxa => Finset.disjoint_right.mp hc.1
            (Finset.mem_singleton.mpr hxa) hx, Or.inl hx⟩,
            fun ⟨hxa, h'⟩ => h'.resolve_right hxa⟩
        · intro K _ hK; simp [hK]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg ha, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun J _ => ?_
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨{a}, Finset.card_singleton a⟩]
      · exact (congrArg (MvPolynomial.coeff p)
          (if_neg fun hc : Disjoint J.1 {a} ∧ J.1 ∪ {a} = I.1 =>
            ha (hc.2 ▸ Finset.mem_union_right J.1 (Finset.mem_singleton_self a)))).trans
          (MvPolynomial.coeff_zero p)
      · intro K _ hK; simp [hK]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hkcyc : ∀ (l : Fin n) (p : Fin n →₀ ℕ) (d' : ℕ) (hd : g - t = d' + 1),
      kAdj k n (t - s) d' (fun m J => MvPolynomial.coeff p
        ((φ ⟨m.1, m.2.trans hd.symm⟩ J).1 l)) = 0 := fun l p d' hd => by
    funext m' I
    rw [← hformula (fun m J => (φ ⟨m.1, m.2.trans hd.symm⟩ J).1 l) m' I p]
    have h0 := congrArg (fun v : ProjR k n _ => MvPolynomial.coeff p (v.1 l))
      (congrFun (congrFun (hcyc (by omega)) ⟨m'.1, m'.2.trans (by omega)⟩)
        ⟨I.1, I.2.trans (by omega)⟩)
    exact h0.trans (MvPolynomial.coeff_zero p)
  refine ⟨fun hts => funext fun m => funext fun J => Subtype.ext <| funext fun l => ?_,
    fun hs1 => ?_⟩
  · ext p
    exact congrFun (congrFun ((kAdj_exact k n (t - s) (g - t) (by omega)
      (fun m J => MvPolynomial.coeff p ((φ m J).1 l)) (hkcyc l p)).1 (by omega)) m) J
  · have hr' : t - s = (t - 1 - s) + 1 := by omega
    have hex_lp : ∀ (l : { l : Fin n // l.1 ≤ n - 1 - s }) (p : MonIdx n (n - 1 - s - l.1.1)),
        ∃ u : KSpace k n (t - 1 - s) (g - t + 1),
          kAdj k n (t - 1 - s) (g - t) u = fun m I =>
            MvPolynomial.coeff p.1 ((φ m ⟨I.1, I.2.trans hr'.symm⟩).1 l.1) := fun l p =>
      (kAdj_exact k n (t - s) (g - t) (by omega)
        (fun m J => MvPolynomial.coeff p.1 ((φ m J).1 l.1)) (hkcyc l.1 p.1)).2 _ hr'
    choose ulp hulp using hex_lp
    let η : DblTerm k n g (t - 1) s hg := fun m₁ K =>
      ⟨fun l => if hl : l.1 ≤ n - 1 - s then
        ∑ p : MonIdx n (n - 1 - s - l.1), MvPolynomial.monomial p.1
          (ulp ⟨l, hl⟩ p ⟨m₁.1, m₁.2.trans (by omega)⟩ K)
        else 0,
       fun l =>
        ⟨fun hl => by
          dsimp only; change l.1 ≤ n - 1 - s at hl; rw [dif_pos hl]
          exact Submodule.sum_mem _ fun p _ => by
            simpa [MvPolynomial.smul_monomial] using
              Submodule.smul_mem (Homog k n _) _ (monomial_mem_homog k p),
         fun hl => dif_neg hl⟩⟩
    refine ⟨η, funext fun m => funext fun I => Subtype.ext <| funext fun l => ?_⟩
    by_cases hl : l.1 ≤ n - 1 - s
    · have hhomL := ((dblHoriz k hg (by omega) (by omega) η m I).2 l).1 hl
      have hhomR := ((φ ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).2 l).1 hl
      rw [MvPolynomial.mem_homogeneousSubmodule] at hhomL hhomR
      ext q
      by_cases hq : (q.sum fun _ c => c) = n - 1 - s - l.1
      · let p : MonIdx n (n - 1 - s - l.1) := ⟨q, hq⟩
        have hcoeff_η : ∀ (m₁ : MonIdx n (g - t + 1)) (K : ExtIdx n (t - 1 - s)),
            MvPolynomial.coeff q ((η ⟨m₁.1, m₁.2.trans (by omega)⟩ K).1 l) =
              ulp ⟨l, hl⟩ p m₁ K := fun m₁ K => by
          dsimp [η]; rw [dif_pos hl, MvPolynomial.coeff_sum, Finset.sum_eq_single p]
          · simp [p]; rfl
          · intro p' _ hp'; rw [MvPolynomial.coeff_monomial]; exact if_neg fun hc => hp' (Subtype.ext hc)
          · intro hc; exact absurd (Finset.mem_univ p) hc
        dsimp [dblHoriz]
        have h1 := hformula (r := t - 1 - s) (d := g - t)
          (fun m₁ K => (η ⟨m₁.1, m₁.2.trans (by omega)⟩ K).1 l)
          ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩ q
        simp_rw [hcoeff_η] at h1
        rw [hulp ⟨l, hl⟩ p] at h1
        exact h1
      · have h0L : MvPolynomial.coeff q ((dblHoriz k hg (by omega) (by omega) η m I).1 l) = 0 := by
          by_contra hne
          exact hq (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhomL hne)
        have h0R : MvPolynomial.coeff q
            ((φ ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l) = 0 := by
          by_contra hne
          exact hq (by simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhomR hne)
        rw [h0L, h0R]
    · rw [((dblHoriz k hg (by omega) (by omega) η m I).2 l).2 hl,
          ((φ ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).2 l).2 hl]

/-- Diagonal embedding of `q : ProjR k n i` into `DblTerm k n g_i s s` (`0 ≤ s ≤ g_i`). -/
private def dblEmbed (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (q : ProjR k n i) (s : ℕ) (hs : s ≤ gStd n i) :
    DblTerm k n (gStd n i) s s (by dsimp [gStd]; omega) := fun m _ =>
  projRMul (m := i) (m' := ⟨n - 1 - s, by dsimp [gStd] at hs; omega⟩)
    (show i.1 ≤ n - 1 - s by have := i.2; dsimp [gStd] at hs; omega)
    (MvPolynomial.monomial m.1 1)
    (by simpa [show n - 1 - s - i.1 = gStd n i - s by have := i.2; dsimp [gStd]; omega] using
      monomial_mem_homog k m) q

private lemma dblEmbed_comm {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (q : ProjR k n i) {s : ℕ} (hs1 : s + 1 ≤ gStd n i) :
    dblHoriz k (by dsimp [gStd]; omega) le_rfl hs1 (dblEmbed k hn i q s (by omega)) =
      dblVert k (by dsimp [gStd]; omega) le_rfl hs1 (dblEmbed k hn i q (s + 1) hs1) := by
  funext m' I; apply Subtype.ext; funext l
  dsimp [dblHoriz, dblVert, dblEmbed, projRMul, polyRwedge, koszulCodel, extSingle, extBasis]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ I.1
  · have hI : I.1 = {a} := by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (I.2.trans (by omega))
      rw [hb] at ha ⊢; rw [Finset.mem_singleton.mp ha]
    rw [dif_pos ha, Finset.sum_eq_single ⟨∅, by simp⟩,
      Finset.sum_eq_single ⟨{a}, Finset.card_singleton a⟩]
    · have hmul : MvPolynomial.monomial (monAdd m' a).1 (1 : k) =
          MvPolynomial.X a * MvPolynomial.monomial m'.1 (1 : k) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        exact congrArg (MvPolynomial.monomial · (1 : k)) (add_comm _ _)
      simp [hI, wsgn_empty_left, ksgn, hmul, mul_assoc]; rfl
    · intro K _ hK; simp [hK]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro J _ hJ; exact absurd (Subtype.ext (Finset.card_eq_zero.mp (by have := J.2; omega))) hJ
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg ha]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [Finset.sum_eq_single ⟨{a}, Finset.card_singleton a⟩]
    · exact if_neg fun hc : Disjoint J.1 {a} ∧ J.1 ∪ {a} = I.1 =>
        ha (hc.2 ▸ Finset.mem_union_right J.1 (Finset.mem_singleton_self a))
    · intro K _ hK; simp [hK]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite exact coresolution `0 → Q_i → C_i^0 → ⋯ → C_i^{g_i} → 0` of a single row `Q_i`. -/
private def rowCoresX (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (j : ℤ) :
    ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ :=
  if j = -1 then projRMod k n i
  else if h : 0 ≤ j ∧ j ≤ (gStd n i : ℤ) then
    let t := j.toNat
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (MonIdx n (gStd n i - t) → CokerCarrier k n hn ⟨n - 1 - t, by dsimp [gStd] at h; omega⟩)
  else ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ PUnit.{u + 1}

private def rowCoresAug (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    projRMod k n i ⟶
      ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
        (MonIdx n (gStd n i - 0) → CokerCarrier k n hn ⟨n - 1 - 0, by omega⟩) :=
  ModuleCat.ofHom
    { toFun := fun q m => Submodule.Quotient.mk fun _ =>
        (projRMul (m := i) (m' := ⟨n - 1, by omega⟩) (show i.1 ≤ n - 1 by have := i.2; omega)
          (MvPolynomial.monomial m.1 1)
          (by simpa [show n - 1 - i.1 = gStd n i - 0 by rfl] using monomial_mem_homog k m)).hom q
      map_add' := fun q₁ q₂ => funext fun m => by
        exact (congrArg (coboundSub k n hn _).mkQ (funext fun _ => map_add _ q₁ q₂)).trans
          (map_add (coboundSub k n hn _).mkQ _ _)
      map_smul' := fun a q => funext fun m => by
        exact (congrArg (coboundSub k n hn _).mkQ
          (funext fun _ => (projRMul _ _ _).hom.map_smul a q)).trans
          ((coboundSub k n hn _).mkQ.map_smul a _) }

private def rowCoresStep (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    (t : ℕ) (ht1 : t + 1 ≤ gStd n i) :
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (MonIdx n (gStd n i - t) → CokerCarrier k n hn ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩) ⟶
    ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (MonIdx n (gStd n i - (t + 1)) →
        CokerCarrier k n hn ⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩) :=
  have hle : (⟨n - 1 - (t + 1), by dsimp [gStd] at ht1; omega⟩ : Fin n) ≤
      ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩ :=
    show n - 1 - (t + 1) ≤ n - 1 - t by omega
  have hdiff : (n - 1 - t) - (n - 1 - (t + 1)) = 1 := by dsimp [gStd] at ht1; omega
  ModuleCat.ofHom
    { toFun := fun φ m' => ∑ a : Fin n,
        rwedgeHom k hn hle (extCast hdiff.symm (extSingle k a))
          (φ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩)
      map_add' := fun φ₁ φ₂ => funext fun m' =>
        (Finset.sum_congr rfl fun a _ =>
          map_add (rwedgeHom k hn hle (extCast hdiff.symm (extSingle k a))).hom
            (φ₁ _) (φ₂ _)).trans Finset.sum_add_distrib
      map_smul' := fun r φ => funext fun m' =>
        (Finset.sum_congr rfl fun a _ =>
          (rwedgeHom k hn hle (extCast hdiff.symm (extSingle k a))).hom.map_smul r
            (φ _)).trans Finset.smul_sum.symm }

private lemma rowCoresStep_mk {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    {t : ℕ} (ht1 : t + 1 ≤ gStd n i)
    (φ : DblTerm k n (gStd n i) t 0 (by dsimp [gStd]; omega))
    (m' : MonIdx n (gStd n i - (t + 1))) :
    (rowCoresStep k n hn i t ht1).hom
      (fun m => Submodule.Quotient.mk fun J =>
        φ m ⟨J.1, J.2.trans (by dsimp [gStd] at ht1 ⊢; omega)⟩) m' =
    Submodule.Quotient.mk fun I =>
      dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le t) ht1 φ m'
        ⟨I.1, I.2.trans (by dsimp [gStd] at ht1 ⊢; omega)⟩ := by
  dsimp [rowCoresStep]
  change (∑ a : Fin n, Submodule.Quotient.mk _) = Submodule.Quotient.mk _
  change (∑ a : Fin n, (coboundSub k n hn _).mkQ _) = (coboundSub k n hn _).mkQ _
  rw [← map_sum]; congr 1
  funext I; apply Subtype.ext; funext l
  simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, topRwedge, LinearMap.coe_mk,
    AddHom.coe_mk, dblHoriz]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcast : ∀ (u v : ℕ) (hu : t - 0 = u) (hv : 1 = v)
      (f : ExtIdx n (t - 0) → Poly k n) (M : ExtIdx n (u + v)),
      polyRwedge (fun J : ExtIdx n u => f ⟨J.1, J.2.trans hu.symm⟩)
        (extCast hv (extSingle k a)) M =
      polyRwedge f (extSingle k a) ⟨M.1, by rw [M.2, ← hu, ← hv]⟩ := by
    rintro _ _ rfl rfl _ _; rfl
  exact hcast (gStd n ⟨n - 1 - t, by dsimp [gStd] at ht1; omega⟩)
    ((n - 1 - t) - (n - 1 - (t + 1))) (by dsimp [gStd] at ht1 ⊢; omega)
    (by dsimp [gStd] at ht1; omega)
    (fun J => (φ ⟨(monAdd m' a).1, (monAdd m' a).2.trans (by omega)⟩ J).1 l) _

private lemma dbl_mem_cobound_iff {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    {t : ℕ} (ht : t ≤ gStd n i)
    (w : MonIdx n (gStd n i - t) →
      TopCo k n hn ⟨n - 1 - t,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos)⟩) :
    (∀ m, w m ∈ coboundSub k n hn
      ⟨n - 1 - t,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos)⟩) ↔
      (t = 0 → w = 0) ∧
      (∀ ht1 : 1 ≤ t, ∃ ψ : DblTerm k n (gStd n i) t 1 (by dsimp [gStd]; omega),
        dblVert k (by dsimp [gStd]; omega) ht1 ht ψ =
          fun m I => w m ⟨I.1, I.2.trans (by dsimp [gStd] at ht ⊢; omega)⟩) := by
  have hgt : gStd n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩ = t := by
    dsimp [gStd] at ht ⊢; omega
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp only [true_implies, show ¬ 1 ≤ 0 by omega, IsEmpty.forall_iff, and_true,
      mem_coboundSub_zero hn hgt]
    exact ⟨fun h => funext h, fun h m => congrFun h m⟩
  · have ht1 : 1 ≤ t := htpos
    have hgt' : gStd n ⟨n - 1 - t, by dsimp [gStd] at ht; omega⟩ = (t - 1) + 1 := by omega
    simp only [show t ≠ 0 by omega, false_implies, true_and, mem_coboundSub_succ hn hgt']
    refine ⟨fun h _ => ?_, fun h m => let ⟨ψ, hψ⟩ := h ht1; ⟨ψ m, fun I l =>
      congrArg (fun v : ProjR k n _ => v.1 l)
        (congrFun (congrFun hψ m) ⟨I.1, I.2.trans (by omega)⟩)⟩⟩
    choose ψ hψ using h
    exact ⟨ψ, funext fun m => funext fun I => Subtype.ext <| funext fun l =>
      hψ m ⟨I.1, I.2.trans (by omega)⟩ l⟩

private lemma rowCoresX_m1 (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    {p : ℤ} (hp : p = -1) :
    rowCoresX k n hn i p = projRMod k n i := by
  dsimp only [rowCoresX]; exact if_pos hp

private lemma rowCoresX_nonneg (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    {p : ℤ} {t : ℕ} (hp : 0 ≤ p ∧ p ≤ (gStd n i : ℤ)) (ht : p.toNat = t) :
    rowCoresX k n hn i p = ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (MonIdx n (gStd n i - t) →
        CokerCarrier k n hn ⟨n - 1 - t, by dsimp [gStd] at hp; omega⟩) := by
  dsimp only [rowCoresX]; rw [if_neg (by omega), dif_pos hp]; subst ht; rfl

private lemma rowCoresX_isZero (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n)
    {p : ℤ} (h1 : p ≠ -1) (h2 : ¬ (0 ≤ p ∧ p ≤ (gStd n i : ℤ))) :
    IsZero (rowCoresX k n hn i p) := by
  dsimp only [rowCoresX]; rw [if_neg h1, dif_neg h2]
  exact ModuleCat.isZero_of_subsingleton _

private def rowCoresD (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (p q : ℤ) :
    rowCoresX k n hn i p ⟶ rowCoresX k n hn i q :=
  if hp : p = -1 ∧ q = 0 then
    eqToHom (rowCoresX_m1 k n hn i hp.1) ≫ rowCoresAug k n hn i ≫
      eqToHom (rowCoresX_nonneg k n hn i (t := 0)
        ⟨by omega, by omega⟩ (by omega)).symm
  else if hq : 0 ≤ p ∧ p + 1 = q ∧ q ≤ (gStd n i : ℤ) then
    eqToHom (rowCoresX_nonneg k n hn i (t := p.toNat) ⟨hq.1, by omega⟩ rfl) ≫
      rowCoresStep k n hn i p.toNat (by omega) ≫
      eqToHom (rowCoresX_nonneg k n hn i (t := p.toNat + 1) ⟨by omega, hq.2.2⟩ (by omega)).symm
  else 0

private def rowCoresComplex (k : Type u) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    CochainComplex (ModuleCat.{u} (BeilinsonAlgebra k n)ᵐᵒᵖ) ℤ where
  X := rowCoresX k n hn i
  d := rowCoresD k n hn i
  shape p q hpq := by
    change ¬ p + 1 = q at hpq
    dsimp only [rowCoresD]; rw [dif_neg (by omega), dif_neg (by omega)]
  d_comp_d' p q r hpq hqr := by
    change p + 1 = q at hpq; change q + 1 = r at hqr
    by_cases hp1 : p = -1
    · have hq0 : q = 0 := by omega
      have hr1 : r = 1 := by omega
      subst hp1; subst hq0; subst hr1
      have hd1 : rowCoresD k n hn i (-1) 0 =
          eqToHom (rowCoresX_m1 k n hn i rfl) ≫ rowCoresAug k n hn i ≫
            eqToHom (rowCoresX_nonneg k n hn i (t := 0) ⟨le_rfl, Nat.cast_nonneg _⟩ rfl).symm :=
        dif_pos ⟨rfl, rfl⟩
      rw [hd1]
      by_cases hg1 : (1 : ℤ) ≤ (gStd n i : ℤ)
      · have hd2 : rowCoresD k n hn i 0 1 =
            eqToHom (rowCoresX_nonneg k n hn i (t := 0) ⟨le_rfl, Nat.cast_nonneg _⟩ rfl) ≫
              rowCoresStep k n hn i 0 (by omega) ≫
              eqToHom (rowCoresX_nonneg k n hn i (t := 1) ⟨by omega, hg1⟩ rfl).symm := by
          dsimp only [rowCoresD]; rw [dif_neg (by omega), dif_pos ⟨le_rfl, zero_add 1, hg1⟩]; rfl
        rw [hd2, Category.assoc, Category.assoc,
          eqToHom_cancel_left (rowCoresX_nonneg k n hn i (t := 0) ⟨le_rfl, Nat.cast_nonneg _⟩ rfl).symm]
        suffices rowCoresAug k n hn i ≫ rowCoresStep k n hn i 0 (by omega) = 0 by
          rw [← Category.assoc (rowCoresAug k n hn i), this, zero_comp, comp_zero]
        refine ModuleCat.hom_ext <| LinearMap.ext fun q0 => funext fun m' => ?_
        have h1 := rowCoresStep_mk hn i (by omega : 1 ≤ gStd n i)
          (dblEmbed k hn i q0 0 (Nat.zero_le _)) m'
        refine h1.trans ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
        have hcm := dblEmbed_comm hn i q0 (s := 0) (show 0 + 1 ≤ gStd n i by omega)
        exact ((dbl_mem_cobound_iff hn i (t := 0 + 1) (show 0 + 1 ≤ gStd n i by omega)
          (fun m I => dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le 0) (by omega)
            (dblEmbed k hn i q0 0 (Nat.zero_le _)) m
            ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩)).mpr
          ⟨by omega, fun _ => ⟨dblEmbed k hn i q0 (0 + 1) (by omega),
            funext fun m => funext fun I => (congrFun (congrFun hcm m) I).symm⟩⟩) m'
      · have hd2 : rowCoresD k n hn i 0 1 = 0 := by
          dsimp only [rowCoresD]; rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hd2, comp_zero]
    · by_cases hpr : 0 ≤ p ∧ r ≤ (gStd n i : ℤ)
      · dsimp only [rowCoresD]
        rw [dif_neg (by omega), dif_pos ⟨hpr.1, hpq, by omega⟩,
            dif_neg (by omega), dif_pos ⟨by omega, hqr, hpr.2⟩]
        set t := p.toNat
        have hqt : q.toNat = t + 1 := by omega
        have ht2 : t + 2 ≤ gStd n i := by omega
        have hcomp0 : ∀ φ, (rowCoresStep k n hn i (t + 1) ht2).hom
            ((rowCoresStep k n hn i t (by omega)).hom φ) = 0 := fun φ => by
          have hlift : ∀ m, ∃ wm, Submodule.Quotient.mk wm = φ m :=
            fun m => Submodule.Quotient.mk_surjective _ (φ m)
          choose wm hwm using hlift
          let φ0 : DblTerm k n (gStd n i) t 0 (by dsimp [gStd]; omega) :=
            fun m J => wm m ⟨J.1, J.2.trans (by dsimp [gStd] at ht2 ⊢; omega)⟩
          have hφ : φ = fun m => Submodule.Quotient.mk fun J =>
              φ0 m ⟨J.1, J.2.trans (by dsimp [gStd] at ht2 ⊢; omega)⟩ :=
            funext fun m => (hwm m).symm
          rw [hφ]
          have hs1 : (rowCoresStep k n hn i t (by omega)).hom
              (fun m => Submodule.Quotient.mk fun J =>
                φ0 m ⟨J.1, J.2.trans (by dsimp [gStd] at ht2 ⊢; omega)⟩) =
              fun m' => Submodule.Quotient.mk fun I =>
                dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le t) (by omega) φ0 m'
                  ⟨I.1, I.2.trans (by dsimp [gStd] at ht2 ⊢; omega)⟩ :=
            funext fun m' => rowCoresStep_mk hn i (by omega) φ0 m'
          rw [hs1]; funext m''
          refine (rowCoresStep_mk hn i ht2
            (dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le t) (by omega) φ0) m'').trans ?_
          have h0fn : (fun I : ExtIdx n (gStd n ⟨n - 1 - (t + 2), by dsimp [gStd] at ht2; omega⟩) =>
              dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le (t + 1)) ht2
                (dblHoriz k (by dsimp [gStd]; omega) (Nat.zero_le t) (by omega) φ0) m''
                ⟨I.1, I.2.trans (by dsimp [gStd] at ht2 ⊢; omega)⟩) = 0 :=
            funext fun I => congrFun (congrFun
              (dblHoriz_comp (by dsimp [gStd]; omega) (Nat.zero_le t) ht2 φ0) m'') _
          rw [h0fn]; exact Submodule.Quotient.mk_zero _
        have hmid : ∀ (qt : ℕ) (hqt' : qt = t + 1) (hq2 : qt + 1 ≤ gStd n i)
            (h1 : rowCoresX k n hn i q = ModuleCat.of _ (MonIdx n (gStd n i - (t + 1)) →
              CokerCarrier k n hn ⟨n - 1 - (t + 1), by dsimp [gStd] at ht2; omega⟩))
            (h2 : rowCoresX k n hn i q = ModuleCat.of _ (MonIdx n (gStd n i - qt) →
              CokerCarrier k n hn ⟨n - 1 - qt, by dsimp [gStd] at hq2; omega⟩)),
            rowCoresStep k n hn i t (by omega) ≫ eqToHom h1.symm ≫ eqToHom h2 ≫
              rowCoresStep k n hn i qt hq2 = 0 := by
          rintro _ rfl _ h1 h2
          rw [eqToHom_cancel_left h1.symm]
          exact ModuleCat.hom_ext <| LinearMap.ext hcomp0
        have h1q := rowCoresX_nonneg k n hn i (p := q) (t := t + 1) ⟨by omega, by omega⟩ (by omega)
        have h2q := rowCoresX_nonneg k n hn i (p := q) (t := q.toNat) ⟨by omega, by omega⟩ rfl
        have hrq := rowCoresX_nonneg k n hn i (p := r) (t := q.toNat + 1)
          ⟨by omega, by omega⟩ (by omega)
        have hpq' := rowCoresX_nonneg k n hn i (p := p) (t := t) ⟨by omega, by omega⟩ rfl
        have hmid' := hmid q.toNat hqt (by omega) h1q h2q
        have htail := congrArg (eqToHom hpq' ≫ · ≫ eqToHom hrq.symm) hmid'
        simpa only [Category.assoc, zero_comp, comp_zero] using htail
      · dsimp only [rowCoresD]
        by_cases h1 : 0 ≤ p ∧ p + 1 = q ∧ q ≤ (gStd n i : ℤ)
        · rw [dif_neg (by omega), dif_pos h1, dif_neg (by omega),
              dif_neg (show ¬ (0 ≤ q ∧ q + 1 = r ∧ r ≤ (gStd n i : ℤ)) by omega), comp_zero]
        · rw [dif_neg (by omega), dif_neg h1, zero_comp]

private lemma dblHoriz_cast_val {k : Type u} [Field k] {n g s : ℕ} (hg : g < n)
    {a b : ℕ} (hab : a = b) (hsa : s ≤ a) (ha1 : a + 1 ≤ g) (hsb : s ≤ b) (hb1 : b + 1 ≤ g)
    (f : DblTerm k n g b s hg) (m' : MonIdx n (g - (a + 1))) (I : ExtIdx n (a + 1 - s))
    (l : Fin n) :
    (dblHoriz k hg hsa ha1
      (fun m J => f ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩) m' I).1 l =
    (dblHoriz k hg hsb hb1 f
      ⟨m'.1, m'.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l := by
  subst hab; rfl

private lemma dblVert_cast_val' {k : Type u} [Field k] {n g s : ℕ} (hg : g < n)
    {a b : ℕ} (hab : a = b) (h1a : s + 1 ≤ a) (ha : a ≤ g) (h1b : s + 1 ≤ b) (hb : b ≤ g)
    (f : DblTerm k n g b (s + 1) hg) (m : MonIdx n (g - a)) (I : ExtIdx n (a - s)) (l : Fin n) :
    (dblVert k hg h1a ha
      (fun m' J => f ⟨m'.1, m'.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩) m I).1 l =
    (dblVert k hg h1b hb f
      ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l := by
  subst hab; rfl

private lemma rowCores_zigzag {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (hg : gStd n i < n) {t : ℕ} (ht : t ≤ gStd n i)
    (z₀ : DblTerm k n (gStd n i) t 0 hg)
    (hstep0 : ∀ ht1 : t + 1 ≤ gStd n i,
      ∃ ψ : DblTerm k n (gStd n i) (t + 1) 1 hg,
        dblVert k hg (by omega) ht1 ψ = dblHoriz k hg (Nat.zero_le t) ht1 z₀) :
    ∀ (K : ℕ) (_hK : K ≤ gStd n i - t),
      ∃ W : ∀ s : ℕ, s ≤ K → DblTerm k n (gStd n i) (t + s) s hg,
        W 0 (Nat.zero_le K) = (show t + 0 = t from Nat.add_zero t) ▸ z₀ ∧
        ∀ (s : ℕ) (hs1 : s + 1 ≤ K),
          dblVert k hg (by omega) (by omega) (W (s + 1) hs1) =
            dblHoriz k hg (by omega) (by omega) (W s (by omega)) := by
  intro K hK
  induction K with
  | zero =>
      exact ⟨fun s hs => by
        have hs0 : s = 0 := by omega
        subst hs0; exact z₀, rfl, fun _ hs1 => by omega⟩
  | succ K ih =>
      obtain ⟨W, hW0, hWstep⟩ := ih (by omega)
      have hex_next : ∃ wnext : DblTerm k n (gStd n i) (t + (K + 1)) (K + 1) hg,
          dblVert k hg (by omega) (by omega) wnext =
            dblHoriz k hg (by omega) (by omega) (W K (Nat.le_refl K)) := by
        cases K with
        | zero =>
            obtain ⟨ψ, hψ⟩ := hstep0 (by omega)
            rw [hW0]; exact ⟨ψ, hψ⟩
        | succ K' =>
            have hprev := hWstep K' (Nat.le_refl (K' + 1))
            have hvc : dblVert k hg (show K' + 1 ≤ t + (K' + 2) by omega)
                (show t + (K' + 2) ≤ gStd n i by omega)
                (dblHoriz k hg (show K' + 1 ≤ t + (K' + 1) by omega)
                  (show t + (K' + 1) + 1 ≤ gStd n i by omega) (W (K' + 1) le_rfl)) = 0 := by
              refine (dbl_comm hg (show K' + 1 ≤ t + (K' + 1) by omega)
                (show t + (K' + 1) + 1 ≤ gStd n i by omega)
                (W (K' + 1) le_rfl)).symm.trans ?_
              rw [hprev]; exact dblHoriz_comp hg (by omega) (by omega) (W K' (Nat.le_succ K'))
            exact (dblVert_exact hg (by omega) (by omega) _ hvc).2 (by omega)
      obtain ⟨wnext, hwnext⟩ := hex_next
      let W' : ∀ s : ℕ, s ≤ K + 1 → DblTerm k n (gStd n i) (t + s) s hg := fun s hs =>
        if hlt : s ≤ K then W s hlt
        else (show s = K + 1 by omega) ▸ wnext
      refine ⟨W', hW0, fun s hs1 => ?_⟩
      by_cases hsK : s + 1 ≤ K
      · have h1 : W' (s + 1) hs1 = W (s + 1) hsK := dif_pos hsK
        have h2 : W' s (by omega) = W s (by omega) := dif_pos (by omega)
        rw [h1, h2]; exact hWstep s hsK
      · have hseq : s = K := by omega
        subst hseq
        have h1 : W' (s + 1) hs1 = wnext := dif_neg (by omega)
        have h2 : W' s (by omega) = W s le_rfl := dif_pos le_rfl
        rw [h1, h2]; exact hwnext

private lemma rowCores_exact_zero_aux {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (hg : gStd n i < n)
    (W : ∀ s : ℕ, s ≤ gStd n i - 0 → DblTerm k n (gStd n i) (0 + s) s hg)
    (hWstep : ∀ (s : ℕ) (hs1 : s + 1 ≤ gStd n i - 0),
      dblVert k hg (by omega) (by omega) (W (s + 1) hs1) =
        dblHoriz k hg (by omega) (by omega) (W s (by omega))) :
    ∃ q : ProjR k n i, ∀ (s : ℕ) (hs : s ≤ gStd n i),
      (fun m J => W s (by omega) ⟨m.1, m.2.trans (by omega)⟩
        ⟨J.1, J.2.trans (by omega)⟩) = dblEmbed k hn i q s hs := by
  have hfin_i : (⟨n - 1 - gStd n i, by omega⟩ : Fin n) = i :=
    Fin.ext (by have := i.2; dsimp [gStd]; omega)
  let m0 : MonIdx n (gStd n i - (0 + gStd n i)) := ⟨0, by simp⟩
  let I0 : ExtIdx n (0 + gStd n i - gStd n i) := ⟨∅, by simp⟩
  let q : ProjR k n i := castProjR hfin_i (W (gStd n i) (by omega) m0 I0)
  refine ⟨q, fun s hs => ?_⟩
  obtain ⟨r, hsr, hr⟩ : ∃ r, s = gStd n i - r ∧ r ≤ gStd n i :=
    ⟨gStd n i - s, by omega, by omega⟩
  revert hs; subst hsr; intro hs
  induction r with
  | zero =>
      simp only [Nat.sub_zero]
      funext m J; apply Subtype.ext; funext l
      have hm : (⟨m.1, m.2.trans (by omega)⟩ :
          MonIdx n (gStd n i - (0 + gStd n i))) = m0 :=
        Subtype.ext <| Finsupp.support_eq_empty.mp <|
          Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
            Finsupp.mem_support_iff.mp ha <| by
              have hle : m.1 a ≤ m.1.support.sum (fun x => m.1 x) :=
                Finset.single_le_sum (f := fun x => m.1 x) (fun _ _ => Nat.zero_le _) ha
              have hm2 : m.1.support.sum (fun x => m.1 x) = gStd n i - gStd n i := m.2
              change m.1 a = 0; omega
      have hJ : (⟨J.1, J.2.trans (by omega)⟩ :
          ExtIdx n (0 + gStd n i - gStd n i)) = I0 :=
        Subtype.ext <| Finset.card_eq_zero.mp (J.2.trans (Nat.sub_self (gStd n i)))
      have hm_val : m.1 = 0 := congrArg Subtype.val hm
      rw [hm, hJ]
      change (W (gStd n i) hs m0 I0).1 l = MvPolynomial.monomial m.1 1 * q.1 l
      rw [hm_val, MvPolynomial.monomial_zero', map_one, one_mul]; rfl
  | succ r ih =>
      set s := gStd n i - (r + 1)
      have hs1 : s + 1 ≤ gStd n i := by omega
      have hs1_eq : s + 1 = gStd n i - r := by omega
      have hih : (fun m J => W (s + 1) (by omega)
          ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩) =
          dblEmbed k hn i q (s + 1) hs1 := by
        have ih0 := ih (by omega)
        revert ih0; rw [← hs1_eq]; intro ih0; exact ih0 hs1
      let Ws : DblTerm k n (gStd n i) s s hg := fun m J =>
        W s (by omega) ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩
      have hdh : dblHoriz k hg le_rfl hs1 (Ws - dblEmbed k hn i q s (by omega)) = 0 := by
        rw [dblHoriz_sub, dblEmbed_comm hn i q hs1, ← hih, sub_eq_zero]
        have hst := hWstep s (by omega)
        funext m' I; apply Subtype.ext; funext l
        have hst' := (congrArg (fun v : ProjR k n _ => v.1 l)
          (congrFun (congrFun hst ⟨m'.1, m'.2.trans (by omega)⟩)
            ⟨I.1, I.2.trans (by omega)⟩)).symm
        have hL1 := dblHoriz_cast_val (s := s) hg (show s = 0 + s by omega) le_rfl hs1
          (by omega) (by omega) (W s (by omega)) m' I l
        have hR1 := dblVert_cast_val' (s := s) hg (show s + 1 = 0 + (s + 1) by omega)
          le_rfl hs1 (by omega) (by omega) (W (s + 1) (by omega)) m' I l
        exact hL1.trans (hst'.trans hR1.symm)
      exact sub_eq_zero.mp
        ((dblHoriz_exact hg (by omega) le_rfl (by omega) _ (fun _ => hdh)).1 rfl)

private lemma rowCores_exact_pos_aux {k : Type u} [Field k] {n : ℕ} (i : Fin n)
    (hg : gStd n i < n) {t : ℕ} (htpos : 1 ≤ t) (ht : t ≤ gStd n i)
    (W : ∀ s : ℕ, s ≤ gStd n i - t → DblTerm k n (gStd n i) (t + s) s hg)
    (hWstep : ∀ (s : ℕ) (hs1 : s + 1 ≤ gStd n i - t),
      dblVert k hg (by omega) (by omega) (W (s + 1) hs1) =
        dblHoriz k hg (by omega) (by omega) (W s (by omega))) :
    ∃ (u0 : DblTerm k n (gStd n i) (t - 1) 0 hg) (v0 : DblTerm k n (gStd n i) t 1 hg),
      ∀ (m : MonIdx n (gStd n i - t)) (I : ExtIdx n (t - 0)) (l : Fin n),
        (W 0 (Nat.zero_le _) ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l =
          (dblHoriz k hg (Nat.zero_le _) (by omega) u0
            ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l +
          (dblVert k hg htpos ht v0 m I).1 l := by
  have hcob : ∀ (s : ℕ) (hs : s ≤ gStd n i - t),
      ∃ (u : DblTerm k n (gStd n i) (t + s - 1) s hg)
        (v : DblTerm k n (gStd n i) (t + s) (s + 1) hg),
        W s hs =
          (fun (m : MonIdx n (gStd n i - (t + s))) (I : ExtIdx n (t + s - s)) =>
            dblHoriz k hg (show s ≤ t + s - 1 by omega)
              (show t + s - 1 + 1 ≤ gStd n i by omega) u
              ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩) +
          dblVert k hg (by omega) (by omega) v := by
    intro s hs
    obtain ⟨r, hsr, hr⟩ : ∃ r, s = (gStd n i - t) - r ∧ r ≤ gStd n i - t :=
      ⟨gStd n i - t - s, by omega, by omega⟩
    revert hs; subst hsr; intro hs
    induction r with
    | zero =>
        simp only [Nat.sub_zero]
        obtain ⟨u, hu⟩ := (dblHoriz_exact hg (show gStd n i - t < gStd n i by omega)
          (show gStd n i - t ≤ t + (gStd n i - t) by omega) (by omega)
          (W (gStd n i - t) hs) (fun _ => by omega)).2 (by omega)
        refine ⟨u, 0, ?_⟩
        rw [dblVert_zero, add_zero]
        funext m I; apply Subtype.ext; funext l
        exact (congrArg (fun v : ProjR k n _ => v.1 l)
          (congrFun (congrFun hu ⟨m.1, m.2.trans (by omega)⟩) ⟨I.1, I.2.trans (by omega)⟩)).symm
    | succ r ih =>
        set s := gStd n i - t - (r + 1)
        have hs1 : s + 1 ≤ gStd n i - t := by omega
        have hs1_eq : s + 1 = gStd n i - t - r := by omega
        obtain ⟨u1, v1, hv1_eq⟩ :
            ∃ (u1 : DblTerm k n (gStd n i) (t + (s + 1) - 1) (s + 1) hg)
              (v1 : DblTerm k n (gStd n i) (t + (s + 1)) (s + 2) hg),
              W (s + 1) hs1 =
                (fun (m : MonIdx n (gStd n i - (t + (s + 1))))
                    (I : ExtIdx n (t + (s + 1) - (s + 1))) =>
                  dblHoriz k hg (by omega) (by omega) u1
                    ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩) +
                dblVert k hg (by omega) (by omega) v1 := by
          have ih0 := ih (by omega)
          revert ih0; rw [← hs1_eq]; intro ih0; exact ih0 hs1
        let u1' : DblTerm k n (gStd n i) (t + s) (s + 1) hg := fun m I =>
          u1 ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩
        let diff : DblTerm k n (gStd n i) (t + s) s hg :=
          W s (by omega) - dblVert k hg (by omega) (by omega) u1'
        have hdiff_cyc : dblHoriz k hg (by omega) (by omega : t + s + 1 ≤ gStd n i)
            diff = 0 := by
          change dblHoriz k hg _ _ (W s (by omega) - dblVert k hg _ _ u1') = 0
          rw [dblHoriz_sub, dbl_comm hg (by omega) (by omega)]
          have hst := hWstep s hs1
          rw [hv1_eq, dblVert_add, dblVert_comp, add_zero] at hst
          funext m' I; apply Subtype.ext; funext l
          have hL := congrArg (fun v : ProjR k n _ => v.1 l)
            (congrFun (congrFun hst ⟨m'.1, m'.2.trans (by omega)⟩)
              ⟨I.1, I.2.trans (by omega)⟩)
          have h1 : (dblVert k hg (show s + 1 ≤ t + s + 1 by omega)
              (show t + s + 1 ≤ gStd n i by omega)
              (dblHoriz k hg (by omega) (by omega) u1') m' I).1 l =
              (dblVert k hg (show s + 1 ≤ t + (s + 1) by omega)
                (show t + (s + 1) ≤ gStd n i by omega)
                (fun m J => dblHoriz k hg (by omega) (by omega) u1
                  ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩)
                ⟨m'.1, m'.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩).1 l := by
            have hhu : dblHoriz k hg (show s + 1 ≤ t + s by omega)
                (show t + s + 1 ≤ gStd n i by omega) u1' =
                fun m J => dblHoriz k hg (by omega) (by omega) u1
                  ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩ :=
              funext fun m => funext fun J => Subtype.ext <| funext fun l' =>
                dblHoriz_cast_val (s := s + 1) hg (show t + s = t + (s + 1) - 1 by omega)
                  (by omega) (by omega) (by omega) (by omega) u1 m J l'
            rw [hhu]
            exact dblVert_cast_val' (s := s) hg (show t + s + 1 = t + (s + 1) by omega)
              (by omega) (by omega) (by omega) (by omega)
              (fun m J => dblHoriz k hg (by omega) (by omega) u1
                ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩) m' I l
          exact sub_eq_zero.mpr (hL.symm.trans h1.symm)
        obtain ⟨u, hu⟩ := (dblHoriz_exact hg (by omega : s < gStd n i)
          (by omega) (by omega) diff (fun _ => hdiff_cyc)).2 (by omega)
        refine ⟨u, u1', eq_add_of_sub_eq <| funext fun m => funext fun I =>
          (congrFun (congrFun hu ⟨m.1, m.2.trans (by omega)⟩)
            ⟨I.1, I.2.trans (by omega)⟩).symm⟩
  obtain ⟨u0, v0, h0⟩ := hcob 0 (Nat.zero_le _)
  refine ⟨fun m J => u0 ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩,
    fun m J => v0 ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩,
    fun m I l => ?_⟩
  have h1 := congrArg (fun q : ProjR k n _ => q.1 l)
    (congrFun (congrFun h0 ⟨m.1, m.2.trans (by omega)⟩) ⟨I.1, I.2.trans (by omega)⟩)
  have hh := dblHoriz_cast_val (s := 0) hg (show t - 1 = t + 0 - 1 by omega)
    (Nat.zero_le _) (by omega) (by omega) (by omega) u0
    ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by omega)⟩ l
  have hv := dblVert_cast_val' (s := 0) hg (show t = t + 0 by omega)
    htpos ht (by omega) (by omega) v0 m I l
  exact h1.trans (congrArg₂ (· + ·) hh.symm hv.symm)

private lemma rowCores_cast_end {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (hg : gStd n i < n) {t a : ℕ} (ha : a = t) (hat : a ≤ gStd n i)
    (z : DblTerm k n (gStd n i) t 0 hg)
    (e : ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
      (MonIdx n (gStd n i - a) → CokerCarrier k n hn ⟨n - 1 - a, by dsimp [gStd] at hat; omega⟩) =
      ModuleCat.of (BeilinsonAlgebra k n)ᵐᵒᵖ
        (MonIdx n (gStd n i - t) →
          CokerCarrier k n hn ⟨n - 1 - t, by dsimp [gStd] at hat; omega⟩)) :
    (eqToHom e).hom (fun m => Submodule.Quotient.mk fun I =>
      z ⟨m.1, m.2.trans (by omega)⟩ ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩) =
    fun m => Submodule.Quotient.mk fun I =>
      z m ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩ := by
  subst ha
  have he : e = rfl := Subsingleton.elim _ _
  subst he; rfl

private lemma rowCoresComplex_exact (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (j : ℤ) : (rowCoresComplex k n hn i).ExactAt j := by
  let C := rowCoresComplex k n hn i
  have hg : gStd n i < n := by dsimp [gStd]; omega
  rw [HomologicalComplex.exactAt_iff' C (j - 1) j (j + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  by_cases hj_lt : j < -1
  · have hz : IsZero (C.X j) := rowCoresX_isZero k n hn i (by omega) (by omega)
    refine ⟨0, ?_⟩; rw [map_zero]
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (hz.eq_of_src 0 (𝟙 _))) _
  · by_cases hj_m1 : j = -1
    · subst hj_m1
      refine ⟨0, ?_⟩; rw [map_zero]; symm
      have hXm1 : rowCoresX k n hn i (-1) = projRMod k n i := rowCoresX_m1 k n hn i rfl
      let q : ProjR k n i := (eqToHom hXm1).hom x
      suffices hq0 : q = 0 by
        rw [← mod_eqToHom_symm' hXm1 x]; change (eqToHom hXm1.symm).hom q = 0
        rw [hq0]; exact map_zero (eqToHom hXm1.symm).hom
      have haug : (rowCoresAug k n hn i).hom q = 0 := by
        have hd : (C.d (-1) (-1 + 1)).hom x = 0 := hx
        rw [show (-1 : ℤ) + 1 = 0 by omega] at hd
        have hX0 : rowCoresX k n hn i 0 = ModuleCat.of _ (MonIdx n (gStd n i) →
            CokerCarrier k n hn ⟨n - 1, by omega⟩) :=
          rowCoresX_nonneg k n hn i (t := 0) ⟨le_rfl, Nat.cast_nonneg _⟩ rfl
        have hd0 : rowCoresD k n hn i (-1) 0 ≫ eqToHom hX0 =
            eqToHom hXm1 ≫ rowCoresAug k n hn i := by
          have h1 : rowCoresD k n hn i (-1) 0 =
              eqToHom hXm1 ≫ rowCoresAug k n hn i ≫ eqToHom hX0.symm := dif_pos ⟨rfl, rfl⟩
          refine (congrArg (· ≫ eqToHom hX0) h1).trans ?_
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hd0.symm) x).trans
          ((congrArg (eqToHom hX0).hom hd).trans (map_zero _))
      let m₀ : MonIdx n (gStd n i - 0) :=
        ⟨Finsupp.single ⟨0, by omega⟩ (gStd n i - 0), by simp⟩
      have hm₀ := congrFun haug m₀
      have hgn1 : gStd n ⟨n - 1, by omega⟩ = 0 := Nat.sub_self (n - 1)
      have hil : i.1 ≤ (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp only; have := i.2; omega
      have hmon_h : MvPolynomial.monomial m₀.1 (1 : k) ∈
          Homog k n ((⟨n - 1, by omega⟩ : Fin n).1 - i.1) := by
        simpa [show n - 1 - i.1 = gStd n i - 0 from rfl] using monomial_mem_homog k m₀
      let topF : Fin n := ⟨n - 1, Nat.sub_lt (by omega) (by omega)⟩
      let w0 : TopCo k n hn topF := fun _ =>
        (projRMul (m := i) (m' := topF) hil (MvPolynomial.monomial m₀.1 1) hmon_h).hom q
      have hm₀' : w0 ∈ coboundSub k n hn topF := (Submodule.Quotient.mk_eq_zero _).mp hm₀
      rw [mem_coboundSub_zero hn hgn1] at hm₀'
      have hne_mon : MvPolynomial.monomial m₀.1 (1 : k) ≠ 0 := fun hc => by
        have := congrArg (MvPolynomial.coeff m₀.1) hc; simp at this
      apply Subtype.ext; funext l
      have hl : MvPolynomial.monomial m₀.1 (1 : k) * q.1 l = 0 :=
        congrArg (fun v : ProjR k n _ => v.1 l)
          (congrFun hm₀' ⟨∅, Finset.card_empty.trans hgn1.symm⟩)
      exact (mul_eq_zero.mp hl).resolve_left hne_mon
    · by_cases hj_gt : (gStd n i : ℤ) < j
      · have hz : IsZero (C.X j) := rowCoresX_isZero k n hn i (by omega) (by omega)
        refine ⟨0, ?_⟩; rw [map_zero]
        exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hz.eq_of_src 0 (𝟙 _))) x
      · obtain ⟨t, htj⟩ : ∃ t : ℕ, t = j.toNat := ⟨j.toNat, rfl⟩
        have hjt : j = (t : ℤ) := by omega
        have ht : t ≤ gStd n i := by omega
        have hXj : rowCoresX k n hn i j = ModuleCat.of _ (MonIdx n (gStd n i - t) →
            CokerCarrier k n hn ⟨n - 1 - t, by omega⟩) :=
          rowCoresX_nonneg k n hn i (t := t) ⟨by omega, by omega⟩ htj.symm
        let φbar := (eqToHom hXj).hom x
        choose wm hwm using fun m => Submodule.Quotient.mk_surjective _ (φbar m)
        let z₀ : DblTerm k n (gStd n i) t 0 hg :=
          fun m J => wm m ⟨J.1, J.2.trans (by dsimp [gStd]; omega)⟩
        have hφbar : φbar = fun m => Submodule.Quotient.mk fun J =>
            z₀ m ⟨J.1, J.2.trans (by dsimp [gStd]; omega)⟩ :=
          funext fun m => (hwm m).symm
        have hstep0 : ∀ ht1 : t + 1 ≤ gStd n i,
            ∃ ψ : DblTerm k n (gStd n i) (t + 1) 1 hg,
              dblVert k hg (by omega) ht1 ψ = dblHoriz k hg (Nat.zero_le t) ht1 z₀ :=
          fun ht1 => by
            have hdj : ∀ (p0 : ℕ) (hp0 : p0 = t) (hp1 : p0 + 1 ≤ gStd n i)
                (h1 : rowCoresX k n hn i j = ModuleCat.of _ (MonIdx n (gStd n i - p0) →
                  CokerCarrier k n hn ⟨n - 1 - p0, by dsimp [gStd] at hp1; omega⟩))
                (h2 : rowCoresX k n hn i (j + 1) =
                  ModuleCat.of _ (MonIdx n (gStd n i - (p0 + 1)) →
                    CokerCarrier k n hn ⟨n - 1 - (p0 + 1), by dsimp [gStd] at hp1; omega⟩)),
                (eqToHom h1 ≫ rowCoresStep k n hn i p0 hp1 ≫ eqToHom h2.symm).hom x = 0 →
                  (rowCoresStep k n hn i t ht1).hom φbar = 0 := by
              rintro p0 rfl _ h1 h2 h0
              have hc : (eqToHom h1 ≫ rowCoresStep k n hn i p0 ht1 ≫ eqToHom h2.symm) ≫
                  eqToHom h2 = eqToHom hXj ≫ rowCoresStep k n hn i p0 ht1 := by
                simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
              exact (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hc.symm) x).trans
                ((congrArg (eqToHom h2).hom h0).trans (map_zero _))
            have hd : (rowCoresD k n hn i j (j + 1)).hom x = 0 := hx
            dsimp only [rowCoresD] at hd
            rw [dif_neg (by omega), dif_pos ⟨by omega, rfl, by omega⟩] at hd
            have hs := hdj j.toNat htj.symm (by omega)
              (rowCoresX_nonneg k n hn i ⟨by omega, by omega⟩ (by omega))
              (rowCoresX_nonneg k n hn i ⟨by omega, by omega⟩ (by omega)) hd
            rw [hφbar] at hs
            have hmem : ∀ m', (fun I => dblHoriz k hg (Nat.zero_le t) ht1 z₀ m'
                ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩) ∈
                coboundSub k n hn ⟨n - 1 - (t + 1), by omega⟩ := fun m' =>
              (Submodule.Quotient.mk_eq_zero _).mp
                ((rowCoresStep_mk hn i ht1 z₀ m').symm.trans (congrFun hs m'))
            exact ((dbl_mem_cobound_iff hn i ht1 _).mp hmem).2 (by omega)
        obtain ⟨W, hW0, hWstep⟩ := rowCores_zigzag i hg ht z₀ hstep0 (gStd n i - t) le_rfl
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · obtain ⟨q, hWeq⟩ := rowCores_exact_zero_aux hn i hg W hWstep
          have hz0_eq : z₀ = dblEmbed k hn i q 0 (Nat.zero_le _) := by
            rw [← hWeq 0 (Nat.zero_le _)]; funext m J; rw [hW0]; rfl
          have hjm1 : j - 1 = -1 := by omega
          have hXm1 : rowCoresX k n hn i (j - 1) = projRMod k n i := rowCoresX_m1 k n hn i hjm1
          refine ⟨(eqToHom hXm1.symm).hom q, ?_⟩
          apply_fun (eqToHom hXj).hom using (ModuleCat.mono_iff_injective _).mp inferInstance
          have hc : eqToHom hXm1.symm ≫ rowCoresD k n hn i (j - 1) j ≫ eqToHom hXj =
              rowCoresAug k n hn i := by
            have hd1 : rowCoresD k n hn i (j - 1) j =
                eqToHom hXm1 ≫ rowCoresAug k n hn i ≫ eqToHom hXj.symm := dif_pos ⟨hjm1, hjt⟩
            rw [hd1]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id]
          refine (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hc) q).trans ?_
          change (rowCoresAug k n hn i).hom q = φbar
          rw [hφbar, hz0_eq]; rfl
        · obtain ⟨u0', v0, hv0⟩ := rowCores_exact_pos_aux i hg htpos ht W hWstep
          have hstep_y : ∀ (tm1 : ℕ) (_htm1 : tm1 = t - 1) (htm1_le : tm1 + 1 ≤ gStd n i),
              (rowCoresStep k n hn i tm1 htm1_le).hom
                (fun m => Submodule.Quotient.mk fun J =>
                  u0' ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by dsimp [gStd]; omega)⟩) =
              fun (m : MonIdx n (gStd n i - (tm1 + 1))) =>
                (Submodule.Quotient.mk (fun I =>
                  z₀ ⟨m.1, m.2.trans (by omega)⟩
                    ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩) :
                  CokerCarrier k n hn ⟨n - 1 - (tm1 + 1), by omega⟩) := by
            intro tm1 htm1 htm1_le
            let u0'' : DblTerm k n (gStd n i) tm1 0 hg := fun m₂ J =>
              u0' ⟨m₂.1, m₂.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by omega)⟩
            funext m
            refine (rowCoresStep_mk hn i htm1_le u0'' m).trans ?_
            rw [eq_comm, Submodule.Quotient.eq]
            refine ((dbl_mem_cobound_iff hn i htm1_le
              (fun m₁ I => z₀ ⟨m₁.1, m₁.2.trans (by omega)⟩
                  ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩ -
                dblHoriz k hg (Nat.zero_le tm1) htm1_le u0'' m₁
                  ⟨I.1, I.2.trans (by dsimp [gStd]; omega)⟩)).mpr
              ⟨by omega, fun h1tm => ⟨fun m₁ I => v0 ⟨m₁.1, m₁.2.trans (by omega)⟩
                ⟨I.1, I.2.trans (by omega)⟩, ?_⟩⟩) m
            funext m₁ I; apply Subtype.ext; funext l
            let m₁' : MonIdx n (gStd n i - t) := ⟨m₁.1, m₁.2.trans (by omega)⟩
            let I' : ExtIdx n (t - 0) := ⟨I.1, I.2.trans (by omega)⟩
            have heq := hv0 m₁' I' l
            have hw0 : (W 0 (Nat.zero_le _) ⟨m₁'.1, m₁'.2.trans (by omega)⟩
                ⟨I'.1, I'.2.trans (by omega)⟩).1 l = (z₀ m₁' I').1 l := by
              rw [hW0]
            have hch := dblHoriz_cast_val (s := 0) hg htm1 (Nat.zero_le tm1) htm1_le
              (Nat.zero_le _) (by omega) u0' m₁ I l
            have hcv := dblVert_cast_val' (s := 0) hg (show tm1 + 1 = t by omega) h1tm htm1_le
              htpos ht v0 m₁ I l
            exact hcv.trans (eq_sub_of_add_eq' ((hw0.symm.trans heq).trans
              (congrArg (· + (dblVert k hg htpos ht v0 m₁' I').1 l) hch.symm)).symm)
          have hXjm1 : rowCoresX k n hn i (j - 1) =
              ModuleCat.of _ (MonIdx n (gStd n i - (j - 1).toNat) →
                CokerCarrier k n hn ⟨n - 1 - (j - 1).toNat, by omega⟩) :=
            rowCoresX_nonneg k n hn i ⟨by omega, by omega⟩ rfl
          let y0 : MonIdx n (gStd n i - (j - 1).toNat) →
              CokerCarrier k n hn ⟨n - 1 - (j - 1).toNat, by omega⟩ := fun m =>
            Submodule.Quotient.mk fun J =>
              u0' ⟨m.1, m.2.trans (by omega)⟩ ⟨J.1, J.2.trans (by dsimp [gStd]; omega)⟩
          refine ⟨(eqToHom hXjm1.symm).hom y0, ?_⟩
          apply_fun (eqToHom hXj).hom using (ModuleCat.mono_iff_injective _).mp inferInstance
          have hXj' : rowCoresX k n hn i j =
              ModuleCat.of _ (MonIdx n (gStd n i - ((j - 1).toNat + 1)) →
                CokerCarrier k n hn ⟨n - 1 - ((j - 1).toNat + 1), by omega⟩) :=
            rowCoresX_nonneg k n hn i ⟨by omega, by omega⟩ (by omega)
          have hcomp_d : eqToHom hXjm1.symm ≫ rowCoresD k n hn i (j - 1) j ≫ eqToHom hXj =
              rowCoresStep k n hn i (j - 1).toNat (by omega) ≫
                eqToHom (hXj'.symm.trans hXj) := by
            have hd1 : rowCoresD k n hn i (j - 1) j =
                eqToHom hXjm1 ≫ rowCoresStep k n hn i (j - 1).toNat (by omega) ≫
                  eqToHom hXj'.symm := by
              dsimp only [rowCoresD]
              rw [dif_neg (by omega), dif_pos ⟨by omega, by omega, by omega⟩]
            rw [hd1]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp]
          refine (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hcomp_d) y0).trans ?_
          change (eqToHom (hXj'.symm.trans hXj)).hom
            ((rowCoresStep k n hn i (j - 1).toNat (by omega)).hom y0) = φbar
          rw [hstep_y (j - 1).toNat (by omega) (by omega), hφbar]
          exact rowCores_cast_end hn i hg (by omega) (by omega) z₀ (hXj'.symm.trans hXj)

/-- Closure properties of `InAddClosure`. -/
private lemma inAddClosure_zero {R : Type u} [Ring R] (T X : ModuleCat.{u} R) (hX : IsZero X) :
    InAddClosure T X :=
  ⟨0, 0, 0, hX.eq_of_src _ _⟩

private lemma inAddClosure_of_iso {R : Type u} [Ring R] {T X Y : ModuleCat.{u} R}
    (e : X ≅ Y) (hX : InAddClosure T X) : InAddClosure T Y := by
  obtain ⟨m, ι, π, h⟩ := hX
  exact ⟨m, e.inv ≫ ι, π ≫ e.hom, by simp [Category.assoc, reassoc_of% h]⟩

private lemma inAddClosure_pi {R : Type u} [Ring R] {T : ModuleCat.{u} R}
    {α : Type} [Fintype α] [DecidableEq α]
    (M : α → Type u) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    (hM : ∀ a, InAddClosure T (ModuleCat.of R (M a))) :
    InAddClosure T (ModuleCat.of R (∀ a, M a)) := by
  classical
  have hfin : ∀ (m : ℕ) (F : Fin m → Type u) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      (∀ i, InAddClosure T (ModuleCat.of R (F i))) →
      InAddClosure T (ModuleCat.of R (∀ i, F i)) := by
    intro m
    induction m with
    | zero =>
        intro F _ _ _
        exact inAddClosure_zero T _ (ModuleCat.isZero_of_subsingleton _)
    | succ m ih =>
        intro F _ _ hF
        obtain ⟨k₁, ι₁, π₁, h₁⟩ := hF 0
        obtain ⟨k₂, ι₂, π₂, h₂⟩ := ih (fun i : Fin m => F i.succ) (fun i => hF i.succ)
        refine ⟨k₁ + k₂,
          ModuleCat.ofHom
            { toFun := fun x j => Fin.addCases
                (fun j₁ => ι₁ (x 0) j₁)
                (fun j₂ => ι₂ (fun i => x i.succ) j₂) j
              map_add' := fun x y => funext fun j => by
                dsimp only [Pi.add_apply]
                refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
                · simp only [Fin.addCases_left]; exact congrFun (map_add ι₁.hom (x 0) (y 0)) j₁
                · simp only [Fin.addCases_right]
                  exact congrFun (map_add ι₂.hom (fun i : Fin m => x i.succ)
                    (fun i : Fin m => y i.succ)) j₂
              map_smul' := fun r x => funext fun j => by
                dsimp only [Pi.smul_apply, RingHom.id_apply]
                refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
                · simp only [Fin.addCases_left]; exact congrFun (ι₁.hom.map_smul r (x 0)) j₁
                · simp only [Fin.addCases_right]
                  exact congrFun (ι₂.hom.map_smul r (fun i : Fin m => x i.succ)) j₂ },
          ModuleCat.ofHom
            { toFun := fun v i => Fin.cases
                (π₁.hom (fun j₁ => v (Fin.castAdd k₂ j₁)))
                (fun i' => π₂.hom (fun j₂ => v (Fin.natAdd k₁ j₂)) i') i
              map_add' := fun v w => funext fun i => by
                refine Fin.cases ?_ (fun i' => ?_) i
                · change π₁.hom ((fun j₁ => v _) + (fun j₁ => w _)) = _; rw [map_add]; rfl
                · change π₂.hom ((fun j₂ => v _) + (fun j₂ => w _)) i' = _; rw [map_add]; rfl
              map_smul' := fun r v => funext fun i => by
                refine Fin.cases ?_ (fun i' => ?_) i
                · change π₁.hom (r • fun j₁ => v _) = _; rw [map_smul]; rfl
                · change π₂.hom (r • fun j₂ => v _) i' = _; rw [map_smul]; rfl },
          ?_⟩
        refine ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i => ?_
        refine Fin.cases ?_ (fun i' => ?_) i
        · have hf1 : (fun j₁ : Fin k₁ =>
              Fin.addCases (fun j₁ => ι₁.hom (x 0) j₁)
                (fun j₂ => ι₂.hom (fun i : Fin m => x i.succ) j₂)
                (Fin.castAdd k₂ j₁)) = ι₁.hom (x 0) :=
            funext fun j₁ => Fin.addCases_left j₁
          exact (congrArg π₁.hom hf1).trans
            (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h₁) (x 0))
        · have hf2 : (fun j₂ : Fin k₂ =>
              Fin.addCases (fun j₁ => ι₁.hom (x 0) j₁)
                (fun j₂ => ι₂.hom (fun i : Fin m => x i.succ) j₂)
                (Fin.natAdd k₁ j₂)) = ι₂.hom (fun j : Fin m => x j.succ) :=
            funext fun j₂ => Fin.addCases_right j₂
          exact (congrFun (congrArg π₂.hom hf2) i').trans
            (congrFun (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h₂)
              (fun j : Fin m => x j.succ)) i')
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have h1 := hfin (Fintype.card α) (fun i => M (e i)) (fun i => hM (e i))
  refine inAddClosure_of_iso (LinearEquiv.toModuleIso (LinearEquiv.piCongrLeft R M e)) h1

/-- Part (b): `tiltingMod k n (gStd n)` is a tilting module over `A_nᵐᵒᵖ`. -/
private lemma tiltingMod_isTilting (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    IsTiltingModule (BeilinsonAlgebra k n)ᵐᵒᵖ (tiltingMod k n (gStd n)) := by
  let A := BeilinsonAlgebra k n
  let W := tiltingMod k n (gStd n)
  let eU : ∀ i : Fin n, ExtDualCarrier A (simpleMod k n i) (gStd n i) ≃ₗ[Aᵐᵒᵖ]
      CokerCarrier k n hn i := fun i => dualEquivCoker k n hn i
  -- (1) Module.Finite
  have hfinU : ∀ i : Fin n, Module.Finite Aᵐᵒᵖ
      (ExtDualCarrier A (simpleMod k n i) (gStd n i)) :=
    fun i => Module.Finite.equiv (eU i).symm
  have hfinW : Module.Finite Aᵐᵒᵖ W := Module.Finite.pi
  -- (2) Finite projective dimension ≤ n - 1
  have hpdim : HasProjectiveDimensionLE W (n - 1) :=
    hasProjDimLE_pi _ (n - 1) fun i =>
      HasProjectiveDimensionLT.mk fun q hq Y α => by
        have hle_c : HasProjectiveDimensionLE (cokerMod k n hn i) (gStd n i) :=
          hasProjDimLE_of_res (dualKoszulRes k n hn i) (gStd n i) fun r hr => by
            have hX : (dualKoszulRes k n hn i).complex.X r = dualRX k n hn i r := rfl
            rw [hX]; dsimp [dualRX]; rw [if_neg (by omega)]
            exact ModuleCat.isZero_of_subsingleton _
        let iso := (eU i).toModuleIso
        have hsub0 : Subsingleton (Ext.{u} (cokerMod k n hn i) Y q) := by
          have : HasProjectiveDimensionLT (cokerMod k n hn i) (gStd n i + 1) := hle_c
          have hlt : gStd n i + 1 ≤ q := by have := i.2; dsimp [gStd]; omega
          exact HasProjectiveDimensionLT.subsingleton (cokerMod k n hn i) (gStd n i + 1) q hlt Y
        have h0 : (Ext.mk₀ iso.inv).comp α (zero_add q) = 0 := hsub0.elim _ _
        calc α = (Ext.mk₀ iso.hom).comp ((Ext.mk₀ iso.inv).comp α (zero_add q)) (zero_add q) := by
              rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add q),
                Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
          _ = 0 := by rw [h0, Ext.comp_zero]
  -- (3) Self-orthogonality Ext^q(W, W) = 0 for all q > 0
  have horth : ∀ q : ℕ, 0 < q → Subsingleton (Ext.{u} W W q) := fun q hq =>
    ext_zero_of_pi_left _ fun i => ext_zero_of_pi_right _ fun j => by
      let isoI := (eU i).toModuleIso
      let isoJ := (eU j).toModuleIso
      refine Subsingleton.intro fun α β => ?_
      suffices ∀ γ : Ext.{u} (dualMod A (simpleMod k n i) (gStd n i))
          (dualMod A (simpleMod k n j) (gStd n j)) q, γ = 0 by rw [this α, this β]
      intro γ
      have h0 : ((Ext.mk₀ isoI.inv).comp γ (zero_add q)).comp (Ext.mk₀ isoJ.hom) (add_zero q) = 0 :=
        (coker_ext_coker_zero_of_pos k hn i j hq).elim _ _
      have hidJ : 𝟙 (dualMod A (simpleMod k n j) (gStd n j)) = isoJ.hom ≫ isoJ.inv :=
        isoJ.hom_inv_id.symm
      have hidI : 𝟙 (dualMod A (simpleMod k n i) (gStd n i)) = isoI.hom ≫ isoI.inv :=
        isoI.hom_inv_id.symm
      have h1 : (Ext.mk₀ isoI.inv).comp γ (zero_add q) = 0 := by
        have h1a : (((Ext.mk₀ isoI.inv).comp γ (zero_add q)).comp
            (Ext.mk₀ isoJ.hom) (add_zero q)).comp (Ext.mk₀ isoJ.inv) (add_zero q) =
            (Ext.mk₀ isoI.inv).comp γ (zero_add q) := by
          have hjid : (Ext.mk₀ isoJ.hom).comp (Ext.mk₀ isoJ.inv) (zero_add 0) =
              Ext.mk₀ (𝟙 _) := (Ext.mk₀_comp_mk₀ isoJ.hom isoJ.inv).trans (congrArg Ext.mk₀ hidJ.symm)
          exact (Ext.comp_assoc ((Ext.mk₀ isoI.inv).comp γ (zero_add q))
            (Ext.mk₀ isoJ.hom) (Ext.mk₀ isoJ.inv)
            (add_zero q) (zero_add 0) (add_zero q)).trans
            ((congrArg (fun z => ((Ext.mk₀ isoI.inv).comp γ (zero_add q)).comp z (add_zero q))
              hjid).trans (Ext.comp_mk₀_id _))
        exact h1a.symm.trans ((congrArg (fun z => z.comp (Ext.mk₀ isoJ.inv) (add_zero q)) h0).trans
          (Ext.zero_comp _ _ _ _ (add_zero q)))
      have h2a : (Ext.mk₀ isoI.hom).comp ((Ext.mk₀ isoI.inv).comp γ (zero_add q)) (zero_add q) =
          γ := by
        have hiid : (Ext.mk₀ isoI.hom).comp (Ext.mk₀ isoI.inv) (zero_add 0) =
            Ext.mk₀ (𝟙 _) := (Ext.mk₀_comp_mk₀ isoI.hom isoI.inv).trans (congrArg Ext.mk₀ hidI.symm)
        exact (Ext.comp_assoc (Ext.mk₀ isoI.hom) (Ext.mk₀ isoI.inv) γ
          (zero_add 0) (zero_add q) (zero_add q)).symm.trans
          ((congrArg (fun z => z.comp γ (zero_add q)) hiid).trans (Ext.mk₀_id_comp γ))
      exact h2a.symm.trans ((congrArg (fun z => (Ext.mk₀ isoI.hom).comp z (zero_add q)) h1).trans
        (Ext.comp_zero _ _ _ _ (zero_add q)))
  -- (4) Direct sum of rowCoresComplex i over i : Fin n gives HasFiniteAddCoresolution Aᵐᵒᵖ W
  let Ci := fun i : Fin n => rowCoresComplex k n hn i
  let Ctot : CochainComplex (ModuleCat.{u} Aᵐᵒᵖ) ℤ :=
    { X := fun j => ModuleCat.of Aᵐᵒᵖ (∀ i : Fin n, (Ci i).X j)
      d := fun p q => ModuleCat.ofHom
        { toFun := fun x i => (Ci i).d p q (x i)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
      shape := fun p q hpq =>
        ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i => by
          change ((Ci i).d p q).hom (x i) = 0; rw [(Ci i).shape p q hpq]; rfl
      d_comp_d' := fun p q r _ _ =>
        ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i => by
          change ((Ci i).d p q ≫ (Ci i).d q r).hom (x i) = 0
          rw [(Ci i).d_comp_d]; rfl }
  have hcoker_in : ∀ m : Fin n, InAddClosure W (cokerMod k n hn m) := fun m =>
    inAddClosure_of_iso (eU m).toModuleIso
      ⟨1, ModuleCat.ofHom
          { toFun := fun u _ => Pi.single m u
            map_add' := fun _ _ => funext fun _ => Pi.single_add m _ _
            map_smul' := fun _ _ => funext fun _ => Pi.single_smul m _ _ },
        ModuleCat.ofHom
          { toFun := fun f => f 0 m
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl },
        ModuleCat.hom_ext <| LinearMap.ext fun u =>
          @Pi.single_eq_same (Fin n)
            (fun l => ExtDualCarrier A (simpleMod k n l) (gStd n l)) _ _ m u⟩
  refine ⟨hfinW, ⟨n - 1, hpdim⟩, horth, ⟨Ctot, n - 1, fun j => ?_, ⟨?_⟩, fun j hj => ?_,
    fun j hj0 hjm => ?_⟩⟩
  · rw [HomologicalComplex.exactAt_iff' Ctot (j - 1) j (j + 1)
      (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hex_i : ∀ i : Fin n, ∃ yi : (Ci i).X (j - 1), (Ci i).d (j - 1) j yi = x i := fun i => by
      have hi := rowCoresComplex_exact k hn i j
      rw [HomologicalComplex.exactAt_iff' (Ci i) (j - 1) j (j + 1)
        (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff] at hi
      exact hi (x i) (congrFun hx i)
    choose y hy using hex_i
    exact ⟨y, funext hy⟩
  · have hEq : ∀ i : Fin n, (Ci i).X (-1) = projRMod k n i := fun i => rowCoresX_m1 k n hn i rfl
    refine (LinearEquiv.toModuleIso
      ({ toFun := fun (x : ∀ i : Fin n, (Ci i).X (-1)) i => (eqToHom (hEq i)).hom (x i)
         invFun := fun (y : ∀ i : Fin n, ProjR k n i) i => (eqToHom (hEq i).symm).hom (y i)
         left_inv := fun x => funext fun i => mod_eqToHom_symm' (hEq i) (x i)
         right_inv := fun y => funext fun i => mod_eqToHom_symm (hEq i) (y i)
         map_add' := fun x y => funext fun i => map_add (eqToHom (hEq i)).hom (x i) (y i)
         map_smul' := fun r x => funext fun i => (eqToHom (hEq i)).hom.map_smul r (x i) } :
        (∀ i : Fin n, (Ci i).X (-1)) ≃ₗ[Aᵐᵒᵖ] (∀ i : Fin n, ProjR k n i))).trans (opRegIso k n).symm
  · have hsub : ∀ i : Fin n, IsZero ((Ci i).X j) := fun i => by
      have hX : (Ci i).X j = rowCoresX k n hn i j := rfl
      rw [hX]; dsimp only [rowCoresX]
      rw [if_neg (by omega), dif_neg (by dsimp [gStd]; omega)]
      exact ModuleCat.isZero_of_subsingleton _
    have : Subsingleton (∀ i : Fin n, (Ci i).X j) :=
      ⟨fun x y => funext fun i =>
        let h0 : ∀ z : (Ci i).X j, z = 0 := fun z =>
          DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp ((hsub i).eq_of_src (𝟙 _) 0)) z
        (h0 (x i)).trans (h0 (y i)).symm⟩
    exact ModuleCat.isZero_of_subsingleton (Ctot.X j)
  · refine inAddClosure_pi (fun i : Fin n => (Ci i).X j) fun i => ?_
    change InAddClosure W ((Ci i).X j)
    have hX : (Ci i).X j = rowCoresX k n hn i j := rfl
    rw [hX]; dsimp only [rowCoresX]
    rw [if_neg (by omega)]
    by_cases hij : 0 ≤ j ∧ j ≤ (gStd n i : ℤ)
    · rw [dif_pos hij]
      exact inAddClosure_pi _ fun _ => hcoker_in _
    · rw [dif_neg hij]
      exact inAddClosure_zero W _ (ModuleCat.isZero_of_subsingleton _)

/-! #### 4C. Upper-triangular exterior algebra `TriExt k n`, isomorphism `TriExt k n ≃ₐ[k] End(W_A)`,
and Yoneda isomorphism `E(A_n) ≃ TriExt k n` -/

private def TriExt (k : Type u) [Field k] (n : ℕ) : Type u :=
  { M : ∀ i j : Fin n, ExtVec k n (j.1 - i.1) // ∀ i j : Fin n, ¬ i ≤ j → M i j = 0 }

private instance instAddCommGroupTriExt (k : Type u) [Field k] (n : ℕ) :
    AddCommGroup (TriExt k n) where
  zero := ⟨fun _ _ => 0, fun _ _ _ => rfl⟩
  add M N := ⟨fun i j => M.1 i j + N.1 i j, fun i j h => by simp [M.2 i j h, N.2 i j h]⟩
  neg M := ⟨fun i j => -M.1 i j, fun i j h => by simp [M.2 i j h]⟩
  sub M N := ⟨fun i j => M.1 i j - N.1 i j, fun i j h => by simp [M.2 i j h, N.2 i j h]⟩
  nsmul m M := ⟨fun i j => m • M.1 i j, fun i j h => by simp [M.2 i j h]⟩
  zsmul m M := ⟨fun i j => m • M.1 i j, fun i j h => by simp [M.2 i j h]⟩
  add_assoc _ _ _ := Subtype.ext <| funext fun _ => funext fun _ => add_assoc _ _ _
  zero_add _ := Subtype.ext <| funext fun _ => funext fun _ => zero_add _
  add_zero _ := Subtype.ext <| funext fun _ => funext fun _ => add_zero _
  neg_add_cancel _ := Subtype.ext <| funext fun _ => funext fun _ => neg_add_cancel _
  add_comm _ _ := Subtype.ext <| funext fun _ => funext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := Subtype.ext <| funext fun _ => funext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := Subtype.ext <| funext fun _ => funext fun _ => zero_nsmul _
  nsmul_succ _ _ := Subtype.ext <| funext fun _ => funext fun _ => succ_nsmul _ _
  zsmul_zero' _ := Subtype.ext <| funext fun _ => funext fun _ => zero_zsmul _
  zsmul_succ' _ _ := Subtype.ext <| funext fun _ => funext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := Subtype.ext <| funext fun _ => funext fun _ => SubNegMonoid.zsmul_neg' _ _

private def triExtOne (k : Type u) [Field k] (n : ℕ) : TriExt k n :=
  ⟨fun i j => if h : i = j then extCast (by rw [h, Nat.sub_self]) (extUnit k n) else 0,
   fun i j h => dif_neg fun heq : i = j => h (heq ▸ le_rfl)⟩

private def triExtMul {k : Type u} [Field k] {n : ℕ} (M N : TriExt k n) : TriExt k n :=
  ⟨fun i l => if i ≤ l then
      ∑ j : Fin n, if hj : i ≤ j ∧ j ≤ l then
        extCast (by change i.1 ≤ j.1 ∧ j.1 ≤ l.1 at hj; omega) (extWedge (M.1 i j) (N.1 j l))
      else 0
    else 0,
   fun i l h => if_neg h⟩

private instance instRingTriExt (k : Type u) [Field k] (n : ℕ) : Ring (TriExt k n) where
  __ := instAddCommGroupTriExt k n
  one := triExtOne k n
  mul := triExtMul
  zero_mul _ := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul 0 _).1 i l = 0; dsimp [triExtMul]
    split_ifs
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · change extCast _ (extWedge 0 _) = 0; rw [extWedge_zero_left]; rfl
      · rfl
    · rfl
  mul_zero _ := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul _ 0).1 i l = 0; dsimp [triExtMul]
    split_ifs
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · change extCast _ (extWedge _ 0) = 0; rw [extWedge_zero_right]; rfl
      · rfl
    · rfl
  one_mul M := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul (triExtOne k n) M).1 i l = M.1 i l
    dsimp [triExtMul, triExtOne]
    by_cases hil : i ≤ l
    · rw [if_pos hil, Finset.sum_eq_single i]
      · rw [dif_pos ⟨le_rfl, hil⟩, dif_pos rfl]
        have h1 : ∀ (d : ℕ) (hd : d = 0),
            extCast (show d + (l.1 - i.1) = l.1 - i.1 by omega)
              (extWedge (extCast hd.symm (extUnit k n)) (M.1 i l)) = M.1 i l := by
          rintro _ rfl; rw [show extCast rfl (extUnit k n) = extUnit k n from rfl,
            extWedge_unit_left]; rfl
        exact h1 (i.1 - i.1) (Nat.sub_self i.1)
      · intro j _ hji
        by_cases hj : i ≤ j ∧ j ≤ l
        · rw [dif_pos hj, dif_neg hji.symm, extWedge_zero_left]; rfl
        · rw [dif_neg hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [if_neg hil, M.2 i l hil]
  mul_one M := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul M (triExtOne k n)).1 i l = M.1 i l
    dsimp [triExtMul, triExtOne]
    by_cases hil : i ≤ l
    · rw [if_pos hil, Finset.sum_eq_single l]
      · rw [dif_pos ⟨hil, le_rfl⟩, dif_pos rfl]
        have h1 : ∀ (d : ℕ) (hd : d = 0),
            extCast (show (l.1 - i.1) + d = l.1 - i.1 by omega)
              (extWedge (M.1 i l) (extCast hd.symm (extUnit k n))) = M.1 i l := by
          rintro _ rfl; rw [show extCast rfl (extUnit k n) = extUnit k n from rfl,
            extWedge_unit_right]; rfl
        exact h1 (l.1 - l.1) (Nat.sub_self l.1)
      · intro j _ hjl
        by_cases hj : i ≤ j ∧ j ≤ l
        · rw [dif_pos hj, dif_neg hjl, extWedge_zero_right]; rfl
        · rw [dif_neg hj]
      · intro h; exact absurd (Finset.mem_univ l) h
    · rw [if_neg hil, M.2 i l hil]
  left_distrib M N P := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul M (N + P)).1 i l = (triExtMul M N).1 i l + (triExtMul M P).1 i l
    dsimp [triExtMul]
    split_ifs
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · change extCast _ (extWedge _ (N.1 j l + P.1 j l)) = _
        rw [extWedge_add_right]; rfl
      · simp
    · simp
  right_distrib M N P := Subtype.ext <| funext fun i => funext fun l => by
    change (triExtMul (M + N) P).1 i l = (triExtMul M P).1 i l + (triExtMul N P).1 i l
    dsimp [triExtMul]
    split_ifs
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · change extCast _ (extWedge (M.1 i j + N.1 i j) _) = _
        rw [extWedge_add_left]; rfl
      · simp
    · simp
  mul_assoc M N P := Subtype.ext <| funext fun i => funext fun m => by
    change (triExtMul (triExtMul M N) P).1 i m = (triExtMul M (triExtMul N P)).1 i m
    dsimp [triExtMul]
    by_cases him : i ≤ m
    · rw [if_pos him, if_pos him]; funext L
      simp only [Finset.sum_apply]
      let term : Fin n → Fin n → k := fun j l =>
        if h : i ≤ j ∧ j ≤ l ∧ l ≤ m then
          extWedge (extWedge (M.1 i j) (N.1 j l)) (P.1 l m)
            ⟨L.1, by change i.1 ≤ j.1 ∧ j.1 ≤ l.1 ∧ l.1 ≤ m.1 at h; rw [L.2]; omega⟩
        else 0
      have hL : (∑ l : Fin n, (if hl : i ≤ l ∧ l ≤ m then
          extCast (show (l.1 - i.1) + (m.1 - l.1) = m.1 - i.1 by
              have h1 : i.1 ≤ l.1 := hl.1; have h2 : l.1 ≤ m.1 := hl.2; omega)
            (extWedge ((if i ≤ l then ∑ j : Fin n, if hj : i ≤ j ∧ j ≤ l then
              extCast (by change i.1 ≤ j.1 ∧ j.1 ≤ l.1 at hj; omega)
                (extWedge (M.1 i j) (N.1 j l)) else 0 else 0) : ExtVec k n (l.1 - i.1))
              (P.1 l m))
          else 0) L) = ∑ j : Fin n, ∑ l : Fin n, term j l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : i ≤ l ∧ l ≤ m
        · rw [dif_pos hl, if_pos hl.1]
          have hsum : ∀ {a b : ℕ} (F : Fin n → ExtVec k n a) (β : ExtVec k n b) (K : ExtIdx n (a + b)),
              extWedge (∑ j : Fin n, F j) β K = ∑ j : Fin n, extWedge (F j) β K := fun F β K => by
            dsimp [extWedge]; simp only [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
            symm
            refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
              Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_))
            split_ifs <;> simp
          dsimp only [extCast]; rw [hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : i ≤ j ∧ j ≤ l
          · rw [dif_pos hj]; dsimp only [term]; rw [dif_pos ⟨hj.1, hj.2, hl.2⟩]
            have hc : ∀ (u : ℕ) (hu : (j.1 - i.1) + (l.1 - j.1) = u)
                (α : ExtVec k n ((j.1 - i.1) + (l.1 - j.1)))
                (K : ExtIdx n (u + (m.1 - l.1))),
                extWedge (extCast hu α) (P.1 l m) K =
                  extWedge α (P.1 l m) ⟨K.1, by rw [K.2, hu]⟩ := by rintro _ rfl _ _; rfl
            exact hc (l.1 - i.1) (by change i.1 ≤ j.1 ∧ j.1 ≤ l.1 at hj; omega) _ _
          · rw [dif_neg hj, extWedge_zero_left]; dsimp only [term]
            rw [dif_neg fun hc => hj ⟨hc.1, hc.2.1⟩]; rfl
        · rw [dif_neg hl]; symm; refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [term]; exact dif_neg fun hc => hl ⟨le_trans hc.1 hc.2.1, hc.2.2⟩
      have hR : (∑ j : Fin n, (if hj : i ≤ j ∧ j ≤ m then
          extCast (show (j.1 - i.1) + (m.1 - j.1) = m.1 - i.1 by
              have h1 : i.1 ≤ j.1 := hj.1; have h2 : j.1 ≤ m.1 := hj.2; omega)
            (extWedge (M.1 i j) ((if j ≤ m then ∑ l : Fin n, if hl : j ≤ l ∧ l ≤ m then
              extCast (by change j.1 ≤ l.1 ∧ l.1 ≤ m.1 at hl; omega)
                (extWedge (N.1 j l) (P.1 l m)) else 0 else 0) : ExtVec k n (m.1 - j.1)))
          else 0) L) = ∑ j : Fin n, ∑ l : Fin n, term j l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : i ≤ j ∧ j ≤ m
        · rw [dif_pos hj, if_pos hj.2]
          have hsum : ∀ {a b : ℕ} (α : ExtVec k n a) (F : Fin n → ExtVec k n b) (K : ExtIdx n (a + b)),
              extWedge α (∑ l : Fin n, F l) K = ∑ l : Fin n, extWedge α (F l) K := fun α F K => by
            dsimp [extWedge]; simp only [Finset.sum_apply, Finset.mul_sum]
            symm
            refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
              Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_))
            split_ifs <;> simp
          dsimp only [extCast]; rw [hsum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : j ≤ l ∧ l ≤ m
          · rw [dif_pos hl]; dsimp only [term]; rw [dif_pos ⟨hj.1, hl.1, hl.2⟩]
            have hc : ∀ (u : ℕ) (hu : (l.1 - j.1) + (m.1 - l.1) = u)
                (β : ExtVec k n ((l.1 - j.1) + (m.1 - l.1)))
                (K : ExtIdx n ((j.1 - i.1) + u)),
                extWedge (M.1 i j) (extCast hu β) K =
                  extWedge (M.1 i j) β ⟨K.1, by rw [K.2, hu]⟩ := by rintro _ rfl _ _; rfl
            rw [hc (m.1 - j.1) (by change j.1 ≤ l.1 ∧ l.1 ≤ m.1 at hl; omega),
              extWedge_assoc]; rfl
          · rw [dif_neg hl, extWedge_zero_right]; dsimp only [term]
            rw [dif_neg fun hc => hl ⟨hc.2.1, hc.2.2⟩]; rfl
        · rw [dif_neg hj]; symm; refine Finset.sum_eq_zero fun l _ => ?_
          dsimp only [term]; exact dif_neg fun hc => hj ⟨hc.1, le_trans hc.2.1 hc.2.2⟩
      exact hL.trans hR.symm
    · rw [if_neg him, if_neg him]

private instance instAlgebraTriExt (k : Type u) [Field k] (n : ℕ) : Algebra k (TriExt k n) :=
  letI : Module k (TriExt k n) :=
    { smul := fun c M => ⟨fun i j => c • M.1 i j, fun i j h => by simp [M.2 i j h]⟩
      one_smul := fun _ => Subtype.ext <| funext fun _ => funext fun _ => one_smul k _
      mul_smul := fun _ _ _ => Subtype.ext <| funext fun _ => funext fun _ => mul_smul _ _ _
      smul_zero := fun _ => Subtype.ext <| funext fun _ => funext fun _ => smul_zero _
      smul_add := fun _ _ _ => Subtype.ext <| funext fun _ => funext fun _ => smul_add _ _ _
      add_smul := fun _ _ _ => Subtype.ext <| funext fun _ => funext fun _ => add_smul _ _ _
      zero_smul := fun _ => Subtype.ext <| funext fun _ => funext fun _ => zero_smul k _ }
  Algebra.ofModule
    (fun c M N => Subtype.ext <| funext fun i => funext fun l => by
      change (triExtMul ⟨fun a b => c • M.1 a b, _⟩ N).1 i l = c • (triExtMul M N).1 i l
      dsimp [triExtMul]; split_ifs
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        split_ifs
        · rw [extWedge_smul_left]; rfl
        · simp
      · simp)
    (fun c M N => Subtype.ext <| funext fun i => funext fun l => by
      change (triExtMul M ⟨fun a b => c • N.1 a b, _⟩).1 i l = c • (triExtMul M N).1 i l
      dsimp [triExtMul]; split_ifs
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        split_ifs
        · rw [extWedge_smul_right]; rfl
        · simp
      · simp)

private instance instModuleTriExt (k : Type u) [Field k] (n : ℕ) : Module k (TriExt k n) :=
  (instAlgebraTriExt k n).toModule

private lemma triExt_smul_val {k : Type u} [Field k] {n : ℕ} (c : k) (M : TriExt k n)
    (i j : Fin n) : (c • M).1 i j = c • M.1 i j := rfl

private lemma triExt_finrank (k : Type u) [Field k] (n : ℕ) :
    Module.Finite k (TriExt k n) ∧
    Module.finrank k (TriExt k n) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then n.choose (j.1 - i.1) else 0 := by
  let P := { p : Fin n × Fin n // p.1 ≤ p.2 }
  let e : TriExt k n ≃ₗ[k] (∀ p : P, ExtVec k n (p.1.2.1 - p.1.1.1)) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      invFun := fun f => ⟨fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else 0,
        fun i j h => dif_neg h⟩
      left_inv := fun M => Subtype.ext <| funext fun i => funext fun j => by
        by_cases h : i ≤ j
        · exact dif_pos h
        · exact (dif_neg h).trans (M.2 i j h).symm
      right_inv := fun f => funext fun ⟨⟨i, j⟩, h⟩ => dif_pos h
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi, card_extIdx]

  have hcs : (∑ p : P, n.choose (p.1.2.1 - p.1.1.1)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2), n.choose (p.2.1 - p.1.1) :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2))
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun p => n.choose (p.2.1 - p.1.1))).symm
  rw [hcs, Finset.sum_filter, Fintype.sum_prod_type]

/-- `k`-algebra isomorphism `TriExt k n ≃ₐ[k] Module.End A_nᵐᵒᵖ (TiltingCarrier k n (gStd n))`. -/
private def triExtEquivEnd (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    TriExt k n ≃ₐ[k]
      Module.End (BeilinsonAlgebra k n)ᵐᵒᵖ (TiltingCarrier k n (gStd n)) := by
  let A := BeilinsonAlgebra k n
  let Ctot := ∀ i : Fin n, CokerCarrier k n hn i
  let _ : AddCommGroup Ctot := Pi.addCommGroup
  let _ : Module Aᵐᵒᵖ Ctot := Pi.module _ _ _
  let _ : Module k Ctot := Pi.module _ _ _
  let _ : IsScalarTower k Aᵐᵒᵖ Ctot := Pi.isScalarTower
  let _ : Ring (Module.End Aᵐᵒᵖ Ctot) := Module.End.instRing
  let _ : Algebra k (Module.End Aᵐᵒᵖ Ctot) := Module.End.instAlgebra k Aᵐᵒᵖ Ctot
  let toEndC : TriExt k n →ₐ[k] Module.End Aᵐᵒᵖ Ctot :=
    { toFun := fun M =>
        { toFun := fun u i => ∑ j : Fin n,
            if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))) (u j) else 0
          map_add' := fun u v => funext fun i => by
            let t : Ctot → Fin n → CokerCarrier k n hn i := fun w j =>
              if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (w j) else 0
            refine (Finset.sum_congr rfl (f := t (u + v)) (g := fun j => t u j + t v j)
              fun j _ => ?_).trans Finset.sum_add_distrib
            by_cases h : i ≤ j
            · change (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom ((u + v) j)
                else 0) = (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
                else 0) + (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (v j)
                else 0)
              rw [dif_pos h, dif_pos h, dif_pos h]
              exact map_add (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j) (v j)
            · change (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom ((u + v) j)
                else 0) = (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
                else 0) + (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (v j)
                else 0)
              rw [dif_neg h, dif_neg h, dif_neg h]; exact (add_zero _).symm
          map_smul' := fun a u => funext fun i => by
            let t : Ctot → Fin n → CokerCarrier k n hn i := fun w j =>
              if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (w j) else 0
            refine (Finset.sum_congr rfl (f := t (a • u)) (g := fun j => a • t u j)
              fun j _ => ?_).trans Finset.smul_sum.symm
            by_cases h : i ≤ j
            · change (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom ((a • u) j)
                else 0) = a • (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
                else 0)
              rw [dif_pos h, dif_pos h]
              exact (rwedgeHom k hn h (extRev (M.1 i j))).hom.map_smul a (u j)
            · change (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom ((a • u) j)
                else 0) = a • (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
                else 0)
              rw [dif_neg h, dif_neg h]
              exact (@smul_zero Aᵐᵒᵖ (CokerCarrier k n hn i) _ _ a).symm }
      map_one' := LinearMap.ext fun u => funext fun i => by
        change (∑ j : Fin n, if h : i ≤ j then
          (rwedgeHom k hn h (extRev ((triExtOne k n).1 i j))).hom (u j) else 0) = u i
        rw [Finset.sum_eq_single i]
        · rw [dif_pos le_rfl]; dsimp only [triExtOne]; rw [dif_pos rfl]
          have h1 : ∀ (d : ℕ) (hd : d = 0),
              extRev (extCast hd.symm (extUnit k n)) = extCast hd.symm (extUnit k n) := by
            rintro _ rfl; exact extRev_unit k n
          rw [h1 (i.1 - i.1) (Nat.sub_self i.1), rwedgeHom_id]; rfl
        · intro j _ hji
          by_cases hij : i ≤ j
          · rw [dif_pos hij]; dsimp only [triExtOne]
            rw [dif_neg hji.symm, extRev_zero, rwedgeHom_zero]; rfl
          · rw [dif_neg hij]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_mul' := fun M N => LinearMap.ext fun u => funext fun i => by
        simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hR : (∑ j : Fin n, if hij : i ≤ j then
            rwedgeHom k hn hij (extRev (M.1 i j))
              (∑ l : Fin n, if hjl : j ≤ l then
                rwedgeHom k hn hjl (extRev (N.1 j l)) (u l) else 0) else 0) =
            ∑ l : Fin n, if hil : i ≤ l then
              (∑ j : Fin n, if h : i ≤ j ∧ j ≤ l then
                rwedgeHom k hn hil
                  (extCast (by change i.1 ≤ j.1 ∧ j.1 ≤ l.1 at h; omega)
                    (extRev (extWedge (M.1 i j) (N.1 j l))))
              else 0) (u l)
            else 0 := by
          simp_rw [map_sum]
          have hswap : (∑ j : Fin n, if hij : i ≤ j then ∑ l : Fin n,
              rwedgeHom k hn hij (extRev (M.1 i j))
                (if hjl : j ≤ l then rwedgeHom k hn hjl (extRev (N.1 j l)) (u l) else 0) else 0) =
              ∑ l : Fin n, ∑ j : Fin n, if h : i ≤ j ∧ j ≤ l then
                (rwedgeHom k hn h.2 (extRev (N.1 j l)) ≫
                  rwedgeHom k hn h.1 (extRev (M.1 i j))) (u l)
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i ≤ j
            · rw [dif_pos hij]; refine Finset.sum_congr rfl fun l _ => ?_
              by_cases hjl : j ≤ l
              · rw [dif_pos hjl, dif_pos ⟨hij, hjl⟩]; rfl
              · rw [dif_neg hjl, dif_neg (fun hc => hjl hc.2), map_zero]
            · rw [dif_neg hij]; symm; refine Finset.sum_eq_zero fun l _ =>
                dif_neg fun hc => hij hc.1
          rw [hswap]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hil : i ≤ l
          · rw [dif_pos hil]
            have hhs : ((∑ j : Fin n, if h : i ≤ j ∧ j ≤ l then
                rwedgeHom k hn hil
                  (extCast (by have : i.1 ≤ j.1 := h.1; have : j.1 ≤ l.1 := h.2; omega)
                    (extRev (extWedge (M.1 i j) (N.1 j l))))
                else 0).hom (u l)) =
                ∑ j : Fin n, (if h : i ≤ j ∧ j ≤ l then
                  rwedgeHom k hn hil
                    (extCast (by have : i.1 ≤ j.1 := h.1; have : j.1 ≤ l.1 := h.2; omega)
                      (extRev (extWedge (M.1 i j) (N.1 j l))))
                  else 0).hom (u l) := by
              rw [ModuleCat.hom_sum]; exact LinearMap.sum_apply _ _ _
            rw [hhs]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i ≤ j ∧ j ≤ l
            · rw [dif_pos h, dif_pos h, rwedgeHom_comp, extRev_wedge]
              congr 2
            · rw [dif_neg h, dif_neg h]; rfl
          · rw [dif_neg hil]; refine Finset.sum_eq_zero fun j _ =>
              dif_neg fun hc => hil (le_trans hc.1 hc.2)
        symm; refine hR.trans (Finset.sum_congr rfl fun l _ => ?_)
        by_cases hil : i ≤ l
        · rw [dif_pos hil]
          refine Eq.trans ?_ (dif_pos hil).symm
          change (∑ j : Fin n, if h : i ≤ j ∧ j ≤ l then
              rwedgeHom k hn hil
                (extCast (by have : i.1 ≤ j.1 := h.1; have : j.1 ≤ l.1 := h.2; omega)
                  (extRev (extWedge (M.1 i j) (N.1 j l))))
              else 0).hom (u l) =
            (rwedgeHom k hn hil (extRev ((triExtMul M N).1 i l))).hom (u l)
          dsimp [triExtMul]; rw [if_pos hil]
          have hlin : ∀ (F : Fin n → ExtVec k n (l.1 - i.1)),
              rwedgeHom k hn hil (extRev (∑ j : Fin n, F j)) =
                ∑ j : Fin n, rwedgeHom k hn hil (extRev (F j)) := fun F => by
            classical
            have hgen : ∀ s : Finset (Fin n),
                rwedgeHom k hn hil (extRev (∑ j ∈ s, F j)) =
                  ∑ j ∈ s, rwedgeHom k hn hil (extRev (F j)) := fun s => by
              refine Finset.induction_on s ?_ fun a s has ih => ?_
              · rw [Finset.sum_empty, Finset.sum_empty, extRev_zero, rwedgeHom_zero]
              · rw [Finset.sum_insert has, Finset.sum_insert has, extRev_add,
                  rwedgeHom_add, ih]
            exact hgen Finset.univ
          rw [hlin]
          refine congrArg (fun g : cokerMod k n hn l ⟶ cokerMod k n hn i => g.hom (u l))
            (Finset.sum_congr rfl fun j _ => ?_)
          by_cases h : i ≤ j ∧ j ≤ l
          · rw [dif_pos h, dif_pos h]; congr 1
            have hrc : ∀ (u v : ℕ) (hu : u = v) (α : ExtVec k n u),
                extRev (extCast hu α) = extCast hu (extRev α) := by rintro _ _ rfl _; rfl
            exact (hrc _ _ _ _).symm
          · rw [dif_neg h, dif_neg h, extRev_zero, rwedgeHom_zero]
        · rw [dif_neg hil]; symm; exact dif_neg hil
      map_zero' := LinearMap.ext fun u => funext fun i => by
        change (∑ j : Fin n, if h : i ≤ j then
          (rwedgeHom k hn h (extRev ((0 : TriExt k n).1 i j))).hom (u j) else 0) = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i ≤ j
        · rw [dif_pos h]
          have h0 : ((0 : TriExt k n).1 i j) = 0 := rfl
          rw [h0, extRev_zero, rwedgeHom_zero]; rfl
        · exact dif_neg h
      map_add' := fun M N => LinearMap.ext fun u => funext fun i => by
        let f : TriExt k n → Fin n → CokerCarrier k n hn i := fun P j =>
          if h : i ≤ j then (rwedgeHom k hn h (extRev (P.1 i j))).hom (u j) else 0
        change (∑ j : Fin n, f (M + N) j) = (∑ j : Fin n, f M j) + (∑ j : Fin n, f N j)
        refine (Finset.sum_congr rfl fun j _ => ?_).trans Finset.sum_add_distrib
        by_cases h : i ≤ j
        · change (if h : i ≤ j then (rwedgeHom k hn h (extRev ((M + N).1 i j))).hom (u j)
            else 0) = (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
            else 0) + (if h : i ≤ j then (rwedgeHom k hn h (extRev (N.1 i j))).hom (u j)
            else 0)
          rw [dif_pos h, dif_pos h, dif_pos h]
          have ha : (M + N).1 i j = M.1 i j + N.1 i j := rfl
          rw [ha, extRev_add, rwedgeHom_add]; rfl
        · change (if h : i ≤ j then (rwedgeHom k hn h (extRev ((M + N).1 i j))).hom (u j)
            else 0) = (if h : i ≤ j then (rwedgeHom k hn h (extRev (M.1 i j))).hom (u j)
            else 0) + (if h : i ≤ j then (rwedgeHom k hn h (extRev (N.1 i j))).hom (u j)
            else 0)
          rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      commutes' := fun c => LinearMap.ext fun u => funext fun i => by
        change (∑ j : Fin n, if h : i ≤ j then
          (rwedgeHom k hn h (extRev ((algebraMap k (TriExt k n) c).1 i j))).hom (u j) else 0) =
          c • u i
        have halg : ∀ j, (algebraMap k (TriExt k n) c).1 i j = c • (triExtOne k n).1 i j :=
          fun _ => rfl
        rw [Finset.sum_eq_single i]
        · rw [dif_pos le_rfl, halg i, extRev_smul, rwedgeHom_smul]
          have h1 : rwedgeHom k hn (le_refl i) (extRev ((triExtOne k n).1 i i)) = 𝟙 _ := by
            have h1i : (triExtOne k n).1 i i =
                extCast (Nat.sub_self i.1).symm (extUnit k n) := dif_pos rfl
            rw [h1i]
            have hc : ∀ (d : ℕ) (hd : d = 0),
                extRev (extCast hd.symm (extUnit k n)) = extCast hd.symm (extUnit k n) := by
              rintro _ rfl; exact extRev_unit k n
            rw [hc (i.1 - i.1) (Nat.sub_self i.1), rwedgeHom_id]
          rw [h1]; exact algebraMap_smul Aᵐᵒᵖ c (u i)
        · intro j _ hji
          by_cases h : i ≤ j
          · rw [dif_pos h, halg j]
            have h0i : (triExtOne k n).1 i j = 0 := dif_neg hji.symm
            rw [h0i, smul_zero, extRev_zero, rwedgeHom_zero]; rfl
          · exact dif_neg h
        · intro h; exact absurd (Finset.mem_univ i) h }
  have hinj : Function.Injective toEndC := by
    intro M₁ M₂ h12
    rw [← sub_eq_zero]
    have hM : toEndC (M₁ - M₂) = 0 := sub_eq_zero.mpr h12 |> fun h => (map_sub toEndC M₁ M₂).trans h
    set M := M₁ - M₂
    apply Subtype.ext; funext i j
    by_cases hij : i ≤ j
    · have hrw : rwedgeHom k hn hij (extRev (M.1 i j)) = 0 := by
        refine ModuleCat.hom_ext <| LinearMap.ext fun (x : CokerCarrier k n hn j) => ?_
        let sx : Ctot := @Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j x
        have h1 : (∑ j' : Fin n,
            if h : i ≤ j' then (rwedgeHom k hn h (extRev (M.1 i j'))).hom (sx j') else 0) = 0 :=
          congrFun (LinearMap.congr_fun hM sx) i
        rw [Finset.sum_eq_single j] at h1
        · rw [dif_pos hij] at h1
          have hsj : sx j = x := Pi.single_eq_same j x
          rwa [hsj] at h1
        · intro j' _ hj'
          by_cases h' : i ≤ j'
          · rw [dif_pos h']
            have hsj : sx j' = 0 := Pi.single_eq_of_ne hj' x
            rw [hsj]; exact map_zero _
          · exact dif_neg h'
        · intro hc; exact absurd (Finset.mem_univ j) hc
      have hrev := rwedgeHom_injective k hn hij hrw
      rw [← extRev_involutive (M.1 i j), hrev, extRev_zero]; rfl
    · exact M.2 i j hij
  -- Compare k-dimensions to deduce surjectivity of toEndC
  let endDecomp : Module.End Aᵐᵒᵖ Ctot ≃ₗ[k]
      (∀ i j : Fin n, cokerMod k n hn j ⟶ cokerMod k n hn i) :=
    { toFun := fun F i j => ModuleCat.ofHom
        { toFun := fun (x : CokerCarrier k n hn j) =>
            F (@Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j x) i
          map_add' := fun x y => by
            have hs : (@Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j (x + y)) =
                Pi.single j x + Pi.single j y := Pi.single_add j x y
            rw [hs, map_add]; rfl
          map_smul' := fun a x => by
            have hs : (@Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j (a • x)) =
                a • Pi.single j x := Pi.single_smul j a x
            rw [hs, map_smul]; rfl }
      invFun := fun G =>
        { toFun := fun u i => ∑ j : Fin n, (G i j).hom (u j)
          map_add' := fun u v => funext fun i =>
            (Finset.sum_congr rfl fun j _ => map_add (G i j).hom (u j) (v j)).trans
              Finset.sum_add_distrib
          map_smul' := fun a u => funext fun i =>
            (Finset.sum_congr rfl fun j _ => (G i j).hom.map_smul a (u j)).trans
              Finset.smul_sum.symm }
      left_inv := fun F => LinearMap.ext fun u => funext fun i => by
        have hu : u = ∑ j : Fin n,
            @Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j (u j) :=
          funext fun j => by
            rw [Finset.sum_apply, Finset.sum_eq_single j, Pi.single_eq_same]
            · intro l _ hl; exact Pi.single_eq_of_ne' hl _
            · intro hc; exact absurd (Finset.mem_univ j) hc
        change (∑ j : Fin n, F (Pi.single j (u j)) i) = F u i
        conv_rhs => rw [hu]
        rw [map_sum, Finset.sum_apply]
      right_inv := fun G => funext fun i => funext fun j => ModuleCat.hom_ext <|
        LinearMap.ext fun (x : CokerCarrier k n hn j) => by
          let sx : ∀ l : Fin n, CokerCarrier k n hn l := Pi.single j x
          change (∑ j' : Fin n, (G i j').hom (sx j')) = (G i j).hom x
          rw [Finset.sum_eq_single j]
          · dsimp only [sx]; rw [Pi.single_eq_same]
          · intro j' _ hj'; dsimp only [sx]; rw [Pi.single_eq_of_ne hj']; exact map_zero (G i j').hom
          · intro hc; exact absurd (Finset.mem_univ j) hc
      map_add' := fun _ _ => rfl
      map_smul' := fun c F => funext fun i => funext fun j =>
        ModuleCat.hom_ext <| LinearMap.ext fun (x : CokerCarrier k n hn j) => by
          let y : CokerCarrier k n hn i :=
            F (@Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j x) i
          have hL : (c • F) (@Pi.single (Fin n) (fun l => CokerCarrier k n hn l) _ _ j x) i =
              c • y := rfl
          exact hL.trans (algebraMap_smul Aᵐᵒᵖ c y).symm }
  have hfinBlock : ∀ i j : Fin n, Module.Finite k (cokerMod k n hn j ⟶ cokerMod k n hn i) :=
    fun i j => (coker_hom_finrank_le k hn j i).1
  have hfinEnd : Module.Finite k (Module.End Aᵐᵒᵖ Ctot) :=
    Module.Finite.equiv endDecomp.symm
  obtain ⟨hfinTri, hrkTri⟩ := triExt_finrank k n
  haveI := hfinTri
  have hrkEnd_le : Module.finrank k (Module.End Aᵐᵒᵖ Ctot) ≤ Module.finrank k (TriExt k n) := by
    rw [LinearEquiv.finrank_eq endDecomp, Module.finrank_pi_fintype, hrkTri]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_le_sum fun j _ => (coker_hom_finrank_le k hn j i).2
  have hrk_eq : Module.finrank k (TriExt k n) = Module.finrank k (Module.End Aᵐᵒᵖ Ctot) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := toEndC.toLinearMap) hinj)
      hrkEnd_le
  have hsurj : Function.Surjective toEndC :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := toEndC.toLinearMap)
      hrk_eq).mp hinj
  let algC : TriExt k n ≃ₐ[k] Module.End Aᵐᵒᵖ Ctot :=
    AlgEquiv.ofBijective toEndC ⟨hinj, hsurj⟩
  -- Conjugate Module.End Aᵐᵒᵖ Ctot with TiltingCarrier k n (gStd n) via dualEquivCoker
  let eW : TiltingCarrier k n (gStd n) ≃ₗ[Aᵐᵒᵖ] Ctot :=
    { toFun := fun u i => dualEquivCoker k n hn i (u i)
      invFun := fun v i => (dualEquivCoker k n hn i).symm (v i)
      left_inv := fun u => funext fun i => (dualEquivCoker k n hn i).symm_apply_apply (u i)
      right_inv := fun v => funext fun i => (dualEquivCoker k n hn i).apply_symm_apply (v i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun r x => funext fun i => (dualEquivCoker k n hn i).map_smul r (x i) }
  let conj : Module.End Aᵐᵒᵖ Ctot ≃ₐ[k] Module.End Aᵐᵒᵖ (TiltingCarrier k n (gStd n)) :=
    { toFun := fun F => (eW.symm.toLinearMap.comp F).comp eW.toLinearMap
      invFun := fun G => (eW.toLinearMap.comp G).comp eW.symm.toLinearMap
      left_inv := fun F => LinearMap.ext fun v => by simp
      right_inv := fun G => LinearMap.ext fun u => by simp
      map_mul' := fun F₁ F₂ => LinearMap.ext fun u => by simp
      map_add' := fun F₁ F₂ => LinearMap.ext fun u => by simp
      commutes' := fun c => LinearMap.ext fun u => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.algebraMap_end_apply,
          ← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c, map_smul, LinearEquiv.symm_apply_apply] }
  exact algC.trans conj

/-! #### 4D. Yoneda algebra `⨁ d, Ext_{A_n}^d(S, S)` is isomorphic to `TriExt k n` -/

private def simpleCocycle (k : Type u) [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (h : i.1 + d = j.1) (ω : ExtVec k n d) :
    (koszulRes k n i).complex.X d ⟶ simpleMod k n j :=
  have hd : i.1 + d < n := h ▸ j.2
  have hfin : (⟨i.1 + d, hd⟩ : Fin n) = j := Fin.ext h
  eqToHom (koszulLX_eq k n i d hd) ≫
    ∑ I : ExtIdx n d,
      piProj (fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, hd⟩) I ≫
      eqToHom (congrArg (projLMod k n) hfin) ≫
      (ω I • projLAug k n j)

private lemma simpleCocycle_d {k : Type u} [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (h : i.1 + d = j.1) (ω : ExtVec k n d) :
    (koszulRes k n i).complex.d (d + 1) d ≫ simpleCocycle k i j d h ω = 0 := by
  have hd : (koszulRes k n i).complex.d (d + 1) d = koszulLd k n i d := ChainComplex.of_d _ _ _
  rw [hd]; dsimp [koszulLd, simpleCocycle]
  by_cases h1 : i.1 + (d + 1) < n
  · rw [dif_pos h1]
    refine hom_zero_of_epi (eqToHom (koszulLX_eq k n i (d + 1) h1).symm) ?_
    have hmid := eqToHom_sandwich (koszulLX_eq k n i (d + 1) h1)
      (koszulLX_eq k n i (d + 1) h1) (koszulDelL k n i d h1)
      (koszulLX_eq k n i d (h ▸ j.2)) (koszulLX_eq k n i d (h ▸ j.2))
    have hsimp : eqToHom (koszulLX_eq k n i (d + 1) h1).symm ≫
        ((eqToHom (koszulLX_eq k n i (d + 1) h1) ≫ koszulDelL k n i d h1 ≫
          eqToHom (koszulLX_eq k n i d (h ▸ j.2)).symm) ≫
        (eqToHom (koszulLX_eq k n i d (h ▸ j.2)) ≫
          ∑ I : ExtIdx n d,
            piProj (fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, h ▸ j.2⟩) I ≫
            eqToHom (congrArg (projLMod k n) (Fin.ext h)) ≫
            (ω I • projLAug k n j))) =
        koszulDelL k n i d h1 ≫
          ∑ I : ExtIdx n d,
            piProj (fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, h ▸ j.2⟩) I ≫
            eqToHom (congrArg (projLMod k n) (Fin.ext h)) ≫
            (ω I • projLAug k n j) := by
      have h1' := congrArg (· ≫ ∑ I : ExtIdx n d,
        piProj (fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, h ▸ j.2⟩) I ≫
        eqToHom (congrArg (projLMod k n) (Fin.ext h)) ≫
        (ω I • projLAug k n j)) hmid
      simpa only [Category.assoc] using h1'
    refine hsimp.trans ?_
    rw [Preadditive.comp_sum]
    refine ModuleCat.hom_ext <| LinearMap.ext fun f => ?_
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    refine congrArg SimpleCarrier.mk ?_
    have hzero : ∀ I : ExtIdx n d,
        (eqToHom (by rw [show (⟨i.1 + d, h ▸ j.2⟩ : Fin n) = j from Fin.ext h] :
          projLMod k n ⟨i.1 + d, h ▸ j.2⟩ = projLMod k n j)
          (koszulDelL k n i d h1 f I)).1 j = 0 := fun I => by
      have hv : (koszulDelL k n i d h1 f I).1 j = 0 := by
        change koszulDel k n d (fun K => (f K).1 j) I = 0
        rw [show (fun K => (f K).1 j) = 0 from
          funext fun K => ((f K).2 j).2 (show ¬ i.1 + (d + 1) ≤ j.1 by omega), map_zero]; rfl
      have heq1 : ∀ {p : Fin n} (hp : p = j) (u : ProjL k n p),
          ((eqToHom (congrArg (projLMod k n) hp)).hom u).1 j = u.1 j := by
        rintro _ rfl _; rfl
      exact (heq1 (Fin.ext h) _).trans hv
    have hsum0 : ∀ I : ExtIdx n d,
        (((ω I • projLAug k n j).hom
          ((eqToHom (congrArg (projLMod k n) (Fin.ext h : (⟨i.1 + d, h ▸ j.2⟩ : Fin n) = j))).hom
            ((koszulDelL k n i d h1).hom f I)))).val = 0 := fun I => by
      change vertexAug k n j (algebraMap k _ (ω I)) * MvPolynomial.constantCoeff _ = 0
      rw [hzero I, map_zero, mul_zero]
    have hval_sum : ∀ (s : Finset (ExtIdx n d)) (g : ExtIdx n d → SimpleCarrier k n j),
        (∑ I ∈ s, g I).val = ∑ I ∈ s, (g I).val := fun s g =>
      Finset.induction_on s rfl fun a s has ih => by rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg (_ + ·) ih
    exact (hval_sum Finset.univ _).trans (Finset.sum_eq_zero fun I _ => hsum0 I)
  · rw [dif_neg h1]; exact zero_comp

private def simpleExtEquiv (k : Type u) [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (h : i.1 + d = j.1) :
    ExtVec k n d ≃+ Ext.{u} (simpleMod k n i) (simpleMod k n j) d := by
  let mkE : ExtVec k n d →+ Ext.{u} (simpleMod k n i) (simpleMod k n j) d :=
    { toFun := fun ω =>
        (koszulRes k n i).extMk (simpleCocycle k i j d h ω) (d + 1) rfl (simpleCocycle_d i j d h ω)
      map_zero' := by
        have h0 : simpleCocycle k i j d h 0 = 0 := by simp [simpleCocycle]
        simp [h0]
      map_add' := fun ω₁ ω₂ => by
        have hadd : simpleCocycle k i j d h (ω₁ + ω₂) =
            simpleCocycle k i j d h ω₁ + simpleCocycle k i j d h ω₂ := by
          dsimp [simpleCocycle]; simp [add_smul, Finset.sum_add_distrib, Preadditive.comp_add]
        refine Eq.trans ?_ (((koszulRes k n i).add_extMk (simpleCocycle k i j d h ω₁)
          (simpleCocycle k i j d h ω₂) (d + 1) rfl
          (simpleCocycle_d i j d h ω₁) (simpleCocycle_d i j d h ω₂)).symm)
        congr 1 }
  refine AddEquiv.ofBijective mkE ⟨?_, ?_⟩
  · intro ω₁ ω₂ heq
    rw [← sub_eq_zero]
    have h0 : mkE (ω₁ - ω₂) = 0 := by rw [map_sub, heq, sub_self]
    set ω := ω₁ - ω₂
    have hcoc : simpleCocycle k i j d h ω = 0 := by
      cases d with
      | zero => exact extMk_zero_eq_zero (koszulRes k n i) _ (simpleCocycle_d i j 0 h ω) h0
      | succ d' =>
          obtain ⟨ψ, hψ⟩ := ((koszulRes k n i).extMk_eq_zero_iff
            (simpleCocycle k i j (d' + 1) h ω) (d' + 2) rfl
            (simpleCocycle_d i j (d' + 1) h ω) d' rfl).mp h0
          have hd' : i.1 + d' < n := by have := j.2; omega
          let F := fun _ : ExtIdx n d' => ProjL k n ⟨i.1 + d', hd'⟩
          have hψ0 : ψ = 0 := by
            have hcomp : ∀ J, piIncl F J ≫ eqToHom (koszulLX_eq k n i d' hd').symm ≫ ψ = 0 := fun _ =>
              projL_to_simple_eq_zero (fun hc => by
                have hcv : i.1 + d' = j.1 := congrArg Fin.val hc; omega) _
            have hsum : (∑ J, piProj F J ≫ piIncl F J) ≫
                (eqToHom (koszulLX_eq k n i d' hd').symm ≫ ψ) = 0 := by
              rw [Preadditive.sum_comp]
              exact Finset.sum_eq_zero fun J _ => by rw [Category.assoc, hcomp J, comp_zero]
            rw [sum_piProj_comp_piIncl, Category.id_comp] at hsum
            exact hom_zero_of_epi (eqToHom (koszulLX_eq k n i d' hd').symm) hsum
          rw [← hψ, hψ0, comp_zero]
    funext I
    have hd : i.1 + d < n := h ▸ j.2
    have hfin : (⟨i.1 + d, hd⟩ : Fin n) = j := Fin.ext h
    let F := fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, hd⟩
    have hred : piIncl F I ≫ eqToHom (koszulLX_eq k n i d hd).symm ≫
        simpleCocycle k i j d h ω =
        eqToHom (congrArg (projLMod k n) hfin) ≫ (ω I • projLAug k n j) :=
      (eqToHom_cancel_mid (piIncl F I) (koszulLX_eq k n i d hd)
        (∑ K : ExtIdx n d, piProj F K ≫ eqToHom (congrArg (projLMod k n) hfin) ≫
          (ω K • projLAug k n j))).trans
        (comp_piIncl_piProj_single F
          (fun K => eqToHom (congrArg (projLMod k n) hfin) ≫ (ω K • projLAug k n j)) I)
    have hI : (((eqToHom (congrArg (projLMod k n) hfin) ≫ (ω I • projLAug k n j)).hom
        (genL k n ⟨i.1 + d, hd⟩))).val = 0 := by
      have h1 := congrArg (fun f => (f.hom (genL k n ⟨i.1 + d, hd⟩)).val) hred.symm
      rw [hcoc] at h1; exact h1
    have hgen : ∀ (p : Fin n) (hp : p = j),
        ((eqToHom (congrArg (projLMod k n) hp)).hom (genL k n p)).1 j = 1 := by
      rintro _ rfl; exact if_pos rfl
    have hev : (((eqToHom (congrArg (projLMod k n) hfin) ≫ (ω I • projLAug k n j)).hom
        (genL k n ⟨i.1 + d, hd⟩))).val = ω I := by
      change vertexAug k n j (algebraMap k _ (ω I)) * MvPolynomial.constantCoeff
        (((eqToHom (congrArg (projLMod k n) hfin)).hom (genL k n ⟨i.1 + d, hd⟩)).1 j) = ω I
      rw [(vertexAug k n j).commutes (ω I), hgen _ hfin, map_one, mul_one]; rfl
    exact hev.symm.trans hI
  · intro α
    obtain ⟨φ, _, rfl⟩ := (koszulRes k n i).extMk_surjective α (d + 1) rfl
    have hd : i.1 + d < n := h ▸ j.2
    have hfin : (⟨i.1 + d, hd⟩ : Fin n) = j := Fin.ext h
    let F := fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, hd⟩
    let ω : ExtVec k n d := fun I =>
      ((eqToHom (by rw [hfin] : projLMod k n j = projLMod k n ⟨i.1 + d, hd⟩) ≫
        piIncl F I ≫ eqToHom (koszulLX_eq k n i d hd).symm ≫ φ) (genL k n j)).val
    refine ⟨ω, ?_⟩
    dsimp [mkE]; congr 1
    have hcomp : ∀ I, piIncl F I ≫ eqToHom (koszulLX_eq k n i d hd).symm ≫ φ =
        eqToHom (congrArg (projLMod k n) hfin) ≫ (ω I • projLAug k n j) := fun I => by
      have h1 := projL_to_simple_eq j
        (eqToHom (congrArg (projLMod k n) hfin.symm) ≫
          piIncl F I ≫ eqToHom (koszulLX_eq k n i d hd).symm ≫ φ)
      exact (eqToHom_cancel_left (congrArg (projLMod k n) hfin) _).symm.trans
        (congrArg (eqToHom (congrArg (projLMod k n) hfin) ≫ ·) h1)
    exact (congrArg (eqToHom (koszulLX_eq k n i d hd) ≫ ·)
      (sum_piProj_piIncl_comp F (eqToHom (koszulLX_eq k n i d hd).symm ≫ φ) _
        fun I => (hcomp I).symm)).trans
      (eqToHom_cancel_left (koszulLX_eq k n i d hd) φ)

private lemma simpleExtEquiv_apply (k : Type u) [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (h : i.1 + d = j.1) (ω : ExtVec k n d) :
    simpleExtEquiv k i j d h ω =
      (koszulRes k n i).extMk (simpleCocycle k i j d h ω) (d + 1) rfl
        (simpleCocycle_d i j d h ω) := by
  unfold simpleExtEquiv; rfl

private lemma simpleExt_zero_of_ne (k : Type u) [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (hne : i.1 + d ≠ j.1) :
    Subsingleton (Ext.{u} (simpleMod k n i) (simpleMod k n j) d) := by
  refine Subsingleton.intro fun α β => ?_
  suffices ∀ γ : Ext.{u} (simpleMod k n i) (simpleMod k n j) d, γ = 0 by rw [this α, this β]
  intro γ
  obtain ⟨φ, _, rfl⟩ := (koszulRes k n i).extMk_surjective γ (d + 1) rfl
  have hφ0 : φ = 0 := by
    by_cases hd : i.1 + d < n
    · let F := fun _ : ExtIdx n d => ProjL k n ⟨i.1 + d, hd⟩
      have h1 : ∀ I, piIncl F I ≫ eqToHom (koszulLX_eq k n i d hd).symm ≫ φ = 0 := fun _ =>
        projL_to_simple_eq_zero (fun hc => hne (congrArg Fin.val hc)) _
      have hsum : (∑ I, piProj F I ≫ piIncl F I) ≫
          (eqToHom (koszulLX_eq k n i d hd).symm ≫ φ) = 0 := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun I _ => by rw [Category.assoc, h1 I, comp_zero]
      rw [sum_piProj_comp_piIncl, Category.id_comp] at hsum
      exact hom_zero_of_epi (eqToHom (koszulLX_eq k n i d hd).symm) hsum
    · have hz : IsZero ((koszulRes k n i).complex.X d) := by
        change IsZero (koszulLX k n i d); dsimp [koszulLX]; rw [dif_neg hd]
        exact ModuleCat.isZero_of_subsingleton _
      exact hz.eq_of_src φ 0
  subst hφ0; exact (koszulRes k n i).extMk_zero (d + 1) rfl

-- simpleExtEquiv_zero_id proved right after simpleExtEquiv_comp via idempotence in k

private lemma simpleExtEquiv_smul (k : Type u) [Field k] {n : ℕ} (i j : Fin n) (d : ℕ)
    (h : i.1 + d = j.1) (c : k) (ω : ExtVec k n d) :
    (Ext.mk₀ (c • 𝟙 (simpleMod k n i))).comp (simpleExtEquiv k i j d h ω) (zero_add d) =
      simpleExtEquiv k i j d h (c • ω) := by
  let R := koszulRes k n i
  let smL : ∀ M : ModuleCat.{u} (BeilinsonAlgebra k n), M ⟶ M := fun M =>
    ModuleCat.ofHom
      { toFun := fun x => algebraMap k (BeilinsonAlgebra k n) c • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun a x => by
          change algebraMap k _ c • (a • x) = a • (algebraMap k _ c • x)
          rw [smul_smul, Algebra.commutes, smul_smul] }
  have hsm_nat : ∀ {M N : ModuleCat.{u} (BeilinsonAlgebra k n)} (g : M ⟶ N),
      smL M ≫ g = g ≫ smL N := fun g =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => g.hom.map_smul _ x
  let φ : ProjectiveResolution.Hom R R (c • 𝟙 (simpleMod k n i)) :=
    { hom :=
        { f := fun r => smL (R.complex.X r)
          comm' := fun _ _ _ => hsm_nat _ }
      hom_f_zero_comp_π_f_zero := (hsm_nat (R.π.f 0)).trans
        (congrArg (R.π.f 0 ≫ ·) (ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl)) }
  rw [simpleExtEquiv_apply, simpleExtEquiv_apply,
    ProjectiveResolution.mk₀_comp_extMk _ (d + 1) rfl _ φ]; congr 1
  change smL (R.complex.X d) ≫ simpleCocycle k i j d h ω = simpleCocycle k i j d h (c • ω)
  rw [hsm_nat]
  dsimp only [simpleCocycle]
  rw [Category.assoc, Preadditive.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Category.assoc, Category.assoc]
  congr 2
  refine ModuleCat.hom_ext <| LinearMap.ext fun v => congrArg SimpleCarrier.mk ?_
  have hsm_app : ∀ (r : k), ((r • projLAug k n j).hom v).val =
      r * MvPolynomial.constantCoeff (v.1 j) := fun r => by
    change vertexAug k n j (algebraMap k _ r) * MvPolynomial.constantCoeff (v.1 j) = _
    rw [(vertexAug k n j).commutes r]; rfl
  change vertexAug k n j (algebraMap k _ c) * ((ω I • projLAug k n j).hom v).val =
    (((c * ω I) • projLAug k n j).hom v).val
  rw [hsm_app, hsm_app, (vertexAug k n j).commutes c]; exact (mul_assoc c (ω I) _).symm

/-- Yoneda product `Ext.comp` on simple modules equals exterior multiplication `extWedge`. -/
private lemma simpleExtEquiv_comp (k : Type u) [Field k] {n : ℕ} (i j l : Fin n) (a b : ℕ)
    (h₁ : i.1 + a = j.1) (h₂ : j.1 + b = l.1) (α : ExtVec k n a) (β : ExtVec k n b) :
    (simpleExtEquiv k i j a h₁ α).comp (simpleExtEquiv k j l b h₂ β) rfl =
      simpleExtEquiv k i l (a + b) (by omega) (extWedge α β) := by
  -- Reduce by linearity in α to basis elements α = extBasis k J
  have hdecomp : α = ∑ J : ExtIdx n a, α J • extBasis k J :=
    funext fun J => by simp [extBasis]
  rw [hdecomp]
  have hmap_sum : ∀ {d : ℕ} {j' : Fin n} (hd : i.1 + d = j'.1) (F : ExtIdx n a → ExtVec k n d),
      simpleExtEquiv k i j' d hd (∑ J, F J) = ∑ J, simpleExtEquiv k i j' d hd (F J) :=
    fun _ _ => map_sum _ _ _
  have hwsum : extWedge (∑ J : ExtIdx n a, α J • extBasis k J) β =
      ∑ J : ExtIdx n a, α J • extWedge (extBasis k J) β := by
    funext L; simp only [extWedge, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    symm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun J' _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun K _ => ?_))
    split_ifs
    · exact Finset.sum_congr rfl fun J _ => by ring
    · simp
  rw [hmap_sum h₁, Ext.sum_comp, hwsum, hmap_sum (by omega)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← simpleExtEquiv_smul, ← simpleExtEquiv_smul,
    Ext.comp_assoc _ _ _ (zero_add a) rfl (by omega)]
  congr 1
  -- Construct explicit Koszul chain-map lift φ of simpleCocycle (extBasis k J)
  let R₁ := koszulRes k n i
  let R₂ := koszulRes k n j
  let liftCore : ∀ (t : ℕ) (ht : j.1 + t < n),
      ModuleCat.of (BeilinsonAlgebra k n)
        (ExtIdx n (t + a) → ProjL k n ⟨i.1 + (t + a), by omega⟩) ⟶
      ModuleCat.of (BeilinsonAlgebra k n)
        (ExtIdx n t → ProjL k n ⟨j.1 + t, ht⟩) := fun t ht =>
    have hfin : (⟨i.1 + (t + a), by omega⟩ : Fin n) = ⟨j.1 + t, ht⟩ := Fin.ext (by dsimp only; omega)
    ModuleCat.ofHom
      { toFun := fun v K =>
          if hJK : Disjoint J.1 K.1 then
            algebraMap k (BeilinsonAlgebra k n) (wsgn k J.1 K.1) •
              castProjL hfin (v ⟨J.1 ∪ K.1, by
                rw [Finset.card_union_of_disjoint hJK, J.2, K.2, add_comm]⟩)
          else 0
        map_add' := fun v₁ v₂ => funext fun K => by
          dsimp only [Pi.add_apply]
          split_ifs with hJK
          · rw [← smul_add, ← map_add]
          · exact (add_zero _).symm
        map_smul' := fun r v => funext fun K => by
          dsimp only [RingHom.id_apply, Pi.smul_apply]
          split_ifs with hJK
          · rw [map_smul, smul_smul, Algebra.commutes, smul_smul]
          · exact (smul_zero r).symm }
  let φ : ∀ t : ℕ, R₁.complex.X (t + a) ⟶ R₂.complex.X t := fun t =>
    if ht : j.1 + t < n then
      eqToHom (koszulLX_eq k n i (t + a) (by omega)) ≫
        liftCore t ht ≫ eqToHom (koszulLX_eq k n j t ht).symm
    else 0
  have hval_cast : ∀ {p q : Fin n} (hpq : p = q) (v : ProjL k n p) (s : Fin n),
      (hpq ▸ v : ProjL k n q).1 s = v.1 s := fun hpq _ _ => by cases hpq; rfl
  have hval_alg : ∀ {p : Fin n} (c : k) (v : ProjL k n p) (s : Fin n),
      ((algebraMap k (BeilinsonAlgebra k n) c) • v).1 s = c • v.1 s := fun c v s => by
    change (∑ r, (beilinsonEquiv k n (algebraMap k _ c)).1 s r * v.1 r) = c • v.1 s
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    change (∑ r, (c • (1 : Matrix (Fin n) (Fin n) (Poly k n))) s r * v.1 r) = c • v.1 s
    rw [Finset.sum_eq_single s]
    · simp [Algebra.smul_def]
    · intro r _ hrs; simp [Ne.symm hrs]
    · intro hc; exact absurd (Finset.mem_univ s) hc
  have hφ₀ : eqToHom (congrArg R₁.complex.X (zero_add a).symm) ≫ φ 0 ≫
      (ChainComplex.toSingle₀Equiv R₂.complex (simpleMod k n j) R₂.π).1 =
      simpleCocycle k i j a h₁ (extBasis k J) := by
    have hπ : (ChainComplex.toSingle₀Equiv R₂.complex (simpleMod k n j) R₂.π).1 =
        koszulLAug k n j := by
      change R₂.π.f 0 = koszulLAug k n j; rfl
    rw [hπ]
    have hj0 : j.1 + 0 < n := by simp [j.2]
    have hia : i.1 + (0 + a) < n := by omega
    have hia' : i.1 + a < n := h₁ ▸ j.2
    have hφ0eq : φ 0 = eqToHom (koszulLX_eq k n i (0 + a) hia) ≫
        liftCore 0 hj0 ≫ eqToHom (koszulLX_eq k n j 0 hj0).symm := dif_pos hj0
    rw [hφ0eq]; dsimp only [koszulLAug, simpleCocycle, extBasis]
    apply (cancel_epi (eqToHom (koszulLX_eq k n i a hia').symm)).mp
    have hmodEq : ∀ (u v : ℕ) (huv : u = v) (hu : i.1 + u < n) (hv : i.1 + v < n),
        ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u → ProjL k n ⟨i.1 + u, hu⟩) =
          ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n v → ProjL k n ⟨i.1 + v, hv⟩) := by
      rintro u _ rfl _ _; rfl
    have hc0 := hmodEq a (0 + a) (zero_add a).symm hia' hia
    have hL0 : eqToHom (koszulLX_eq k n i a hia').symm ≫
        eqToHom (congrArg R₁.complex.X (zero_add a).symm) ≫
        (eqToHom (koszulLX_eq k n i (0 + a) hia) ≫
          liftCore 0 hj0 ≫ eqToHom (koszulLX_eq k n j 0 hj0).symm) ≫
        (eqToHom (koszulLX_eq k n j 0 hj0) ≫
          piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨j.1 + 0, hj0⟩) ⟨∅, Finset.card_empty⟩ ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext (Nat.add_zero j.1))) ≫
          projLAug k n j) =
        eqToHom hc0 ≫ liftCore 0 hj0 ≫
          piProj (fun _ : ExtIdx n 0 => ProjL k n ⟨j.1 + 0, hj0⟩) ⟨∅, Finset.card_empty⟩ ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext (Nat.add_zero j.1))) ≫
          projLAug k n j := by
      have h3eq : ∀ {W X Y Z V : ModuleCat.{u} (BeilinsonAlgebra k n)}
          (e1 : X = W) (e2 : X = Y) (e3 : Y = Z) (e4 : W = Z) (g : Z ⟶ V),
          eqToHom e1.symm ≫ eqToHom e2 ≫ eqToHom e3 ≫ g = eqToHom e4 ≫ g := by
        rintro _ _ _ _ _ rfl rfl rfl _ _; simp
      simp only [Category.assoc]
      rw [eqToHom_trans_assoc (koszulLX_eq k n j 0 hj0).symm (koszulLX_eq k n j 0 hj0),
        eqToHom_refl, Category.id_comp]
      exact h3eq (koszulLX_eq k n i a hia') (congrArg R₁.complex.X (zero_add a).symm)
        (koszulLX_eq k n i (0 + a) hia) hc0 _
    have hR0 : eqToHom (koszulLX_eq k n i a hia').symm ≫
        eqToHom (koszulLX_eq k n i a hia') ≫
        (∑ K : ExtIdx n a,
          piProj (fun _ : ExtIdx n a => ProjL k n ⟨i.1 + a, hia'⟩) K ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext h₁)) ≫
          ((if K = J then (1 : k) else 0) • projLAug k n j)) =
        piProj (fun _ : ExtIdx n a => ProjL k n ⟨i.1 + a, hia'⟩) J ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext h₁)) ≫ projLAug k n j := by
      rw [eqToHom_cancel_left, Finset.sum_eq_single J]
      · rw [if_pos rfl, one_smul]
      · intro J' _ hJ'; rw [if_neg hJ', zero_smul, comp_zero, comp_zero]
      · intro hc; exact absurd (Finset.mem_univ J) hc
    refine hL0.trans (Eq.trans ?_ hR0.symm)
    refine ModuleCat.hom_ext <| LinearMap.ext fun v => congrArg SimpleCarrier.mk ?_
    change MvPolynomial.constantCoeff _ = MvPolynomial.constantCoeff _
    congr 1
    have heq1 : ∀ {p : Fin n} (hp : p = j) (u : ProjL k n p),
        ((eqToHom (congrArg (projLMod k n) hp)).hom u).1 j = u.1 j := by
      rintro _ rfl _; rfl
    refine (heq1 (Fin.ext (Nat.add_zero j.1)) _).trans (Eq.trans ?_ (heq1 (Fin.ext h₁) _).symm)
    let w : ExtIdx n (0 + a) → ProjL k n ⟨i.1 + (0 + a), hia⟩ := (eqToHom hc0).hom v
    change ((liftCore 0 hj0).hom w ⟨∅, Finset.card_empty⟩).1 j = (v J).1 j
    dsimp [liftCore]
    rw [dif_pos (Finset.disjoint_empty_right J.1), hval_alg, wsgn_empty_right, one_smul]; dsimp only [castProjL]
    have hJeq : (⟨J.1 ∪ ∅, by simp [J.2]⟩ : ExtIdx n (0 + a)) =
        ⟨J.1, J.2.trans (zero_add a).symm⟩ := Subtype.ext (Finset.union_empty J.1)
    rw [hJeq]
    have hwv : ∀ (u : ℕ) (hu : a = u) (hiu : i.1 + u < n)
        (hE : ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n a → ProjL k n ⟨i.1 + a, hia'⟩) =
          ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u → ProjL k n ⟨i.1 + u, hiu⟩)),
        ((eqToHom hE).hom v ⟨J.1, J.2.trans hu⟩).1 j = (v J).1 j := by
      rintro _ rfl _ _; rfl
    exact hwv (0 + a) (zero_add a).symm hia hc0
  have hφd : ∀ t : ℕ, R₁.complex.d (t + 1 + a) (t + a) ≫ φ t =
      (a : ℤ).negOnePow • (φ (t + 1) ≫ R₂.complex.d (t + 1) t) := fun t => by
    have hd1 : R₁.complex.d (t + 1 + a) (t + a) =
        eqToHom (congrArg (koszulLX k n i) (show t + 1 + a = (t + a) + 1 by omega)) ≫
          koszulLd k n i (t + a) := by
      have hgen : ∀ (u : ℕ) (hu : u = (t + a) + 1),
          (koszulLComplex k n i).d u (t + a) =
            eqToHom (congrArg (koszulLX k n i) hu) ≫ koszulLd k n i (t + a) := by
        rintro _ rfl; rw [eqToHom_refl, Category.id_comp]
        exact ChainComplex.of_d (koszulLX k n i) (koszulLd k n i) (t + a)
      exact hgen (t + 1 + a) (by omega)
    have hd2 : R₂.complex.d (t + 1) t = koszulLd k n j t :=
      ChainComplex.of_d (koszulLX k n j) (koszulLd k n j) t
    rw [hd1, hd2]
    by_cases ht1 : j.1 + (t + 1) < n
    · have ht0 : j.1 + t < n := by omega
      have hi1 : i.1 + (t + a + 1) < n := by omega
      have hi1' : i.1 + (t + 1 + a) < n := by omega
      dsimp [φ, koszulLd]
      rw [dif_pos hi1, dif_pos ht0, dif_pos ht1, dif_pos ht1]
      apply (cancel_epi (eqToHom (koszulLX_eq k n i (t + 1 + a) hi1').symm)).mp
      apply (cancel_mono (eqToHom (koszulLX_eq k n j t ht0))).mp
      have hmodEq : ∀ (u v : ℕ) (huv : u = v) (hu : i.1 + u < n) (hv : i.1 + v < n),
          ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u → ProjL k n ⟨i.1 + u, hu⟩) =
            ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n v → ProjL k n ⟨i.1 + v, hv⟩) := by
        rintro u _ rfl _ _; rfl
      have hcast1 := hmodEq (t + 1 + a) (t + a + 1) (by omega) hi1' hi1
      have hLsimp : (eqToHom (koszulLX_eq k n i (t + 1 + a) hi1').symm ≫
          (eqToHom (congrArg (koszulLX k n i) (show t + 1 + a = (t + a) + 1 by omega)) ≫
            (eqToHom (koszulLX_eq k n i (t + a + 1) hi1) ≫
              koszulDelL k n i (t + a) hi1 ≫
              eqToHom (koszulLX_eq k n i (t + a) (by omega)).symm)) ≫
            (eqToHom (koszulLX_eq k n i (t + a) (by omega)) ≫
              liftCore t ht0 ≫ eqToHom (koszulLX_eq k n j t ht0).symm)) ≫
          eqToHom (koszulLX_eq k n j t ht0) =
          eqToHom hcast1 ≫ koszulDelL k n i (t + a) hi1 ≫ liftCore t ht0 := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      have hRsimp : (eqToHom (koszulLX_eq k n i (t + 1 + a) hi1').symm ≫
          ((a : ℤ).negOnePow •
            ((eqToHom (koszulLX_eq k n i (t + 1 + a) hi1') ≫
              liftCore (t + 1) ht1 ≫ eqToHom (koszulLX_eq k n j (t + 1) ht1).symm) ≫
              (eqToHom (koszulLX_eq k n j (t + 1) ht1) ≫
                koszulDelL k n j t ht1 ≫ eqToHom (koszulLX_eq k n j t ht0).symm)))) ≫
          eqToHom (koszulLX_eq k n j t ht0) =
          (a : ℤ).negOnePow • (liftCore (t + 1) ht1 ≫ koszulDelL k n j t ht1) := by
        simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
        congr 1
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      refine hLsimp.trans (Eq.trans ?_ hRsimp.symm)
      refine ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun K => Subtype.ext <|
        funext fun s => ?_
      have hneg_app : ((((a : ℤ).negOnePow •
          (liftCore (t + 1) ht1 ≫ koszulDelL k n j t ht1)).hom v K)).1 s =
          ((-1 : k) ^ a) •
            (((koszulDelL k n j t ht1).hom ((liftCore (t + 1) ht1).hom v) K).1 s) := by
        let p0 : Poly k n := ((koszulDelL k n j t ht1).hom ((liftCore (t + 1) ht1).hom v) K).1 s
        have hz : ∀ z : ℤ,
            (((z • (liftCore (t + 1) ht1 ≫ koszulDelL k n j t ht1)).hom v K)).1 s = z • p0 :=
          fun _ => rfl
        refine (hz ((a : ℤ).negOnePow : ℤ)).trans ?_
        have h1 : (((a : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ a := by
          simp [Int.negOnePow_def]
        rw [h1]
        have hpow : ∀ m : ℕ, ((-1 : ℤ) ^ m) • p0 = ((-1 : k) ^ m) • p0 := fun m => by
          induction m with
          | zero => rw [pow_zero, pow_zero, one_zsmul, one_smul]
          | succ r ihr =>
              rw [pow_succ' (-1 : ℤ), pow_succ' (-1 : k), mul_zsmul, mul_smul,
                neg_one_zsmul, neg_one_smul, ihr]
        exact hpow a
      refine Eq.trans ?_ hneg_app.symm
      change ((liftCore t ht0).hom ((koszulDelL k n i (t + a) hi1).hom
        ((eqToHom hcast1).hom v)) K).1 s = _
      have hv_cast : ∀ (u1 u2 : ℕ) (hu : u1 = u2) (h1' : i.1 + u1 < n) (h2' : i.1 + u2 < n)
          (hEq : ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u1 → ProjL k n ⟨i.1 + u1, h1'⟩) =
            ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u2 → ProjL k n ⟨i.1 + u2, h2'⟩))
          (w : ExtIdx n u1 → ProjL k n ⟨i.1 + u1, h1'⟩) (M : ExtIdx n u2),
          (eqToHom hEq w M).1 s = (w ⟨M.1, M.2.trans hu.symm⟩).1 s := by
        rintro _ _ rfl _ _ _ _ _; rfl
      by_cases hJK : Disjoint J.1 K.1
      · dsimp only [liftCore, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_pos hJK, hval_alg]; dsimp only [castProjL]
        change wsgn k J.1 K.1 • koszulDel k n (t + a) _ _ =
          (-1 : k) ^ a • koszulDel k n t _ K
        dsimp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hxK : x ∉ K.1
        · by_cases hxJ : x ∉ J.1
          · have hxJK : x ∉ J.1 ∪ K.1 := fun hc => (Finset.mem_union.mp hc).elim hxJ hxK
            have hJKx : Disjoint J.1 (insert x K.1) :=
              Finset.disjoint_insert_right.mpr ⟨hxJ, hJK⟩
            rw [dif_pos hxJK, dif_pos hxK, dif_pos hJKx, hval_alg,
              hv_cast _ _ (by omega) _ _ hcast1,
              mul_smul_comm, smul_smul, smul_smul, smul_smul]
            dsimp only [castProjL]
            have hset : insert x (J.1 ∪ K.1) = J.1 ∪ insert x K.1 := by
              ext y; simp only [Finset.mem_insert, Finset.mem_union]; tauto
            have hsub : (⟨insert x (J.1 ∪ K.1), by
                rw [Finset.card_insert_of_notMem hxJK, Finset.card_union_of_disjoint hJK,
                  J.2, K.2]; omega⟩ : ExtIdx n (t + 1 + a)) =
              ⟨J.1 ∪ insert x K.1, by
                rw [Finset.card_union_of_disjoint hJKx, Finset.card_insert_of_notMem hxK,
                  J.2, K.2]; omega⟩ := Subtype.ext hset
            rw [hsub]; congr 1
            have hsign := wsgn_insert_right k J.1 K.1 x hxJ hxK
            rw [J.2] at hsign
            rw [ksgn_union k x hJK]
            calc wsgn k J.1 K.1 * (ksgn k x J.1 * ksgn k x K.1)
                = (wsgn k J.1 K.1 * ksgn k x J.1) * ksgn k x K.1 := by ring
              _ = ((-1 : k) ^ a * wsgn k J.1 (insert x K.1)) * ksgn k x K.1 := by rw [← hsign]
              _ = (-1 : k) ^ a * ksgn k x K.1 * wsgn k J.1 (insert x K.1) := by ring
          · have hxJ' : x ∈ J.1 := Classical.not_not.mp hxJ
            have hxJK : ¬ x ∉ J.1 ∪ K.1 := fun hc => hc (Finset.mem_union_left K.1 hxJ')
            have hJKx : ¬ Disjoint J.1 (insert x K.1) := fun hc =>
              Finset.disjoint_left.mp hc hxJ' (Finset.mem_insert_self x K.1)
            rw [dif_neg hxJK, dif_pos hxK, dif_neg hJKx]; simp
        · have hxJK : ¬ x ∉ J.1 ∪ K.1 := fun hc =>
            hc (Finset.mem_union_right J.1 (Classical.not_not.mp hxK))
          rw [dif_neg hxJK, dif_neg hxK, smul_zero, smul_zero]
      · dsimp only [liftCore, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_neg hJK]
        change (0 : Poly k n) = (-1 : k) ^ a • koszulDel k n t _ K
        dsimp only [koszulDel, LinearMap.coe_mk, AddHom.coe_mk]
        symm; rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxK : x ∉ K.1
        · have hJKx : ¬ Disjoint J.1 (insert x K.1) := fun hc =>
            hJK (Finset.disjoint_of_subset_right (Finset.subset_insert x K.1) hc)
          rw [dif_pos hxK, dif_neg hJKx]; simp
        · rw [dif_neg hxK, smul_zero]
    · have hi1 : ¬ i.1 + (t + a + 1) < n := by omega
      dsimp [φ, koszulLd]
      rw [dif_neg hi1, dif_neg ht1, comp_zero]
      have h0L : (0 : R₁.complex.X (t + 1 + a) ⟶ R₁.complex.X (t + a)) ≫
          (if ht : j.1 + t < n then
            eqToHom (koszulLX_eq k n i (t + a) (by omega)) ≫ liftCore t ht ≫
              eqToHom (koszulLX_eq k n j t ht).symm
          else 0) = 0 := zero_comp
      have h0R : (0 : R₁.complex.X (t + 1 + a) ⟶ R₂.complex.X (t + 1)) ≫
          (if h1 : j.1 + (t + 1) < n then
            eqToHom (koszulLX_eq k n j (t + 1) h1) ≫ koszulDelL k n j t h1 ≫
              eqToHom (koszulLX_eq k n j t (by omega)).symm
          else 0) = 0 := zero_comp
      exact h0L.trans ((congrArg ((a : ℤ).negOnePow • ·) h0R).trans (smul_zero _)).symm
  rw [simpleExtEquiv_apply, simpleExtEquiv_apply, simpleExtEquiv_apply]
  rw [extMk_comp_extMk R₁ R₂ a b _ _ _ _ φ hφ₀ hφd]; congr 1
  -- Show eqToHom ≫ φ b ≫ simpleCocycle β = simpleCocycle (extWedge (extBasis J) β)
  have hjb : j.1 + b < n := h₂ ▸ l.2
  have hiab : i.1 + (a + b) < n := by omega
  dsimp [φ, simpleCocycle]
  rw [dif_pos hjb]
  apply (cancel_epi (eqToHom (koszulLX_eq k n i (a + b) hiab).symm)).mp
  have hcast_ab : ModuleCat.of (BeilinsonAlgebra k n)
      (ExtIdx n (a + b) → ProjL k n ⟨i.1 + (a + b), hiab⟩) =
      ModuleCat.of (BeilinsonAlgebra k n)
        (ExtIdx n (b + a) → ProjL k n ⟨i.1 + (b + a), by omega⟩) := by
    have hgen : ∀ (u v : ℕ) (huv : u = v) (hu : i.1 + u < n) (hv : i.1 + v < n),
        ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u → ProjL k n ⟨i.1 + u, hu⟩) =
          ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n v → ProjL k n ⟨i.1 + v, hv⟩) := by
      rintro u _ rfl _ _; rfl
    exact hgen (a + b) (b + a) (add_comm a b) hiab (by omega)
  have hLab : eqToHom (koszulLX_eq k n i (a + b) hiab).symm ≫
      eqToHom (congrArg R₁.complex.X (add_comm a b)) ≫
      (eqToHom (koszulLX_eq k n i (b + a) (by omega)) ≫
        liftCore b hjb ≫ eqToHom (koszulLX_eq k n j b hjb).symm) ≫
      (eqToHom (koszulLX_eq k n j b hjb) ≫
        ∑ K : ExtIdx n b,
          piProj (fun _ : ExtIdx n b => ProjL k n ⟨j.1 + b, hjb⟩) K ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext h₂)) ≫ (β K • projLAug k n l)) =
      eqToHom hcast_ab ≫ liftCore b hjb ≫
        ∑ K : ExtIdx n b,
          piProj (fun _ : ExtIdx n b => ProjL k n ⟨j.1 + b, hjb⟩) K ≫
          eqToHom (congrArg (projLMod k n) (Fin.ext h₂)) ≫ (β K • projLAug k n l) := by
    have h3eq : ∀ {W X Y Z V : ModuleCat.{u} (BeilinsonAlgebra k n)}
        (e1 : X = W) (e2 : X = Y) (e3 : Y = Z) (e4 : W = Z) (g : Z ⟶ V),
        eqToHom e1.symm ≫ eqToHom e2 ≫ eqToHom e3 ≫ g = eqToHom e4 ≫ g := by
      rintro _ _ _ _ _ rfl rfl rfl _ _; simp
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc (koszulLX_eq k n j b hjb).symm (koszulLX_eq k n j b hjb),
      eqToHom_refl, Category.id_comp]
    exact h3eq (koszulLX_eq k n i (a + b) hiab) (congrArg R₁.complex.X (add_comm a b))
      (koszulLX_eq k n i (b + a) (by omega)) hcast_ab _
  have h12 : i.1 + (a + b) = l.1 := by omega
  have hRab : eqToHom (koszulLX_eq k n i (a + b) hiab).symm ≫
      eqToHom (koszulLX_eq k n i (a + b) (by omega)) ≫
      (∑ L : ExtIdx n (a + b),
        piProj (fun _ : ExtIdx n (a + b) => ProjL k n ⟨i.1 + (a + b), by omega⟩) L ≫
        eqToHom (congrArg (projLMod k n) (Fin.ext h12)) ≫
        (extWedge (extBasis k J) β L • projLAug k n l)) =
      ∑ L : ExtIdx n (a + b),
        piProj (fun _ : ExtIdx n (a + b) => ProjL k n ⟨i.1 + (a + b), hiab⟩) L ≫
        eqToHom (congrArg (projLMod k n) (Fin.ext h12)) ≫
        (extWedge (extBasis k J) β L • projLAug k n l) := by
    rw [eqToHom_cancel_left]
  refine hLab.trans (Eq.trans ?_ hRab.symm)
  simp only [Preadditive.comp_sum]
  refine ModuleCat.hom_ext <| LinearMap.ext fun v => ?_
  rw [ModuleCat.hom_sum, ModuleCat.hom_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  have hval_sum : ∀ {ι : Type} [Fintype ι] (g : ι → SimpleCarrier k n l),
      (∑ x : ι, g x).val = ∑ x : ι, (g x).val := by
    intro ι _ g; classical
    exact Finset.induction_on Finset.univ rfl fun x s hxs ih => by
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]; exact congrArg (_ + ·) ih
  refine congrArg SimpleCarrier.mk ?_
  refine (hval_sum (ι := ExtIdx n b) _).trans
    (Eq.trans ?_ (hval_sum (ι := ExtIdx n (a + b)) _).symm)
  have heq_l : ∀ {p : Fin n} (hp : p = l) (u : ProjL k n p),
      ((eqToHom (congrArg (projLMod k n) hp)).hom u).1 l = u.1 l := by
    rintro _ rfl _; rfl
  have hv_cast : ∀ (u1 u2 : ℕ) (hu : u1 = u2) (h1' : i.1 + u1 < n) (h2' : i.1 + u2 < n)
      (hEq : ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u1 → ProjL k n ⟨i.1 + u1, h1'⟩) =
        ModuleCat.of (BeilinsonAlgebra k n) (ExtIdx n u2 → ProjL k n ⟨i.1 + u2, h2'⟩))
      (w : ExtIdx n u1 → ProjL k n ⟨i.1 + u1, h1'⟩) (M : ExtIdx n u2),
      ((eqToHom hEq).hom w M).1 l = (w ⟨M.1, M.2.trans hu.symm⟩).1 l := by
    rintro _ _ rfl _ _ _ _ _; rfl
  have hL : (∑ K : ExtIdx n b,
      ((β K • projLAug k n l).hom
        ((eqToHom (congrArg (projLMod k n) (Fin.ext h₂ : (⟨j.1 + b, hjb⟩ : Fin n) = l))).hom
          ((liftCore b hjb).hom ((eqToHom hcast_ab).hom v) K))).val) =
      ∑ K : ExtIdx n b, if hJK : Disjoint J.1 K.1 then
        wsgn k J.1 K.1 * β K * MvPolynomial.constantCoeff
          ((v ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint hJK, J.2, K.2]⟩).1 l)
      else 0 := by
    refine Finset.sum_congr rfl fun K _ => ?_
    change vertexAug k n l (algebraMap k _ (β K)) * MvPolynomial.constantCoeff _ = _
    rw [AlgHom.commutes, heq_l (Fin.ext h₂)]
    dsimp [liftCore]
    by_cases hJK : Disjoint J.1 K.1
    · rw [dif_pos hJK, dif_pos hJK, hval_alg]
      have hcv : ∀ {p q : Fin n} (hpq : p = q) (w : ProjL k n p),
          (castProjL hpq w).1 l = w.1 l := fun _ _ => rfl
      rw [hcv, hv_cast (a + b) (b + a) (add_comm a b) hiab (by omega) hcast_ab v,
        MvPolynomial.constantCoeff_smul, smul_eq_mul]; ring
    · rw [dif_neg hJK, dif_neg hJK]; simp
  have hR : (∑ L : ExtIdx n (a + b),
      ((extWedge (extBasis k J) β L • projLAug k n l).hom
        ((eqToHom (congrArg (projLMod k n) (Fin.ext h12 : (⟨i.1 + (a + b), hiab⟩ : Fin n) = l))).hom
          (v L))).val) =
      ∑ K : ExtIdx n b, if hJK : Disjoint J.1 K.1 then
        wsgn k J.1 K.1 * β K * MvPolynomial.constantCoeff
          ((v ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint hJK, J.2, K.2]⟩).1 l)
      else 0 := by
    have hR1 : ∀ L : ExtIdx n (a + b),
        ((extWedge (extBasis k J) β L • projLAug k n l).hom
          ((eqToHom (congrArg (projLMod k n)
            (Fin.ext h12 : (⟨i.1 + (a + b), hiab⟩ : Fin n) = l))).hom (v L))).val =
        ∑ K : ExtIdx n b, if Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1 then
          wsgn k J.1 K.1 * β K * MvPolynomial.constantCoeff ((v L).1 l) else 0 := fun L => by
      change vertexAug k n l (algebraMap k _ _) * MvPolynomial.constantCoeff _ = _
      rw [AlgHom.commutes, heq_l (Fin.ext h12)]
      dsimp [extWedge, extBasis]
      rw [Finset.sum_eq_single J, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun K _ => ?_
        by_cases h1 : Disjoint J.1 K.1 ∧ J.1 ∪ K.1 = L.1
        · rw [if_pos h1, if_pos h1, if_pos rfl, mul_one]
        · rw [if_neg h1, if_neg h1, zero_mul]
      · intro J' _ hJ'; exact Finset.sum_eq_zero fun _ _ => by simp [hJ']
      · intro hc; exact absurd (Finset.mem_univ J) hc
    simp_rw [hR1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hJK : Disjoint J.1 K.1
    · rw [dif_pos hJK, Finset.sum_eq_single
        ⟨J.1 ∪ K.1, by rw [Finset.card_union_of_disjoint hJK, J.2, K.2]⟩]
      · simp [hJK]
      · intro L _ hL; exact if_neg fun hc => hL (Subtype.ext hc.2.symm)
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [dif_neg hJK]; exact Finset.sum_eq_zero fun _ _ => if_neg fun hc => hJK hc.1
  exact hL.trans hR.symm

/-- Additive isomorphism `(⨁ d, Ext_{A_n}^d(S, S)) ≃+ TriExt k n` preserving `1`, `k`-action,
and Yoneda composition `Ext.comp`. -/
private lemma simpleExtEquiv_zero_id (k : Type u) [Field k] {n : ℕ} (i : Fin n) :
    simpleExtEquiv k i i 0 (Nat.add_zero i.1) (extUnit k n) = Ext.mk₀ (𝟙 (simpleMod k n i)) := by
  set e0 := simpleExtEquiv k i i 0 (Nat.add_zero i.1) (extUnit k n)
  have hidem : e0.comp e0 (zero_add 0) = e0 := by
    refine (simpleExtEquiv_comp k i i i 0 0 (Nat.add_zero i.1) (Nat.add_zero i.1)
      (extUnit k n) (extUnit k n)).trans ?_
    congr 1; funext I
    have hI : I = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp I.2)
    subst hI; dsimp [extWedge, extUnit, wsgn]
    rw [Finset.sum_eq_single ⟨∅, Finset.card_empty⟩,
      Finset.sum_eq_single ⟨∅, Finset.card_empty⟩]
    · simp
    · intro K _ hK; exact absurd (Subtype.ext (Finset.card_eq_zero.mp K.2)) hK
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro J _ hJ; exact absurd (Subtype.ext (Finset.card_eq_zero.mp J.2)) hJ
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hne : e0 ≠ 0 := fun h0 => by
    have hu : extUnit k n = 0 := (simpleExtEquiv k i i 0 (Nat.add_zero i.1)).injective
      (h0.trans (map_zero _).symm)
    exact one_ne_zero (congrFun hu ⟨∅, Finset.card_empty⟩ : (1 : k) = 0)
  let g : simpleMod k n i ⟶ simpleMod k n i := Ext.addEquiv₀ e0
  have hg : Ext.mk₀ g = e0 := Ext.addEquiv₀.left_inv e0
  let c : k := (g.hom ⟨1⟩).val
  have hgc : g = c • 𝟙 (simpleMod k n i) := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun (x : SimpleCarrier k n i) => ?_
    have hx : x = algebraMap k (BeilinsonAlgebra k n) x.val • (⟨1⟩ : SimpleCarrier k n i) := by
      cases x with | mk xv =>
      refine congrArg SimpleCarrier.mk ?_
      change xv = vertexAug k n i (algebraMap k _ xv) * 1
      rw [(vertexAug k n i).commutes xv, mul_one]; rfl
    have h1 : (g.hom x).val = x.val * c := by
      have hgs : g.hom (algebraMap k (BeilinsonAlgebra k n) x.val •
          (⟨1⟩ : SimpleCarrier k n i)) =
          algebraMap k (BeilinsonAlgebra k n) x.val • g.hom (⟨1⟩ : SimpleCarrier k n i) :=
        g.hom.map_smul _ _
      rw [← hx] at hgs
      refine (congrArg SimpleCarrier.val hgs).trans ?_
      change vertexAug k n i (algebraMap k _ x.val) * c = x.val * c
      rw [(vertexAug k n i).commutes x.val]; rfl
    have h2 : ((c • 𝟙 (simpleMod k n i)).hom x).val = c * x.val := by
      change vertexAug k n i (algebraMap k _ c) * x.val = c * x.val
      rw [(vertexAug k n i).commutes c]; rfl
    cases hg1 : g.hom x with | mk gv =>
    cases hg2 : (c • 𝟙 (simpleMod k n i)).hom x with | mk cv =>
    rw [hg1] at h1; rw [hg2] at h2
    exact congrArg SimpleCarrier.mk (h1.trans ((mul_comm x.val c).trans h2.symm))
  have hc_ne : c ≠ 0 := fun hc0 => hne (by rw [← hg, hgc, hc0, zero_smul, Ext.mk₀_zero])
  have hcc : c * c = c := by
    rw [← hg, Ext.mk₀_comp_mk₀] at hidem
    have hgg : g ≫ g = g := Ext.addEquiv₀.symm.injective hidem
    have h1 := congrArg (fun f : simpleMod k n i ⟶ simpleMod k n i => (f.hom ⟨1⟩).val) hgg
    rw [hgc] at h1
    have hL : (((c • 𝟙 (simpleMod k n i)) ≫ (c • 𝟙 (simpleMod k n i))).hom ⟨1⟩).val =
        c * (c * 1) := by
      change vertexAug k n i (algebraMap k _ c) *
        (vertexAug k n i (algebraMap k _ c) * 1) = c * (c * 1)
      rw [(vertexAug k n i).commutes c]; rfl
    have hR : ((c • 𝟙 (simpleMod k n i)).hom ⟨1⟩).val = c * 1 := by
      change vertexAug k n i (algebraMap k _ c) * 1 = c * 1
      rw [(vertexAug k n i).commutes c]; rfl
    have h2 := hL.symm.trans (h1.trans hR)
    simpa only [mul_one] using h2
  have hc1 : c = 1 := mul_left_cancel₀ hc_ne (hcc.trans (mul_one c).symm)
  rw [← hg, hgc, hc1, one_smul]

private lemma koszulDual_iso_triExt (k : Type u) [Field k] (n : ℕ) :
    let S := semisimpleMod k n
    ∃ e : (⨁ d : ℕ, Ext.{u} S S d) ≃+ TriExt k n,
      e (DirectSum.of (fun d => Ext.{u} S S d) 0 (Ext.mk₀ (𝟙 S))) = 1 ∧
      (∀ (c : k) (d : ℕ) (α : Ext.{u} S S d),
        e (DirectSum.of (fun d => Ext.{u} S S d) d
          ((Ext.mk₀ (c • 𝟙 S)).comp α (Nat.zero_add d))) =
        c • e (DirectSum.of (fun d => Ext.{u} S S d) d α)) ∧
      (∀ (a b : ℕ) (α : Ext.{u} S S a) (β : Ext.{u} S S b),
        e (DirectSum.of (fun d => Ext.{u} S S d) (a + b) (α.comp β rfl)) =
        e (DirectSum.of (fun d => Ext.{u} S S d) a α) *
          e (DirectSum.of (fun d => Ext.{u} S S d) b β)) := by
  let F := fun i : Fin n => SimpleCarrier k n i
  let S := semisimpleMod k n
  let sIncl : ∀ i : Fin n, simpleMod k n i ⟶ S := fun i => piIncl F i
  let sProj : ∀ i : Fin n, S ⟶ simpleMod k n i := fun i => piProj F i
  have hsSelf : ∀ i : Fin n, sIncl i ≫ sProj i = 𝟙 (simpleMod k n i) :=
    fun i => ModuleCat.hom_ext <| LinearMap.ext fun x => Pi.single_eq_same i x
  have hsNe : ∀ {i j : Fin n}, i ≠ j → sIncl i ≫ sProj j = 0 :=
    fun h => ModuleCat.hom_ext <| LinearMap.ext fun x => Pi.single_eq_of_ne' h x
  have hsSum : ∑ i : Fin n, sProj i ≫ sIncl i = 𝟙 S :=
    sum_piProj_comp_piIncl F
  let blockOf : ∀ (d : ℕ), Ext.{u} S S d → ∀ i j : Fin n,
      Ext.{u} (simpleMod k n i) (simpleMod k n j) d := fun d α i j =>
    ((Ext.mk₀ (sIncl i)).comp α (zero_add d)).comp (Ext.mk₀ (sProj j)) (add_zero d)
  let degMap : ∀ d : ℕ, Ext.{u} S S d →+ TriExt k n := fun d =>
    { toFun := fun α =>
        ⟨fun i j => if h : i.1 + d = j.1 then
            extCast (show d = j.1 - i.1 by omega)
              ((simpleExtEquiv k i j d h).symm (blockOf d α i j))
          else 0,
         fun i j hij => dif_neg (by change ¬ i.1 ≤ j.1 at hij; omega)⟩
      map_zero' := Subtype.ext <| funext fun i => funext fun j => by
        by_cases h : i.1 + d = j.1
        · change (if h' : i.1 + d = j.1 then
            extCast _ ((simpleExtEquiv k i j d h').symm (blockOf d 0 i j)) else 0) = 0
          rw [dif_pos h]
          have hb0 : blockOf d 0 i j = 0 := by
            dsimp only [blockOf]; rw [Ext.comp_zero, Ext.zero_comp]
          rw [hb0, map_zero]; rfl
        · exact dif_neg h
      map_add' := fun α β => Subtype.ext <| funext fun i => funext fun j => by
        by_cases h : i.1 + d = j.1
        · change (if h' : i.1 + d = j.1 then _ else 0) =
            (if h' : i.1 + d = j.1 then _ else 0) + (if h' : i.1 + d = j.1 then _ else 0)
          rw [dif_pos h, dif_pos h, dif_pos h]
          have hba : blockOf d (α + β) i j = blockOf d α i j + blockOf d β i j := by
            dsimp only [blockOf]; rw [Ext.comp_add, Ext.add_comp]
          rw [hba, map_add]; rfl
        · change (if h' : i.1 + d = j.1 then _ else 0) =
            (if h' : i.1 + d = j.1 then _ else 0) + (if h' : i.1 + d = j.1 then _ else 0)
          rw [dif_neg h, dif_neg h, dif_neg h, add_zero] }
  have hdeg_val : ∀ (d : ℕ) (α : Ext.{u} S S d) (i j : Fin n),
      (degMap d α).1 i j =
        if h : i.1 + d = j.1 then
          extCast (show d = j.1 - i.1 by omega)
            ((simpleExtEquiv k i j d h).symm (blockOf d α i j))
        else 0 := fun _ _ _ _ => rfl
  let toTriE : (⨁ d : ℕ, Ext.{u} S S d) →+ TriExt k n := DirectSum.toAddMonoid degMap
  let fromTriE : TriExt k n →+ (⨁ d : ℕ, Ext.{u} S S d) :=
    { toFun := fun M => ∑ i : Fin n, ∑ j : Fin n,
        if h : i ≤ j then
          DirectSum.of (fun d => Ext.{u} S S d) (j.1 - i.1)
            ((Ext.mk₀ (sProj i)).comp
              ((simpleExtEquiv k i j (j.1 - i.1) (by change i.1 ≤ j.1 at h; omega) (M.1 i j)).comp
                (Ext.mk₀ (sIncl j)) (add_zero _)) (zero_add _))
        else 0
      map_zero' := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i ≤ j
        · rw [dif_pos h]
          have hz : simpleExtEquiv k i j (j.1 - i.1) (by change i.1 ≤ j.1 at h; omega)
              ((0 : TriExt k n).1 i j) = 0 := map_zero _
          rw [hz, Ext.zero_comp, Ext.comp_zero, map_zero]
        · rw [dif_neg h]
      map_add' := fun M N => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i ≤ j
        · rw [dif_pos h, dif_pos h, dif_pos h]
          have ha : simpleExtEquiv k i j (j.1 - i.1) (by change i.1 ≤ j.1 at h; omega)
              ((M + N).1 i j) =
              simpleExtEquiv k i j _ _ (M.1 i j) + simpleExtEquiv k i j _ _ (N.1 i j) :=
            map_add _ (M.1 i j) (N.1 i j)
          rw [ha, Ext.add_comp, Ext.comp_add, map_add]
        · simp only [dif_neg h, add_zero] }
  have hblock_embed : ∀ (d : ℕ) (i j i' j' : Fin n)
      (γ : Ext.{u} (simpleMod k n i) (simpleMod k n j) d),
      blockOf d ((Ext.mk₀ (sProj i)).comp
        (γ.comp (Ext.mk₀ (sIncl j)) (add_zero d)) (zero_add d)) i' j' =
        if h : i' = i ∧ j' = j then h.1 ▸ h.2 ▸ γ else 0 := fun d i j i' j' γ => by
    dsimp only [blockOf]
    rw [← Ext.comp_assoc (Ext.mk₀ (sIncl i')) (Ext.mk₀ (sProj i)) _
      (zero_add 0) (zero_add d) (zero_add d), Ext.mk₀_comp_mk₀]
    by_cases hi : i' = i
    · subst hi; rw [hsSelf _, Ext.mk₀_id_comp,
        Ext.comp_assoc _ _ _ (add_zero d) (zero_add 0) (add_zero d), Ext.mk₀_comp_mk₀]
      by_cases hj : j' = j
      · subst hj; rw [hsSelf _, Ext.comp_mk₀_id, dif_pos ⟨rfl, rfl⟩]
      · rw [hsNe (Ne.symm hj), Ext.mk₀_zero, Ext.comp_zero,
          dif_neg (fun hc => hj hc.2)]
    · rw [hsNe hi, Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp,
        dif_neg (fun hc => hi hc.1)]
  have hdecomp_ext : ∀ (d : ℕ) (α : Ext.{u} S S d),
      α = ∑ i : Fin n, ∑ j : Fin n,
        (Ext.mk₀ (sProj i)).comp
          ((blockOf d α i j).comp (Ext.mk₀ (sIncl j)) (add_zero d)) (zero_add d) :=
    fun d α => by
      have hidS : 𝟙 S = ∑ i : Fin n, sProj i ≫ sIncl i := hsSum.symm
      have h1 : α = (Ext.mk₀ (𝟙 S)).comp (α.comp (Ext.mk₀ (𝟙 S)) (add_zero d)) (zero_add d) := by
        rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp]
      conv_lhs => rw [h1, hidS]
      simp only [Ext.mk₀_sum, Ext.sum_comp, Ext.comp_sum]
      refine Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      dsimp only [blockOf]
      rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
        Ext.comp_assoc (Ext.mk₀ (sProj i)) (Ext.mk₀ (sIncl i)) _
          (zero_add 0) (zero_add d) (zero_add d),
        ← Ext.comp_assoc α (Ext.mk₀ (sProj j)) (Ext.mk₀ (sIncl j))
          (add_zero d) (zero_add 0) (add_zero d),
        ← Ext.comp_assoc (Ext.mk₀ (sIncl i)) (α.comp (Ext.mk₀ (sProj j)) (add_zero d))
          (Ext.mk₀ (sIncl j)) (zero_add d) (add_zero d) (zero_add d),
        ← Ext.comp_assoc (Ext.mk₀ (sIncl i)) α (Ext.mk₀ (sProj j))
          (zero_add d) (add_zero d) (zero_add d)]
  have hleft : Function.LeftInverse fromTriE toTriE := fun x => by
    refine DirectSum.induction_on x (by simp) (fun d α => ?_)
      (fun _ _ hx hy => by rw [map_add, map_add, hx, hy])
    have htof0 : toTriE (DirectSum.of (fun r => Ext.{u} S S r) d α) = degMap d α :=
      DirectSum.toAddMonoid_of degMap d α
    rw [htof0]
    change (∑ i : Fin n, ∑ j : Fin n, if h : i ≤ j then
        DirectSum.of (fun r => Ext.{u} S S r) (j.1 - i.1)
          ((Ext.mk₀ (sProj i)).comp
            ((simpleExtEquiv k i j (j.1 - i.1) (by change i.1 ≤ j.1 at h; omega)
              ((degMap d α).1 i j)).comp
              (Ext.mk₀ (sIncl j)) (add_zero _)) (zero_add _))
        else 0) = DirectSum.of (fun r => Ext.{u} S S r) d α
    conv_rhs => rw [hdecomp_ext d α]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.1 + d = j.1
    · have hle : i ≤ j := show i.1 ≤ j.1 by omega
      rw [dif_pos hle, hdeg_val]
      have hcast_of : ∀ (d' : ℕ) (hd' : d = d') (hd'' : i.1 + d' = j.1),
          DirectSum.of (fun r => Ext.{u} S S r) d'
            ((Ext.mk₀ (sProj i)).comp
              ((simpleExtEquiv k i j d' hd''
                (if h : i.1 + d = j.1 then
                  extCast hd' ((simpleExtEquiv k i j d h).symm (blockOf d α i j))
                else 0)).comp (Ext.mk₀ (sIncl j)) (add_zero d')) (zero_add d')) =
          DirectSum.of (fun r => Ext.{u} S S r) d
            ((Ext.mk₀ (sProj i)).comp
              ((blockOf d α i j).comp (Ext.mk₀ (sIncl j)) (add_zero d)) (zero_add d)) := by
        rintro _ rfl _; rw [dif_pos hij]
        exact congrArg (DirectSum.of (fun r => Ext.{u} S S r) d)
          (congrArg ((Ext.mk₀ (sProj i)).comp · (zero_add d))
            (congrArg (·.comp (Ext.mk₀ (sIncl j)) (add_zero d))
              ((simpleExtEquiv k i j d hij).apply_symm_apply (blockOf d α i j))))
      exact hcast_of (j.1 - i.1) (by omega) (by omega)
    · have h0 : blockOf d α i j = 0 := (simpleExt_zero_of_ne k i j d hij).elim _ _
      rw [h0, Ext.zero_comp, Ext.comp_zero, map_zero]
      split_ifs with hle
      · rw [hdeg_val, dif_neg hij, map_zero, Ext.zero_comp, Ext.comp_zero, map_zero]
      · rfl
  have hright : Function.RightInverse fromTriE toTriE := fun M => by
    dsimp [fromTriE]
    simp only [map_sum]
    apply Subtype.ext; funext i' j'
    have hval_sum : ∀ (G : Fin n → TriExt k n),
        (∑ a : Fin n, G a).1 i' j' = ∑ a : Fin n, (G a).1 i' j' := fun G => by
      have hgen : ∀ s : Finset (Fin n), (∑ a ∈ s, G a).1 i' j' = ∑ a ∈ s, (G a).1 i' j' :=
        fun s => Finset.induction_on s rfl fun a s has ih => by
          rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg (_ + ·) ih
      exact hgen Finset.univ
    have htof : ∀ (d : ℕ) (γ : Ext.{u} S S d),
        toTriE (DirectSum.of (fun r => Ext.{u} S S r) d γ) = degMap d γ :=
      DirectSum.toAddMonoid_of degMap
    rw [hval_sum, Finset.sum_eq_single i']
    · rw [hval_sum, Finset.sum_eq_single j']
      · by_cases h : i' ≤ j'
        · rw [dif_pos h, show toTriE (DirectSum.of _ _ _) = degMap _ _ from htof _ _, hdeg_val]
          have hd : i'.1 + (j'.1 - i'.1) = j'.1 := by change i'.1 ≤ j'.1 at h; omega
          rw [dif_pos hd, hblock_embed, dif_pos ⟨rfl, rfl⟩, AddEquiv.symm_apply_apply]; rfl
        · rw [dif_neg h, map_zero, M.2 i' j' h]; rfl
      · intro j _ hj; by_cases h : i' ≤ j
        · rw [dif_pos h, show toTriE (DirectSum.of _ _ _) = degMap _ _ from htof _ _]; change (if h' : i'.1 + (j.1 - i'.1) = j'.1 then
            extCast _ ((simpleExtEquiv k i' j' _ h').symm (blockOf _ _ i' j')) else 0) = 0
          split_ifs
          · rw [hblock_embed, dif_neg (fun hc => hj hc.2.symm), map_zero]; rfl
          · rfl
        · rw [dif_neg h, map_zero]; rfl
      · intro hc; exact absurd (Finset.mem_univ j') hc
    · intro i _ hi; rw [hval_sum]; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : i ≤ j
      · rw [dif_pos h, show toTriE (DirectSum.of _ _ _) = degMap _ _ from htof _ _]; change (if h' : i'.1 + (j.1 - i.1) = j'.1 then
          extCast _ ((simpleExtEquiv k i' j' _ h').symm (blockOf _ _ i' j')) else 0) = 0
        split_ifs
        · rw [hblock_embed, dif_neg (fun hc => hi hc.1.symm), map_zero]; rfl
        · rfl
      · rw [dif_neg h, map_zero]; rfl
    · intro hc; exact absurd (Finset.mem_univ i') hc
  let e : (⨁ d : ℕ, Ext.{u} S S d) ≃+ TriExt k n :=
    { toFun := toTriE
      invFun := fromTriE
      left_inv := hleft
      right_inv := hright
      map_add' := toTriE.map_add' }
  have he_of : ∀ (d : ℕ) (γ : Ext.{u} S S d),
      e (DirectSum.of (fun r => Ext.{u} S S r) d γ) = degMap d γ :=
    DirectSum.toAddMonoid_of degMap
  refine ⟨e, ?_, fun c d α => ?_, fun a b α β => ?_⟩
  · -- e(1) = 1
    rw [he_of]
    apply Subtype.ext; funext i j
    change (degMap 0 (Ext.mk₀ (𝟙 S))).1 i j = (triExtOne k n).1 i j
    rw [hdeg_val]; dsimp only [triExtOne, blockOf]
    by_cases hij : i = j
    · subst hij
      rw [dif_pos (Nat.add_zero i.1), dif_pos rfl, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀,
        hsSelf _, ← simpleExtEquiv_zero_id, AddEquiv.symm_apply_apply]
    · have hne : i.1 + 0 ≠ j.1 := fun hc => hij (Fin.ext (by omega))
      rw [dif_neg hne, dif_neg hij]
  · -- k-scalar compatibility
    rw [he_of, he_of]
    apply Subtype.ext; funext i j
    change (degMap d ((Ext.mk₀ (c • 𝟙 S)).comp α (zero_add d))).1 i j =
      c • (degMap d α).1 i j
    rw [hdeg_val, hdeg_val]
    by_cases hij : i.1 + d = j.1
    · rw [dif_pos hij, dif_pos hij]
      have hbl : blockOf d ((Ext.mk₀ (c • 𝟙 S)).comp α (zero_add d)) i j =
          (Ext.mk₀ (c • 𝟙 (simpleMod k n i))).comp (blockOf d α i j) (zero_add d) := by
        dsimp [blockOf]
        have hcomm : sIncl i ≫ (c • 𝟙 S) = (c • 𝟙 (simpleMod k n i)) ≫ sIncl i := by
          ext x; simp
        rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add d) (zero_add d), Ext.mk₀_comp_mk₀,
          hcomm, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc _ _ _ (zero_add 0) (zero_add d) (zero_add d),
          Ext.comp_assoc _ _ _ (zero_add d) (add_zero d) (zero_add d)]
      set ω := (simpleExtEquiv k i j d hij).symm (blockOf d α i j)
      have hbl' : blockOf d α i j = simpleExtEquiv k i j d hij ω :=
        ((simpleExtEquiv k i j d hij).apply_symm_apply _).symm
      rw [hbl, hbl', simpleExtEquiv_smul, AddEquiv.symm_apply_apply]; rfl
    · rw [dif_neg hij, dif_neg hij, smul_zero]
  · -- Multiplicativity under Ext.comp
    rw [he_of, he_of, he_of]
    apply Subtype.ext; funext i l
    change (degMap (a + b) (α.comp β rfl)).1 i l =
      (triExtMul (degMap a α) (degMap b β)).1 i l
    rw [hdeg_val]; dsimp only [triExtMul]
    have hfactor : ∀ j : Fin n,
        ((Ext.mk₀ (sIncl i)).comp
          ((α.comp (Ext.mk₀ (sProj j ≫ sIncl j)) (add_zero a)).comp β rfl)
          (zero_add (a + b))).comp (Ext.mk₀ (sProj l)) (add_zero (a + b)) =
        (blockOf a α i j).comp (blockOf b β j l) rfl := fun j => by
      dsimp only [blockOf]
      rw [← Ext.mk₀_comp_mk₀,
        ← Ext.comp_assoc α (Ext.mk₀ (sProj j)) (Ext.mk₀ (sIncl j))
          (add_zero a) (zero_add 0) (add_zero a),
        Ext.comp_assoc (α.comp (Ext.mk₀ (sProj j)) (add_zero a))
          (Ext.mk₀ (sIncl j)) β (add_zero a) (zero_add b) rfl,
        ← Ext.comp_assoc (Ext.mk₀ (sIncl i))
          (α.comp (Ext.mk₀ (sProj j)) (add_zero a))
          ((Ext.mk₀ (sIncl j)).comp β (zero_add b))
          (zero_add a) rfl (by omega),
        Ext.comp_assoc
          ((Ext.mk₀ (sIncl i)).comp (α.comp (Ext.mk₀ (sProj j)) (add_zero a)) (zero_add a))
          ((Ext.mk₀ (sIncl j)).comp β (zero_add b))
          (Ext.mk₀ (sProj l)) rfl (add_zero b) (add_zero (a + b)),
        ← Ext.comp_assoc (Ext.mk₀ (sIncl i)) α (Ext.mk₀ (sProj j))
          (zero_add a) (add_zero a) (zero_add a)]
    by_cases hil : i.1 + (a + b) = l.1
    · have hle : i ≤ l := show i.1 ≤ l.1 by omega
      have hj_lt : i.1 + a < n := by have := l.2; omega
      let j₀ : Fin n := ⟨i.1 + a, hj_lt⟩
      have hbl_prod : blockOf (a + b) (α.comp β rfl) i l =
          (blockOf a α i j₀).comp (blockOf b β j₀ l) rfl := by
        have hmid : α.comp β rfl = (α.comp (Ext.mk₀ (𝟙 S)) (add_zero a)).comp β rfl := by
          rw [Ext.comp_mk₀_id]
        have hidS : 𝟙 S = ∑ j : Fin n, sProj j ≫ sIncl j := hsSum.symm
        dsimp only [blockOf]
        rw [hmid, hidS]
        simp only [Ext.mk₀_sum, Ext.comp_sum, Ext.sum_comp]
        rw [Finset.sum_eq_single j₀]
        · exact hfactor j₀
        · intro j _ hjj₀
          have hne : i.1 + a ≠ j.1 := fun hc => hjj₀ (Fin.ext hc.symm)
          rw [hfactor j, (simpleExt_zero_of_ne k i j a hne).elim (blockOf a α i j) 0,
            Ext.zero_comp]
        · intro hc; exact absurd (Finset.mem_univ j₀) hc
      rw [dif_pos hil, if_pos hle, Finset.sum_eq_single j₀]
      · have hj1 : i.1 + a = j₀.1 := rfl
        have hj2 : j₀.1 + b = l.1 := by dsimp [j₀]; omega
        rw [dif_pos ⟨show i.1 ≤ j₀.1 by omega, show j₀.1 ≤ l.1 by omega⟩,
            hdeg_val, hdeg_val, dif_pos hj1, dif_pos hj2]
        set ω₁ := (simpleExtEquiv k i j₀ a hj1).symm (blockOf a α i j₀)
        set ω₂ := (simpleExtEquiv k j₀ l b hj2).symm (blockOf b β j₀ l)
        have hb1 : blockOf a α i j₀ = simpleExtEquiv k i j₀ a hj1 ω₁ :=
          ((simpleExtEquiv k i j₀ a hj1).apply_symm_apply _).symm
        have hb2 : blockOf b β j₀ l = simpleExtEquiv k j₀ l b hj2 ω₂ :=
          ((simpleExtEquiv k j₀ l b hj2).apply_symm_apply _).symm
        rw [hbl_prod, hb1, hb2, simpleExtEquiv_comp, AddEquiv.symm_apply_apply]
        have hcw : ∀ (a' b' : ℕ) (ha' : a = a') (hb' : b = b'),
            extCast (show a + b = l.1 - i.1 by omega) (extWedge ω₁ ω₂) =
              extCast (show a' + b' = l.1 - i.1 by omega)
                (extWedge (extCast ha' ω₁) (extCast hb' ω₂)) := by rintro _ _ rfl rfl; rfl
        exact hcw (j₀.1 - i.1) (l.1 - j₀.1) (by dsimp [j₀]; omega) (by dsimp [j₀]; omega)
      · intro j _ hjj₀
        by_cases hj : i ≤ j ∧ j ≤ l
        · rw [dif_pos hj, hdeg_val, dif_neg (fun hja => hjj₀ (Fin.ext hja.symm)),
            extWedge_zero_left]; rfl
        · exact dif_neg hj
      · intro hc; exact absurd (Finset.mem_univ j₀) hc
    · rw [dif_neg hil]
      split_ifs with hle
      · symm; refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : i ≤ j ∧ j ≤ l
        · rw [dif_pos hj, hdeg_val, hdeg_val]
          by_cases hja : i.1 + a = j.1
          · by_cases hjb : j.1 + b = l.1
            · exact absurd (show i.1 + (a + b) = l.1 by omega) hil
            · rw [dif_pos hja, dif_neg hjb, extWedge_zero_right]; rfl
          · rw [dif_neg hja, extWedge_zero_left]; rfl
        · exact dif_neg hj
      · rfl

/-- Part (c): `End_{A_nᵐᵒᵖ}(W_A)` is isomorphic as a `k`-algebra to the Koszul dual `E(A_n)`. -/
private lemma end_tilting_iso_koszulDual (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) :
    IsIsoToKoszulDual k n
      (Module.End (BeilinsonAlgebra k n)ᵐᵒᵖ (TiltingCarrier k n (gStd n))) := by
  obtain ⟨e₁, h1, hsm, hmul⟩ := koszulDual_iso_triExt k n
  let e₂ := triExtEquivEnd k hn
  refine ⟨e₁.trans e₂.toAddEquiv, ?_, fun c d α => ?_, fun a b α β => ?_⟩
  · change e₂ (e₁ _) = 1; rw [h1, map_one]
  · change e₂ (e₁ _) = c • e₂ (e₁ _); rw [hsm, map_smul]
  · change e₂ (e₁ _) = e₂ (e₁ _) * e₂ (e₁ _); rw [hmul, map_mul]

end OMA.P_mo_373814

/-- Complete affirmative solution to MathOverflow 373814 (R. Marczinzik): for every field `k`
(of arbitrary characteristic) and every `n ≥ 2`, all simple modules `S_i` of the Beilinson algebra
`A_n` are perfect (of grade `pdim(S_i) = n - 1 - i`), their duals `U_{S_i} = Ext_{A_n}^{g_i}(S_i, A_n)`
are again perfect of the same grade with `U_{U_{S_i}} ≅ S_i`, the direct sum `W_A = ⨁_{i=1}^n U_{S_i}`
is a tilting module, and the tilted algebra `B = End(W_A)` is isomorphic as a `k`-algebra to the
Koszul dual `E(A_n) = ⨁_{d ≥ 0} Ext_{A_n}^d(S, S)` of `A_n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_373814.main := by
  intro k _ n hn
  refine ⟨⟨OMA.P_mo_373814.gStd n, fun i => OMA.P_mo_373814.simple_isPerfect k hn i⟩,
    fun g hg => ?_⟩
  have hgeq : g = OMA.P_mo_373814.gStd n := funext fun i =>
    OMA.P_mo_373814.hasGrade_unique (hg i).1 (OMA.P_mo_373814.simple_isPerfect k hn i).1
  subst hgeq
  exact ⟨fun i => OMA.P_mo_373814.dual_perfect_and_bidual k hn i,
    OMA.P_mo_373814.tiltingMod_isTilting k hn,
    OMA.P_mo_373814.end_tilting_iso_koszulDual k hn⟩

end
