import OMAStatements.S_mo_492282
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz

/-!
# Disproof of MathOverflow 492282

This file constructs the smooth projective complex Fano fourfold
`X = {([x_0 : x_1 : x_2], [y_0 : y_1 : y_2 : y_3]) in P^2 x P^3 | x_0 y_1 + x_1 y_2 + x_2 y_3 = 0}`
embedded in `P^11` via the Segre map (`n = 11`, `N = 4`). By adjunction its anticanonical bundle
is `O_X(2, 3)`, which is very ample via the Segre-Veronese closed immersion into `P^575`, so `X`
is Fano. In degree `d = 1`, the space `Mor^1(P^1, X)` splits into two disjoint closed sets of
bidegrees `(1, 0)` and `(0, 1)`, and the bidegree-`(1, 0)` family `Y` is an irreducible component
of dimension `6` whose general curve is free with `f^* TX = O(2) + O(0)^3`. Its non-free locus `V`
is the closed irreducible `5`-dimensional subfamily `Mor^1(P^1, P^2) x {[1 : 0 : 0 : 0]}`, and
every `f` in `V` satisfies `f^* TX = O(2) + O(1) + O(0) + O(-1)`. However, the evaluation map
`F : P^1 x V -> X` has closed image `P^2 x {[1 : 0 : 0 : 0]}` of Krull dimension `2` and
codimension `2 != 1` in `X`, disproving the codimension-one claim.
-/

namespace Mo492282

open OMA.S_mo_492282

/-! ## Section 1. Projective and affine Zariski topologies and regular maps -/

section ZariskiAndRegular

def basicOpen {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) : Set (ProjSpace ι) :=
  {x | MvPolynomial.eval x.rep P ≠ 0}

def coordOpen {ι : Type} [Fintype ι] (a : ι) : Set (ProjSpace ι) :=
  {x | x.rep a ≠ 0}

def projZeroLocus {ι : Type} [Fintype ι] (S : Set (MvPolynomial ι ℂ)) : Set (ProjSpace ι) :=
  {x | ∀ P ∈ S, MvPolynomial.eval x.rep P = 0}

lemma isOpen_basicOpen {ι : Type} [Fintype ι] {m : ℕ} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous m) :
    @IsOpen (ProjSpace ι) (projZariski ι) (basicOpen P) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨m, P, hP, rfl⟩

lemma isOpen_coordOpen {ι : Type} [Fintype ι] (a : ι) :
    @IsOpen (ProjSpace ι) (projZariski ι) (coordOpen a) := by
  have h : coordOpen a = basicOpen (MvPolynomial.X a) := by
    ext x
    simp [coordOpen, basicOpen]
  rw [h]
  exact isOpen_basicOpen (MvPolynomial.isHomogeneous_X ℂ a)

lemma isClosed_projZeroLocus {ι : Type} [Fintype ι] (S : Set (MvPolynomial ι ℂ))
    (hS : ∀ P ∈ S, ∃ m : ℕ, P.IsHomogeneous m) :
    @IsClosed (ProjSpace ι) (projZariski ι) (projZeroLocus S) := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  rw [← isOpen_compl_iff]
  have hcompl : (projZeroLocus S)ᶜ = ⋃ P ∈ S, basicOpen P := by
    ext x
    simp [projZeroLocus, basicOpen]
  rw [hcompl]
  refine isOpen_iUnion fun P => isOpen_iUnion fun hP => ?_
  obtain ⟨m, hm⟩ := hS P hP
  exact isOpen_basicOpen hm

lemma mk_eq_mk_of_smul {ι : Type} {v w : ι → ℂ} {hv : v ≠ 0} {hw : w ≠ 0}
    {c : ℂ} (hc : c ≠ 0) (h : ∀ j, v j = c * w j) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 c hc, ?_⟩
  ext j; rw [Units.smul_def, Pi.smul_apply, Units.val_mk0, smul_eq_mul, h j]

lemma rep_eq_smul_of_mk_eq {ι : Type} {v : ι → ℂ} {hv : v ≠ 0} {x : ProjSpace ι}
    (hx : Projectivization.mk ℂ v hv = x) :
    ∃ c : ℂˣ, x.rep = (c : ℂ) • v := by
  have hmk : Projectivization.mk ℂ x.rep x.rep_nonzero = Projectivization.mk ℂ v hv := by
    rw [Projectivization.mk_rep, hx]
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  exact ⟨c, hc.symm⟩

lemma eval_smul_homogeneous {ι : Type} {m : ℕ} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous m) (c : ℂ) (v : ι → ℂ) :
    MvPolynomial.eval (c • v) P = c ^ m * MvPolynomial.eval v P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = m := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, mul_left_comm]

lemma eval_rep_ne_zero_iff {ι : Type} {m : ℕ} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous m) {v : ι → ℂ} {hv : v ≠ 0} {x : ProjSpace ι}
    (hx : Projectivization.mk ℂ v hv = x) :
    MvPolynomial.eval x.rep P ≠ 0 ↔ MvPolynomial.eval v P ≠ 0 := by
  obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq hx
  rw [hc, eval_smul_homogeneous hP]
  exact mul_ne_zero_iff.trans ⟨fun h => h.2, fun h => ⟨pow_ne_zero m c.ne_zero, h⟩⟩

lemma eval_rep_eq_zero_iff {ι : Type} {m : ℕ} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous m) {v : ι → ℂ} {hv : v ≠ 0} {x : ProjSpace ι}
    (hx : Projectivization.mk ℂ v hv = x) :
    MvPolynomial.eval x.rep P = 0 ↔ MvPolynomial.eval v P = 0 :=
  not_iff_not.mp (eval_rep_ne_zero_iff hP hx)

lemma mk_eval_X_eq_zero {ι : Type} {v : ι → ℂ} {hv : v ≠ 0} {a : ι} (ha : v a = 0) :
    MvPolynomial.eval (Projectivization.mk ℂ v hv).rep (MvPolynomial.X a) = 0 := by
  exact (eval_rep_eq_zero_iff (P := MvPolynomial.X a)
    (MvPolynomial.isHomogeneous_X ℂ a) (v := v) (hv := hv) rfl).mpr (by simpa using ha)

lemma mk_coord_eq_zero {ι : Type} {v : ι → ℂ} {hv : v ≠ 0} {a : ι} (ha : v a = 0) :
    (Projectivization.mk ℂ v hv).rep a = 0 := by
  have h := (eval_rep_eq_zero_iff (P := MvPolynomial.X a)
    (MvPolynomial.isHomogeneous_X ℂ a) (v := v) (hv := hv) rfl).mpr (by simpa using ha)
  simpa using h

lemma eval_rep_div_eq {ι : Type} {m : ℕ} {A B : MvPolynomial ι ℂ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    {v : ι → ℂ} {hv : v ≠ 0} {x : ProjSpace ι}
    (hx : Projectivization.mk ℂ v hv = x) :
    MvPolynomial.eval x.rep A / MvPolynomial.eval x.rep B =
      MvPolynomial.eval v A / MvPolynomial.eval v B := by
  obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq hx
  rw [hc, eval_smul_homogeneous hA, eval_smul_homogeneous hB,
    mul_div_mul_left _ _ (pow_ne_zero m c.ne_zero)]

lemma rep_div_eq_of_mk_eq {ι : Type} {v : ι → ℂ} {hv : v ≠ 0} {x : ProjSpace ι}
    (hx : Projectivization.mk ℂ v hv = x) (a b : ι) :
    x.rep a / x.rep b = v a / v b := by
  simpa using eval_rep_div_eq (MvPolynomial.isHomogeneous_X ℂ a)
    (MvPolynomial.isHomogeneous_X ℂ b) hx

lemma isOpen_iff_forall_basicOpen {ι : Type} [Fintype ι] (U : Set (ProjSpace ι)) :
    @IsOpen (ProjSpace ι) (projZariski ι) U ↔
      ∀ x ∈ U, ∃ (m : ℕ) (P : MvPolynomial ι ℂ),
        P.IsHomogeneous m ∧ x ∈ basicOpen P ∧ basicOpen P ⊆ U := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  constructor
  · intro hU
    induction hU with
    | basic V hV =>
      obtain ⟨m, P, hP, rfl⟩ := hV
      exact fun x hx => ⟨m, P, hP, hx, Set.Subset.rfl⟩
    | univ =>
      exact fun x _ => ⟨0, 1, MvPolynomial.isHomogeneous_one ι ℂ,
        by simp [basicOpen], Set.subset_univ _⟩
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
      intro x ⟨hx₁, hx₂⟩
      obtain ⟨m₁, P₁, hP₁, hxP₁, hsub₁⟩ := ih₁ x hx₁
      obtain ⟨m₂, P₂, hP₂, hxP₂, hsub₂⟩ := ih₂ x hx₂
      refine ⟨m₁ + m₂, P₁ * P₂, hP₁.mul hP₂, ?_, ?_⟩
      · simp only [basicOpen, map_mul]
        exact mul_ne_zero hxP₁ hxP₂
      · intro y hy
        simp only [basicOpen, map_mul] at hy
        exact ⟨hsub₁ (left_ne_zero_of_mul hy), hsub₂ (right_ne_zero_of_mul hy)⟩
    | sUnion F _ ih =>
      intro x ⟨V, hVF, hxV⟩
      obtain ⟨m, P, hP, hxP, hsub⟩ := ih V hVF x hxV
      exact ⟨m, P, hP, hxP, hsub.trans (Set.subset_sUnion_of_mem hVF)⟩
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨m, P, hP, hxP, hsub⟩ := h x hx
    exact Filter.mem_of_superset ((isOpen_basicOpen hP).mem_nhds hxP) hsub

lemma isClosed_iff_projZeroLocus {ι : Type} [Fintype ι] (Z : Set (ProjSpace ι)) :
    @IsClosed (ProjSpace ι) (projZariski ι) Z ↔
      ∃ S : Set (MvPolynomial ι ℂ),
        (∀ P ∈ S, ∃ m : ℕ, P.IsHomogeneous m) ∧ Z = projZeroLocus S := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  constructor
  · intro hZ
    have hU := (isOpen_iff_forall_basicOpen Zᶜ).mp hZ.isOpen_compl
    refine ⟨{P | (∃ m : ℕ, P.IsHomogeneous m) ∧ basicOpen P ⊆ Zᶜ},
      fun P hP => hP.1, ?_⟩
    ext x
    simp only [projZeroLocus]
    constructor
    · intro hx P ⟨_, hsub⟩
      by_contra hne
      exact hsub hne hx
    · intro hx
      by_contra hxZ
      obtain ⟨m, P, hP, hxP, hsub⟩ := hU x hxZ
      exact hxP (hx P ⟨⟨m, hP⟩, hsub⟩)
  · rintro ⟨S, hS, rfl⟩
    exact isClosed_projZeroLocus S hS

lemma isHomogeneous_aeval {ι₁ ι₂ : Type} {m k : ℕ}
    {G : ι₂ → MvPolynomial ι₁ ℂ} (hG : ∀ j, (G j).IsHomogeneous k)
    {P : MvPolynomial ι₂ ℂ} (hP : P.IsHomogeneous m) :
    (MvPolynomial.aeval G P).IsHomogeneous (k * m) := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ (k * m) fun d hd => ?_
  have hdeg : ∑ j ∈ d.support, d j = m := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hprod : (d.prod fun j e => G j ^ e).IsHomogeneous (∑ j ∈ d.support, k * d j) :=
    MvPolynomial.IsHomogeneous.prod d.support (fun j => G j ^ d j) (fun j => k * d j)
      fun j _ => (hG j).pow (d j)
  rw [← Finset.mul_sum, hdeg] at hprod
  rw [← MvPolynomial.C_mul']; exact hprod.C_mul (MvPolynomial.coeff d P)

lemma eval_aeval_eq {ι₁ ι₂ : Type} (v : ι₁ → ℂ)
    (G : ι₂ → MvPolynomial ι₁ ℂ) (P : MvPolynomial ι₂ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval G P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval v (G j)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

/-! ### Regular functions and regular maps -/

lemma isRegularAt_congr {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ₁ φ₂ : X → ℂ} {x : X} (h₁ : IsRegularAt X φ₁ x)
    {W : Set (ProjSpace ι)} (hW : @IsOpen (ProjSpace ι) (projZariski ι) W)
    (hxW : x.1 ∈ W) (heq : ∀ y : X, y.1 ∈ W → φ₂ y = φ₁ y) :
    IsRegularAt X φ₂ x := by
  obtain ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩ := h₁
  refine ⟨@Set.inter _ U W, m, A, B,
    @IsOpen.inter _ (projZariski ι) _ _ hU hW, ⟨hxU, hxW⟩, hA, hB, ?_⟩
  intro y ⟨hyU, hyW⟩
  exact ⟨(hAB y hyU).1, (heq y hyW).trans (hAB y hyU).2⟩

lemma isRegularAt_const {ι : Type} [Fintype ι] (X : Set (ProjSpace ι)) (c : ℂ) (x : X) :
    IsRegularAt X (fun _ => c) x :=
  ⟨Set.univ, 0, MvPolynomial.C c, 1,
    @isOpen_univ _ (projZariski ι), trivial,
    MvPolynomial.isHomogeneous_C ι c, MvPolynomial.isHomogeneous_one ι ℂ,
    fun _ _ => ⟨by simp, by simp⟩⟩

lemma isRegularAt_ratio {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {m : ℕ}
    {A B : MvPolynomial ι ℂ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    {x : X} (hx : MvPolynomial.eval x.1.rep B ≠ 0) :
    IsRegularAt X (fun y => MvPolynomial.eval y.1.rep A / MvPolynomial.eval y.1.rep B) x :=
  ⟨basicOpen B, m, A, B, isOpen_basicOpen hB, hx, hA, hB, fun _ hy => ⟨hy, rfl⟩⟩

lemma isRegularAt_coord_div {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (a b : ι) {x : X} (hx : x.1.rep b ≠ 0) :
    IsRegularAt X (fun y => y.1.rep a / y.1.rep b) x := by
  simpa using isRegularAt_ratio (X := X) (MvPolynomial.isHomogeneous_X ℂ a)
    (MvPolynomial.isHomogeneous_X ℂ b) (x := x) (by simpa using hx)

lemma isRegularAt_add {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ₁ φ₂ : X → ℂ} {x : X} (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x) :
    IsRegularAt X (φ₁ + φ₂) x := by
  obtain ⟨U₁, m₁, A₁, B₁, hU₁, hx₁, hA₁, hB₁, hF₁⟩ := h₁
  obtain ⟨U₂, m₂, A₂, B₂, hU₂, hx₂, hA₂, hB₂, hF₂⟩ := h₂
  refine ⟨U₁ ∩ U₂, m₁ + m₂, A₁ * B₂ + B₁ * A₂, B₁ * B₂,
    @IsOpen.inter _ (projZariski ι) _ _ hU₁ hU₂, ⟨hx₁, hx₂⟩,
    (hA₁.mul hB₂).add (hB₁.mul hA₂), hB₁.mul hB₂, ?_⟩
  intro y ⟨hy₁, hy₂⟩
  obtain ⟨hb₁, he₁⟩ := hF₁ y hy₁
  obtain ⟨hb₂, he₂⟩ := hF₂ y hy₂
  refine ⟨by simp [hb₁, hb₂], ?_⟩
  simp only [Pi.add_apply, he₁, he₂, map_add, map_mul]
  exact div_add_div _ _ hb₁ hb₂

lemma isRegularAt_smul {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (c : ℂ) {φ : X → ℂ} {x : X} (h : IsRegularAt X φ x) :
    IsRegularAt X (c • φ) x := by
  obtain ⟨U, m, A, B, hU, hx, hA, hB, hF⟩ := h
  refine ⟨U, m, MvPolynomial.C c * A, B, hU, hx, hA.C_mul c, hB, ?_⟩
  intro y hy
  obtain ⟨hb, he⟩ := hF y hy
  exact ⟨hb, by simp [Pi.smul_apply, he, mul_div_assoc]⟩

lemma isRegularAt_neg {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ : X → ℂ} {x : X} (h : IsRegularAt X φ x) :
    IsRegularAt X (-φ) x := by
  have hs : (-φ) = (-1 : ℂ) • φ := by ext y; simp
  rw [hs]
  exact isRegularAt_smul (-1) h

lemma isRegularAt_sub {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ₁ φ₂ : X → ℂ} {x : X} (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x) :
    IsRegularAt X (φ₁ - φ₂) x := by
  rw [sub_eq_add_neg]
  exact isRegularAt_add h₁ (isRegularAt_neg h₂)

lemma isRegularAt_mul {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ₁ φ₂ : X → ℂ} {x : X} (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x) :
    IsRegularAt X (φ₁ * φ₂) x := by
  obtain ⟨U₁, m₁, A₁, B₁, hU₁, hx₁, hA₁, hB₁, hF₁⟩ := h₁
  obtain ⟨U₂, m₂, A₂, B₂, hU₂, hx₂, hA₂, hB₂, hF₂⟩ := h₂
  refine ⟨U₁ ∩ U₂, m₁ + m₂, A₁ * A₂, B₁ * B₂,
    @IsOpen.inter _ (projZariski ι) _ _ hU₁ hU₂, ⟨hx₁, hx₂⟩,
    hA₁.mul hA₂, hB₁.mul hB₂, ?_⟩
  intro y ⟨hy₁, hy₂⟩
  obtain ⟨hb₁, he₁⟩ := hF₁ y hy₁
  obtain ⟨hb₂, he₂⟩ := hF₂ y hy₂
  exact ⟨by simp [hb₁, hb₂], by simp [Pi.mul_apply, he₁, he₂, div_mul_div_comm]⟩

lemma isRegularAt_sum {ι α : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (s : Finset α) {f : α → X → ℂ} {x : X} (hf : ∀ a ∈ s, IsRegularAt X (f a) x) :
    IsRegularAt X (fun y => ∑ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularAt_const X 0 x
  | insert a s ha ih =>
    have heq : (fun y => ∑ b ∈ insert a s, f b y) = f a + fun y => ∑ b ∈ s, f b y := by
      ext y; simp [Finset.sum_insert ha]
    rw [heq]
    exact isRegularAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isRegularAt_prod {ι α : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (s : Finset α) {f : α → X → ℂ} {x : X} (hf : ∀ a ∈ s, IsRegularAt X (f a) x) :
    IsRegularAt X (fun y => ∏ a ∈ s, f a y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRegularAt_const X 1 x
  | insert a s ha ih =>
    have heq : (fun y => ∏ b ∈ insert a s, f b y) = f a * fun y => ∏ b ∈ s, f b y := by
      ext y; simp [Finset.prod_insert ha]
    rw [heq]
    exact isRegularAt_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isRegularAt_pow {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ : X → ℂ} {x : X} (h : IsRegularAt X φ x) (k : ℕ) :
    IsRegularAt X (fun y => φ y ^ k) x := by
  induction k with
  | zero => simpa using isRegularAt_const X 1 x
  | succ k ih =>
    have heq : (fun y => φ y ^ (k + 1)) = (fun y => φ y ^ k) * φ := by
      ext y; simp [pow_succ]
    rw [heq]
    exact isRegularAt_mul ih h

lemma isRegularAt_inv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ : X → ℂ} {x : X} (h : IsRegularAt X φ x) (hne : φ x ≠ 0) :
    IsRegularAt X (fun y => (φ y)⁻¹) x := by
  obtain ⟨U, m, A, B, hU, hx, hA, hB, hF⟩ := h
  have hAx : MvPolynomial.eval x.1.rep A ≠ 0 := by
    intro h0
    apply hne
    rw [(hF x hx).2, h0, zero_div]
  refine ⟨U ∩ basicOpen A, m, B, A,
    @IsOpen.inter _ (projZariski ι) _ _ hU (isOpen_basicOpen hA),
    ⟨hx, hAx⟩, hB, hA, ?_⟩
  intro y ⟨hyU, hyA⟩
  exact ⟨hyA, by dsimp only; rw [(hF y hyU).2, inv_div]⟩

lemma isRegularAt_zpow {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {φ : X → ℂ} {x : X} (h : IsRegularAt X φ x) (hne : φ x ≠ 0) (k : ℤ) :
    IsRegularAt X (fun y => φ y ^ k) x := by
  cases k with
  | ofNat m => simpa using isRegularAt_pow h m
  | negSucc m =>
    have heq : (fun y => φ y ^ Int.negSucc m) = fun y => (φ y ^ (m + 1))⁻¹ := by
      ext y; rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    rw [heq]
    exact isRegularAt_inv (isRegularAt_pow h (m + 1)) (pow_ne_zero (m + 1) hne)

lemma isRegularAt_det {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    {X : Set (ProjSpace ι)} {M : X → Matrix α α ℂ} {x : X}
    (hM : ∀ i j, IsRegularAt X (fun y => M y i j) x) :
    IsRegularAt X (fun y => (M y).det) x := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M y (σ i) i := by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine isRegularAt_sum Finset.univ fun σ _ => ?_
  have hsmul : (fun y => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : α, M y (σ i) i) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • fun y => ∏ i : α, M y (σ i) i := rfl
  rw [hsmul]
  exact isRegularAt_smul _ (isRegularAt_prod Finset.univ fun i _ => hM (σ i) i)

lemma isRegularAt_mvPoly {ι σ : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {u : σ → X → ℂ} {x : X} (hu : ∀ s, IsRegularAt X (u s) x) (P : MvPolynomial σ ℂ) :
    IsRegularAt X (fun y => MvPolynomial.eval (fun s => u s y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using isRegularAt_const X c x
  | add p q hp hq =>
    have heq : (fun y => MvPolynomial.eval (fun s => u s y) (p + q)) =
        (fun y => MvPolynomial.eval (fun s => u s y) p) +
        (fun y => MvPolynomial.eval (fun s => u s y) q) := by ext y; simp
    rw [heq]; exact isRegularAt_add hp hq
  | mul_X p s hp =>
    have heq : (fun y => MvPolynomial.eval (fun s => u s y) (p * MvPolynomial.X s)) =
        (fun y => MvPolynomial.eval (fun s => u s y) p) * u s := by ext y; simp
    rw [heq]; exact isRegularAt_mul hp (hu s)

lemma isRegularMap_isOpen_preimage {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {Y : Set (ProjSpace ι₁)} {Z : Set (ProjSpace ι₂)} {f : Y → Z}
    (hf : IsRegularMap Y Z f) {V : Set (ProjSpace ι₂)}
    (hV : @IsOpen (ProjSpace ι₂) (projZariski ι₂) V) (y : Y) (hy : (f y).1 ∈ V) :
    ∃ W : Set (ProjSpace ι₁),
      @IsOpen (ProjSpace ι₁) (projZariski ι₁) W ∧ y.1 ∈ W ∧
      ∀ z : Y, z.1 ∈ W → (f z).1 ∈ V := by
  obtain ⟨U, k, G, hU, hyU, hG, hUG⟩ := hf y
  obtain ⟨m, P, hP, hfyP, hPV⟩ := (isOpen_iff_forall_basicOpen V).mp hV (f y).1 hy
  let Q : MvPolynomial ι₁ ℂ := MvPolynomial.aeval G P
  have hQ : Q.IsHomogeneous (k * m) := isHomogeneous_aeval hG hP
  have hiff : ∀ z : Y, z.1 ∈ U → ((f z).1 ∈ basicOpen P ↔ z.1 ∈ basicOpen Q) := by
    intro z hzU
    obtain ⟨hz, hfz⟩ := hUG z hzU
    have hev : MvPolynomial.eval z.1.rep Q =
        MvPolynomial.eval (fun j => MvPolynomial.eval z.1.rep (G j)) P :=
      eval_aeval_eq z.1.rep G P
    change MvPolynomial.eval (f z).1.rep P ≠ 0 ↔ MvPolynomial.eval z.1.rep Q ≠ 0
    rw [hev]; exact eval_rep_ne_zero_iff hP hfz.symm
  refine ⟨U ∩ basicOpen Q,
    @IsOpen.inter _ (projZariski ι₁) _ _ hU (isOpen_basicOpen hQ),
    ⟨hyU, (hiff y hyU).mp hfyP⟩, ?_⟩
  intro z ⟨hzU, hzQ⟩
  exact hPV ((hiff z hzU).mpr hzQ)

lemma isRegularAt_comp_map {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {Y : Set (ProjSpace ι₁)} {Z : Set (ProjSpace ι₂)} {f : Y → Z}
    (hf : IsRegularMap Y Z f) {φ : Z → ℂ} {y : Y}
    (hφ : IsRegularAt Z φ (f y)) :
    IsRegularAt Y (φ ∘ f) y := by
  obtain ⟨V, m, A, B, hV, hfyV, hA, hB, hAB⟩ := hφ
  obtain ⟨U, k, G, hU, hyU, hG, hUG⟩ := hf y
  obtain ⟨W, hW, hyW, hWV⟩ := isRegularMap_isOpen_preimage hf hV y hfyV
  refine ⟨U ∩ W, k * m, MvPolynomial.aeval G A, MvPolynomial.aeval G B,
    @IsOpen.inter _ (projZariski ι₁) _ _ hU hW, ⟨hyU, hyW⟩,
    isHomogeneous_aeval hG hA, isHomogeneous_aeval hG hB, ?_⟩
  intro z ⟨hzU, hzW⟩
  obtain ⟨hz, hfz⟩ := hUG z hzU
  obtain ⟨hBz, heq⟩ := hAB (f z) (hWV z hzW)
  have hevA := eval_aeval_eq z.1.rep G A
  have hevB := eval_aeval_eq z.1.rep G B
  refine ⟨?_, ?_⟩
  · rw [hevB]
    exact (eval_rep_ne_zero_iff hB hfz.symm).mp hBz
  · simp only [Function.comp_apply, heq, hevA, hevB]
    exact eval_rep_div_eq hA hB hfz.symm

lemma isRegularMap_comp {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {X : Set (ProjSpace ι₁)} {Y : Set (ProjSpace ι₂)} {Z : Set (ProjSpace ι₃)}
    {f : X → Y} {g : Y → Z} (hf : IsRegularMap X Y f) (hg : IsRegularMap Y Z g) :
    IsRegularMap X Z (g ∘ f) := by
  intro x
  obtain ⟨U₁, k₁, G₁, hU₁, hx₁, hG₁, hF₁⟩ := hf x
  obtain ⟨U₂, k₂, G₂, hU₂, hfx₂, hG₂, hF₂⟩ := hg (f x)
  obtain ⟨W, hW, hxW, hWU₂⟩ := isRegularMap_isOpen_preimage hf hU₂ x hfx₂
  refine ⟨U₁ ∩ W, k₁ * k₂, fun j => MvPolynomial.aeval G₁ (G₂ j),
    @IsOpen.inter _ (projZariski ι₁) _ _ hU₁ hW, ⟨hx₁, hxW⟩,
    fun j => isHomogeneous_aeval hG₁ (hG₂ j), ?_⟩
  intro z ⟨hz₁, hzW⟩
  obtain ⟨hv₁, hfz⟩ := hF₁ z hz₁
  obtain ⟨hv₂, hgz⟩ := hF₂ (f z) (hWU₂ z hzW)
  obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq hfz.symm
  have hrel : ∀ j, MvPolynomial.eval (f z).1.rep (G₂ j) =
      (c : ℂ) ^ k₂ * MvPolynomial.eval z.1.rep (MvPolynomial.aeval G₁ (G₂ j)) := by
    intro j
    rw [hc, eval_smul_homogeneous (hG₂ j), eval_aeval_eq]
  have hcpow : (c : ℂ) ^ k₂ ≠ 0 := pow_ne_zero k₂ c.ne_zero
  have hne : (fun j => MvPolynomial.eval z.1.rep (MvPolynomial.aeval G₁ (G₂ j))) ≠ 0 := by
    intro h0
    apply hv₂
    ext j
    rw [hrel j, congrFun h0 j]; simp
  refine ⟨hne, ?_⟩
  change (g (f z)).1 = _
  rw [hgz, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((c : ℂ) ^ k₂) hcpow, ?_⟩
  ext j; exact (hrel j).symm

lemma isRegularMap_of_global {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {Y : Set (ProjSpace ι₁)} {Z : Set (ProjSpace ι₂)} {f : Y → Z}
    (m : ℕ) (G : ι₂ → MvPolynomial ι₁ ℂ) (hG : ∀ j, (G j).IsHomogeneous m)
    (hf : ∀ z : Y, ∃ hz : (fun j => MvPolynomial.eval z.1.rep (G j)) ≠ 0,
      (f z).1 = Projectivization.mk ℂ (fun j => MvPolynomial.eval z.1.rep (G j)) hz) :
    IsRegularMap Y Z f :=
  fun _ => ⟨Set.univ, m, G, @isOpen_univ _ (projZariski ι₁), trivial, hG, fun z _ => hf z⟩

/-! ### Affine Zariski topology, irreducibility, and Krull dimension -/

abbrev affZariski (k : ℕ) : TopologicalSpace (Fin k → ℂ) :=
  TopologicalSpace.generateFrom
    {U | ∃ P : MvPolynomial (Fin k) ℂ, U = {u | MvPolynomial.eval u P ≠ 0}}

def affBasicOpen {k : ℕ} (P : MvPolynomial (Fin k) ℂ) : Set (Fin k → ℂ) :=
  {u | MvPolynomial.eval u P ≠ 0}

lemma isOpen_affBasicOpen {k : ℕ} (P : MvPolynomial (Fin k) ℂ) :
    @IsOpen (Fin k → ℂ) (affZariski k) (affBasicOpen P) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨P, rfl⟩

lemma isOpen_aff_iff {k : ℕ} (U : Set (Fin k → ℂ)) :
    @IsOpen (Fin k → ℂ) (affZariski k) U ↔
      ∀ u ∈ U, ∃ P : MvPolynomial (Fin k) ℂ, u ∈ affBasicOpen P ∧ affBasicOpen P ⊆ U := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  constructor
  · intro hU
    induction hU with
    | basic V hV =>
      obtain ⟨P, rfl⟩ := hV
      exact fun u hu => ⟨P, hu, Set.Subset.rfl⟩
    | univ =>
      exact fun _ _ => ⟨1, by simp [affBasicOpen], Set.subset_univ _⟩
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
      intro u ⟨hu₁, hu₂⟩
      obtain ⟨P₁, h₁, hs₁⟩ := ih₁ u hu₁
      obtain ⟨P₂, h₂, hs₂⟩ := ih₂ u hu₂
      refine ⟨P₁ * P₂, ?_, ?_⟩
      · simp only [affBasicOpen, map_mul]; exact mul_ne_zero h₁ h₂
      · intro v hv
        simp only [affBasicOpen, map_mul] at hv
        exact ⟨hs₁ (left_ne_zero_of_mul hv), hs₂ (right_ne_zero_of_mul hv)⟩
    | sUnion F _ ih =>
      intro u ⟨V, hVF, huV⟩
      obtain ⟨P, hP, hs⟩ := ih V hVF u huV
      exact ⟨P, hP, hs.trans (Set.subset_sUnion_of_mem hVF)⟩
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨P, huP, hs⟩ := h u hu
    exact Filter.mem_of_superset ((isOpen_affBasicOpen P).mem_nhds huP) hs

lemma isClosed_aff_eq_zeroLocus {k : ℕ} {Z : Set (Fin k → ℂ)}
    (hZ : @IsClosed (Fin k → ℂ) (affZariski k) Z) :
    Z = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z) := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  apply Set.Subset.antisymm
  · intro u hu P hP
    exact hP u hu
  · intro u hu
    by_contra huZ
    obtain ⟨P, huP, hsub⟩ := (isOpen_aff_iff Zᶜ).mp hZ.isOpen_compl u huZ
    have hmem : P ∈ MvPolynomial.vanishingIdeal ℂ Z := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv
      by_contra hne
      exact hsub hne hv
    exact huP (hu P hmem)

lemma mvPoly_eq_zero_of_eval_zero {k : ℕ} (P : MvPolynomial (Fin k) ℂ)
    (h : ∀ u : Fin k → ℂ, MvPolynomial.eval u P = 0) : P = 0 :=
  MvPolynomial.funext h

lemma isPreirreducible_aff_univ (k : ℕ) :
    @IsPreirreducible (Fin k → ℂ) (affZariski k) Set.univ := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro z₁ z₂ hz₁ hz₂ hunion
  rw [or_iff_not_imp_left]
  intro hnot₁
  have hex₁ : ∃ u₁, u₁ ∉ z₁ := by
    by_contra hall
    apply hnot₁
    intro u _
    by_contra hu
    exact hall ⟨u, hu⟩
  obtain ⟨u₁, hu₁⟩ := hex₁
  intro u₂ _
  by_contra hu₂
  obtain ⟨P₁, hP₁, hs₁⟩ := (isOpen_aff_iff z₁ᶜ).mp hz₁.isOpen_compl u₁ hu₁
  obtain ⟨P₂, hP₂, hs₂⟩ := (isOpen_aff_iff z₂ᶜ).mp hz₂.isOpen_compl u₂ hu₂
  have hprod : P₁ * P₂ = 0 := by
    apply mvPoly_eq_zero_of_eval_zero
    intro v
    rcases hunion (Set.mem_univ v) with hv | hv
    · have : MvPolynomial.eval v P₁ = 0 := by by_contra h; exact hs₁ h hv
      simp [this]
    · have : MvPolynomial.eval v P₂ = 0 := by by_contra h; exact hs₂ h hv
      simp [this]
  rcases mul_eq_zero.mp hprod with rfl | rfl
  · exact hP₁ (by simp)
  · exact hP₂ (by simp)

lemma isIrreducible_aff_open {k : ℕ} {U : Set (Fin k → ℂ)}
    (hU : @IsOpen (Fin k → ℂ) (affZariski k) U) (hne : U.Nonempty) :
    @IsIrreducible (Fin k → ℂ) (affZariski k) U := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  exact ⟨hne, (isPreirreducible_aff_univ k).open_subset hU (Set.subset_univ U)⟩

lemma mvPoly_eq_zero_of_open {k : ℕ} {U : Set (Fin k → ℂ)}
    (hU : @IsOpen (Fin k → ℂ) (affZariski k) U) (hne : U.Nonempty)
    {P : MvPolynomial (Fin k) ℂ} (hP : ∀ u ∈ U, MvPolynomial.eval u P = 0) :
    P = 0 := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨Q, huQ, hsub⟩ := (isOpen_aff_iff U).mp hU u₀ hu₀
  have hPQ : Q * P = 0 := by
    apply mvPoly_eq_zero_of_eval_zero
    intro v
    by_cases hv : MvPolynomial.eval v Q = 0
    · simp [hv]
    · simp [hP v (hsub hv)]
  have hQ0 : Q ≠ 0 := fun h0 => huQ (by simp [h0])
  exact (mul_eq_zero.mp hPQ).resolve_left hQ0

lemma continuous_aff_to_proj {ι : Type} [Fintype ι] {k : ℕ}
    {U : Set (Fin k → ℂ)} (G : ι → MvPolynomial (Fin k) ℂ)
    (f : U → ProjSpace ι)
    (hf : ∀ u : U, ∃ hu : (fun j => MvPolynomial.eval u.1 (G j)) ≠ 0,
      f u = Projectivization.mk ℂ (fun j => MvPolynomial.eval u.1 (G j)) hu) :
    @Continuous U (ProjSpace ι)
      (@TopologicalSpace.induced U (Fin k → ℂ) Subtype.val (affZariski k))
      (projZariski ι) f := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  refine continuous_generateFrom_iff.mpr ?_
  rintro V ⟨m, P, hP, rfl⟩
  refine isOpen_induced_iff.mpr ⟨affBasicOpen (MvPolynomial.aeval G P),
    isOpen_affBasicOpen _, ?_⟩
  ext u
  obtain ⟨hu, hfu⟩ := hf u
  have hev := eval_aeval_eq u.1 G P
  change MvPolynomial.eval u.1 (MvPolynomial.aeval G P) ≠ 0 ↔ MvPolynomial.eval (f u).rep P ≠ 0
  rw [hev]; exact (eval_rep_ne_zero_iff hP hfu.symm).symm

lemma isPrime_vanishingIdeal_of_isIrreducible {k : ℕ} {Z : Set (Fin k → ℂ)}
    (hZ : @IsIrreducible (Fin k → ℂ) (affZariski k) Z) :
    (MvPolynomial.vanishingIdeal ℂ Z).IsPrime := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨u, hu⟩ := hZ.nonempty
    have h1 : (1 : MvPolynomial (Fin k) ℂ) ∈ MvPolynomial.vanishingIdeal ℂ Z := by
      rw [htop]; trivial
    have : (1 : ℂ) = 0 := by simpa using (MvPolynomial.mem_vanishingIdeal_iff.mp h1) u hu
    exact one_ne_zero this
  · intro P Q hPQ
    by_contra hnot
    push Not at hnot
    obtain ⟨hP, hQ⟩ := hnot
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hP hQ hPQ
    push Not at hP hQ
    obtain ⟨u₁, hu₁, hPu₁⟩ := hP
    obtain ⟨u₂, hu₂, hQu₂⟩ := hQ
    have hopen : (Z ∩ (affBasicOpen P ∩ affBasicOpen Q)).Nonempty :=
      hZ.isPreirreducible _ _ (isOpen_affBasicOpen P) (isOpen_affBasicOpen Q)
        ⟨u₁, hu₁, hPu₁⟩ ⟨u₂, hu₂, hQu₂⟩
    obtain ⟨v, hvZ, hvP, hvQ⟩ := hopen
    exact mul_ne_zero hvP hvQ (by simpa using hPQ v hvZ)

lemma ringKrullDim_mvPoly_fin (k : ℕ) :
    ringKrullDim (MvPolynomial (Fin k) ℂ) = (k : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin]

lemma aff_krullDim_le (k : ℕ) :
    let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
    Order.krullDim (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) ≤ (k : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  let toPrime : TopologicalSpace.IrreducibleCloseds (Fin k → ℂ) →
      (PrimeSpectrum (MvPolynomial (Fin k) ℂ))ᵒᵈ := fun Z =>
    OrderDual.toDual ⟨MvPolynomial.vanishingIdeal ℂ Z.carrier,
      isPrime_vanishingIdeal_of_isIrreducible Z.isIrreducible⟩
  have hstrict : StrictMono toPrime := by
    intro Z₁ Z₂ hlt
    change MvPolynomial.vanishingIdeal ℂ Z₂.carrier < MvPolynomial.vanishingIdeal ℂ Z₁.carrier
    have hle : MvPolynomial.vanishingIdeal ℂ Z₂.carrier ≤
        MvPolynomial.vanishingIdeal ℂ Z₁.carrier :=
      MvPolynomial.vanishingIdeal_anti_mono hlt.le
    refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
    ext u
    have h1 : Z₁.carrier = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z₁.carrier) :=
      isClosed_aff_eq_zeroLocus Z₁.isClosed
    have h2 : Z₂.carrier = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z₂.carrier) :=
      isClosed_aff_eq_zeroLocus Z₂.isClosed
    change u ∈ Z₁.carrier ↔ u ∈ Z₂.carrier
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    rw [heq]
  have h1 : Order.krullDim (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) ≤
      Order.krullDim (PrimeSpectrum (MvPolynomial (Fin k) ℂ))ᵒᵈ :=
    Order.krullDim_le_of_strictMono toPrime hstrict
  have h2 : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin k) ℂ))ᵒᵈ =
      ringKrullDim (MvPolynomial (Fin k) ℂ) := Order.krullDim_orderDual.trans rfl
  exact h1.trans (h2.trans (ringKrullDim_mvPoly_fin k)).le

lemma zariskiDim_le_of_affine_cover {ι α : Type} [Fintype ι]
    (Z : Set (ProjSpace ι)) (k : ℕ) (U : α → Set (ProjSpace ι))
    (hopen : ∀ a, @IsOpen (ProjSpace ι) (projZariski ι) (U a))
    (hcov : ∀ z ∈ Z, ∃ a, z ∈ U a)
    (hhomeo : ∀ a, Nonempty (@Homeomorph {z : Z // z.1 ∈ U a} (Fin k → ℂ)
      (@TopologicalSpace.induced {z : Z // z.1 ∈ U a} Z Subtype.val (subspaceZariski Z))
      (affZariski k))) :
    zariskiDim Z ≤ (k : WithBot ℕ∞) := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  let _ : TopologicalSpace Z := subspaceZariski Z
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  dsimp only [zariskiDim]
  by_cases hneIC : Nonempty (TopologicalSpace.IrreducibleCloseds Z)
  · rw [Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun s => ?_)
    obtain ⟨z₀, hz₀⟩ := (s 0).isIrreducible.nonempty
    obtain ⟨a, ha⟩ := hcov z₀.1 z₀.2
    have hUa : IsOpen {z : Z | z.1 ∈ U a} := (hopen a).preimage continuous_subtype_val
    let e := (hhomeo a).some
    let f : Fin (s.length + 1) → TopologicalSpace.IrreducibleCloseds (Fin k → ℂ) := fun i =>
      { carrier := e '' {w : {z : Z // z.1 ∈ U a} | w.1 ∈ (s i).carrier}
        isIrreducible' := by
          have hne : ((s i).carrier ∩ {z : Z | z.1 ∈ U a}).Nonempty :=
            ⟨z₀, s.strictMono.monotone (Fin.zero_le i) hz₀, ha⟩
          have hirrZ : IsIrreducible ((s i).carrier ∩ {z : Z | z.1 ∈ U a}) :=
            ⟨hne, fun V₁ V₂ hV₁ hV₂ ⟨w₁, ⟨hw₁s, hw₁U⟩, hw₁V⟩ ⟨w₂, ⟨hw₂s, hw₂U⟩, hw₂V⟩ =>
              let ⟨y, hys, ⟨hyV₁, hyU⟩, hyV₂, _⟩ :=
                (s i).isIrreducible.isPreirreducible _ _ (hV₁.inter hUa) (hV₂.inter hUa)
                  ⟨w₁, hw₁s, hw₁V, hw₁U⟩ ⟨w₂, hw₂s, hw₂V, hw₂U⟩
              ⟨y, ⟨hys, hyU⟩, hyV₁, hyV₂⟩⟩
          have hirrSub : IsIrreducible {w : {z : Z // z.1 ∈ U a} | w.1 ∈ (s i).carrier} := by
            refine ⟨⟨⟨z₀, ha⟩, s.strictMono.monotone (Fin.zero_le i) hz₀⟩, ?_⟩
            intro V₁ V₂ hV₁ hV₂ ⟨w₁, hw₁, hw₁V⟩ ⟨w₂, hw₂, hw₂V⟩
            rw [isOpen_induced_iff] at hV₁ hV₂
            obtain ⟨W₁, hW₁, rfl⟩ := hV₁
            obtain ⟨W₂, hW₂, rfl⟩ := hV₂
            obtain ⟨z, ⟨hzs, hzU⟩, hzW₁, hzW₂⟩ := hirrZ.isPreirreducible W₁ W₂ hW₁ hW₂
              ⟨w₁.1, ⟨hw₁, w₁.2⟩, hw₁V⟩ ⟨w₂.1, ⟨hw₂, w₂.2⟩, hw₂V⟩
            exact ⟨⟨z, hzU⟩, hzs, hzW₁, hzW₂⟩
          exact hirrSub.image e e.continuous.continuousOn
        isClosed' := by
          rw [e.isClosed_image]
          exact (s i).isClosed.preimage continuous_subtype_val }
    have hf_mono : StrictMono f := by
      intro i j hij
      have hlt : s i < s j := s.strictMono hij
      have hle : f i ≤ f j := Set.image_mono fun w hw => hlt.le hw
      refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
      have hsub_eq : {w : {z : Z // z.1 ∈ U a} | w.1 ∈ (s i).carrier} =
          {w : {z : Z // z.1 ∈ U a} | w.1 ∈ (s j).carrier} :=
        e.injective.image_injective (congrArg TopologicalSpace.IrreducibleCloseds.carrier heq)
      have hinter : (s j).carrier ∩ {z : Z | z.1 ∈ U a} ⊆ (s i).carrier := by
        intro z ⟨hzj, hzU⟩
        have hw : (⟨z, hzU⟩ : {z : Z // z.1 ∈ U a}) ∈
            {w : {z : Z // z.1 ∈ U a} | w.1 ∈ (s j).carrier} := hzj
        rw [← hsub_eq] at hw
        exact hw
      have hjsub : (s j).carrier ⊆ (s i).carrier := by
        intro z hzj
        by_contra hzi
        have hne : ((s j).carrier ∩ ((s i).carrierᶜ ∩ {z : Z | z.1 ∈ U a})).Nonempty :=
          (s j).isIrreducible.isPreirreducible _ _ (s i).isClosed.isOpen_compl hUa
            ⟨z, hzj, hzi⟩ ⟨z₀, hlt.le (s.strictMono.monotone (Fin.zero_le i) hz₀), ha⟩
        obtain ⟨y, hyj, hyi, hyU⟩ := hne
        exact hyi (hinter ⟨hyj, hyU⟩)
      exact SetLike.coe_injective (Set.Subset.antisymm hlt.le hjsub)
    let s' : LTSeries (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) :=
      { length := s.length
        toFun := f
        step := fun i => hf_mono i.castSucc_lt_succ }
    have _ : Nonempty (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) := ⟨f 0⟩
    have hlen : (s.length : WithBot ℕ∞) ≤
        Order.krullDim (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) := by
      rw [Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun t :
        LTSeries (TopologicalSpace.IrreducibleCloseds (Fin k → ℂ)) => (t.length : ℕ∞)) s')
    exact WithBot.coe_le_coe.mp (hlen.trans (aff_krullDim_le k))
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds Z) := not_nonempty_iff.mp hneIC
    rw [Order.krullDim_eq_bot]; exact bot_le

lemma affineChartHomeo {ι : Type} [Fintype ι] {Z : Set (ProjSpace ι)} {k : ℕ}
    {a : ι} (G : ι → MvPolynomial (Fin k) ℂ)
    (φ : (Fin k → ℂ) → {z : Z // z.1 ∈ coordOpen a})
    (hφ : ∀ u : Fin k → ℂ, ∃ hu : (fun j => MvPolynomial.eval u (G j)) ≠ 0,
      (φ u).1.1 = Projectivization.mk ℂ (fun j => MvPolynomial.eval u (G j)) hu)
    (ψ : {z : Z // z.1 ∈ coordOpen a} → (Fin k → ℂ))
    (idx : Fin k → ι) (hψ : ∀ w i, ψ w i = w.1.1.rep (idx i) / w.1.1.rep a)
    (hleft : Function.LeftInverse ψ φ) (hright : Function.RightInverse ψ φ) :
    Nonempty (@Homeomorph {z : Z // z.1 ∈ coordOpen a} (Fin k → ℂ)
      (@TopologicalSpace.induced {z : Z // z.1 ∈ coordOpen a} Z Subtype.val (subspaceZariski Z))
      (affZariski k)) := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  let _ : TopologicalSpace Z := subspaceZariski Z
  let _ : TopologicalSpace {z : Z // z.1 ∈ coordOpen a} :=
    TopologicalSpace.induced Subtype.val (subspaceZariski Z)
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  have hcont_φ : Continuous φ := by
    rw [continuous_induced_rng, continuous_induced_rng]
    refine continuous_generateFrom_iff.mpr ?_
    rintro V ⟨m, P, hP, rfl⟩
    have hpre : (fun u => (φ u).1.1) ⁻¹' {x : ProjSpace ι | MvPolynomial.eval x.rep P ≠ 0} =
        affBasicOpen (MvPolynomial.aeval G P) := by
      ext u
      obtain ⟨hu, hfu⟩ := hφ u
      have hev := eval_aeval_eq u G P
      change MvPolynomial.eval (φ u).1.1.rep P ≠ 0 ↔
        MvPolynomial.eval u (MvPolynomial.aeval G P) ≠ 0
      rw [hev]; exact eval_rep_ne_zero_iff hP hfu.symm
    exact hpre ▸ isOpen_affBasicOpen _
  have hcont_ψ : Continuous ψ := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro V ⟨P, rfl⟩
    let d : ℕ := P.totalDegree
    let Ph : MvPolynomial ι ℂ :=
      ∑ m ∈ P.support, MvPolynomial.C (MvPolynomial.coeff m P) *
        (MvPolynomial.X a ^ (d - ∑ i : Fin k, m i) *
          ∏ i : Fin k, MvPolynomial.X (idx i) ^ m i)
    have hPh : Ph.IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum P.support _ d fun m hm => ?_
      have hle : ∑ i : Fin k, m i ≤ d := by
        have h1 : m.sum (fun _ e => e) ≤ d := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      have hXpow : ∀ (b : ι) (e : ℕ),
          (MvPolynomial.X b ^ e : MvPolynomial ι ℂ).IsHomogeneous e := by
        intro b e; simpa using (MvPolynomial.isHomogeneous_X ℂ b).pow e
      have h1 := hXpow a (d - ∑ i : Fin k, m i)
      have h2 : (∏ i : Fin k, (MvPolynomial.X (idx i) : MvPolynomial ι ℂ) ^ m i).IsHomogeneous
          (∑ i : Fin k, m i) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i => m i) fun i _ => hXpow (idx i) (m i)
      have h12 := h1.mul h2
      rw [Nat.sub_add_cancel hle] at h12
      exact h12.C_mul _
    have hpre : ψ ⁻¹' {u | MvPolynomial.eval u P ≠ 0} =
        (fun w : {z : Z // z.1 ∈ coordOpen a} => w.1.1) ⁻¹' basicOpen Ph := by
      ext w
      have hwa : w.1.1.rep a ≠ 0 := w.2
      have hev : MvPolynomial.eval w.1.1.rep Ph =
          w.1.1.rep a ^ d * MvPolynomial.eval (ψ w) P := by
        conv_rhs => rw [MvPolynomial.eval_eq']
        rw [Finset.mul_sum]
        simp only [Ph, map_sum, map_mul, MvPolynomial.eval_C, map_pow, map_prod,
          MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hle : ∑ i : Fin k, m i ≤ d := by
          have h1 : m.sum (fun _ e => e) ≤ d := MvPolynomial.le_totalDegree hm
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
        have hprod : w.1.1.rep a ^ (d - ∑ i : Fin k, m i) *
            ∏ i : Fin k, w.1.1.rep (idx i) ^ m i =
            w.1.1.rep a ^ d * ∏ i : Fin k, (ψ w i) ^ m i := by
          have hrw : ∏ i : Fin k, w.1.1.rep (idx i) ^ m i =
              (∏ i : Fin k, w.1.1.rep a ^ m i) * ∏ i : Fin k, (ψ w i) ^ m i := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hψ w i, ← mul_pow, mul_div_cancel₀ _ hwa]
          rw [hrw, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hprod, mul_left_comm]
      change MvPolynomial.eval (ψ w) P ≠ 0 ↔ MvPolynomial.eval w.1.1.rep Ph ≠ 0
      rw [hev]
      exact ⟨fun h => mul_ne_zero (pow_ne_zero d hwa) h, right_ne_zero_of_mul⟩
    rw [hpre]
    exact (isOpen_basicOpen hPh).preimage (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨{ toFun := ψ, invFun := φ, left_inv := hright, right_inv := hleft,
           continuous_toFun := hcont_ψ, continuous_invFun := hcont_φ }⟩

end ZariskiAndRegular

/-! ## Section 2. Point derivations, affine-chart tangent bundles, and automorphisms -/

section TangentAndCharts

lemma pi_single_dec {n : ℕ} (j : Fin n) :
    (@Pi.single (Fin n) (fun _ => ℂ) _ (fun a b => Classical.propDecidable (a = b)) j 1) =
      Pi.single j 1 := by
  ext k; by_cases h : k = j <;> simp [h]

lemma transitionEntry_eq {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {r : ℕ}
    {Fiber : X → Type} [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℂ (Fiber x)]
    (t₁ t₂ : LocalTriv X r Fiber) (i j : Fin r) {x : X}
    (h₁ : x.1 ∈ t₁.baseOpen) (h₂ : x.1 ∈ t₂.baseOpen) :
    transitionEntry t₁ t₂ i j x =
      ((t₂.frame x h₂).symm (t₁.frame x h₁ (Pi.single j 1))) i := by
  dsimp only [transitionEntry]
  rw [dif_pos (⟨h₁, h₂⟩ : x.1 ∈ t₁.baseOpen ∧ x.1 ∈ t₂.baseOpen), pi_single_dec]

lemma deriv_local {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) {φ₁ φ₂ : X → ℂ} {U : Set (ProjSpace ι)}
    (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x)
    (hU : @IsOpen (ProjSpace ι) (projZariski ι) U) (hx : x.1 ∈ U)
    (heq : ∀ y : X, y.1 ∈ U → φ₁ y = φ₂ y) :
    D.1 φ₁ = D.1 φ₂ :=
  D.2.1 φ₁ φ₂ U h₁ h₂ hU hx heq

lemma deriv_add {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) {φ₁ φ₂ : X → ℂ}
    (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x) :
    D.1 (φ₁ + φ₂) = D.1 φ₁ + D.1 φ₂ :=
  D.2.2.1 φ₁ φ₂ h₁ h₂

lemma deriv_smul {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) (c : ℂ) {φ : X → ℂ} (h : IsRegularAt X φ x) :
    D.1 (c • φ) = c * D.1 φ :=
  D.2.2.2.1 c φ h

lemma deriv_mul {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) {φ₁ φ₂ : X → ℂ}
    (h₁ : IsRegularAt X φ₁ x) (h₂ : IsRegularAt X φ₂ x) :
    D.1 (φ₁ * φ₂) = φ₁ x * D.1 φ₂ + φ₂ x * D.1 φ₁ :=
  D.2.2.2.2.1 φ₁ φ₂ h₁ h₂

lemma deriv_ext {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    {D₁ D₂ : ZariskiTangent X x}
    (h : ∀ φ : X → ℂ, IsRegularAt X φ x → D₁.1 φ = D₂.1 φ) : D₁ = D₂ := by
  apply Subtype.ext
  ext φ
  by_cases hφ : IsRegularAt X φ x
  · exact h φ hφ
  · rw [D₁.2.2.2.2.2 φ hφ, D₂.2.2.2.2.2 φ hφ]

lemma deriv_one {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) : D.1 (fun _ => 1) = 0 := by
  have hr : IsRegularAt X (fun _ => (1 : ℂ)) x := isRegularAt_const X 1 x
  have h1 : ((fun _ : X => (1 : ℂ)) * fun _ : X => (1 : ℂ)) = fun _ => 1 := by ext; simp
  have h2 := deriv_mul D hr hr
  rw [h1] at h2; simp only [one_mul] at h2
  linear_combination -h2

lemma deriv_const {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) (c : ℂ) : D.1 (fun _ => c) = 0 := by
  have heq : (fun _ : X => c) = c • fun _ : X => (1 : ℂ) := by ext; simp
  rw [heq, deriv_smul D c (isRegularAt_const X 1 x), deriv_one D, mul_zero]

lemma deriv_mvPoly {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) {N : ℕ} {u : Fin N → X → ℂ}
    (hu : ∀ i, IsRegularAt X (u i) x) (P : MvPolynomial (Fin N) ℂ) :
    D.1 (fun y => MvPolynomial.eval (fun i => u i y) P) =
      ∑ i : Fin N, MvPolynomial.eval (fun j => u j x) (MvPolynomial.pderiv i P) * D.1 (u i) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : (fun y : X => MvPolynomial.eval (fun i => u i y) (MvPolynomial.C c)) =
        fun _ => c := by ext; simp
    rw [hc, deriv_const]
    simp
  | add p q hp hq =>
    have hadd : (fun y : X => MvPolynomial.eval (fun i => u i y) (p + q)) =
        (fun y => MvPolynomial.eval (fun i => u i y) p) +
        (fun y => MvPolynomial.eval (fun i => u i y) q) := by ext; simp
    rw [hadd, deriv_add D (isRegularAt_mvPoly hu p) (isRegularAt_mvPoly hu q), hp, hq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_mul]
  | mul_X p j hp =>
    have hmul : (fun y : X => MvPolynomial.eval (fun i => u i y) (p * MvPolynomial.X j)) =
        (fun y => MvPolynomial.eval (fun i => u i y) p) * u j := by ext; simp
    rw [hmul, deriv_mul D (isRegularAt_mvPoly hu p) (hu j), hp, Finset.mul_sum]
    have hsum : ∀ i : Fin N,
        MvPolynomial.eval (fun k => u k x) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) *
          D.1 (u i) =
        (if j = i then MvPolynomial.eval (fun k => u k x) p * D.1 (u j) else 0) +
          u j x * (MvPolynomial.eval (fun k => u k x) (MvPolynomial.pderiv i p) * D.1 (u i)) := by
      intro i
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp only [if_true, Pi.single_eq_same, map_add, map_mul, map_one,
          MvPolynomial.eval_X]; ring
      · simp only [if_neg hij, Pi.single_eq_of_ne hij, map_add, map_mul, map_zero,
          MvPolynomial.eval_X]; ring
    simp_rw [hsum]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ j), add_comm]

lemma deriv_quotient_eq {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {x : X}
    (D : ZariskiTangent X x) {φ f g : X → ℂ} {U : Set (ProjSpace ι)}
    (hφ : IsRegularAt X φ x) (hf : IsRegularAt X f x) (hg : IsRegularAt X g x)
    (hU : @IsOpen (ProjSpace ι) (projZariski ι) U) (hx : x.1 ∈ U)
    (hgx : g x ≠ 0) (heq : ∀ y : X, y.1 ∈ U → g y ≠ 0 ∧ φ y = f y / g y) :
    D.1 φ = (D.1 f * g x - f x * D.1 g) / (g x ^ 2) := by
  have hprod : D.1 (g * φ) = D.1 f :=
    deriv_local D (isRegularAt_mul hg hφ) hf hU hx fun y hy => by
      obtain ⟨hgy, hφy⟩ := heq y hy
      simp [Pi.mul_apply, hφy, mul_div_cancel₀ _ hgy]
  rw [deriv_mul D hg hφ] at hprod
  have hφx : φ x = f x / g x := (heq x hx).2
  have hsolve : g x * D.1 φ = D.1 f - f x / g x * D.1 g := by
    rw [← hprod, hφx]; ring
  rw [eq_div_iff (pow_ne_zero 2 hgx)]
  calc
    D.1 φ * g x ^ 2 = (g x * D.1 φ) * g x := by ring
    _ = (D.1 f - f x / g x * D.1 g) * g x := by rw [hsolve]
    _ = D.1 f * g x - f x * D.1 g := by
      field_simp [hgx]

/-- Data of an algebraic affine chart `X ∩ coordOpen pivot ≅ C^N`. -/
structure AffineChartData {ι : Type} [Fintype ι] (X : Set (ProjSpace ι)) (N : ℕ) where
  pivot : ι
  idx : Fin N → ι
  poly : ι → MvPolynomial (Fin N) ℂ
  poly_pivot : poly pivot = 1
  poly_idx : ∀ i : Fin N, poly (idx i) = MvPolynomial.X i
  param_mem : ∀ u : Fin N → ℂ,
    ∃ hu : (fun j => MvPolynomial.eval u (poly j)) ≠ 0,
      Projectivization.mk ℂ (fun j => MvPolynomial.eval u (poly j)) hu ∈ X
  coord_recover : ∀ (x : X), x.1 ∈ coordOpen pivot → ∀ j : ι,
    x.1.rep j / x.1.rep pivot =
      MvPolynomial.eval (fun i => x.1.rep (idx i) / x.1.rep pivot) (poly j)

noncomputable def AffineChartData.coord {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (i : Fin N) (x : X) : ℂ :=
  x.1.rep (C.idx i) / x.1.rep C.pivot

noncomputable def AffineChartData.coords {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (x : X) : Fin N → ℂ :=
  fun i => C.coord i x

lemma AffineChartData.coord_isRegularAt {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (i : Fin N) {x : X} (hx : x.1 ∈ coordOpen C.pivot) :
    IsRegularAt X (C.coord i) x :=
  isRegularAt_coord_div (C.idx i) C.pivot hx

noncomputable def AffineChartData.param {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (u : Fin N → ℂ) : {x : X // x.1 ∈ coordOpen C.pivot} :=
  ⟨⟨Projectivization.mk ℂ (fun j => MvPolynomial.eval u (C.poly j)) (C.param_mem u).choose,
    (C.param_mem u).choose_spec⟩, by
    have h1 : MvPolynomial.eval u (C.poly C.pivot) ≠ 0 := by simp [C.poly_pivot]
    have h2 := (eval_rep_ne_zero_iff (P := MvPolynomial.X C.pivot)
      (MvPolynomial.isHomogeneous_X ℂ C.pivot)
      (v := fun j => MvPolynomial.eval u (C.poly j))
      (hv := (C.param_mem u).choose) rfl).mpr (by simpa using h1)
    simpa [coordOpen] using h2⟩

lemma AffineChartData.left_inv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (u : Fin N → ℂ) :
    C.coords (C.param u).1 = u := by
  ext i
  change (C.param u).1.1.rep (C.idx i) / (C.param u).1.1.rep C.pivot = u i
  rw [rep_div_eq_of_mk_eq (x := (C.param u).1.1) rfl, C.poly_idx, C.poly_pivot]
  simp

lemma AffineChartData.right_inv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (w : {x : X // x.1 ∈ coordOpen C.pivot}) :
    C.param (C.coords w.1) = w := by
  apply Subtype.ext
  apply Subtype.ext
  have hpiv : w.1.1.rep C.pivot ≠ 0 := w.2
  change Projectivization.mk ℂ _ _ = w.1.1
  rw [← Projectivization.mk_rep w.1.1, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (w.1.1.rep C.pivot)⁻¹ (inv_ne_zero hpiv), ?_⟩
  ext j
  change (w.1.1.rep C.pivot)⁻¹ * w.1.1.rep j = MvPolynomial.eval (C.coords w.1) (C.poly j)
  rw [← div_eq_inv_mul]
  exact C.coord_recover w.1 hpiv j

lemma AffineChartData.homeomorph {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) :
    Nonempty (@Homeomorph {x : X // x.1 ∈ coordOpen C.pivot} (Fin N → ℂ)
      (@TopologicalSpace.induced {x : X // x.1 ∈ coordOpen C.pivot} X Subtype.val
        (subspaceZariski X))
      (affZariski N)) :=
  affineChartHomeo C.poly C.param (fun u => ⟨(C.param_mem u).choose, rfl⟩)
    (fun w => C.coords w.1) C.idx (fun _ _ => rfl) C.left_inv C.right_inv

lemma AffineChartData.eval_homog_eq {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) {m : ℕ} {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous m)
    {y : X} (hy : y.1 ∈ coordOpen C.pivot) :
    MvPolynomial.eval y.1.rep P =
      y.1.rep C.pivot ^ m * MvPolynomial.eval (C.coords y) (MvPolynomial.aeval C.poly P) := by
  have hpiv : y.1.rep C.pivot ≠ 0 := hy
  have hvec : y.1.rep = y.1.rep C.pivot • fun j => MvPolynomial.eval (C.coords y) (C.poly j) := by
    ext j
    change y.1.rep j = y.1.rep C.pivot * MvPolynomial.eval (C.coords y) (C.poly j)
    have hrec : y.1.rep j / y.1.rep C.pivot = MvPolynomial.eval (C.coords y) (C.poly j) :=
      C.coord_recover y hy j
    rw [← hrec, mul_div_cancel₀ _ hpiv]
  rw [eval_aeval_eq, ← eval_smul_homogeneous hP, ← hvec]

lemma AffineChartData.ratio_eq_aeval {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) {m : ℕ} {A B : MvPolynomial ι ℂ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    {y : X} (hy : y.1 ∈ coordOpen C.pivot) (hBy : MvPolynomial.eval y.1.rep B ≠ 0) :
    MvPolynomial.eval (C.coords y) (MvPolynomial.aeval C.poly B) ≠ 0 ∧
    MvPolynomial.eval y.1.rep A / MvPolynomial.eval y.1.rep B =
      MvPolynomial.eval (C.coords y) (MvPolynomial.aeval C.poly A) /
        MvPolynomial.eval (C.coords y) (MvPolynomial.aeval C.poly B) := by
  have hpiv : y.1.rep C.pivot ^ m ≠ 0 := pow_ne_zero m hy
  rw [C.eval_homog_eq hA hy, C.eval_homog_eq hB hy]
  rw [C.eval_homog_eq hB hy] at hBy
  exact ⟨right_ne_zero_of_mul hBy, mul_div_mul_left _ _ hpiv⟩

lemma AffineChartData.param_preimage_open {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) {U : Set (ProjSpace ι)}
    (hU : @IsOpen (ProjSpace ι) (projZariski ι) U) :
    @IsOpen (Fin N → ℂ) (affZariski N) {u | (C.param u).1.1 ∈ U} := by
  let _ : TopologicalSpace (Fin N → ℂ) := affZariski N
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  obtain ⟨m, P, hP, huP, hPU⟩ := (isOpen_iff_forall_basicOpen U).mp hU _ hu
  have hmem : u ∈ affBasicOpen (MvPolynomial.aeval C.poly P) := by
    change MvPolynomial.eval u (MvPolynomial.aeval C.poly P) ≠ 0
    rw [eval_aeval_eq]
    exact (eval_rep_ne_zero_iff hP (x := (C.param u).1.1) rfl).mp huP
  refine Filter.mem_of_superset ((isOpen_affBasicOpen _).mem_nhds hmem) fun v hv => hPU ?_
  have hv' : MvPolynomial.eval v (MvPolynomial.aeval C.poly P) ≠ 0 := hv
  rw [eval_aeval_eq] at hv'
  exact (eval_rep_ne_zero_iff hP (x := (C.param v).1.1) rfl).mpr hv'

/-- Partial derivative along `i : Fin N` of an affine rational expression `p / q` at `u`. -/
noncomputable def ratPDeriv {N : ℕ} (i : Fin N) (p q : MvPolynomial (Fin N) ℂ)
    (u : Fin N → ℂ) : ℂ :=
  (MvPolynomial.eval u (MvPolynomial.pderiv i p) * MvPolynomial.eval u q -
    MvPolynomial.eval u p * MvPolynomial.eval u (MvPolynomial.pderiv i q)) /
    (MvPolynomial.eval u q ^ 2)

lemma ratPDeriv_congr {N : ℕ} (i : Fin N) {p₁ q₁ p₂ q₂ : MvPolynomial (Fin N) ℂ}
    {W : Set (Fin N → ℂ)} (hW : @IsOpen (Fin N → ℂ) (affZariski N) W)
    {u : Fin N → ℂ} (hu : u ∈ W)
    (hq₁ : MvPolynomial.eval u q₁ ≠ 0) (hq₂ : MvPolynomial.eval u q₂ ≠ 0)
    (heq : ∀ v ∈ W, MvPolynomial.eval v q₁ ≠ 0 ∧ MvPolynomial.eval v q₂ ≠ 0 ∧
      MvPolynomial.eval v p₁ / MvPolynomial.eval v q₁ =
        MvPolynomial.eval v p₂ / MvPolynomial.eval v q₂) :
    ratPDeriv i p₁ q₁ u = ratPDeriv i p₂ q₂ u := by
  have hpoly : p₁ * q₂ - p₂ * q₁ = 0 := by
    refine mvPoly_eq_zero_of_open hW ⟨u, hu⟩ fun v hv => ?_
    obtain ⟨h1, h2, h3⟩ := heq v hv
    rw [div_eq_div_iff h1 h2] at h3
    simp [h3]
  have hval : MvPolynomial.eval u p₁ * MvPolynomial.eval u q₂ =
      MvPolynomial.eval u p₂ * MvPolynomial.eval u q₁ := by
    have := (heq u hu).2.2
    exact (div_eq_div_iff hq₁ hq₂).mp this
  have hpd : MvPolynomial.eval u (MvPolynomial.pderiv i (p₁ * q₂ - p₂ * q₁)) = 0 := by
    rw [hpoly]; simp
  simp only [map_sub, MvPolynomial.pderiv_mul, map_add, map_mul] at hpd
  simp only [ratPDeriv]
  rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
  linear_combination (MvPolynomial.eval u q₁ * MvPolynomial.eval u q₂) * hpd -
    (MvPolynomial.eval u (MvPolynomial.pderiv i q₁) * MvPolynomial.eval u q₂ +
      MvPolynomial.eval u q₁ * MvPolynomial.eval u (MvPolynomial.pderiv i q₂)) * hval

/-- The `i`-th coordinate basis derivation on `X ∩ coordOpen C.pivot`. -/
noncomputable def AffineChartData.partialFun {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {N : ℕ} (C : AffineChartData X N) (i : Fin N) (x : X) (φ : X → ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if h : IsRegularAt X φ x then
    let A := h.choose_spec.choose_spec.choose
    let B := h.choose_spec.choose_spec.choose_spec.choose
    ratPDeriv i (MvPolynomial.aeval C.poly A) (MvPolynomial.aeval C.poly B) (C.coords x)
  else 0

lemma AffineChartData.partialFun_eq {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (i : Fin N) {x : X} (hx : x.1 ∈ coordOpen C.pivot)
    {φ : X → ℂ} {U : Set (ProjSpace ι)} {m : ℕ} {A B : MvPolynomial ι ℂ}
    (hU : @IsOpen (ProjSpace ι) (projZariski ι) U) (hxU : x.1 ∈ U)
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hAB : ∀ y : X, y.1 ∈ U →
      MvPolynomial.eval y.1.rep B ≠ 0 ∧
      φ y = MvPolynomial.eval y.1.rep A / MvPolynomial.eval y.1.rep B) :
    C.partialFun i x φ =
      ratPDeriv i (MvPolynomial.aeval C.poly A) (MvPolynomial.aeval C.poly B) (C.coords x) := by
  have hreg : IsRegularAt X φ x := ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩
  simp only [AffineChartData.partialFun, dif_pos hreg]
  set U₀ := hreg.choose
  set m₀ := hreg.choose_spec.choose
  set A₀ := hreg.choose_spec.choose_spec.choose
  set B₀ := hreg.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨hU₀, hxU₀, hA₀, hB₀, hAB₀⟩ := hreg.choose_spec.choose_spec.choose_spec.choose_spec
  let W : Set (Fin N → ℂ) := {u | (C.param u).1.1 ∈ U₀ ∩ U}
  have hW : @IsOpen (Fin N → ℂ) (affZariski N) W :=
    C.param_preimage_open (@IsOpen.inter _ (projZariski ι) _ _ hU₀ hU)
  have hxW : C.coords x ∈ W := by
    change (C.param (C.coords (⟨x, hx⟩ : {y : X // y.1 ∈ coordOpen C.pivot}).1)).1.1 ∈ U₀ ∩ U
    rw [C.right_inv ⟨x, hx⟩]
    exact ⟨hxU₀, hxU⟩
  have hq₀ := (C.ratio_eq_aeval hA₀ hB₀ hx (hAB₀ x hxU₀).1).1
  have hq := (C.ratio_eq_aeval hA hB hx (hAB x hxU).1).1
  refine ratPDeriv_congr i hW hxW hq₀ hq fun v ⟨hv₀, hv⟩ => ?_
  have hpv : (C.param v).1.1 ∈ coordOpen C.pivot := (C.param v).2
  obtain ⟨h1, hr1⟩ := C.ratio_eq_aeval hA₀ hB₀ hpv (hAB₀ (C.param v).1 hv₀).1
  obtain ⟨h2, hr2⟩ := C.ratio_eq_aeval hA hB hpv (hAB (C.param v).1 hv).1
  rw [C.left_inv v] at h1 h2 hr1 hr2
  refine ⟨h1, h2, ?_⟩
  rw [← hr1, ← (hAB₀ (C.param v).1 hv₀).2, (hAB (C.param v).1 hv).2, hr2]

lemma AffineChartData.partialFun_eq_poly {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (i : Fin N) {x : X} (hx : x.1 ∈ coordOpen C.pivot)
    (P : MvPolynomial (Fin N) ℂ) :
    C.partialFun i x (fun y => MvPolynomial.eval (C.coords y) P) =
      MvPolynomial.eval (C.coords x) (MvPolynomial.pderiv i P) := by
  let φ : X → ℂ := fun y => MvPolynomial.eval (C.coords y) P
  have hφ : IsRegularAt X φ x := isRegularAt_mvPoly (fun j => C.coord_isRegularAt j hx) P
  obtain ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩ := hφ
  rw [C.partialFun_eq i hx hU hxU hA hB hAB]
  let W : Set (Fin N → ℂ) := {u | (C.param u).1.1 ∈ U}
  have hW : @IsOpen (Fin N → ℂ) (affZariski N) W := C.param_preimage_open hU
  have hxW : C.coords x ∈ W := by
    change (C.param (C.coords (⟨x, hx⟩ : {y : X // y.1 ∈ coordOpen C.pivot}).1)).1.1 ∈ U
    rw [C.right_inv ⟨x, hx⟩]; exact hxU
  have hq := (C.ratio_eq_aeval hA hB hx (hAB x hxU).1).1
  have hcr := ratPDeriv_congr i (p₂ := P) (q₂ := 1) hW hxW hq (by simp) fun v hv => by
    obtain ⟨h1, hr1⟩ := C.ratio_eq_aeval hA hB (C.param v).2 (hAB (C.param v).1 hv).1
    rw [C.left_inv v] at h1 hr1
    refine ⟨h1, by simp, ?_⟩
    rw [← hr1, ← (hAB (C.param v).1 hv).2]
    simp [φ, C.left_inv v]
  rw [hcr]
  simp [ratPDeriv]

noncomputable def AffineChartData.partialDeriv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {N : ℕ} (C : AffineChartData X N) (i : Fin N) (x : X) (hx : x.1 ∈ coordOpen C.pivot) :
    ZariskiTangent X x :=
  ⟨C.partialFun i x, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ₁ φ₂ U r₁ r₂ hU hxU heq
      obtain ⟨U₁, m₁, A₁, B₁, hU₁, hx₁, hA₁, hB₁, hF₁⟩ := r₁
      have hU' := @IsOpen.inter _ (projZariski ι) _ _ hU₁ hU
      have h1 := C.partialFun_eq i hx hU₁ hx₁ hA₁ hB₁ hF₁
      have h2 := C.partialFun_eq i (φ := φ₂) hx hU' ⟨hx₁, hxU⟩ hA₁ hB₁
        fun y ⟨hy₁, hyU⟩ => ⟨(hF₁ y hy₁).1, (heq y hyU).symm.trans (hF₁ y hy₁).2⟩
      exact h1.trans h2.symm
    · intro φ₁ φ₂ r₁ r₂
      obtain ⟨U₁, m₁, A₁, B₁, hU₁, hx₁, hA₁, hB₁, hF₁⟩ := r₁
      obtain ⟨U₂, m₂, A₂, B₂, hU₂, hx₂, hA₂, hB₂, hF₂⟩ := r₂
      rw [C.partialFun_eq i hx hU₁ hx₁ hA₁ hB₁ hF₁,
        C.partialFun_eq i hx hU₂ hx₂ hA₂ hB₂ hF₂,
        C.partialFun_eq i (φ := φ₁ + φ₂) (A := A₁ * B₂ + B₁ * A₂) (B := B₁ * B₂) hx
          (@IsOpen.inter _ (projZariski ι) _ _ hU₁ hU₂) ⟨hx₁, hx₂⟩
          ((hA₁.mul hB₂).add (hB₁.mul hA₂)) (hB₁.mul hB₂) fun y ⟨hy₁, hy₂⟩ =>
            ⟨by simp [(hF₁ y hy₁).1, (hF₂ y hy₂).1], by
              simp only [Pi.add_apply, (hF₁ y hy₁).2, (hF₂ y hy₂).2, map_add, map_mul]
              exact div_add_div _ _ (hF₁ y hy₁).1 (hF₂ y hy₂).1⟩]
      have hq₁ := (C.ratio_eq_aeval hA₁ hB₁ hx (hF₁ x hx₁).1).1
      have hq₂ := (C.ratio_eq_aeval hA₂ hB₂ hx (hF₂ x hx₂).1).1
      have hq₁₂ : MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₁) *
          MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₂) ≠ 0 := mul_ne_zero hq₁ hq₂
      simp only [ratPDeriv, map_add, map_mul, MvPolynomial.pderiv_mul]
      rw [div_add_div _ _ (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂),
        div_eq_div_iff (pow_ne_zero 2 hq₁₂)
          (mul_ne_zero (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂))]
      ring
    · intro c φ r
      obtain ⟨U, m, A, B, hU, hxU, hA, hB, hF⟩ := r
      rw [C.partialFun_eq i hx hU hxU hA hB hF,
        C.partialFun_eq i (φ := c • φ) (A := MvPolynomial.C c * A) (B := B) hx
          hU hxU (hA.C_mul c) hB fun y hy =>
            ⟨(hF y hy).1, by simp [Pi.smul_apply, (hF y hy).2, mul_div_assoc]⟩]
      simp only [ratPDeriv, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.pderiv_mul]
      have hc0 : MvPolynomial.pderiv i (MvPolynomial.C c : MvPolynomial (Fin N) ℂ) = 0 :=
        MvPolynomial.pderiv_C
      have hs1 : c • (1 : MvPolynomial (Fin N) ℂ) = MvPolynomial.C c :=
        MvPolynomial.C_eq_smul_one.symm
      simp only [hs1, hc0, map_add, map_mul, map_zero, MvPolynomial.eval_C]
      ring
    · intro φ₁ φ₂ r₁ r₂
      obtain ⟨U₁, m₁, A₁, B₁, hU₁, hx₁, hA₁, hB₁, hF₁⟩ := r₁
      obtain ⟨U₂, m₂, A₂, B₂, hU₂, hx₂, hA₂, hB₂, hF₂⟩ := r₂
      obtain ⟨hq₁, hr₁⟩ := C.ratio_eq_aeval hA₁ hB₁ hx (hF₁ x hx₁).1
      obtain ⟨hq₂, hr₂⟩ := C.ratio_eq_aeval hA₂ hB₂ hx (hF₂ x hx₂).1
      rw [(hF₁ x hx₁).2, hr₁, (hF₂ x hx₂).2, hr₂,
        C.partialFun_eq i hx hU₁ hx₁ hA₁ hB₁ hF₁,
        C.partialFun_eq i hx hU₂ hx₂ hA₂ hB₂ hF₂,
        C.partialFun_eq i (φ := φ₁ * φ₂) (A := A₁ * A₂) (B := B₁ * B₂) hx
          (@IsOpen.inter _ (projZariski ι) _ _ hU₁ hU₂) ⟨hx₁, hx₂⟩
          (hA₁.mul hA₂) (hB₁.mul hB₂) fun y ⟨hy₁, hy₂⟩ =>
            ⟨by simp [(hF₁ y hy₁).1, (hF₂ y hy₂).1],
             by simp [Pi.mul_apply, (hF₁ y hy₁).2, (hF₂ y hy₂).2, div_mul_div_comm]⟩]
      have hq₁₂ : MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₁) *
          MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₂) ≠ 0 := mul_ne_zero hq₁ hq₂
      simp only [ratPDeriv, map_mul, MvPolynomial.pderiv_mul]
      have hsq₁ : MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₁) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hq₁
      have hsq₂ : MvPolynomial.eval (C.coords x) (MvPolynomial.aeval C.poly B₂) ^ 2 ≠ 0 :=
        pow_ne_zero 2 hq₂
      rw [div_mul_div_comm, div_mul_div_comm,
        div_add_div _ _ (mul_ne_zero hq₁ hsq₂) (mul_ne_zero hq₂ hsq₁),
        div_eq_div_iff (pow_ne_zero 2 hq₁₂)
          (mul_ne_zero (mul_ne_zero hq₁ hsq₂) (mul_ne_zero hq₂ hsq₁))]
      simp only [map_add, map_mul]; ring
    · intro φ hnr
      simp [AffineChartData.partialFun, dif_neg hnr]⟩

lemma AffineChartData.partialDeriv_coord {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (i j : Fin N) {x : X} (hx : x.1 ∈ coordOpen C.pivot) :
    (C.partialDeriv i x hx).1 (C.coord j) = if j = i then 1 else 0 := by
  have heq : C.coord j = fun y : X => MvPolynomial.eval (C.coords y) (MvPolynomial.X j) := by
    ext y; simp [AffineChartData.coords]
  change C.partialFun i x (C.coord j) = _
  rw [heq, C.partialFun_eq_poly i hx (MvPolynomial.X j), MvPolynomial.pderiv_X]
  by_cases h : j = i
  · subst h; simp [Pi.single_eq_same]
  · rw [if_neg h, Pi.single_eq_of_ne (M := fun _ : Fin N => MvPolynomial (Fin N) ℂ) h, map_zero]

lemma AffineChartData.deriv_expand {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) {x : X} (hx : x.1 ∈ coordOpen C.pivot)
    (D : ZariskiTangent X x) :
    D = ∑ i : Fin N, D.1 (C.coord i) • C.partialDeriv i x hx := by
  refine deriv_ext fun φ hφ => ?_
  rcases hφ with ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩
  have hφ : IsRegularAt X φ x := ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩
  let p := MvPolynomial.aeval C.poly A
  let q := MvPolynomial.aeval C.poly B
  let f : X → ℂ := fun y => MvPolynomial.eval (C.coords y) p
  let g : X → ℂ := fun y => MvPolynomial.eval (C.coords y) q
  have hu : ∀ i, IsRegularAt X (C.coord i) x := fun i => C.coord_isRegularAt i hx
  have hU' := @IsOpen.inter _ (projZariski ι) _ _ hU (isOpen_coordOpen C.pivot)
  have hgx : g x ≠ 0 := (C.ratio_eq_aeval hA hB hx (hAB x hxU).1).1
  have hDφ : D.1 φ = (D.1 f * g x - f x * D.1 g) / (g x ^ 2) :=
    deriv_quotient_eq D hφ (isRegularAt_mvPoly hu p) (isRegularAt_mvPoly hu q)
      hU' ⟨hxU, hx⟩ hgx fun y ⟨hyU, hyp⟩ => by
        obtain ⟨h1, h2⟩ := C.ratio_eq_aeval hA hB hyp (hAB y hyU).1
        exact ⟨h1, (hAB y hyU).2.trans h2⟩
  have hdf := deriv_mvPoly D hu p
  have hdg := deriv_mvPoly D hu q
  change D.1 f = _ at hdf; change D.1 g = _ at hdg
  rw [hDφ, hdf, hdg]
  change _ = _
  have hrhs : (∑ i : Fin N, D.1 (C.coord i) • C.partialDeriv i x hx).1 φ =
      ∑ i : Fin N, D.1 (C.coord i) * ratPDeriv i p q (C.coords x) := by
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact C.partialFun_eq i hx hU hxU hA hB hAB
  rw [hrhs]
  have hfc : ∀ R : MvPolynomial (Fin N) ℂ,
      MvPolynomial.eval (fun j => C.coord j x) R = MvPolynomial.eval (C.coords x) R :=
    fun _ => rfl
  simp only [ratPDeriv, f, g, hfc, mul_div_assoc', ← Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The canonical coordinate trivialization of `TX` over `X ∩ coordOpen C.pivot`. -/
noncomputable def AffineChartData.toLocalTriv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    {N : ℕ} (C : AffineChartData X N) : LocalTriv X N (ZariskiTangent X) where
  baseOpen := coordOpen C.pivot
  isOpen_base := isOpen_coordOpen C.pivot
  frame x hx :=
    { toFun := fun v => ∑ i : Fin N, v i • C.partialDeriv i x hx
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.smul_sum, mul_smul]
      invFun := fun D i => D.1 (C.coord i)
      left_inv := fun v => by
        ext j
        change (∑ i : Fin N, v i • C.partialDeriv i x hx).1 (C.coord j) = v j
        rw [Submodule.coe_sum]; simp only [SetLike.val_smul]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, C.partialDeriv_coord _ j hx]
        simp
      right_inv := fun D => (C.deriv_expand hx D).symm }

lemma AffineChartData.frame_single {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (x : X) (hx : x.1 ∈ coordOpen C.pivot) (j : Fin N) :
    C.toLocalTriv.frame x hx (Pi.single j 1) = C.partialDeriv j x hx := by
  change ∑ i : Fin N, (Pi.single j (1 : ℂ) : Fin N → ℂ) i • C.partialDeriv i x hx = _
  rw [Fintype.sum_eq_single j fun i hij => by simp [Pi.single_eq_of_ne hij]]
  simp

lemma AffineChartData.frame_symm_apply {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) (x : X) (hx : x.1 ∈ coordOpen C.pivot)
    (D : ZariskiTangent X x) (i : Fin N) :
    (C.toLocalTriv.frame x hx).symm D i = D.1 (C.coord i) :=
  rfl

lemma AffineChartData.mem_tangentTrivs {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C : AffineChartData X N) : C.toLocalTriv ∈ tangentTrivs X N := by
  intro V φ j hV hVsub hφ x hxV
  have hxp : x.1 ∈ coordOpen C.pivot := hVsub hxV
  obtain ⟨U, m, A, B, hU, hxU, hA, hB, hAB⟩ := hφ x hxV
  let p := MvPolynomial.aeval C.poly A
  let q := MvPolynomial.aeval C.poly B
  have hu : ∀ i, IsRegularAt X (C.coord i) x := fun i => C.coord_isRegularAt i hxp
  have hnum : IsRegularAt X (fun y =>
      MvPolynomial.eval (C.coords y) (MvPolynomial.pderiv j p) * MvPolynomial.eval (C.coords y) q -
      MvPolynomial.eval (C.coords y) p * MvPolynomial.eval (C.coords y) (MvPolynomial.pderiv j q))
      x :=
    isRegularAt_sub
      (isRegularAt_mul (isRegularAt_mvPoly hu _) (isRegularAt_mvPoly hu _))
      (isRegularAt_mul (isRegularAt_mvPoly hu _) (isRegularAt_mvPoly hu _))
  have hq_ne : MvPolynomial.eval (C.coords x) q ≠ 0 :=
    (C.ratio_eq_aeval hA hB hxp (hAB x hxU).1).1
  have hden : IsRegularAt X (fun y => (MvPolynomial.eval (C.coords y) q ^ 2)⁻¹) x :=
    isRegularAt_inv (isRegularAt_pow (isRegularAt_mvPoly hu q) 2) (pow_ne_zero 2 hq_ne)
  have hrat : IsRegularAt X (fun y => ratPDeriv j p q (C.coords y)) x := by
    have heq : (fun y => ratPDeriv j p q (C.coords y)) =
        (fun y =>
          MvPolynomial.eval (C.coords y) (MvPolynomial.pderiv j p) *
            MvPolynomial.eval (C.coords y) q -
          MvPolynomial.eval (C.coords y) p *
            MvPolynomial.eval (C.coords y) (MvPolynomial.pderiv j q)) *
        (fun y => (MvPolynomial.eval (C.coords y) q ^ 2)⁻¹) := by
      ext y; simp [ratPDeriv, div_eq_mul_inv]
    rw [heq]; exact isRegularAt_mul hnum hden
  refine isRegularAt_congr hrat (@IsOpen.inter _ (projZariski ι) _ _ hV hU) ⟨hxV, hxU⟩ ?_
  intro y ⟨hyV, hyU⟩
  have hyp : y.1 ∈ C.toLocalTriv.baseOpen := hVsub hyV
  have hif : (let _ := Classical.propDecidable
      if hx : y.1 ∈ C.toLocalTriv.baseOpen then
        (C.toLocalTriv.frame y hx (Pi.single j 1)).1 φ else 0) =
      (C.partialDeriv j y hyp).1 φ := by
    dsimp only; rw [dif_pos hyp, pi_single_dec, C.frame_single y hyp j]
  exact hif.trans (C.partialFun_eq j hyp hU hyU hA hB hAB)

lemma AffineChartData.transition_apply {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (C₁ C₂ : AffineChartData X N) (i j : Fin N) {x : X}
    (h₁ : x.1 ∈ coordOpen C₁.pivot) (h₂ : x.1 ∈ coordOpen C₂.pivot) :
    transitionEntry C₁.toLocalTriv C₂.toLocalTriv i j x =
      ratPDeriv j (C₁.poly (C₂.idx i)) (C₁.poly C₂.pivot) (C₁.coords x) := by
  rw [transitionEntry_eq _ _ i j h₁ h₂, C₁.frame_single x h₁ j, C₂.frame_symm_apply]
  have h1 := C₁.partialFun_eq j (φ := C₂.coord i) h₁ (isOpen_coordOpen C₂.pivot) h₂
    (MvPolynomial.isHomogeneous_X ℂ (C₂.idx i)) (MvPolynomial.isHomogeneous_X ℂ C₂.pivot)
    fun y hy => ⟨by simpa [coordOpen] using hy, by simp [AffineChartData.coord]⟩
  change C₁.partialFun j x (C₂.coord i) = _
  rw [h1, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- Transition cocycle identity for `LocalTriv`s on triple overlaps. -/
lemma transitionEntry_cocycle {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {r : ℕ}
    {Fiber : X → Type} [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℂ (Fiber x)]
    (t₁ t₂ t₃ : LocalTriv X r Fiber) {x : X}
    (h₁ : x.1 ∈ t₁.baseOpen) (h₂ : x.1 ∈ t₂.baseOpen) (h₃ : x.1 ∈ t₃.baseOpen)
    (i j : Fin r) :
    transitionEntry t₁ t₃ i j x =
      ∑ k : Fin r, transitionEntry t₂ t₃ i k x * transitionEntry t₁ t₂ k j x := by
  have hexp : ∀ (f : (Fin r → ℂ) ≃ₗ[ℂ] Fiber x) (w : Fiber x),
      w = ∑ k : Fin r, (f.symm w k) • f (Pi.single k 1) := by
    intro f w
    apply f.symm.injective
    rw [map_sum]
    ext m
    simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single m fun k hk => by simp [Pi.single_eq_of_ne' hk]]
    simp
  rw [transitionEntry_eq _ _ i j h₁ h₃,
    hexp (t₂.frame x h₂) (t₁.frame x h₁ (Pi.single j 1)), map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [transitionEntry_eq _ _ i k h₂ h₃, transitionEntry_eq _ _ k j h₁ h₂, mul_comm]

lemma transitionEntry_self {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {r : ℕ}
    {Fiber : X → Type} [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℂ (Fiber x)]
    (t : LocalTriv X r Fiber) {x : X} (hx : x.1 ∈ t.baseOpen) (i j : Fin r) :
    transitionEntry t t i j x = if i = j then 1 else 0 := by
  rw [transitionEntry_eq _ _ i j hx hx, LinearEquiv.symm_apply_apply]
  by_cases h : i = j <;> simp [h]

lemma transitionMatrix_mul {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {r : ℕ}
    {Fiber : X → Type} [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℂ (Fiber x)]
    (t₁ t₂ t₃ : LocalTriv X r Fiber) {x : X}
    (h₁ : x.1 ∈ t₁.baseOpen) (h₂ : x.1 ∈ t₂.baseOpen) (h₃ : x.1 ∈ t₃.baseOpen) :
    Matrix.of (fun i j => transitionEntry t₁ t₃ i j x) =
      Matrix.of (fun i k => transitionEntry t₂ t₃ i k x) *
        Matrix.of (fun k j => transitionEntry t₁ t₂ k j x) := by
  ext i j
  simp [Matrix.mul_apply, transitionEntry_cocycle t₁ t₂ t₃ h₁ h₂ h₃ i j]

lemma transitionMatrix_det_ne_zero {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {r : ℕ}
    {Fiber : X → Type} [∀ x, AddCommGroup (Fiber x)] [∀ x, Module ℂ (Fiber x)]
    (t₁ t₂ : LocalTriv X r Fiber) {x : X}
    (h₁ : x.1 ∈ t₁.baseOpen) (h₂ : x.1 ∈ t₂.baseOpen) :
    (Matrix.of (fun i j => transitionEntry t₁ t₂ i j x)).det ≠ 0 := by
  have hmul := transitionMatrix_mul t₁ t₂ t₁ h₁ h₂ h₁
  have hone :
      Matrix.of (fun i j => transitionEntry t₁ t₁ i j x) = (1 : Matrix (Fin r) (Fin r) ℂ) := by
    ext i j; simp [transitionEntry_self t₁ h₁, Matrix.one_apply]
  rw [hone] at hmul
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_one, Matrix.det_mul] at hdet
  exact right_ne_zero_of_mul (hdet.symm.trans_ne one_ne_zero)

/-- Build the canonical tangent bundle `AlgVecBundle X N (ZariskiTangent X)` from a covering
family of algebraic affine charts. -/
noncomputable def mkTangentBundleOfCharts {ι α : Type} [Fintype ι]
    (X : Set (ProjSpace ι)) (N : ℕ) (C : α → AffineChartData X N)
    (hcov : ∀ x : X, ∃ a : α, x.1 ∈ coordOpen (C a).pivot) :
    AlgVecBundle X N (ZariskiTangent X) where
  trivs := tangentTrivs X N
  covers x := by
    obtain ⟨a, ha⟩ := hcov x
    exact ⟨(C a).toLocalTriv, (C a).mem_tangentTrivs, ha⟩
  compat t₁ ht₁ t₂ ht₂ i j x hx := by
    obtain ⟨hx₁, hx₂⟩ := hx
    obtain ⟨a, ha⟩ := hcov x
    let V : Set (ProjSpace ι) := (t₁.baseOpen ∩ t₂.baseOpen) ∩ coordOpen (C a).pivot
    have hV : @IsOpen (ProjSpace ι) (projZariski ι) V :=
      @IsOpen.inter _ (projZariski ι) _ _
        (@IsOpen.inter _ (projZariski ι) _ _ t₁.isOpen_base t₂.isOpen_base)
        (isOpen_coordOpen (C a).pivot)
    have hxV : x.1 ∈ V := ⟨⟨hx₁, hx₂⟩, ha⟩
    have hA_reg : ∀ k m : Fin N,
        IsRegularAt X (transitionEntry t₁ (C a).toLocalTriv k m) x := by
      intro k m
      have hcoord : IsRegularOn X V ((C a).coord k) := fun y hy =>
        (C a).coord_isRegularAt k hy.2
      have hd := ht₁ V ((C a).coord k) m hV (fun y hy => hy.1.1) hcoord x hxV
      refine isRegularAt_congr hd hV hxV fun y hy => ?_
      have h12 : y.1 ∈ t₁.baseOpen ∧ y.1 ∈ (C a).toLocalTriv.baseOpen := ⟨hy.1.1, hy.2⟩
      dsimp only [transitionEntry]
      rw [dif_pos h12, dif_pos hy.1.1]; rfl
    have hB_reg : ∀ k m : Fin N,
        IsRegularAt X (transitionEntry t₂ (C a).toLocalTriv k m) x := by
      intro k m
      have hcoord : IsRegularOn X V ((C a).coord k) := fun y hy =>
        (C a).coord_isRegularAt k hy.2
      have hd := ht₂ V ((C a).coord k) m hV (fun y hy => hy.1.2) hcoord x hxV
      refine isRegularAt_congr hd hV hxV fun y hy => ?_
      have h12 : y.1 ∈ t₂.baseOpen ∧ y.1 ∈ (C a).toLocalTriv.baseOpen := ⟨hy.1.2, hy.2⟩
      dsimp only [transitionEntry]
      rw [dif_pos h12, dif_pos hy.1.2]; rfl
    let Bmat : X → Matrix (Fin N) (Fin N) ℂ :=
      fun y => Matrix.of (fun k m => transitionEntry t₂ (C a).toLocalTriv k m y)
    let Amat : X → Matrix (Fin N) (Fin N) ℂ :=
      fun y => Matrix.of (fun k m => transitionEntry t₁ (C a).toLocalTriv k m y)
    have hdet_reg : IsRegularAt X (fun y => (Bmat y).det) x := isRegularAt_det hB_reg
    have hdet_ne : (Bmat x).det ≠ 0 := transitionMatrix_det_ne_zero t₂ (C a).toLocalTriv hx₂ ha
    have hadj_reg : ∀ m : Fin N, IsRegularAt X (fun y => (Bmat y).adjugate i m) x := by
      intro m
      have heq : (fun y => (Bmat y).adjugate i m) =
          fun y => ((Bmat y).updateRow m (Pi.single i 1)).det := by
        ext y; simp [Matrix.adjugate_apply]
      rw [heq]
      refine isRegularAt_det fun r s => ?_
      by_cases hrm : r = m
      · subst hrm; simpa [Matrix.updateRow_self] using isRegularAt_const X _ x
      · have heqr : (fun y => (Bmat y).updateRow m (Pi.single i 1) r s) =
            transitionEntry t₂ (C a).toLocalTriv r s := by
          ext y; simp [Bmat, Matrix.updateRow_ne hrm]
        rw [heqr]; exact hB_reg r s
    have hformula : IsRegularAt X
        (fun y => ((Bmat y).det)⁻¹ * ∑ m : Fin N, (Bmat y).adjugate i m * Amat y m j) x :=
      isRegularAt_mul (isRegularAt_inv hdet_reg hdet_ne)
        (isRegularAt_sum Finset.univ fun m _ => isRegularAt_mul (hadj_reg m) (hA_reg m j))
    refine isRegularAt_congr hformula hV hxV fun y hy => ?_
    have hmul : Amat y = Bmat y * Matrix.of (fun r s => transitionEntry t₁ t₂ r s y) :=
      transitionMatrix_mul t₁ t₂ (C a).toLocalTriv hy.1.1 hy.1.2 hy.2
    have hdy : (Bmat y).det ≠ 0 :=
      transitionMatrix_det_ne_zero t₂ (C a).toLocalTriv hy.1.2 hy.2
    have hkey : (Bmat y).adjugate * Amat y =
        (Bmat y).det • Matrix.of (fun r s => transitionEntry t₁ t₂ r s y) := by
      rw [hmul, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    have hent := congrArg (fun M => M i j) hkey
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hent
    rw [hent, inv_mul_cancel_left₀ hdy]

/-! ### Pushforward of Zariski tangent vectors along automorphisms -/

noncomputable def pushTangentFun {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (g : X → X) (hg : IsRegularMap X X g) (x : X) (D : ZariskiTangent X x) :
    ZariskiTangent X (g x) :=
  ⟨fun φ =>
    let _ := Classical.propDecidable
    if IsRegularAt X φ (g x) then D.1 (φ ∘ g) else 0, by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ₁ φ₂ U r₁ r₂ hU hgx heq
      simp only [if_pos r₁, if_pos r₂]
      obtain ⟨W, hW, hxW, hWU⟩ := isRegularMap_isOpen_preimage hg hU x hgx
      exact deriv_local D (isRegularAt_comp_map hg r₁) (isRegularAt_comp_map hg r₂) hW hxW
        fun y hy => heq (g y) (hWU y hy)
    · intro φ₁ φ₂ r₁ r₂
      simp only [if_pos (isRegularAt_add r₁ r₂), if_pos r₁, if_pos r₂]
      exact deriv_add D (isRegularAt_comp_map hg r₁) (isRegularAt_comp_map hg r₂)
    · intro c φ r
      simp only [if_pos (isRegularAt_smul c r), if_pos r]
      exact deriv_smul D c (isRegularAt_comp_map hg r)
    · intro φ₁ φ₂ r₁ r₂
      simp only [if_pos (isRegularAt_mul r₁ r₂), if_pos r₁, if_pos r₂]
      exact deriv_mul D (isRegularAt_comp_map hg r₁) (isRegularAt_comp_map hg r₂)
    · intro φ nr
      simp [if_neg nr]⟩

noncomputable def pushTangentEquiv {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)}
    (g ginv : X → X) (hg : IsRegularMap X X g) (hginv : IsRegularMap X X ginv)
    (hleft : ∀ x, ginv (g x) = x) (hright : ∀ x, g (ginv x) = x) (x : X) :
    ZariskiTangent X x ≃ₗ[ℂ] ZariskiTangent X (g x) where
  toFun := pushTangentFun g hg x
  map_add' D₁ D₂ := by
    apply Subtype.ext; ext φ
    by_cases h : IsRegularAt X φ (g x)
    · simp [pushTangentFun, if_pos h]
    · simp [pushTangentFun, if_neg h]
  map_smul' c D := by
    apply Subtype.ext; ext φ
    by_cases h : IsRegularAt X φ (g x)
    · simp [pushTangentFun, if_pos h]
    · simp [pushTangentFun, if_neg h]
  invFun D := (hleft x) ▸ pushTangentFun ginv hginv (g x) D
  left_inv D := by
    refine deriv_ext fun φ hφ => ?_
    have hφ' : IsRegularAt X (φ ∘ ginv) (g x) := by
      have hr : IsRegularAt X φ (ginv (g x)) := (hleft x).symm ▸ hφ
      exact isRegularAt_comp_map hginv hr
    have hr2 : IsRegularAt X φ (ginv (g x)) := (hleft x).symm ▸ hφ
    have hval : ((hleft x ▸ pushTangentFun ginv hginv (g x) (pushTangentFun g hg x D)) :
        ZariskiTangent X x).1 φ = D.1 ((φ ∘ ginv) ∘ g) := by
      have h1 : ∀ (y : X) (hy : y = x) (E : ZariskiTangent X y),
          (hy ▸ E : ZariskiTangent X x).1 φ = E.1 φ := by
        intro y hy E; subst hy; rfl
      rw [h1 _ (hleft x)]
      simp only [pushTangentFun, if_pos hr2, if_pos hφ']
    rw [hval]
    have hcomp : (φ ∘ ginv) ∘ g = φ := by ext y; simp [hleft]
    rw [hcomp]
  right_inv D := by
    let _ := Classical.propDecidable
    refine deriv_ext fun φ hφ => ?_
    have h1 : ∀ (y : X) (hy : y = x) (E : ZariskiTangent X y),
        (pushTangentFun g hg x (hy ▸ E)).1 φ =
          (if IsRegularAt X φ (g x) then E.1 (φ ∘ g) else 0) := by
      intro y hy E; subst hy; rfl
    change (pushTangentFun g hg x (hleft x ▸ pushTangentFun ginv hginv (g x) D)).1 φ = D.1 φ
    rw [h1 _ (hleft x), if_pos hφ]
    have hfg : IsRegularAt X (φ ∘ g) (ginv (g x)) := by
      have hr : IsRegularAt X φ (g (ginv (g x))) := by rw [hright]; exact hφ
      exact isRegularAt_comp_map hg hr
    simp only [pushTangentFun, if_pos hfg]
    have hcomp : (φ ∘ g) ∘ ginv = φ := by ext y; simp [hright]
    rw [hcomp]

lemma pushbackTriv_mem_tangentTrivs {ι : Type} [Fintype ι] {X : Set (ProjSpace ι)} {N : ℕ}
    (g ginv : X → X) (hg : IsRegularMap X X g) (hginv : IsRegularMap X X ginv)
    (hleft : ∀ x, ginv (g x) = x) (hright : ∀ x, g (ginv x) = x)
    {t : LocalTriv X N (ZariskiTangent X)} (ht : t ∈ tangentTrivs X N)
    {U : Set (ProjSpace ι)} (hU : @IsOpen (ProjSpace ι) (projZariski ι) U)
    (hUt : ∀ x : X, x.1 ∈ U → (g x).1 ∈ t.baseOpen) :
    ({ baseOpen := U
       isOpen_base := hU
       frame := fun x hx => (t.frame (g x) (hUt x hx)).trans
         (pushTangentEquiv g ginv hg hginv hleft hright x).symm } :
      LocalTriv X N (ZariskiTangent X)) ∈ tangentTrivs X N := by
  intro V φ j hV hVU hφ x hxV
  have hxU : x.1 ∈ U := hVU hxV
  obtain ⟨W, hW, hgxW, hWV⟩ := isRegularMap_isOpen_preimage hginv hV (g x)
    (by rw [hleft]; exact hxV)
  let W' : Set (ProjSpace ι) := W ∩ t.baseOpen
  have hW' : @IsOpen (ProjSpace ι) (projZariski ι) W' :=
    @IsOpen.inter _ (projZariski ι) _ _ hW t.isOpen_base
  have hφg : IsRegularOn X W' (φ ∘ ginv) := fun z hz =>
    isRegularAt_comp_map hginv (hφ (ginv z) (hWV z hz.1))
  have hd := ht W' (φ ∘ ginv) j hW' (fun _ hz => hz.2) hφg (g x) ⟨hgxW, hUt x hxU⟩
  have hcomp := isRegularAt_comp_map hg hd
  obtain ⟨W₂, hW₂, hxW₂, hW₂W⟩ := isRegularMap_isOpen_preimage hg hW x hgxW
  let V' : Set (ProjSpace ι) := V ∩ W₂
  have hV' : @IsOpen (ProjSpace ι) (projZariski ι) V' :=
    @IsOpen.inter _ (projZariski ι) _ _ hV hW₂
  refine isRegularAt_congr hcomp hV' ⟨hxV, hxW₂⟩ fun y ⟨hyV, hyW₂⟩ => ?_
  have hyU : y.1 ∈ U := hVU hyV
  have hgy : (g y).1 ∈ t.baseOpen := hUt y hyU
  have h1 : ∀ (z : X) (hz : z = y) (E : ZariskiTangent X z),
      (hz ▸ E : ZariskiTangent X y).1 φ = E.1 φ := by intro z hz E; subst hz; rfl
  have hps : (@Pi.single (Fin N) (fun _ => ℂ) _ (fun a b => Classical.propDecidable (a = b)) j 1) =
      Pi.single j 1 := pi_single_dec _
  have hlhs : (let _ := Classical.propDecidable
      if hx : y.1 ∈ U then
        (((t.frame (g y) (hUt y hx)).trans
          (pushTangentEquiv g ginv hg hginv hleft hright y).symm) (Pi.single j 1)).1 φ
      else 0) =
      (hleft y ▸ pushTangentFun ginv hginv (g y) (t.frame (g y) hgy (Pi.single j 1))).1 φ := by
    dsimp only; rw [dif_pos hyU, hps]; rfl
  have hrhs : (let _ := Classical.propDecidable
      if hx : (g y).1 ∈ t.baseOpen then (t.frame (g y) hx (Pi.single j 1)).1 (φ ∘ ginv)
      else 0) = (t.frame (g y) hgy (Pi.single j 1)).1 (φ ∘ ginv) := by
    dsimp only; rw [dif_pos hgy, hps]
  change _ = _
  rw [hlhs, Function.comp_apply, hrhs]
  rw [h1 _ (hleft y)]
  have hregy : IsRegularAt X φ (ginv (g y)) := (hleft y).symm ▸ hφ y hyV
  simp [pushTangentFun, if_pos hregy]

end TangentAndCharts

/-! ## Section 3. Serre bundles, split P^1 bundles, and non-freeness criterion -/

section SerreAndSplit

lemma projLine_coord_ne_zero {ι : Type} {x : ProjSpace ι} {a : ι} (ha : x.rep a ≠ 0)
    (v : ProjLine x) : v.1 a ≠ 0 := by
  obtain ⟨hv, hmk⟩ := v.2
  obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq hmk
  intro h0
  apply ha
  rw [hc, Pi.smul_apply, smul_eq_mul, h0, mul_zero]

lemma projLine_div_eq_rep {ι : Type} {x : ProjSpace ι} (v : ProjLine x) (a b : ι) :
    v.1 a / v.1 b = x.rep a / x.rep b := by
  obtain ⟨hv, hmk⟩ := v.2
  exact (rep_div_eq_of_mk_eq hmk a b).symm

noncomputable def repProjLine {ι : Type} (x : ProjSpace ι) : ProjLine x :=
  ⟨x.rep, x.rep_nonzero, Projectivization.mk_rep x⟩

lemma projLine_eq_smul_rep {ι : Type} {x : ProjSpace ι} (v : ProjLine x) :
    ∃ c : ℂˣ, v.1 = (c : ℂ) • x.rep := by
  obtain ⟨hv, hmk⟩ := v.2
  have h : Projectivization.mk ℂ v.1 hv = Projectivization.mk ℂ x.rep x.rep_nonzero := by
    rw [hmk, Projectivization.mk_rep]
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

noncomputable def serreLocalTriv (ι : Type) [Fintype ι] (k : ℤ) (a : ι) :
    LocalTriv (Set.univ : Set (ProjSpace ι)) 1 (SerreFiber ι k) where
  baseOpen := coordOpen a
  isOpen_base := isOpen_coordOpen a
  frame x hx :=
    { toFun := fun c => ⟨fun v => c 0 * v.1 a ^ k, fun v w u hw => by
        simp only [hw, Pi.smul_apply, smul_eq_mul, mul_zpow]; ring⟩
      map_add' := fun c₁ c₂ => by apply Subtype.ext; ext v; simp [add_mul]
      map_smul' := fun r c => by apply Subtype.ext; ext v; simp [mul_assoc]
      invFun := fun σ _ => σ.1 (repProjLine x.1) * x.1.rep a ^ (-k)
      left_inv := fun c => by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have ha : x.1.rep a ≠ 0 := hx
        dsimp [repProjLine]; rw [mul_assoc, ← zpow_add₀ ha, add_neg_cancel, zpow_zero, mul_one]
      right_inv := fun σ => by
        apply Subtype.ext; ext v
        obtain ⟨u, hu⟩ := projLine_eq_smul_rep v
        have hσ : σ.1 v = (u : ℂ) ^ k * σ.1 (repProjLine x.1) := σ.2 (repProjLine x.1) v u hu
        have ha : x.1.rep a ≠ 0 := hx
        have hcan : x.1.rep a ^ (-k) * x.1.rep a ^ k = 1 := by
          rw [← zpow_add₀ ha, neg_add_cancel, zpow_zero]
        change σ.1 (repProjLine x.1) * x.1.rep a ^ (-k) * v.1 a ^ k = σ.1 v
        have hva : v.1 a ^ k = (u : ℂ) ^ k * x.1.rep a ^ k := by
          rw [hu, Pi.smul_apply, smul_eq_mul, mul_zpow]
        rw [hσ, hva]
        linear_combination (u : ℂ) ^ k * σ.1 (repProjLine x.1) * hcan }

noncomputable def serreBundle (ι : Type) [Fintype ι] (k : ℤ) :
    AlgVecBundle (Set.univ : Set (ProjSpace ι)) 1 (SerreFiber ι k) where
  trivs := {t | ∃ a : ι, t.baseOpen = coordOpen a ∧
    ∀ (x : (Set.univ : Set (ProjSpace ι))) (hx : x.1 ∈ t.baseOpen)
      (c : Fin 1 → ℂ) (v : ProjLine x.1),
      (t.frame x hx c).1 v = c 0 * v.1 a ^ k}
  covers x := by
    have hex : ∃ a : ι, x.1.rep a ≠ 0 := by
      by_contra h; push Not at h; exact x.1.rep_nonzero (funext h)
    obtain ⟨a, ha⟩ := hex
    exact ⟨serreLocalTriv ι k a, ⟨a, rfl, fun _ _ _ _ => rfl⟩, ha⟩
  compat t₁ ht₁ t₂ ht₂ i j x hx := by
    obtain ⟨a₁, hb₁, hf₁⟩ := ht₁
    obtain ⟨a₂, hb₂, hf₂⟩ := ht₂
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    have hx₁ : x.1.rep a₁ ≠ 0 := by have h := hx.1; rwa [hb₁] at h
    have hx₂ : x.1.rep a₂ ≠ 0 := by have h := hx.2; rwa [hb₂] at h
    have hdiv : IsRegularAt (Set.univ : Set (ProjSpace ι))
        (fun y => (y.1.rep a₁ / y.1.rep a₂) ^ k) x :=
      isRegularAt_zpow (isRegularAt_coord_div a₁ a₂ hx₂) (div_ne_zero hx₁ hx₂) k
    refine isRegularAt_congr hdiv
      (@IsOpen.inter _ (projZariski ι) _ _ t₁.isOpen_base t₂.isOpen_base) hx fun y hy => ?_
    simp only [transitionEntry, dif_pos (⟨hy.1, hy.2⟩ : y.1 ∈ t₁.baseOpen ∧ y.1 ∈ t₂.baseOpen)]
    have hy₂ : y.1.rep a₂ ≠ 0 := by have h := hy.2; rwa [hb₂] at h
    set s := ((t₂.frame y hy.2).symm (t₁.frame y hy.1 (Pi.single 0 1))) 0
    have happ : (t₂.frame y hy.2 ((t₂.frame y hy.2).symm (t₁.frame y hy.1 (Pi.single 0 1)))).1
        (repProjLine y.1) = (t₁.frame y hy.1 (Pi.single 0 1)).1 (repProjLine y.1) := by
      rw [LinearEquiv.apply_symm_apply]
    rw [hf₂, hf₁] at happ
    simp only [repProjLine, Pi.single_eq_same, one_mul] at happ
    have hps :
        (@Pi.single (Fin 1) (fun _ => ℂ) _ (fun a b => Classical.propDecidable (a = b)) 0 1) =
        Pi.single 0 1 := pi_single_dec _
    rw [hps, eq_comm, div_zpow, div_eq_iff (zpow_ne_zero k hy₂)]
    exact happ.symm

lemma serreBundle_isSerre (ι : Type) [Fintype ι] (k : ℤ) :
    IsSerreBundle ι k (serreBundle ι k) := rfl

lemma serreLocalTriv_mem (ι : Type) [Fintype ι] (k : ℤ) (a : ι) :
    serreLocalTriv ι k a ∈ (serreBundle ι k).trivs :=
  ⟨a, rfl, fun _ _ _ _ => rfl⟩

noncomputable def splitP1LocalTriv (N : ℕ) (b : Fin N → ℤ) (a : Fin 2) :
    LocalTriv (Set.univ : Set (ProjSpace (Fin 2))) N (SplitP1Fiber N b) where
  baseOpen := coordOpen a
  isOpen_base := isOpen_coordOpen a
  frame p hp :=
    { toFun := fun c i => ⟨fun v => c i * v.1 a ^ b i, fun v w u hw => by
        simp only [hw, Pi.smul_apply, smul_eq_mul, mul_zpow]; ring⟩
      map_add' := fun c₁ c₂ => by ext i v; simp [add_mul]
      map_smul' := fun r c => by ext i v; simp [mul_assoc]
      invFun := fun σ i => (σ i).1 (repProjLine p.1) * p.1.rep a ^ (-b i)
      left_inv := fun c => by
        ext i
        have ha : p.1.rep a ≠ 0 := hp
        dsimp [repProjLine]; rw [mul_assoc, ← zpow_add₀ ha, add_neg_cancel, zpow_zero, mul_one]
      right_inv := fun σ => by
        ext i v
        obtain ⟨u, hu⟩ := projLine_eq_smul_rep v
        have hσ : (σ i).1 v = (u : ℂ) ^ b i * (σ i).1 (repProjLine p.1) :=
          (σ i).2 (repProjLine p.1) v u hu
        have ha : p.1.rep a ≠ 0 := hp
        have hcan : p.1.rep a ^ (-b i) * p.1.rep a ^ b i = 1 := by
          rw [← zpow_add₀ ha, neg_add_cancel, zpow_zero]
        change (σ i).1 (repProjLine p.1) * p.1.rep a ^ (-b i) * v.1 a ^ b i = (σ i).1 v
        have hva : v.1 a ^ b i = (u : ℂ) ^ b i * p.1.rep a ^ b i := by
          rw [hu, Pi.smul_apply, smul_eq_mul, mul_zpow]
        rw [hσ, hva]
        linear_combination (u : ℂ) ^ b i * (σ i).1 (repProjLine p.1) * hcan }

lemma splitP1_triv_symm_eq {N : ℕ} {b : Fin N → ℤ} {a : Fin 2}
    {t : LocalTriv (Set.univ : Set (ProjSpace (Fin 2))) N (SplitP1Fiber N b)}
    (hb : t.baseOpen = coordOpen a)
    (hf : ∀ (p : (Set.univ : Set (ProjSpace (Fin 2)))) (hp : p.1 ∈ t.baseOpen)
      (c : Fin N → ℂ) (i : Fin N) (v : ProjLine p.1),
      (t.frame p hp c i).1 v = c i * v.1 a ^ b i)
    (p : (Set.univ : Set (ProjSpace (Fin 2)))) (hp : p.1 ∈ t.baseOpen)
    (σ : SplitP1Fiber N b p) (i : Fin N) :
    (t.frame p hp).symm σ i = (σ i).1 (repProjLine p.1) * p.1.rep a ^ (-b i) := by
  have ha : p.1.rep a ≠ 0 := by rwa [hb] at hp
  have happ : (t.frame p hp ((t.frame p hp).symm σ) i).1 (repProjLine p.1) =
      (σ i).1 (repProjLine p.1) := by rw [LinearEquiv.apply_symm_apply]
  rw [hf] at happ
  have hrep : (repProjLine p.1).1 a = p.1.rep a := rfl
  rw [hrep] at happ
  rw [← happ, mul_assoc, ← zpow_add₀ ha, add_neg_cancel, zpow_zero, mul_one]

noncomputable def splitP1Bundle (N : ℕ) (b : Fin N → ℤ) :
    AlgVecBundle (Set.univ : Set (ProjSpace (Fin 2))) N (SplitP1Fiber N b) where
  trivs := {t | ∃ a : Fin 2, t.baseOpen = coordOpen a ∧
    ∀ (p : (Set.univ : Set (ProjSpace (Fin 2)))) (hp : p.1 ∈ t.baseOpen)
      (c : Fin N → ℂ) (i : Fin N) (v : ProjLine p.1),
      (t.frame p hp c i).1 v = c i * v.1 a ^ b i}
  covers p := by
    by_cases h0 : p.1.rep 0 ≠ 0
    · exact ⟨splitP1LocalTriv N b 0, ⟨0, rfl, fun _ _ _ _ _ => rfl⟩, h0⟩
    · push Not at h0
      have h1 : p.1.rep 1 ≠ 0 := fun h1 => p.1.rep_nonzero (by ext a; fin_cases a <;> assumption)
      exact ⟨splitP1LocalTriv N b 1, ⟨1, rfl, fun _ _ _ _ _ => rfl⟩, h1⟩
  compat t₁ ht₁ t₂ ht₂ i j p hp := by
    obtain ⟨a₁, hb₁, hf₁⟩ := ht₁
    obtain ⟨a₂, hb₂, hf₂⟩ := ht₂
    have hU := @IsOpen.inter _ (projZariski (Fin 2)) _ _ t₁.isOpen_base t₂.isOpen_base
    by_cases hij : i = j
    · subst hij
      have hp₁ : p.1.rep a₁ ≠ 0 := by have h := hp.1; rwa [hb₁] at h
      have hp₂ : p.1.rep a₂ ≠ 0 := by have h := hp.2; rwa [hb₂] at h
      have hreg := isRegularAt_zpow (X := (Set.univ : Set (ProjSpace (Fin 2))))
        (isRegularAt_coord_div a₁ a₂ hp₂) (div_ne_zero hp₁ hp₂) (b i)
      refine isRegularAt_congr hreg hU hp fun q hq => ?_
      have hq12 : q.1 ∈ t₁.baseOpen ∧ q.1 ∈ t₂.baseOpen := ⟨hq.1, hq.2⟩
      have htr : transitionEntry t₁ t₂ i i q =
          ((t₂.frame q hq.2).symm (t₁.frame q hq.1 (Pi.single i 1))) i := by
        dsimp only [transitionEntry]; rw [dif_pos hq12, pi_single_dec]
      rw [htr, splitP1_triv_symm_eq hb₂ hf₂, hf₁, Pi.single_eq_same, one_mul,
        div_zpow, zpow_neg, div_eq_mul_inv]; rfl
    · refine isRegularAt_congr (isRegularAt_const _ 0 p) hU hp fun q hq => ?_
      have hq12 : q.1 ∈ t₁.baseOpen ∧ q.1 ∈ t₂.baseOpen := ⟨hq.1, hq.2⟩
      have htr : transitionEntry t₁ t₂ i j q =
          ((t₂.frame q hq.2).symm (t₁.frame q hq.1 (Pi.single j 1))) i := by
        dsimp only [transitionEntry]; rw [dif_pos hq12, pi_single_dec]
      rw [htr, splitP1_triv_symm_eq hb₂ hf₂, hf₁, Pi.single_eq_of_ne hij, zero_mul, zero_mul]

lemma splitP1Bundle_isSplit (N : ℕ) (b : Fin N → ℤ) :
    IsSplitP1Bundle N b (splitP1Bundle N b) := rfl

lemma splitP1LocalTriv_mem (N : ℕ) (b : Fin N → ℤ) (a : Fin 2) :
    splitP1LocalTriv N b a ∈ (splitP1Bundle N b).trivs :=
  ⟨a, rfl, fun _ _ _ _ _ => rfl⟩

/-- Local cover criterion for `IsPullbackBundleIso`: it suffices to verify regularity on
covering subfamilies of local trivializations. -/
lemma isPullbackBundleIso_of_cover {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    {Y : Set (ProjSpace ι₁)} {X : Set (ProjSpace ι₂)} {r : ℕ}
    {F₁ : X → Type} [∀ x, AddCommGroup (F₁ x)] [∀ x, Module ℂ (F₁ x)]
    {F₂ : Y → Type} [∀ y, AddCommGroup (F₂ y)] [∀ y, Module ℂ (F₂ y)]
    {f : Y → X} (hf : IsRegularMap Y X f)
    (E₁ : AlgVecBundle X r F₁) (E₂ : AlgVecBundle Y r F₂)
    (iso : ∀ y : Y, F₁ (f y) ≃ₗ[ℂ] F₂ y)
    {α β : Type} (s₁ : α → LocalTriv X r F₁) (hs₁ : ∀ a, s₁ a ∈ E₁.trivs)
    (W₀ : α → Set (ProjSpace ι₁))
    (hW₀_open : ∀ a, @IsOpen (ProjSpace ι₁) (projZariski ι₁) (W₀ a))
    (hW₀_sub : ∀ a (y : Y), y.1 ∈ W₀ a → (f y).1 ∈ (s₁ a).baseOpen)
    (s₂ : β → LocalTriv Y r F₂) (hs₂ : ∀ b, s₂ b ∈ E₂.trivs)
    (hcov : ∀ y : Y, ∃ (a : α) (b : β), y.1 ∈ W₀ a ∧ y.1 ∈ (s₂ b).baseOpen)
    (hto : ∀ (a : α) (b : β) (i j : Fin r),
      IsRegularOn Y (W₀ a ∩ (s₂ b).baseOpen) (fun y =>
        let _ := Classical.propDecidable
        if hy : y.1 ∈ W₀ a ∧ y.1 ∈ (s₂ b).baseOpen then
          (((s₂ b).frame y hy.2).symm
            (iso y ((s₁ a).frame (f y) (hW₀_sub a y hy.1) (Pi.single j 1)))) i
        else 0))
    (hinv : ∀ (a : α) (b : β) (i j : Fin r),
      IsRegularOn Y (W₀ a ∩ (s₂ b).baseOpen) (fun y =>
        let _ := Classical.propDecidable
        if hy : y.1 ∈ W₀ a ∧ y.1 ∈ (s₂ b).baseOpen then
          (((s₁ a).frame (f y) (hW₀_sub a y hy.1)).symm
            ((iso y).symm ((s₂ b).frame y hy.2 (Pi.single j 1)))) i
        else 0)) :
    IsPullbackBundleIso f E₁ E₂ iso := by
  have hexp : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
      (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (v : V),
      v = ∑ k : Fin r, (e.symm v k) • e (Pi.single k 1) := by
    intro V _ _ e v
    apply e.symm.injective
    rw [map_sum]; ext m
    simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single m fun k hk => by simp [Pi.single_eq_of_ne' hk]]; simp
  intro t₁ ht₁ t₂ ht₂ W hW hWsub i j
  constructor
  · intro y ⟨hyW, hyt₂⟩
    obtain ⟨a, b, hyW₀, hys₂⟩ := hcov y
    let U : Set (ProjSpace ι₁) := (W ∩ t₂.baseOpen) ∩ (W₀ a ∩ (s₂ b).baseOpen)
    have hU : @IsOpen (ProjSpace ι₁) (projZariski ι₁) U :=
      @IsOpen.inter _ (projZariski ι₁) _ _
        (@IsOpen.inter _ (projZariski ι₁) _ _ hW t₂.isOpen_base)
        (@IsOpen.inter _ (projZariski ι₁) _ _ (hW₀_open a) (s₂ b).isOpen_base)
    have hreg : IsRegularAt Y (fun z =>
        ∑ k : Fin r, ∑ m : Fin r,
          transitionEntry (s₂ b) t₂ i m z *
          ((let _ := Classical.propDecidable
            if hz : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen then
              (((s₂ b).frame z hz.2).symm
                (iso z ((s₁ a).frame (f z) (hW₀_sub a z hz.1) (Pi.single k 1)))) m
            else 0) *
          transitionEntry t₁ (s₁ a) k j (f z))) y :=
      isRegularAt_sum Finset.univ fun k _ => isRegularAt_sum Finset.univ fun m _ =>
        isRegularAt_mul (E₂.compat (s₂ b) (hs₂ b) t₂ ht₂ i m y ⟨hys₂, hyt₂⟩)
          (isRegularAt_mul (hto a b m k y ⟨hyW₀, hys₂⟩)
            (isRegularAt_comp_map hf
              (E₁.compat t₁ ht₁ (s₁ a) (hs₁ a) k j (f y) ⟨hWsub y hyW, hW₀_sub a y hyW₀⟩)))
    refine isRegularAt_congr hreg hU ⟨⟨hyW, hyt₂⟩, ⟨hyW₀, hys₂⟩⟩ fun z hz => ?_
    obtain ⟨⟨hzW, hzt₂⟩, ⟨hzW₀, hzs₂⟩⟩ := hz
    have hfz₁ : (f z).1 ∈ t₁.baseOpen := hWsub z hzW
    have hfzs : (f z).1 ∈ (s₁ a).baseOpen := hW₀_sub a z hzW₀
    have hs₀ : ∀ (k m : Fin r), (let _ := Classical.propDecidable
        if hz : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen then
          (((s₂ b).frame z hz.2).symm
            (iso z ((s₁ a).frame (f z) (hW₀_sub a z hz.1) (Pi.single k 1)))) m
        else 0) =
        (((s₂ b).frame z hzs₂).symm (iso z ((s₁ a).frame (f z) hfzs (Pi.single k 1)))) m := by
      intro k m; dsimp only
      rw [dif_pos (⟨hzW₀, hzs₂⟩ : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen), pi_single_dec]
    simp only [transitionEntry_eq (s₂ b) t₂ _ _ hzs₂ hzt₂,
      transitionEntry_eq t₁ (s₁ a) _ _ hfz₁ hfzs]
    have hl : (let _ := Classical.propDecidable
        if hy : z.1 ∈ W ∧ z.1 ∈ t₂.baseOpen then
          ((t₂.frame z hy.2).symm (iso z (t₁.frame (f z) (hWsub z hy.1) (Pi.single j 1)))) i
        else 0) = ((t₂.frame z hzt₂).symm (iso z (t₁.frame (f z) hfz₁ (Pi.single j 1)))) i := by
      dsimp only; rw [dif_pos (⟨hzW, hzt₂⟩ : z.1 ∈ W ∧ z.1 ∈ t₂.baseOpen), pi_single_dec]
    rw [hl]
    conv_lhs =>
      rw [hexp ((s₁ a).frame (f z) hfzs) (t₁.frame (f z) hfz₁ (Pi.single j 1)),
        map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs =>
      rw [hexp ((s₂ b).frame z hzs₂) (iso z ((s₁ a).frame (f z) hfzs (Pi.single k 1))), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hs₀ k m]; ring
  · intro y ⟨hyW, hyt₂⟩
    obtain ⟨a, b, hyW₀, hys₂⟩ := hcov y
    let U : Set (ProjSpace ι₁) := (W ∩ t₂.baseOpen) ∩ (W₀ a ∩ (s₂ b).baseOpen)
    have hU : @IsOpen (ProjSpace ι₁) (projZariski ι₁) U :=
      @IsOpen.inter _ (projZariski ι₁) _ _
        (@IsOpen.inter _ (projZariski ι₁) _ _ hW t₂.isOpen_base)
        (@IsOpen.inter _ (projZariski ι₁) _ _ (hW₀_open a) (s₂ b).isOpen_base)
    have hreg : IsRegularAt Y (fun z =>
        ∑ k : Fin r, ∑ m : Fin r,
          transitionEntry (s₁ a) t₁ i m (f z) *
          ((let _ := Classical.propDecidable
            if hz : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen then
              (((s₁ a).frame (f z) (hW₀_sub a z hz.1)).symm
                ((iso z).symm ((s₂ b).frame z hz.2 (Pi.single k 1)))) m
            else 0) *
          transitionEntry t₂ (s₂ b) k j z)) y :=
      isRegularAt_sum Finset.univ fun k _ => isRegularAt_sum Finset.univ fun m _ =>
        isRegularAt_mul
          (isRegularAt_comp_map hf
            (E₁.compat (s₁ a) (hs₁ a) t₁ ht₁ i m (f y) ⟨hW₀_sub a y hyW₀, hWsub y hyW⟩))
          (isRegularAt_mul (hinv a b m k y ⟨hyW₀, hys₂⟩)
            (E₂.compat t₂ ht₂ (s₂ b) (hs₂ b) k j y ⟨hyt₂, hys₂⟩))
    refine isRegularAt_congr hreg hU ⟨⟨hyW, hyt₂⟩, ⟨hyW₀, hys₂⟩⟩ fun z hz => ?_
    obtain ⟨⟨hzW, hzt₂⟩, ⟨hzW₀, hzs₂⟩⟩ := hz
    have hfz₁ : (f z).1 ∈ t₁.baseOpen := hWsub z hzW
    have hfzs : (f z).1 ∈ (s₁ a).baseOpen := hW₀_sub a z hzW₀
    have hs₀ : ∀ (k m : Fin r), (let _ := Classical.propDecidable
        if hz : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen then
          (((s₁ a).frame (f z) (hW₀_sub a z hz.1)).symm
            ((iso z).symm ((s₂ b).frame z hz.2 (Pi.single k 1)))) m
        else 0) =
        (((s₁ a).frame (f z) hfzs).symm
          ((iso z).symm ((s₂ b).frame z hzs₂ (Pi.single k 1)))) m := by
      intro k m; dsimp only
      rw [dif_pos (⟨hzW₀, hzs₂⟩ : z.1 ∈ W₀ a ∧ z.1 ∈ (s₂ b).baseOpen), pi_single_dec]
    simp only [transitionEntry_eq (s₁ a) t₁ _ _ hfzs hfz₁,
      transitionEntry_eq t₂ (s₂ b) _ _ hzt₂ hzs₂]
    have hl : (let _ := Classical.propDecidable
        if hy : z.1 ∈ W ∧ z.1 ∈ t₂.baseOpen then
          ((t₁.frame (f z) (hWsub z hy.1)).symm ((iso z).symm (t₂.frame z hy.2 (Pi.single j 1)))) i
        else 0) =
        ((t₁.frame (f z) hfz₁).symm ((iso z).symm (t₂.frame z hzt₂ (Pi.single j 1)))) i := by
      dsimp only; rw [dif_pos (⟨hzW, hzt₂⟩ : z.1 ∈ W ∧ z.1 ∈ t₂.baseOpen), pi_single_dec]
    rw [hl]
    conv_lhs =>
      rw [hexp ((s₂ b).frame z hzs₂) (t₂.frame z hzt₂ (Pi.single j 1)),
        map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs =>
      rw [hexp ((s₁ a).frame (f z) hfzs) ((iso z).symm ((s₂ b).frame z hzs₂ (Pi.single k 1))),
        map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hs₀ k m]; ring

/-- Splitting type is preserved under postcomposition with a biregular automorphism of `X`. -/
lemma hasSplittingType_comp_aut {n N : ℕ} {X : Set (ProjSpace (Fin (n + 1)))}
    {TX : AlgVecBundle X N (ZariskiTangent X)} (hTX : TX.trivs = tangentTrivs X N)
    (g ginv : X → X) (hg : IsRegularMap X X g) (hginv : IsRegularMap X X ginv)
    (hleft : ∀ x, ginv (g x) = x) (hright : ∀ x, g (ginv x) = x)
    {f : ProjSpace (Fin 2) → X}
    (hf : IsRegularMap (Set.univ : Set (ProjSpace (Fin 2))) X (fun p => f p.1))
    {b : Fin N → ℤ} (hsplit : HasSplittingType X N TX f b) :
    HasSplittingType X N TX (g ∘ f) b := by
  obtain ⟨E, iso, hE, hiso⟩ := hsplit
  let push := pushTangentEquiv g ginv hg hginv hleft hright
  refine ⟨E, fun p => (push (f p.1)).symm.trans (iso p), hE, ?_⟩
  intro t₁ ht₁ t₂ ht₂ W hW hWsub i j
  have ht₁' : t₁ ∈ tangentTrivs X N := hTX ▸ ht₁
  constructor
  · intro p ⟨hpW, hpt₂⟩
    obtain ⟨U, hU, hfpU, hUt₁⟩ := isRegularMap_isOpen_preimage hg t₁.isOpen_base (f p.1)
      (hWsub p hpW)
    obtain ⟨W', hW', hpW', hW'U⟩ := isRegularMap_isOpen_preimage hf hU p hfpU
    let tU : LocalTriv X N (ZariskiTangent X) :=
      { baseOpen := U
        isOpen_base := hU
        frame := fun x hx => (t₁.frame (g x) (hUt₁ x hx)).trans (push x).symm }
    have htU : tU ∈ TX.trivs :=
      hTX.symm ▸ pushbackTriv_mem_tangentTrivs g ginv hg hginv hleft hright ht₁' hU hUt₁
    have hreg := (hiso tU htU t₂ ht₂ W' hW' hW'U i j).1 p ⟨hpW', hpt₂⟩
    refine isRegularAt_congr hreg
      (@IsOpen.inter _ (projZariski (Fin 2)) _ _
        (@IsOpen.inter _ (projZariski (Fin 2)) _ _ hW hW') t₂.isOpen_base)
      ⟨⟨hpW, hpW'⟩, hpt₂⟩ fun q ⟨⟨hqW, hqW'⟩, hqt₂⟩ => ?_
    simp [tU, dif_pos (⟨hqW, hqt₂⟩ : q.1 ∈ W ∧ q.1 ∈ t₂.baseOpen),
      dif_pos (⟨hqW', hqt₂⟩ : q.1 ∈ W' ∧ q.1 ∈ t₂.baseOpen)]
  · intro p ⟨hpW, hpt₂⟩
    obtain ⟨U, hU, hfpU, hUt₁⟩ := isRegularMap_isOpen_preimage hg t₁.isOpen_base (f p.1)
      (hWsub p hpW)
    obtain ⟨W', hW', hpW', hW'U⟩ := isRegularMap_isOpen_preimage hf hU p hfpU
    let tU : LocalTriv X N (ZariskiTangent X) :=
      { baseOpen := U
        isOpen_base := hU
        frame := fun x hx => (t₁.frame (g x) (hUt₁ x hx)).trans (push x).symm }
    have htU : tU ∈ TX.trivs :=
      hTX.symm ▸ pushbackTriv_mem_tangentTrivs g ginv hg hginv hleft hright ht₁' hU hUt₁
    have hreg := (hiso tU htU t₂ ht₂ W' hW' hW'U i j).2 p ⟨hpW', hpt₂⟩
    refine isRegularAt_congr hreg
      (@IsOpen.inter _ (projZariski (Fin 2)) _ _
        (@IsOpen.inter _ (projZariski (Fin 2)) _ _ hW hW') t₂.isOpen_base)
      ⟨⟨hpW, hpW'⟩, hpt₂⟩ fun q ⟨⟨hqW, hqW'⟩, hqt₂⟩ => ?_
    simp [tU, dif_pos (⟨hqW, hqt₂⟩ : q.1 ∈ W ∧ q.1 ∈ t₂.baseOpen),
      dif_pos (⟨hqW', hqt₂⟩ : q.1 ∈ W' ∧ q.1 ∈ t₂.baseOpen)]

/-! ### Global regular functions on A^1 are polynomials, and Hom(O(b), O(-1)) = 0 for b >= 0 -/

noncomputable def p1Chart0 (z : ℂ) : (Set.univ : Set (ProjSpace (Fin 2))) :=
  ⟨Projectivization.mk ℂ ![1, z] (fun h => one_ne_zero (congrFun h 0)), trivial⟩

noncomputable def p1Chart1 (w : ℂ) : (Set.univ : Set (ProjSpace (Fin 2))) :=
  ⟨Projectivization.mk ℂ ![w, 1] (fun h => one_ne_zero (congrFun h 1)), trivial⟩

lemma p1Chart0_mem (z : ℂ) : (p1Chart0 z).1 ∈ coordOpen (0 : Fin 2) := by
  have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.isHomogeneous_X ℂ 0) (x := (p1Chart0 z).1) rfl).mpr (by simp)
  simpa [coordOpen] using h

lemma p1Chart1_mem (w : ℂ) : (p1Chart1 w).1 ∈ coordOpen (1 : Fin 2) := by
  have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (1 : Fin 2))
    (MvPolynomial.isHomogeneous_X ℂ 1) (x := (p1Chart1 w).1) rfl).mpr (by simp)
  simpa [coordOpen] using h

lemma p1Chart0_eq_p1Chart1 {w : ℂ} (hw : w ≠ 0) : p1Chart0 w⁻¹ = p1Chart1 w := by
  apply Subtype.ext
  change Projectivization.mk ℂ ![1, w⁻¹] _ = Projectivization.mk ℂ ![w, 1] _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 w⁻¹ (inv_ne_zero hw), ?_⟩
  ext a; fin_cases a <;> simp [inv_mul_cancel₀ hw]

lemma p1Chart1_ratio {w : ℂ} : (p1Chart1 w).1.rep 0 / (p1Chart1 w).1.rep 1 = w := by
  rw [rep_div_eq_of_mk_eq (x := (p1Chart1 w).1) rfl]; simp

lemma p1_local_rat_of_isRegularAt
    {φ : (@Set.univ (ProjSpace (Fin 2))) → ℂ} (a : Fin 2)
    (f : ℂ → (Set.univ : Set (ProjSpace (Fin 2))))
    (hf : ∀ z, ∃ hz : (if a = 0 then ![1, z] else ![z, 1]) ≠ 0,
      (f z).1 = Projectivization.mk ℂ (if a = 0 then ![1, z] else ![z, 1]) hz)
    (z₀ : ℂ) (hreg : IsRegularAt (Set.univ : Set (ProjSpace (Fin 2))) φ (f z₀)) :
    ∃ P Q S : Polynomial ℂ,
      Polynomial.eval z₀ Q ≠ 0 ∧ Polynomial.eval z₀ S ≠ 0 ∧
      ∀ z : ℂ, Polynomial.eval z S ≠ 0 →
        Polynomial.eval z Q ≠ 0 ∧ φ (f z) = Polynomial.eval z P / Polynomial.eval z Q := by
  obtain ⟨U, m, A, B, hU, hfzU, hA, hB, hAB⟩ := hreg
  obtain ⟨k, H, hH, hfzH, hHU⟩ := (isOpen_iff_forall_basicOpen U).mp hU (f z₀).1 hfzU
  let G : Fin 2 → Polynomial ℂ :=
    if a = 0 then ![1, Polynomial.X] else ![Polynomial.X, 1]
  have hevG : ∀ (z : ℂ) (R : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval z (MvPolynomial.aeval G R) =
        MvPolynomial.eval (if a = 0 then ![1, z] else ![z, 1]) R := by
    intro z R
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      fin_cases a <;> fin_cases i <;> simp [G]
  refine ⟨MvPolynomial.aeval G A, MvPolynomial.aeval G B, MvPolynomial.aeval G H, ?_, ?_, ?_⟩
  · rw [hevG]
    obtain ⟨hz₀, hmk₀⟩ := hf z₀
    exact (eval_rep_ne_zero_iff hB hmk₀.symm).mp (hAB (f z₀) hfzU).1
  · rw [hevG]
    obtain ⟨hz₀, hmk₀⟩ := hf z₀
    exact (eval_rep_ne_zero_iff hH hmk₀.symm).mp hfzH
  · intro z hzS
    obtain ⟨hz, hmk⟩ := hf z
    have hfH : (f z).1 ∈ basicOpen H :=
      (eval_rep_ne_zero_iff hH hmk.symm).mpr (by rwa [← hevG])
    obtain ⟨hBz, hφz⟩ := hAB (f z) (hHU hfH)
    refine ⟨by rw [hevG]; exact (eval_rep_ne_zero_iff hB hmk.symm).mp hBz, ?_⟩
    rw [hφz, eval_rep_div_eq hA hB hmk.symm, ← hevG, ← hevG]

lemma poly_eq_zero_of_cofinite {P S : Polynomial ℂ} (hS : S ≠ 0)
    (h : ∀ z : ℂ, Polynomial.eval z S ≠ 0 → Polynomial.eval z P = 0) : P = 0 := by
  have hSP : S * P = 0 := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases hz : Polynomial.eval z S = 0
    · simp [hz]
    · simp [h z hz]
  exact (mul_eq_zero.mp hSP).resolve_left hS

lemma exists_poly_of_regular_on_affine (g : ℂ → ℂ)
    (hloc : ∀ z₀ : ℂ, ∃ P Q S : Polynomial ℂ,
      Polynomial.eval z₀ Q ≠ 0 ∧ Polynomial.eval z₀ S ≠ 0 ∧
      ∀ z : ℂ, Polynomial.eval z S ≠ 0 →
        Polynomial.eval z Q ≠ 0 ∧ g z = Polynomial.eval z P / Polynomial.eval z Q) :
    ∃ R : Polynomial ℂ, ∀ z : ℂ, g z = Polynomial.eval z R := by
  obtain ⟨P, Q, S, hQ0, hS0, h0⟩ := hloc 0
  have hQne : Q ≠ 0 := fun h => hQ0 (by simp [h])
  have hSne : S ≠ 0 := fun h => hS0 (by simp [h])
  let d : Polynomial ℂ := EuclideanDomain.gcd P Q
  have hdP : d ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hdQ : d ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  obtain ⟨P₀, hP₀⟩ := hdP
  obtain ⟨Q₀, hQ₀⟩ := hdQ
  have hd_ne : d ≠ 0 := fun h => hQne (by rw [hQ₀, h, zero_mul])
  have hQ₀_ne : Q₀ ≠ 0 := fun h => hQne (by rw [hQ₀, h, mul_zero])
  have hcop : IsCoprime P₀ Q₀ := by
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    let e := EuclideanDomain.gcd P₀ Q₀
    have heP : d * e ∣ P := hP₀ ▸ mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_left P₀ Q₀)
    have heQ : d * e ∣ Q := hQ₀ ▸ mul_dvd_mul_left d (EuclideanDomain.gcd_dvd_right P₀ Q₀)
    have hed : d * e ∣ d := EuclideanDomain.dvd_gcd heP heQ
    obtain ⟨u, hu⟩ := hed
    have h1 : e * u = 1 := mul_left_cancel₀ hd_ne (by linear_combination -hu)
    exact isUnit_iff_exists.mpr ⟨u, h1, mul_comm e u ▸ h1⟩
  have hdeg : Q₀.natDegree = 0 := by
    by_contra hpos
    obtain ⟨r, hr⟩ := Complex.exists_root (f := Q₀) (by
      rw [Polynomial.degree_eq_natDegree hQ₀_ne]; exact_mod_cast Nat.pos_of_ne_zero hpos)
    obtain ⟨P₁, Q₁, S₁, hQ₁r, hS₁r, h1⟩ := hloc r
    have hS₁ne : S₁ ≠ 0 := fun h => hS₁r (by simp [h])
    have hrel : P₀ * Q₁ - Q₀ * P₁ = 0 := by
      refine poly_eq_zero_of_cofinite (S := S * (S₁ * d))
        (mul_ne_zero hSne (mul_ne_zero hS₁ne hd_ne)) fun z hz => ?_
      simp only [Polynomial.eval_mul] at hz
      have hzS : Polynomial.eval z S ≠ 0 := left_ne_zero_of_mul hz
      have hzS₁ : Polynomial.eval z S₁ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
      have hzd : Polynomial.eval z d ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
      obtain ⟨hQz, hgz0⟩ := h0 z hzS
      obtain ⟨hQ₁z, hgz1⟩ := h1 z hzS₁
      have hQ₀z : Polynomial.eval z Q₀ ≠ 0 := by
        rw [hQ₀, Polynomial.eval_mul] at hQz; exact right_ne_zero_of_mul hQz
      have hgz0' : g z = Polynomial.eval z P₀ / Polynomial.eval z Q₀ := by
        rw [hgz0, hP₀, hQ₀, Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_left _ _ hzd]
      have heq := (div_eq_div_iff hQ₀z hQ₁z).mp (hgz0'.symm.trans hgz1)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination heq
    have hdvd : Q₀ ∣ P₀ * Q₁ := ⟨P₁, sub_eq_zero.mp hrel⟩
    have hdvdQ₁ : Q₀ ∣ Q₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
    obtain ⟨T, hT⟩ := hdvdQ₁
    apply hQ₁r
    rw [hT, Polynomial.eval_mul, hr, zero_mul]
  have hc_ne : Q₀.coeff 0 ≠ 0 := by
    intro hc0
    exact hQ₀_ne ((Polynomial.eq_C_of_natDegree_eq_zero hdeg).trans (by simp [hc0]))
  let R : Polynomial ℂ := Polynomial.C (Q₀.coeff 0)⁻¹ * P₀
  refine ⟨R, fun z₀ => ?_⟩
  obtain ⟨P₁, Q₁, S₁, hQ₁, hS₁, h1⟩ := hloc z₀
  have hS₁ne : S₁ ≠ 0 := fun h => hS₁ (by simp [h])
  have hQ₀eq : Q₀ = Polynomial.C (Q₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hpoly : P₁ - Q₁ * R = 0 := by
    refine poly_eq_zero_of_cofinite (S := S * (S₁ * d))
      (mul_ne_zero hSne (mul_ne_zero hS₁ne hd_ne)) fun z hz => ?_
    simp only [Polynomial.eval_mul] at hz
    have hzS : Polynomial.eval z S ≠ 0 := left_ne_zero_of_mul hz
    have hzS₁ : Polynomial.eval z S₁ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
    have hzd : Polynomial.eval z d ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
    obtain ⟨_, hgz0⟩ := h0 z hzS
    obtain ⟨hQ₁z, hgz1⟩ := h1 z hzS₁
    have hRz : g z = Polynomial.eval z R := by
      rw [hgz0, hP₀, hQ₀, hQ₀eq]
      simp [R, mul_div_mul_left _ _ hzd, div_eq_inv_mul]
    have heq : Polynomial.eval z P₁ = Polynomial.eval z R * Polynomial.eval z Q₁ :=
      (div_eq_iff hQ₁z).mp (hgz1.symm.trans hRz)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination heq
  have hev : Polynomial.eval z₀ P₁ = Polynomial.eval z₀ Q₁ * Polynomial.eval z₀ R :=
    sub_eq_zero.mp (by simpa using congrArg (Polynomial.eval z₀) hpoly)
  rw [(h1 z₀ hS₁).2, hev, mul_div_cancel_left₀ _ hQ₁]

lemma poly_zero_of_neg_transition {R S : Polynomial ℂ} {m : ℕ}
    (h : ∀ w : ℂ, w ≠ 0 → w ^ (m + 1) * Polynomial.eval w S = Polynomial.eval w⁻¹ R) :
    R = 0 := by
  let d := R.natDegree
  let Rev : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (R.coeff k) * Polynomial.X ^ (d - k)
  have hpol : Polynomial.X ^ (d + m + 1) * S - Rev = 0 := by
    refine poly_eq_zero_of_cofinite (S := Polynomial.X) Polynomial.X_ne_zero fun w hw => ?_
    have hw0 : w ≠ 0 := by simpa using hw
    have hrev : Polynomial.eval w Rev = w ^ d * Polynomial.eval w⁻¹ R := by
      conv_rhs => rw [Polynomial.eval_eq_sum_range]
      rw [Finset.mul_sum]
      simp only [Rev, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : w ^ (d - k) = w ^ d * (w⁻¹) ^ k := by
        rw [inv_pow, mul_comm (w ^ d), ← div_eq_inv_mul, eq_div_iff (pow_ne_zero k hw0),
          ← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; ring
    have hmul : w ^ (d + m + 1) * Polynomial.eval w S = w ^ d * Polynomial.eval w⁻¹ R := by
      calc
        w ^ (d + m + 1) * Polynomial.eval w S =
            w ^ d * (w ^ (m + 1) * Polynomial.eval w S) := by rw [← mul_assoc, ← pow_add]; ring
        _ = w ^ d * Polynomial.eval w⁻¹ R := by rw [h w hw0]
    simp [hmul, hrev]
  have heq : Polynomial.X ^ (d + m + 1) * S = Rev := sub_eq_zero.mp hpol
  have hS0 : S = 0 := by
    by_contra hSne
    have hdeg_lhs : (Polynomial.X ^ (d + m + 1) * S).natDegree = d + m + 1 + S.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hSne,
        Polynomial.natDegree_X_pow]
    have hdeg_rhs : Rev.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (R.coeff k) (d - k)).trans (Nat.sub_le d k)
    rw [heq] at hdeg_lhs
    omega
  refine poly_eq_zero_of_cofinite (S := Polynomial.X) Polynomial.X_ne_zero fun z hz => ?_
  have hz0 : z ≠ 0 := by simpa using hz
  have := h z⁻¹ (inv_ne_zero hz0)
  simpa [hS0, inv_inv] using this.symm

/-- Any regular curve `f : P^1 -> X` with `f^* TX = O(a_1) + ... + O(-1)` is not free. -/
lemma not_free_of_hasMinusOneSplitting {n N : ℕ} {X : Set (ProjSpace (Fin (n + 1)))}
    {TX : AlgVecBundle X N (ZariskiTangent X)} {f : ProjSpace (Fin 2) → X}
    (hf : IsRegularMap (Set.univ : Set (ProjSpace (Fin 2))) X (fun p => f p.1))
    (hm : HasMinusOneSplitting X N TX f) :
    ¬ IsFreeRationalCurve X N TX f := by
  rintro ⟨b, hb, E, iso, hE, hiso⟩
  obtain ⟨b₀, i₀, hbi₀, _, E₀, iso₀, hE₀, hiso₀⟩ := hm
  let s : Fin 2 → LocalTriv _ N (SplitP1Fiber N b) := splitP1LocalTriv N b
  let s₀ : Fin 2 → LocalTriv _ N (SplitP1Fiber N b₀) := splitP1LocalTriv N b₀
  have hs : ∀ a, s a ∈ E.trivs := fun a => hE.symm ▸ ⟨a, rfl, fun _ _ _ _ _ => rfl⟩
  have hs₀ : ∀ a, s₀ a ∈ E₀.trivs := fun a => hE₀.symm ▸ ⟨a, rfl, fun _ _ _ _ _ => rfl⟩
  let ψ : ∀ p : (Set.univ : Set (ProjSpace (Fin 2))),
      SplitP1Fiber N b p ≃ₗ[ℂ] SplitP1Fiber N b₀ p :=
    fun p => (iso p).symm.trans (iso₀ p)
  let entry (a : Fin 2) (j : Fin N) (p : (Set.univ : Set (ProjSpace (Fin 2)))) : ℂ :=
    let _ := Classical.propDecidable
    if hp : p.1 ∈ coordOpen a then
      (((s₀ a).frame p hp).symm (ψ p ((s a).frame p hp (Pi.single j 1)))) i₀
    else 0
  have hentry_reg : ∀ (a : Fin 2) (j : Fin N),
      IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen a) (entry a j) := by
    intro a j p hpa
    obtain ⟨t, ht, hft⟩ := TX.covers (f p.1)
    obtain ⟨W, hW, hpW, hWt⟩ := isRegularMap_isOpen_preimage hf t.isOpen_base p hft
    have hsum : IsRegularAt (Set.univ : Set (ProjSpace (Fin 2))) (fun q =>
        ∑ k : Fin N,
          (let _ := Classical.propDecidable
           if hq : q.1 ∈ W ∧ q.1 ∈ (s₀ a).baseOpen then
             (((s₀ a).frame q hq.2).symm (iso₀ q (t.frame (f q.1) (hWt q hq.1) (Pi.single k 1)))) i₀
           else 0) *
          (let _ := Classical.propDecidable
           if hq : q.1 ∈ W ∧ q.1 ∈ (s a).baseOpen then
             ((t.frame (f q.1) (hWt q hq.1)).symm
               ((iso q).symm ((s a).frame q hq.2 (Pi.single j 1)))) k
           else 0)) p :=
      isRegularAt_sum Finset.univ fun k _ =>
        isRegularAt_mul
          ((hiso₀ t ht (s₀ a) (hs₀ a) W hW hWt i₀ k).1 p ⟨hpW, hpa⟩)
          ((hiso t ht (s a) (hs a) W hW hWt k j).2 p ⟨hpW, hpa⟩)
    refine isRegularAt_congr hsum
      (@IsOpen.inter _ (projZariski (Fin 2)) _ _ hW (isOpen_coordOpen a)) ⟨hpW, hpa⟩
      fun q ⟨hqW, hqa⟩ => ?_
    have hqWa0 : q.1 ∈ W ∧ q.1 ∈ (s₀ a).baseOpen := ⟨hqW, hqa⟩
    have hqWa : q.1 ∈ W ∧ q.1 ∈ (s a).baseOpen := ⟨hqW, hqa⟩
    have hel : entry a j q =
        (((s₀ a).frame q hqa).symm (ψ q ((s a).frame q hqa (Pi.single j 1)))) i₀ := by
      dsimp only [entry]; rw [dif_pos hqa, pi_single_dec]
    rw [hel]
    set w : ZariskiTangent X (f q.1) :=
      (iso q).symm ((s a).frame q hqa (Pi.single j 1))
    have hw : w = ∑ k : Fin N, ((t.frame (f q.1) (hWt q hqW)).symm w k) •
        t.frame (f q.1) (hWt q hqW) (Pi.single k 1) := by
      apply (t.frame (f q.1) (hWt q hqW)).symm.injective
      rw [map_sum]; ext m
      simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Fintype.sum_eq_single m fun k hk => by simp [Pi.single_eq_of_ne' hk]]; simp
    have hpsi : ψ q ((s a).frame q hqa (Pi.single j 1)) = iso₀ q w := rfl
    rw [hpsi, hw, map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd0 : (let _ := Classical.propDecidable
        if hq : q.1 ∈ W ∧ q.1 ∈ (s₀ a).baseOpen then
          (((s₀ a).frame q hq.2).symm (iso₀ q (t.frame (f q.1) (hWt q hq.1) (Pi.single k 1)))) i₀
        else 0) =
        (((s₀ a).frame q hqa).symm (iso₀ q (t.frame (f q.1) (hWt q hqW) (Pi.single k 1)))) i₀ :=
      by dsimp only; rw [dif_pos hqWa0, pi_single_dec]
    have hd1 : (let _ := Classical.propDecidable
        if hq : q.1 ∈ W ∧ q.1 ∈ (s a).baseOpen then
          ((t.frame (f q.1) (hWt q hq.1)).symm
            ((iso q).symm ((s a).frame q hq.2 (Pi.single j 1)))) k
        else 0) =
        ((t.frame (f q.1) (hWt q hqW)).symm w) k := by dsimp only; rw [dif_pos hqWa, pi_single_dec]
    rw [hd0, hd1, mul_comm]
  have hzero : ∀ j : Fin N, entry 0 j (p1Chart0 0) = 0 := by
    intro j
    obtain ⟨R, hR⟩ := exists_poly_of_regular_on_affine (fun z => entry 0 j (p1Chart0 z))
      fun z₀ => p1_local_rat_of_isRegularAt 0 p1Chart0
        (fun z => ⟨by simp, by simp [p1Chart0]⟩) z₀ (hentry_reg 0 j (p1Chart0 z₀) (p1Chart0_mem z₀))
    obtain ⟨S, hS⟩ := exists_poly_of_regular_on_affine (fun w => entry 1 j (p1Chart1 w))
      fun w₀ => p1_local_rat_of_isRegularAt 1 p1Chart1
        (fun w => ⟨by simp, by simp [p1Chart1]⟩) w₀ (hentry_reg 1 j (p1Chart1 w₀) (p1Chart1_mem w₀))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, b j = (m : ℤ) := Int.eq_ofNat_of_zero_le (hb j)
    have htrans : ∀ w : ℂ, w ≠ 0 →
        w ^ (m + 1) * Polynomial.eval w S = Polynomial.eval w⁻¹ R := by
      intro w hw
      rw [← hS w, ← hR w⁻¹, p1Chart0_eq_p1Chart1 hw]
      set p := p1Chart1 w
      have hp0 : p.1 ∈ coordOpen (0 : Fin 2) := by
        change (p1Chart1 w).1 ∈ coordOpen 0
        rw [← p1Chart0_eq_p1Chart1 hw]; exact p1Chart0_mem w⁻¹
      have hp1 : p.1 ∈ coordOpen (1 : Fin 2) := p1Chart1_mem w
      have hrat : p.1.rep 0 / p.1.rep 1 = w := p1Chart1_ratio
      have hvec : (s 0).frame p hp0 (Pi.single j 1) =
          (w ^ b j) • (s 1).frame p hp1 (Pi.single j 1) := by
        ext i v
        simp only [s, splitP1LocalTriv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          have hv1 : v.1 1 ≠ 0 := projLine_coord_ne_zero hp1 v
          have hvd : v.1 0 = w * v.1 1 :=
            (div_eq_iff hv1).mp ((projLine_div_eq_rep v 0 1).trans hrat)
          simp [Pi.single_eq_same, hvd, mul_zpow]
        · simp [Pi.single_eq_of_ne hij]
      have he1 : entry 1 j p =
          (((s₀ 1).frame p hp1).symm (ψ p ((s 1).frame p hp1 (Pi.single j 1)))) i₀ := by
        dsimp only [entry]; rw [dif_pos hp1, pi_single_dec]
      have he0 : entry 0 j p =
          (((s₀ 0).frame p hp0).symm (ψ p ((s 0).frame p hp0 (Pi.single j 1)))) i₀ := by
        dsimp only [entry]; rw [dif_pos hp0, pi_single_dec]
      change w ^ (m + 1) * entry 1 j p = entry 0 j p
      rw [he1, he0]
      set σ : SplitP1Fiber N b₀ p := ψ p ((s 1).frame p hp1 (Pi.single j 1))
      have hlhs : (((s₀ 0).frame p hp0).symm (ψ p ((s 0).frame p hp0 (Pi.single j 1)))) i₀ =
          w ^ b j * (((s₀ 0).frame p hp0).symm σ) i₀ := by
        rw [hvec, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      have hrel0 : (((s₀ 0).frame p hp0).symm σ) i₀ =
          w * (((s₀ 1).frame p hp1).symm σ) i₀ := by
        change (σ i₀).1 (repProjLine p.1) * p.1.rep 0 ^ (-b₀ i₀) =
          w * ((σ i₀).1 (repProjLine p.1) * p.1.rep 1 ^ (-b₀ i₀))
        have hr0 : p.1.rep 0 = w * p.1.rep 1 := (div_eq_iff hp1).mp hrat
        have hneg : -b₀ i₀ = 1 := by rw [hbi₀]; norm_num
        rw [hneg, zpow_one, zpow_one, hr0]; ring
      rw [hlhs, hrel0, hm, zpow_natCast]
      ring
    have hR0 : R = 0 := poly_zero_of_neg_transition htrans
    rw [hR 0, hR0, Polynomial.eval_zero]
  -- Contradiction: row `i₀` of `ψ (p1Chart0 0)` vanishes on a basis, yet `ψ` is surjective.
  let p₀ := p1Chart0 0
  have hp₀ : p₀.1 ∈ coordOpen (0 : Fin 2) := p1Chart0_mem 0
  let v := (ψ p₀).symm ((s₀ 0).frame p₀ hp₀ (Pi.single i₀ 1))
  let c : Fin N → ℂ := ((s 0).frame p₀ hp₀).symm v
  have hv : v = ∑ j : Fin N, c j • (s 0).frame p₀ hp₀ (Pi.single j 1) := by
    apply ((s 0).frame p₀ hp₀).symm.injective
    rw [map_sum]; ext k
    simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single k fun j hj => by simp [Pi.single_eq_of_ne' hj]]; simp [c]
  have h1 : (((s₀ 0).frame p₀ hp₀).symm (ψ p₀ v)) i₀ = 1 := by
    simp [v]
  rw [hv, map_sum, map_sum] at h1
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
  have h0sum : ∑ j : Fin N, c j *
      (((s₀ 0).frame p₀ hp₀).symm (ψ p₀ ((s 0).frame p₀ hp₀ (Pi.single j 1)))) i₀ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj0 : entry 0 j p₀ =
        (((s₀ 0).frame p₀ hp₀).symm (ψ p₀ ((s 0).frame p₀ hp₀ (Pi.single j 1)))) i₀ := by
      dsimp only [entry]; rw [dif_pos hp₀, pi_single_dec]
    have hj := hj0.symm.trans (hzero j)
    rw [hj, mul_zero]
  exact one_ne_zero (h1.symm.trans h0sum)

end SerreAndSplit

/-! ## Section 4. The smooth projective Fano fourfold X in P^2 x P^3 subset P^11 -/

section FanoFourfold

abbrev segreEquiv : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv

def sIdx (i : Fin 3) (a : Fin 4) : Fin 12 := segreEquiv (i, a)

lemma sIdx_surj (m : Fin 12) : ∃ (r : Fin 3) (a : Fin 4), m = sIdx r a :=
  ⟨(segreEquiv.symm m).1, (segreEquiv.symm m).2, by simp [sIdx]⟩

lemma symm_sIdx (r : Fin 3) (a : Fin 4) : segreEquiv.symm (sIdx r a) = (r, a) :=
  segreEquiv.symm_apply_apply (r, a)

lemma sIdx_injective : Function.Injective2 sIdx := fun _ _ _ _ h =>
  Prod.mk.inj (segreEquiv.injective h)

noncomputable def incPoly : MvPolynomial (Fin 12) ℂ :=
  MvPolynomial.X (sIdx 0 1) + MvPolynomial.X (sIdx 1 2) + MvPolynomial.X (sIdx 2 3)

noncomputable def minorPoly (i i' : Fin 3) (a a' : Fin 4) : MvPolynomial (Fin 12) ℂ :=
  MvPolynomial.X (sIdx i a) * MvPolynomial.X (sIdx i' a') -
    MvPolynomial.X (sIdx i a') * MvPolynomial.X (sIdx i' a)

def varXEqs : Set (MvPolynomial (Fin 12) ℂ) :=
  {incPoly} ∪ {P | ∃ (i i' : Fin 3) (a a' : Fin 4), P = minorPoly i i' a a'}

/-- The smooth projective Fano fourfold `X = {x_0 y_1 + x_1 y_2 + x_2 y_3 = 0}` in `P^2 x P^3`,
embedded into `P^11` via the Segre embedding. -/
def varX : Set (ProjSpace (Fin 12)) := projZeroLocus varXEqs

lemma incPoly_homog : incPoly.IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X ℂ (sIdx 0 1)).add
    (MvPolynomial.isHomogeneous_X ℂ (sIdx 1 2))).add
    (MvPolynomial.isHomogeneous_X ℂ (sIdx 2 3))

lemma minorPoly_homog (i i' : Fin 3) (a a' : Fin 4) : (minorPoly i i' a a').IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X ℂ (sIdx i a)).mul
    (MvPolynomial.isHomogeneous_X ℂ (sIdx i' a'))).sub
  ((MvPolynomial.isHomogeneous_X ℂ (sIdx i a')).mul
    (MvPolynomial.isHomogeneous_X ℂ (sIdx i' a)))

lemma varX_isClosed : @IsClosed (ProjSpace (Fin 12)) (projZariski (Fin 12)) varX := by
  refine isClosed_projZeroLocus varXEqs fun P hP => ?_
  rcases hP with rfl | ⟨i, i', a, a', rfl⟩
  · exact ⟨1, incPoly_homog⟩
  · exact ⟨2, minorPoly_homog i i' a a'⟩

def IsIncidence (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) : Prop :=
  x 0 * y 1 + x 1 * y 2 + x 2 * y 3 = 0

noncomputable def segreVec (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) : Fin 12 → ℂ :=
  fun m => x (segreEquiv.symm m).1 * y (segreEquiv.symm m).2

lemma segreVec_sIdx (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (i : Fin 3) (a : Fin 4) :
    segreVec x y (sIdx i a) = x i * y a := by
  simp [segreVec, sIdx]

lemma segreVec_ne_zero {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    segreVec x y ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
  intro h0
  have := congrFun h0 (sIdx i a)
  rw [segreVec_sIdx] at this
  exact mul_ne_zero hi ha this

lemma mk_segreVec_mem_varX {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hinc : IsIncidence x y) :
    Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy) ∈ varX := by
  intro P hP
  rcases hP with rfl | ⟨i, i', a, a', rfl⟩
  · rw [eval_rep_eq_zero_iff incPoly_homog (v := segreVec x y) rfl]
    simpa [incPoly, segreVec_sIdx, IsIncidence, add_assoc] using hinc
  · rw [eval_rep_eq_zero_iff (minorPoly_homog i i' a a') (v := segreVec x y) rfl]
    simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X, segreVec_sIdx]
    ring

noncomputable def segrePt {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hinc : IsIncidence x y) : varX :=
  ⟨Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy),
    mk_segreVec_mem_varX hx hy hinc⟩

lemma mem_varX_relations {z : ProjSpace (Fin 12)} (hz : z ∈ varX) :
    (z.rep (sIdx 0 1) + z.rep (sIdx 1 2) + z.rep (sIdx 2 3) = 0) ∧
    (∀ i i' a a', z.rep (sIdx i a) * z.rep (sIdx i' a') =
      z.rep (sIdx i a') * z.rep (sIdx i' a)) := by
  refine ⟨?_, fun i i' a a' => ?_⟩
  · have h := hz incPoly (Or.inl rfl)
    simpa [incPoly] using h
  · have h := hz (minorPoly i i' a a') (Or.inr ⟨i, i', a, a', rfl⟩)
    simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X] at h
    exact sub_eq_zero.mp h

lemma mem_varX_factor {z : ProjSpace (Fin 12)} (hz : z ∈ varX) :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0),
      IsIncidence x y ∧ z = Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy) := by
  obtain ⟨hinc0, hmin⟩ := mem_varX_relations hz
  have ⟨m₀, hm₀⟩ : ∃ m₀, z.rep m₀ ≠ 0 := by
    by_contra h; push Not at h; exact z.rep_nonzero (funext h)
  let i₀ := (segreEquiv.symm m₀).1
  let a₀ := (segreEquiv.symm m₀).2
  have hc₀ : z.rep (sIdx i₀ a₀) ≠ 0 := by simpa [sIdx, i₀, a₀] using hm₀
  let x : Fin 3 → ℂ := fun i => z.rep (sIdx i a₀)
  let y : Fin 4 → ℂ := fun a => z.rep (sIdx i₀ a)
  have hx : x ≠ 0 := fun h => hc₀ (congrFun h i₀)
  have hy : y ≠ 0 := fun h => hc₀ (congrFun h a₀)
  have hfac : ∀ i a, x i * y a = z.rep (sIdx i₀ a₀) * z.rep (sIdx i a) := fun i a => by
    dsimp only [x, y]; rw [hmin i i₀ a₀ a, mul_comm]
  have hinc : IsIncidence x y := by
    unfold IsIncidence
    rw [hfac 0 1, hfac 1 2, hfac 2 3]
    linear_combination z.rep (sIdx i₀ a₀) * hinc0
  refine ⟨x, y, hx, hy, hinc, ?_⟩
  rw [← Projectivization.mk_rep z, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (z.rep (sIdx i₀ a₀))⁻¹ (inv_ne_zero hc₀), ?_⟩
  ext m; obtain ⟨i, a, rfl⟩ := sIdx_surj m
  simp only [Units.smul_def, Pi.smul_apply, Units.val_mk0, smul_eq_mul, segreVec_sIdx,
    hfac i a, inv_mul_cancel_left₀ hc₀]

/-! ### The 9 algebraic affine charts covering X -/

abbrev Chart9 : Type := Fin 3 × Fin 3

def otherX : Fin 3 → Fin 2 → Fin 3
  | 0 => ![1, 2]
  | 1 => ![0, 2]
  | 2 => ![0, 1]

def availY : Fin 3 → Fin 3 → Fin 4
  | 0 => ![0, 2, 3]
  | 1 => ![0, 1, 3]
  | 2 => ![0, 1, 2]

def otherY (i k : Fin 3) : Fin 2 → Fin 4 := fun t => availY i (otherX k t)

def chartPivot (c : Chart9) : Fin 12 := sIdx c.1 (availY c.1 c.2)

def chartIdx (c : Chart9) : Fin 4 → Fin 12 :=
  ![sIdx (otherX c.1 0) (availY c.1 c.2),
    sIdx (otherX c.1 1) (availY c.1 c.2),
    sIdx c.1 (otherY c.1 c.2 0),
    sIdx c.1 (otherY c.1 c.2 1)]

noncomputable def chartXPoly (i : Fin 3) (r : Fin 3) : MvPolynomial (Fin 4) ℂ :=
  if r = i then 1
  else if r = otherX i 0 then MvPolynomial.X 0
  else MvPolynomial.X 1

noncomputable def chartYBase (i k : Fin 3) (a : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  if a = availY i k then 1
  else if a = otherY i k 0 then MvPolynomial.X 2
  else if a = otherY i k 1 then MvPolynomial.X 3
  else 0

noncomputable def chartYPoly (i k : Fin 3) (a : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  if a = i.succ then
    -(chartXPoly i (otherX i 0) * chartYBase i k (otherX i 0).succ +
      chartXPoly i (otherX i 1) * chartYBase i k (otherX i 1).succ)
  else chartYBase i k a

noncomputable def chartPoly (c : Chart9) (m : Fin 12) : MvPolynomial (Fin 4) ℂ :=
  chartXPoly c.1 (segreEquiv.symm m).1 * chartYPoly c.1 c.2 (segreEquiv.symm m).2

lemma chartPoly_pivot (c : Chart9) : chartPoly c (chartPivot c) = 1 := by
  rcases c with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;>
    simp [chartPoly, chartPivot, sIdx, chartXPoly, chartYPoly, chartYBase, availY]

lemma chartPoly_idx (c : Chart9) (t : Fin 4) :
    chartPoly c (chartIdx c t) = MvPolynomial.X t := by
  rcases c with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> fin_cases t <;>
    simp [chartPoly, chartIdx, sIdx, chartXPoly, chartYPoly, chartYBase, otherX, availY, otherY]

lemma chart_incidence_poly (i k : Fin 3) :
    chartXPoly i 0 * chartYPoly i k 1 + chartXPoly i 1 * chartYPoly i k 2 +
      chartXPoly i 2 * chartYPoly i k 3 = 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [chartXPoly, chartYPoly, chartYBase, otherX, availY, otherY]

noncomputable def chart9 (c : Chart9) : AffineChartData varX 4 where
  pivot := chartPivot c
  idx := chartIdx c
  poly := chartPoly c
  poly_pivot := chartPoly_pivot c
  poly_idx := chartPoly_idx c
  param_mem u := by
    let xv : Fin 3 → ℂ := fun r => MvPolynomial.eval u (chartXPoly c.1 r)
    let yv : Fin 4 → ℂ := fun a => MvPolynomial.eval u (chartYPoly c.1 c.2 a)
    have hxv : xv ≠ 0 := fun h => by
      have := congrFun h c.1; simp [xv, chartXPoly] at this
    have hyv : yv ≠ 0 := fun h => by
      have := congrFun h (availY c.1 c.2)
      rcases c with ⟨i, k⟩
      fin_cases i <;> fin_cases k <;> simp [yv, chartYPoly, chartYBase, availY] at this
    have hinc : IsIncidence xv yv := by
      have h := congrArg (MvPolynomial.eval u) (chart_incidence_poly c.1 c.2)
      simpa [IsIncidence, xv, yv] using h
    have heq : (fun m => MvPolynomial.eval u (chartPoly c m)) = segreVec xv yv := by
      ext m; simp [chartPoly, segreVec, xv, yv]
    rw [heq]
    exact ⟨segreVec_ne_zero hxv hyv, mk_segreVec_mem_varX hxv hyv hinc⟩
  coord_recover z hzp m := by
    obtain ⟨hinc0, hmin⟩ := mem_varX_relations z.2
    rcases c with ⟨i, k⟩
    have hpiv : z.1.rep (sIdx i (availY i k)) ≠ 0 := hzp
    obtain ⟨r, a, rfl⟩ := sIdx_surj m
    let u : Fin 4 → ℂ := fun t => z.1.rep (chartIdx (i, k) t) / z.1.rep (sIdx i (availY i k))
    change z.1.rep (sIdx r a) / z.1.rep (sIdx i (availY i k)) =
      MvPolynomial.eval u (chartPoly (i, k) (sIdx r a))
    simp only [chartPoly, symm_sIdx, map_mul]
    have hsplit : z.1.rep (sIdx r a) / z.1.rep (sIdx i (availY i k)) =
        (z.1.rep (sIdx r (availY i k)) / z.1.rep (sIdx i (availY i k))) *
        (z.1.rep (sIdx i a) / z.1.rep (sIdx i (availY i k))) := by
      rw [div_mul_div_comm, hmin r i (availY i k) a, mul_comm (z.1.rep (sIdx r a)),
        mul_div_mul_left _ _ hpiv]
    rw [hsplit]
    congr 1
    · by_cases hri : r = i
      · subst hri; simp [chartXPoly, div_self hpiv]
      · fin_cases i <;> fin_cases r <;>
          first | exact (hri rfl).elim | simp [chartXPoly, otherX, u, chartIdx]
    · by_cases ha : a = i.succ
      · rw [ha]
        have hrel : z.1.rep (sIdx i i.succ) * z.1.rep (sIdx i (availY i k)) =
            -(z.1.rep (sIdx (otherX i 0) (availY i k)) * z.1.rep (sIdx i (otherX i 0).succ) +
              z.1.rep (sIdx (otherX i 1) (availY i k)) * z.1.rep (sIdx i (otherX i 1).succ)) := by
          fin_cases i
          · simp only [otherX, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ, Fin.isValue]
            change z.1.rep (sIdx 0 1) * z.1.rep (sIdx 0 (availY 0 k)) =
              -(z.1.rep (sIdx 1 (availY 0 k)) * z.1.rep (sIdx 0 2) +
                z.1.rep (sIdx 2 (availY 0 k)) * z.1.rep (sIdx 0 3))
            rw [hmin 1 0 (availY 0 k) 2, hmin 2 0 (availY 0 k) 3]
            linear_combination z.1.rep (sIdx 0 (availY 0 k)) * hinc0
          · simp only [otherX, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ, Fin.isValue]
            change z.1.rep (sIdx 1 2) * z.1.rep (sIdx 1 (availY 1 k)) =
              -(z.1.rep (sIdx 0 (availY 1 k)) * z.1.rep (sIdx 1 1) +
                z.1.rep (sIdx 2 (availY 1 k)) * z.1.rep (sIdx 1 3))
            rw [hmin 0 1 (availY 1 k) 1, hmin 2 1 (availY 1 k) 3]
            linear_combination z.1.rep (sIdx 1 (availY 1 k)) * hinc0
          · simp only [otherX, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ, Fin.isValue]
            change z.1.rep (sIdx 2 3) * z.1.rep (sIdx 2 (availY 2 k)) =
              -(z.1.rep (sIdx 0 (availY 2 k)) * z.1.rep (sIdx 2 1) +
                z.1.rep (sIdx 1 (availY 2 k)) * z.1.rep (sIdx 2 2))
            rw [hmin 0 2 (availY 2 k) 1, hmin 1 2 (availY 2 k) 2]
            linear_combination z.1.rep (sIdx 2 (availY 2 k)) * hinc0
        have hdiv : z.1.rep (sIdx i i.succ) / z.1.rep (sIdx i (availY i k)) =
            -((z.1.rep (sIdx (otherX i 0) (availY i k)) / z.1.rep (sIdx i (availY i k))) *
              (z.1.rep (sIdx i (otherX i 0).succ) / z.1.rep (sIdx i (availY i k))) +
              (z.1.rep (sIdx (otherX i 1) (availY i k)) / z.1.rep (sIdx i (availY i k))) *
              (z.1.rep (sIdx i (otherX i 1).succ) / z.1.rep (sIdx i (availY i k)))) := by
          rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← neg_div, ← hrel,
            mul_div_mul_right _ _ hpiv]
        rw [hdiv]
        fin_cases i <;> fin_cases k
        · simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx]
        · have hp' : z.1.rep (sIdx 0 2) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
        · have hp' : z.1.rep (sIdx 0 3) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
        · simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx]
        · have hp' : z.1.rep (sIdx 1 1) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
        · have hp' : z.1.rep (sIdx 1 3) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
        · simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx]
        · have hp' : z.1.rep (sIdx 2 1) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
        · have hp' : z.1.rep (sIdx 2 2) ≠ 0 := hpiv
          simp [chartYPoly, chartXPoly, chartYBase, otherX, availY, otherY, u, chartIdx,
            div_self hp']
      · by_cases hak : a = availY i k
        · subst hak
          have hne : availY i k ≠ i.succ := by
            have hv : (availY i k).val ≠ (i.succ).val := by
              fin_cases i <;> fin_cases k <;> simp [availY]
            exact fun h => hv (congrArg Fin.val h)
          rw [chartYPoly, if_neg hne, chartYBase, if_pos rfl, map_one, div_self hpiv]
        · fin_cases i <;> fin_cases k <;> fin_cases a <;>
            first | exact (ha rfl).elim | exact (hak rfl).elim |
              simp [chartYPoly, chartYBase, otherX, availY, otherY, u, chartIdx]

lemma chart9_covers (z : varX) : ∃ c : Chart9, z.1 ∈ coordOpen (chart9 c).pivot := by
  obtain ⟨x, y, hx, hy, hinc, hz⟩ := mem_varX_factor z.2
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have ⟨k, hk⟩ : ∃ k : Fin 3, y (availY i k) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    have hys : y i.succ = 0 := by
      unfold IsIncidence at hinc
      fin_cases i
      · have hb : y 2 = 0 := by simpa [availY] using h1
        have hc : y 3 = 0 := by simpa [availY] using h2
        rw [hb, hc] at hinc
        simp only [mul_zero, add_zero] at hinc
        exact (mul_eq_zero.mp hinc).resolve_left hi
      · have hb : y 1 = 0 := by simpa [availY] using h1
        have hc : y 3 = 0 := by simpa [availY] using h2
        rw [hb, hc] at hinc
        simp only [mul_zero, add_zero, zero_add] at hinc
        exact (mul_eq_zero.mp hinc).resolve_left hi
      · have hb : y 1 = 0 := by simpa [availY] using h1
        have hc : y 2 = 0 := by simpa [availY] using h2
        rw [hb, hc] at hinc
        simp only [mul_zero, zero_add] at hinc
        exact (mul_eq_zero.mp hinc).resolve_left hi
    apply hy; ext a
    fin_cases i
    · fin_cases a; exact h0; exact hys; exact h1; exact h2
    · fin_cases a; exact h0; exact h1; exact hys; exact h2
    · fin_cases a; exact h0; exact h1; exact h2; exact hys
  refine ⟨(i, k), ?_⟩
  have hne : segreVec x y (chartPivot (i, k)) ≠ 0 := by
    simp only [chartPivot, segreVec_sIdx]; exact mul_ne_zero hi hk
  have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (chartPivot (i, k)))
    (MvPolynomial.isHomogeneous_X ℂ _) hz.symm).mpr (by simpa using hne)
  simpa [coordOpen, chart9] using h

/-- The canonical tangent bundle `TX` of `varX`. -/
noncomputable def varTX : AlgVecBundle varX 4 (ZariskiTangent varX) :=
  mkTangentBundleOfCharts varX 4 chart9 chart9_covers

/-! ### Irreducibility and Krull dimension 4 of varX -/

lemma poly_zero_on_curve {P : MvPolynomial (Fin 12) ℂ} (G : Fin 12 → Polynomial ℂ)
    (S : Polynomial ℂ) (hS : S ≠ 0)
    (hvan : ∀ t : ℂ, Polynomial.eval t S ≠ 0 →
      MvPolynomial.eval (fun m => Polynomial.eval t (G m)) P = 0) :
    MvPolynomial.eval (fun m => Polynomial.eval 0 (G m)) P = 0 := by
  let Q : Polynomial ℂ := MvPolynomial.aeval G P
  have hev : ∀ t : ℂ, Polynomial.eval t Q =
      MvPolynomial.eval (fun m => Polynomial.eval t (G m)) P := by
    intro t
    exact DFunLike.congr_fun
      (MvPolynomial.ringHom_ext'
        (RingHom.ext fun c => by simp)
        (fun m => by simp) :
        (Polynomial.evalRingHom t).comp (MvPolynomial.aeval (R := ℂ) G).toRingHom =
          MvPolynomial.eval (fun m => Polynomial.eval t (G m))) P
  have hQ0 : Q = 0 := poly_eq_zero_of_cofinite hS fun t ht => (hev t).trans (hvan t ht)
  rw [← hev 0, hQ0, Polynomial.eval_zero]

lemma varX_chart00_dense {m : ℕ} {P : MvPolynomial (Fin 12) ℂ} (hP : P.IsHomogeneous m)
    (hvan : ∀ u : Fin 4 → ℂ, MvPolynomial.eval ((chart9 (0, 0)).param u).1.1.rep P = 0)
    (z : ProjSpace (Fin 12)) (hz : z ∈ varX) :
    MvPolynomial.eval z.rep P = 0 := by
  obtain ⟨x, y, hx, hy, hinc, rfl⟩ := mem_varX_factor hz
  rw [eval_rep_eq_zero_iff hP rfl]
  have hparam : ∀ (s₁ s₂ t₂ t₃ : ℂ),
      MvPolynomial.eval (segreVec ![1, s₁, s₂] ![1, -(s₁ * t₂ + s₂ * t₃), t₂, t₃]) P = 0 := by
    intro s₁ s₂ t₂ t₃
    let u : Fin 4 → ℂ := ![s₁, s₂, t₂, t₃]
    have h0 := (eval_rep_eq_zero_iff hP (x := ((chart9 (0, 0)).param u).1.1) rfl).mp (hvan u)
    have hvec : (fun m => MvPolynomial.eval u (chartPoly (0, 0) m)) =
        segreVec ![1, s₁, s₂] ![1, -(s₁ * t₂ + s₂ * t₃), t₂, t₃] := by
      ext m
      obtain ⟨r, a, rfl⟩ := sIdx_surj m
      fin_cases r <;> fin_cases a <;>
        simp [chartPoly, sIdx, chartXPoly, chartYPoly, chartYBase, otherX, availY, otherY,
          segreVec, u]
    rwa [← hvec]
  have hopen : ∀ (a : Fin 3 → ℂ) (b : Fin 4 → ℂ),
      a 0 ≠ 0 → b 0 ≠ 0 → IsIncidence a b → MvPolynomial.eval (segreVec a b) P = 0 := by
    intro a b ha0 hb0 hab
    have hsc : segreVec a b =
        (a 0 * b 0) • segreVec ![1, a 1 / a 0, a 2 / a 0]
          ![1, -((a 1 / a 0) * (b 2 / b 0) + (a 2 / a 0) * (b 3 / b 0)),
            b 2 / b 0, b 3 / b 0] := by
      have hb1 : b 1 = -((a 1 * b 2 + a 2 * b 3) / a 0) := by
        rw [eq_neg_iff_add_eq_zero, add_div' _ _ _ ha0, div_eq_zero_iff]
        left; unfold IsIncidence at hab; linear_combination hab
      ext m
      obtain ⟨r, q, rfl⟩ := sIdx_surj m
      fin_cases r <;> fin_cases q <;>
        (simp only [Pi.smul_apply, smul_eq_mul, segreVec_sIdx];
         dsimp; (try rw [hb1]); field_simp [ha0, hb0]; try ring)
    rw [hsc, eval_smul_homogeneous hP, hparam, mul_zero]
  -- Step 1: allow b 0 = 0 when a 0 ≠ 0 by deforming b 0 -> b 0 + t
  have ha0_case : ∀ (a : Fin 3 → ℂ) (b : Fin 4 → ℂ),
      a 0 ≠ 0 → IsIncidence a b → MvPolynomial.eval (segreVec a b) P = 0 := by
    intro a b ha0 hab
    by_cases hb0 : b 0 ≠ 0
    · exact hopen a b ha0 hb0 hab
    · push Not at hb0
      let B : Fin 4 → Polynomial ℂ :=
        ![Polynomial.X, Polynomial.C (b 1), Polynomial.C (b 2), Polynomial.C (b 3)]
      let G : Fin 12 → Polynomial ℂ := fun m =>
        Polynomial.C (a (segreEquiv.symm m).1) * B (segreEquiv.symm m).2
      have h0 := poly_zero_on_curve (P := P) G Polynomial.X Polynomial.X_ne_zero fun t ht => by
        have ht0 : t ≠ 0 := by simpa using ht
        have heq : (fun m => Polynomial.eval t (G m)) = segreVec a ![t, b 1, b 2, b 3] := by
          ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
          fin_cases q <;> simp [symm_sIdx, G, B, segreVec]
        rw [heq]; exact hopen a ![t, b 1, b 2, b 3] ha0 ht0 hab
      have h0eq : (fun m => Polynomial.eval 0 (G m)) = segreVec a b := by
        ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
        fin_cases q <;> simp [symm_sIdx, G, B, segreVec, hb0]
      rwa [h0eq] at h0
  -- Step 2: allow x 0 = 0 by deforming x 0 -> t and adjusting y 2 (if x 1 ≠ 0) or y 3 (if x 2 ≠ 0)
  by_cases hx0 : x 0 ≠ 0
  · exact ha0_case x y hx0 hinc
  · push Not at hx0
    by_cases hx1 : x 1 ≠ 0
    · let A : Fin 3 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (x 1), Polynomial.C (x 2)]
      let B : Fin 4 → Polynomial ℂ :=
        ![Polynomial.C (y 0), Polynomial.C (y 1),
          Polynomial.C (y 2) - Polynomial.C (y 1 / x 1) * Polynomial.X, Polynomial.C (y 3)]
      let G : Fin 12 → Polynomial ℂ := fun m =>
        A (segreEquiv.symm m).1 * B (segreEquiv.symm m).2
      have h0 := poly_zero_on_curve (P := P) G Polynomial.X Polynomial.X_ne_zero fun t ht => by
        have ht0 : t ≠ 0 := by simpa using ht
        have heq : (fun m => Polynomial.eval t (G m)) =
            segreVec ![t, x 1, x 2] ![y 0, y 1, y 2 - y 1 / x 1 * t, y 3] := by
          ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases q <;> (simp [symm_sIdx, G, A, B, segreVec]; try ring)
        rw [heq]
        refine ha0_case _ _ ht0 ?_
        unfold IsIncidence at hinc ⊢
        have hc1 : x 1 * (y 1 / x 1 * t) = t * y 1 := by
          rw [← mul_assoc, mul_div_cancel₀ _ hx1, mul_comm]
        rw [hx0] at hinc
        calc (![t, x 1, x 2] : Fin 3 → ℂ) 0 *
              (![y 0, y 1, y 2 - y 1 / x 1 * t, y 3] : Fin 4 → ℂ) 1 +
              ![t, x 1, x 2] 1 * ![y 0, y 1, y 2 - y 1 / x 1 * t, y 3] 2 +
              ![t, x 1, x 2] 2 * ![y 0, y 1, y 2 - y 1 / x 1 * t, y 3] 3
            = t * y 1 + x 1 * (y 2 - y 1 / x 1 * t) + x 2 * y 3 := rfl
          _ = (0 * y 1 + x 1 * y 2 + x 2 * y 3) - (x 1 * (y 1 / x 1 * t) - t * y 1) := by ring
          _ = 0 := by rw [hinc, hc1]; ring
      have h0eq : (fun m => Polynomial.eval 0 (G m)) = segreVec x y := by
        ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
        fin_cases r <;> fin_cases q <;> simp [symm_sIdx, G, A, B, segreVec, hx0]
      rwa [h0eq] at h0
    · push Not at hx1
      have hx2 : x 2 ≠ 0 := fun hx2 => hx (by ext r; fin_cases r <;> assumption)
      let A : Fin 3 → Polynomial ℂ := ![Polynomial.X, 0, Polynomial.C (x 2)]
      let B : Fin 4 → Polynomial ℂ :=
        ![Polynomial.C (y 0), Polynomial.C (y 1), Polynomial.C (y 2),
          Polynomial.C (y 3) - Polynomial.C (y 1 / x 2) * Polynomial.X]
      let G : Fin 12 → Polynomial ℂ := fun m =>
        A (segreEquiv.symm m).1 * B (segreEquiv.symm m).2
      have h0 := poly_zero_on_curve (P := P) G Polynomial.X Polynomial.X_ne_zero fun t ht => by
        have ht0 : t ≠ 0 := by simpa using ht
        have heq : (fun m => Polynomial.eval t (G m)) =
            segreVec ![t, 0, x 2] ![y 0, y 1, y 2, y 3 - y 1 / x 2 * t] := by
          ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases q <;> (simp [symm_sIdx, G, A, B, segreVec]; try ring)
        rw [heq]
        refine ha0_case _ _ ht0 ?_
        unfold IsIncidence at hinc ⊢
        have hc2 : x 2 * (y 1 / x 2 * t) = t * y 1 := by
          rw [← mul_assoc, mul_div_cancel₀ _ hx2, mul_comm]
        rw [hx0, hx1] at hinc
        calc (![t, 0, x 2] : Fin 3 → ℂ) 0 *
              (![y 0, y 1, y 2, y 3 - y 1 / x 2 * t] : Fin 4 → ℂ) 1 +
              ![t, 0, x 2] 1 * ![y 0, y 1, y 2, y 3 - y 1 / x 2 * t] 2 +
              ![t, 0, x 2] 2 * ![y 0, y 1, y 2, y 3 - y 1 / x 2 * t] 3
            = t * y 1 + 0 * y 2 + x 2 * (y 3 - y 1 / x 2 * t) := rfl
          _ = (0 * y 1 + 0 * y 2 + x 2 * y 3) - (x 2 * (y 1 / x 2 * t) - t * y 1) := by ring
          _ = 0 := by rw [hinc, hc2]; ring
      have h0eq : (fun m => Polynomial.eval 0 (G m)) = segreVec x y := by
        ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
        fin_cases r <;> fin_cases q <;> simp [symm_sIdx, G, A, B, segreVec, hx0, hx1]
      rwa [h0eq] at h0

lemma isIrreducible_of_dense_aff_map {ι : Type} [Fintype ι] {k : ℕ}
    (Z : Set (ProjSpace ι)) (G : ι → MvPolynomial (Fin k) ℂ)
    (hmem : ∀ u : Fin k → ℂ, ∃ hu : (fun j => MvPolynomial.eval u (G j)) ≠ 0,
      Projectivization.mk ℂ (fun j => MvPolynomial.eval u (G j)) hu ∈ Z)
    (hdense : ∀ (m : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous m →
      (∀ u : Fin k → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval u (G j)) P = 0) →
      ∀ z ∈ Z, MvPolynomial.eval z.rep P = 0) :
    @IsIrreducible (ProjSpace ι) (projZariski ι) Z := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  let _ : TopologicalSpace (Fin k → ℂ) := affZariski k
  let U : Set (Fin k → ℂ) := Set.univ
  let f : U → ProjSpace ι := fun u =>
    Projectivization.mk ℂ (fun j => MvPolynomial.eval u.1 (G j)) (hmem u.1).choose
  have hcont := continuous_aff_to_proj G f fun u => ⟨(hmem u.1).choose, rfl⟩
  have hirr_u : IsIrreducible U :=
    isIrreducible_aff_open isOpen_univ ⟨0, trivial⟩
  have hirr_im : IsIrreducible (Set.range f) := by
    have heq : Set.range f = (fun u : Fin k → ℂ => f ⟨u, trivial⟩) '' U := by
      ext z; constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.1, trivial, rfl⟩
      · rintro ⟨u, _, rfl⟩; exact ⟨⟨u, trivial⟩, rfl⟩
    have hsu : Continuous (fun u : Fin k → ℂ => (⟨u, trivial⟩ : U)) :=
      Continuous.subtype_mk continuous_id (fun _ => trivial)
    have hcf : Continuous (fun u : Fin k → ℂ => f ⟨u, trivial⟩) := hcont.comp hsu
    rw [heq]; exact hirr_u.image _ hcf.continuousOn
  have hsub1 : Set.range f ⊆ Z := by rintro _ ⟨u, rfl⟩; exact (hmem u.1).choose_spec
  have hsub2 : Z ⊆ closure (Set.range f) := by
    intro z hz
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨m, P, hP, hzP, hPU⟩ := (isOpen_iff_forall_basicOpen U).mp hU z hzU
    have hex : ∃ u : Fin k → ℂ, MvPolynomial.eval (fun j => MvPolynomial.eval u (G j)) P ≠ 0 := by
      by_contra hall; push Not at hall
      exact hzP (hdense m P hP hall z hz)
    obtain ⟨u, hu⟩ := hex
    refine ⟨f ⟨u, trivial⟩, hPU ?_, ⟨⟨u, trivial⟩, rfl⟩⟩
    exact (eval_rep_ne_zero_iff hP (x := f ⟨u, trivial⟩) rfl).mpr hu
  have hcl_eq : closure Z = closure (Set.range f) :=
    Set.Subset.antisymm (closure_minimal hsub2 isClosed_closure) (closure_mono hsub1)
  refine ⟨⟨f ⟨0, trivial⟩, hsub1 ⟨⟨0, trivial⟩, rfl⟩⟩,
    fun V₁ V₂ hV₁ hV₂ h1 h2 => ?_⟩
  have h1' : (closure (Set.range f) ∩ V₁).Nonempty := h1.mono (by
    rw [← hcl_eq]; exact Set.inter_subset_inter_left V₁ subset_closure)
  have h2' : (closure (Set.range f) ∩ V₂).Nonempty := h2.mono (by
    rw [← hcl_eq]; exact Set.inter_subset_inter_left V₂ subset_closure)
  obtain ⟨y, hycl, hyV⟩ := hirr_im.isPreirreducible.closure V₁ V₂ hV₁ hV₂ h1' h2'
  obtain ⟨w, hwV, hwr⟩ := mem_closure_iff.mp hycl (V₁ ∩ V₂) (hV₁.inter hV₂) hyV
  exact ⟨w, hsub1 hwr, hwV⟩

lemma varX_isIrreducible : @IsIrreducible (ProjSpace (Fin 12)) (projZariski (Fin 12)) varX :=
  isIrreducible_of_dense_aff_map varX (chartPoly (0, 0)) (chart9 (0, 0)).param_mem
    fun _ _ hP hall z hz => varX_chart00_dense hP
      (fun u =>
        (eval_rep_eq_zero_iff hP (x := ((chart9 (0, 0)).param u).1.1) rfl).mpr (hall u)) z hz

lemma isIrreducible_subspace_of_proj {ι : Type} [Fintype ι] {X Z : Set (ProjSpace ι)}
    (hZX : Z ⊆ X) (hZ : @IsIrreducible (ProjSpace ι) (projZariski ι) Z) :
    @IsIrreducible X (subspaceZariski X) {x : X | x.1 ∈ Z} := by
  let _ : TopologicalSpace (ProjSpace ι) := projZariski ι
  let _ : TopologicalSpace X := subspaceZariski X
  obtain ⟨z₀, hz₀⟩ := hZ.nonempty
  refine ⟨⟨⟨z₀, hZX hz₀⟩, hz₀⟩, fun U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁, hx₁U⟩ ⟨x₂, hx₂, hx₂U⟩ => ?_⟩
  rw [isOpen_induced_iff] at hU₁ hU₂
  obtain ⟨V₁, hV₁, rfl⟩ := hU₁
  obtain ⟨V₂, hV₂, rfl⟩ := hU₂
  obtain ⟨y, hyZ, hy₁, hy₂⟩ := hZ.isPreirreducible V₁ V₂ hV₁ hV₂
    ⟨x₁.1, hx₁, hx₁U⟩ ⟨x₂.1, hx₂, hx₂U⟩
  exact ⟨⟨y, hZX hyZ⟩, hyZ, hy₁, hy₂⟩

lemma varX_zariskiDim : zariskiDim varX = (4 : WithBot ℕ∞) := by
  apply le_antisymm
  · exact zariskiDim_le_of_affine_cover varX 4 (fun c => coordOpen (chart9 c).pivot)
      (fun c => isOpen_coordOpen _) (fun z hz => chart9_covers ⟨z, hz⟩)
      (fun c => (chart9 c).homeomorph)
  · let _ : TopologicalSpace (ProjSpace (Fin 12)) := projZariski (Fin 12)
    let _ : TopologicalSpace varX := subspaceZariski varX
    -- Explicit strict chain Z₀ ⊂ Z₁ ⊂ Z₂ ⊂ Z₃ ⊂ Z₄ = varX of irreducible closed subsets
    let S₀ : Set (ProjSpace (Fin 12)) :=
      varX ∩ projZeroLocus {P | ∃ m : Fin 12, m ≠ sIdx 0 0 ∧ P = MvPolynomial.X m}
    let S₁ : Set (ProjSpace (Fin 12)) :=
      varX ∩ projZeroLocus {P | ∃ m : Fin 12, m ≠ sIdx 0 0 ∧ m ≠ sIdx 0 2 ∧ P = MvPolynomial.X m}
    let S₂ : Set (ProjSpace (Fin 12)) :=
      varX ∩ projZeroLocus {P | ∃ m : Fin 12,
        m ≠ sIdx 0 0 ∧ m ≠ sIdx 0 2 ∧ m ≠ sIdx 0 3 ∧ P = MvPolynomial.X m}
    let S₃ : Set (ProjSpace (Fin 12)) :=
      varX ∩ projZeroLocus {P | ∃ a : Fin 4, P = MvPolynomial.X (sIdx 2 a)}
    have hcl : ∀ T : Set (MvPolynomial (Fin 12) ℂ),
        (∀ P ∈ T, ∃ m, P.IsHomogeneous m) → IsClosed {x : varX | x.1 ∈ varX ∩ projZeroLocus T} :=
      fun T hT => (varX_isClosed.inter (isClosed_projZeroLocus T hT)).preimage
        continuous_subtype_val
    have hxhom : ∀ m : Fin 12, ∃ d, (MvPolynomial.X m : MvPolynomial (Fin 12) ℂ).IsHomogeneous d :=
      fun m => ⟨1, MvPolynomial.isHomogeneous_X ℂ m⟩
    -- Irreducibility of S₀ (point)
    let p00 := segrePt (x := ![1, 0, 0]) (y := ![1, 0, 0, 0])
      (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))
      (by simp [IsIncidence])
    have hS₀_eq : S₀ = {p00.1} := by
      ext z; constructor
      · rintro ⟨_, hz⟩
        have h0 : ∀ m : Fin 12, m ≠ sIdx 0 0 → z.rep m = 0 := fun m hm =>
          by simpa using hz (MvPolynomial.X m) ⟨m, hm, rfl⟩
        have hc : z.rep (sIdx 0 0) ≠ 0 := fun hc => z.rep_nonzero <| funext fun m =>
          if hm : m = sIdx 0 0 then hm ▸ hc else h0 m hm
        rw [← Projectivization.mk_rep z]
        change _ = Projectivization.mk ℂ (segreVec ![1, 0, 0] ![1, 0, 0, 0]) _
        refine mk_eq_mk_of_smul hc fun m => ?_
        by_cases hm : m = sIdx 0 0
        · subst hm; simp [segreVec_sIdx]
        · rw [h0 m hm]; symm; apply mul_eq_zero_of_right
          obtain ⟨r, a, rfl⟩ := sIdx_surj m
          have hne : ¬(r = 0 ∧ a = 0) := fun ⟨hr, ha⟩ => hm (by rw [hr, ha])
          fin_cases r <;> fin_cases a <;> simp_all [segreVec_sIdx]
      · rintro rfl
        refine ⟨p00.2, ?_⟩; rintro _ ⟨m, hm, rfl⟩
        exact mk_eval_X_eq_zero (by
          obtain ⟨r, a, rfl⟩ := sIdx_surj m
          have hne : ¬(r = 0 ∧ a = 0) := fun ⟨hr, ha⟩ => hm (by rw [hr, ha])
          fin_cases r <;> fin_cases a <;> simp_all [segreVec_sIdx])
    have hS₀_irr : @IsIrreducible (ProjSpace (Fin 12)) (projZariski (Fin 12)) S₀ := by
      rw [hS₀_eq]; exact isIrreducible_singleton
    -- Irreducibility of S₁ (P^1)
    let G₁ : Fin 12 → MvPolynomial (Fin 1) ℂ := fun m =>
      if m = sIdx 0 0 then 1 else if m = sIdx 0 2 then MvPolynomial.X 0 else 0
    have hS₁_irr : @IsIrreducible (ProjSpace (Fin 12)) (projZariski (Fin 12)) S₁ := by
      refine isIrreducible_of_dense_aff_map S₁ G₁ (fun u => ?_) (fun d P hP hall z ⟨_, hz⟩ => ?_)
      · have heq : (fun m => MvPolynomial.eval u (G₁ m)) = segreVec ![1, 0, 0] ![1, 0, u 0, 0] := by
          ext m; obtain ⟨r, a, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases a <;> simp [G₁, sIdx, segreVec]
        rw [heq]
        have hx1 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        have hy1 : (![1, 0, u 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        refine ⟨segreVec_ne_zero hx1 hy1, mk_segreVec_mem_varX hx1 hy1 (by simp [IsIncidence]),
          ?_⟩; rintro _ ⟨m, hm0, hm2, rfl⟩
        exact mk_eval_X_eq_zero ((congrFun heq m).symm.trans (by simp [G₁, hm0, hm2]))
      · have h0 : ∀ m, m ≠ sIdx 0 0 → m ≠ sIdx 0 2 → z.rep m = 0 := fun m h1 h2 =>
          by simpa using hz (MvPolynomial.X m) ⟨m, h1, h2, rfl⟩
        let H : Fin 12 → Polynomial ℂ := fun m =>
          if m = sIdx 0 0 then Polynomial.C (z.rep (sIdx 0 0)) + Polynomial.X
          else if m = sIdx 0 2 then Polynomial.C (z.rep (sIdx 0 2)) else 0
        let S : Polynomial ℂ := Polynomial.C (z.rep (sIdx 0 0)) + Polynomial.X
        have hSne : S ≠ 0 := fun hs => (@one_ne_zero ℂ _ _) (by
          simpa [S] using congrArg (fun q => Polynomial.coeff q 1) hs)
        have hres := poly_zero_on_curve (P := P) H S hSne fun t ht => by
          have hc : z.rep (sIdx 0 0) + t ≠ 0 := by simpa [S] using ht
          let u : Fin 1 → ℂ := ![z.rep (sIdx 0 2) / (z.rep (sIdx 0 0) + t)]
          have hsc : (fun m => Polynomial.eval t (H m)) =
              (z.rep (sIdx 0 0) + t) • fun m => MvPolynomial.eval u (G₁ m) := by
            ext m
            by_cases h1 : m = sIdx 0 0
            · subst h1; simp [H, G₁]
            · by_cases h2 : m = sIdx 0 2
              · subst h2; simp [H, G₁, h1, u, mul_div_cancel₀ _ hc]
              · simp [H, G₁, h1, h2]
          rw [hsc, eval_smul_homogeneous hP, hall u, mul_zero]
        have hz0 : (fun m => Polynomial.eval 0 (H m)) = z.rep := by
          ext m
          by_cases h1 : m = sIdx 0 0
          · subst h1; simp [H]
          · by_cases h2 : m = sIdx 0 2
            · subst h2; simp [H, h1]
            · simp [H, h1, h2, h0 m h1 h2]
        rwa [hz0] at hres
    -- Irreducibility of S₂ (P^2)
    let G₂ : Fin 12 → MvPolynomial (Fin 2) ℂ := fun m =>
      if m = sIdx 0 0 then 1
      else if m = sIdx 0 2 then MvPolynomial.X 0
      else if m = sIdx 0 3 then MvPolynomial.X 1 else 0
    have hS₂_irr : @IsIrreducible (ProjSpace (Fin 12)) (projZariski (Fin 12)) S₂ := by
      refine isIrreducible_of_dense_aff_map S₂ G₂ (fun u => ?_) (fun d P hP hall z ⟨_, hz⟩ => ?_)
      · have heq : (fun m => MvPolynomial.eval u (G₂ m)) =
            segreVec ![1, 0, 0] ![1, 0, u 0, u 1] := by
          ext m; obtain ⟨r, a, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases a <;> simp [G₂, sIdx, segreVec]
        rw [heq]
        have hx2 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        have hy2 : (![1, 0, u 0, u 1] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        refine ⟨segreVec_ne_zero hx2 hy2, mk_segreVec_mem_varX hx2 hy2 (by simp [IsIncidence]),
          ?_⟩; rintro _ ⟨m, hm0, hm2, hm3, rfl⟩
        exact mk_eval_X_eq_zero ((congrFun heq m).symm.trans (by simp [G₂, hm0, hm2, hm3]))
      · have h0 : ∀ m, m ≠ sIdx 0 0 → m ≠ sIdx 0 2 → m ≠ sIdx 0 3 → z.rep m = 0 :=
          fun m h1 h2 h3 => by simpa using hz (MvPolynomial.X m) ⟨m, h1, h2, h3, rfl⟩
        let S : Polynomial ℂ := Polynomial.C (z.rep (sIdx 0 0)) + Polynomial.X
        have hSne : S ≠ 0 := fun hs => (@one_ne_zero ℂ _ _) (by
          simpa [S] using congrArg (fun q => Polynomial.coeff q 1) hs)
        let H : Fin 12 → Polynomial ℂ := fun m =>
          if m = sIdx 0 0 then S
          else if m = sIdx 0 2 then Polynomial.C (z.rep (sIdx 0 2))
          else if m = sIdx 0 3 then Polynomial.C (z.rep (sIdx 0 3)) else 0
        have hres := poly_zero_on_curve (P := P) H S hSne fun t ht => by
          have hc : z.rep (sIdx 0 0) + t ≠ 0 := by simpa [S] using ht
          let u : Fin 2 → ℂ :=
            ![z.rep (sIdx 0 2) / (z.rep (sIdx 0 0) + t), z.rep (sIdx 0 3) / (z.rep (sIdx 0 0) + t)]
          have hsc : (fun m => Polynomial.eval t (H m)) =
              (z.rep (sIdx 0 0) + t) • fun m => MvPolynomial.eval u (G₂ m) := by
            ext m
            by_cases h1 : m = sIdx 0 0
            · subst h1; simp [H, S, G₂]
            · by_cases h2 : m = sIdx 0 2
              · subst h2; simp [H, G₂, h1, u, mul_div_cancel₀ _ hc]
              · by_cases h3 : m = sIdx 0 3
                · subst h3; simp [H, G₂, h1, h2, u, mul_div_cancel₀ _ hc]
                · simp [H, G₂, h1, h2, h3]
          rw [hsc, eval_smul_homogeneous hP, hall u, mul_zero]
        have hz0 : (fun m => Polynomial.eval 0 (H m)) = z.rep := by
          ext m
          by_cases h1 : m = sIdx 0 0
          · subst h1; simp [H, S]
          · by_cases h2 : m = sIdx 0 2
            · subst h2; simp [H, h1]
            · by_cases h3 : m = sIdx 0 3
              · subst h3; simp [H, h1, h2]
              · simp [H, h1, h2, h3, h0 m h1 h2 h3]
        rwa [hz0] at hres
    -- Irreducibility of S₃ ({x_2 = 0} in varX, 3-dimensional)
    let xP₃ : Fin 3 → MvPolynomial (Fin 3) ℂ := ![1, MvPolynomial.X 0, 0]
    let yP₃ : Fin 4 → MvPolynomial (Fin 3) ℂ :=
      ![1, -(MvPolynomial.X 0 * MvPolynomial.X 1), MvPolynomial.X 1, MvPolynomial.X 2]
    let G₃ : Fin 12 → MvPolynomial (Fin 3) ℂ := fun m =>
      xP₃ (segreEquiv.symm m).1 * yP₃ (segreEquiv.symm m).2
    have hS₃_irr : @IsIrreducible (ProjSpace (Fin 12)) (projZariski (Fin 12)) S₃ := by
      refine isIrreducible_of_dense_aff_map S₃ G₃ (fun u => ?_) (fun d P hP hall z ⟨hzX, hz⟩ => ?_)
      · have heq : (fun m => MvPolynomial.eval u (G₃ m)) =
            segreVec ![1, u 0, 0] ![1, -(u 0 * u 1), u 1, u 2] := by
          ext m; obtain ⟨r, a, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases a <;> simp [symm_sIdx, G₃, xP₃, yP₃, segreVec]
        rw [heq]
        have hx3 : (![1, u 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        have hy3 : (![1, -(u 0 * u 1), u 1, u 2] : Fin 4 → ℂ) ≠ 0 :=
          fun h => one_ne_zero (congrFun h 0)
        refine ⟨segreVec_ne_zero hx3 hy3,
          mk_segreVec_mem_varX hx3 hy3 (by simp [IsIncidence]), ?_⟩; rintro _ ⟨a, rfl⟩
        exact mk_eval_X_eq_zero (by simp [segreVec_sIdx])
      · obtain ⟨x, y, hx, hy, hinc, rfl⟩ := mem_varX_factor hzX
        have hx2 : x 2 = 0 := by
          obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
          have hza := (eval_rep_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ (sIdx 2 a)) rfl).mp
            (hz _ ⟨a, rfl⟩)
          simp only [MvPolynomial.eval_X, segreVec_sIdx] at hza
          exact (mul_eq_zero.mp hza).resolve_right ha
        rw [eval_rep_eq_zero_iff hP rfl]
        have hop3 : ∀ (a₁ : ℂ) (b : Fin 4 → ℂ),
            b 0 ≠ 0 → b 1 + a₁ * b 2 = 0 → MvPolynomial.eval (segreVec ![1, a₁, 0] b) P = 0 := by
          intro a₁ b hb0 hb
          let u : Fin 3 → ℂ := ![a₁, b 2 / b 0, b 3 / b 0]
          have hb1 : b 1 = -(a₁ * b 2) := eq_neg_of_add_eq_zero_left hb
          have hsc : segreVec ![1, a₁, 0] b = b 0 • fun m => MvPolynomial.eval u (G₃ m) := by
            ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
            fin_cases r <;> fin_cases q <;>
              (simp [G₃, symm_sIdx, segreVec_sIdx, xP₃, yP₃, u];
               (try rw [hb1]); (try field_simp [hb0]); try ring)
          rw [hsc, eval_smul_homogeneous hP, hall u, mul_zero]
        have ha3 : ∀ (a₀ a₁ : ℂ) (b : Fin 4 → ℂ),
            a₀ ≠ 0 → a₀ * b 1 + a₁ * b 2 = 0 →
            MvPolynomial.eval (segreVec ![a₀, a₁, 0] b) P = 0 := by
          intro a₀ a₁ b ha0 hb
          let S : Polynomial ℂ := Polynomial.C (b 0) + Polynomial.X
          have hSne : S ≠ 0 := fun hs => (@one_ne_zero ℂ _ _) (by
            simpa [S] using congrArg (fun q => Polynomial.coeff q 1) hs)
          let B : Fin 4 → Polynomial ℂ :=
            ![S, Polynomial.C (b 1), Polynomial.C (b 2), Polynomial.C (b 3)]
          let H : Fin 12 → Polynomial ℂ := fun m =>
            Polynomial.C (![a₀, a₁, 0] (segreEquiv.symm m).1) * B (segreEquiv.symm m).2
          have hres := poly_zero_on_curve (P := P) H S hSne fun t ht => by
            have ht0 : b 0 + t ≠ 0 := by simpa [S] using ht
            have hsc : (fun m => Polynomial.eval t (H m)) =
                a₀ • segreVec ![1, a₁ / a₀, 0] ![b 0 + t, b 1, b 2, b 3] := by
              ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
              fin_cases r <;> fin_cases q <;>
                (simp [symm_sIdx, H, S, B, segreVec]; try field_simp [ha0])
            rw [hsc, eval_smul_homogeneous hP, hop3 (a₁ / a₀) _ ht0 (by
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
              field_simp [ha0]; linear_combination hb), mul_zero]
          have hz0 : (fun m => Polynomial.eval 0 (H m)) = segreVec ![a₀, a₁, 0] b := by
            ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
            fin_cases q <;> simp [symm_sIdx, H, S, B, segreVec]
          rwa [hz0] at hres
        have hxeq : x = ![x 0, x 1, 0] := by ext r; fin_cases r <;> simp [hx2]
        have hinc' : x 0 * y 1 + x 1 * y 2 = 0 := by
          unfold IsIncidence at hinc; rw [hx2] at hinc; linear_combination hinc
        rw [hxeq]
        by_cases hx0 : x 0 ≠ 0
        · exact ha3 (x 0) (x 1) y hx0 hinc'
        · push Not at hx0
          have hx1 : x 1 ≠ 0 := fun hx1 => hx (by ext r; fin_cases r <;> assumption)
          let A : Fin 3 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (x 1), 0]
          let B : Fin 4 → Polynomial ℂ :=
            ![Polynomial.C (y 0), Polynomial.C (y 1),
              Polynomial.C (y 2) - Polynomial.C (y 1 / x 1) * Polynomial.X, Polynomial.C (y 3)]
          let H : Fin 12 → Polynomial ℂ := fun m =>
            A (segreEquiv.symm m).1 * B (segreEquiv.symm m).2
          have hres :=
            poly_zero_on_curve (P := P) H Polynomial.X Polynomial.X_ne_zero fun t ht => by
            have ht0 : t ≠ 0 := by simpa using ht
            have heq : (fun m => Polynomial.eval t (H m)) =
                segreVec ![t, x 1, 0] ![y 0, y 1, y 2 - y 1 / x 1 * t, y 3] := by
              ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
              fin_cases r <;> fin_cases q <;> (simp [symm_sIdx, H, A, B, segreVec]; try ring)
            rw [heq]; refine ha3 t (x 1) _ ht0 ?_
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
            have hc1 : x 1 * (y 1 / x 1 * t) = t * y 1 := by
              rw [← mul_assoc, mul_div_cancel₀ _ hx1, mul_comm]
            rw [hx0] at hinc'; linear_combination hinc' - hc1
          have hz0 : (fun m => Polynomial.eval 0 (H m)) = segreVec ![x 0, x 1, 0] y := by
            ext m; obtain ⟨r, q, rfl⟩ := sIdx_surj m
            fin_cases r <;> fin_cases q <;> simp [symm_sIdx, H, A, B, segreVec_sIdx, hx0]
          rwa [hz0] at hres
    -- Assemble LTSeries of length 4
    let IC0 : TopologicalSpace.IrreducibleCloseds varX :=
      ⟨{z | z.1 ∈ S₀}, isIrreducible_subspace_of_proj Set.inter_subset_left hS₀_irr,
        hcl _ fun _ ⟨m, _, h⟩ => h ▸ hxhom m⟩
    let IC1 : TopologicalSpace.IrreducibleCloseds varX :=
      ⟨{z | z.1 ∈ S₁}, isIrreducible_subspace_of_proj Set.inter_subset_left hS₁_irr,
        hcl _ fun _ ⟨m, _, _, h⟩ => h ▸ hxhom m⟩
    let IC2 : TopologicalSpace.IrreducibleCloseds varX :=
      ⟨{z | z.1 ∈ S₂}, isIrreducible_subspace_of_proj Set.inter_subset_left hS₂_irr,
        hcl _ fun _ ⟨m, _, _, _, h⟩ => h ▸ hxhom m⟩
    let IC3 : TopologicalSpace.IrreducibleCloseds varX :=
      ⟨{z | z.1 ∈ S₃}, isIrreducible_subspace_of_proj Set.inter_subset_left hS₃_irr,
        hcl _ fun _ ⟨a, h⟩ => h ▸ hxhom (sIdx 2 a)⟩
    let IC4 : TopologicalSpace.IrreducibleCloseds varX :=
      ⟨{z | z.1 ∈ varX}, isIrreducible_subspace_of_proj Set.Subset.rfl varX_isIrreducible,
        by have : {z : varX | z.1 ∈ varX} = Set.univ := Set.eq_univ_of_forall fun z => z.2
           rw [this]; exact isClosed_univ⟩
    have hne_rep : ∀ {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
        (hinc : IsIncidence x y) (i : Fin 3) (a : Fin 4),
        x i ≠ 0 → y a ≠ 0 → (segrePt hx hy hinc).1.rep (sIdx i a) ≠ 0 := by
      intro x y hx hy hinc i a hxi hya
      have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx i a))
        (MvPolynomial.isHomogeneous_X ℂ _) (x := (segrePt hx hy hinc).1) rfl).mpr
        (by simp [segreVec_sIdx, hxi, hya])
      simpa using h
    have h01 : IC0 < IC1 := by
      refine lt_of_le_of_ne (fun z ⟨hzX, hz⟩ => ⟨hzX, fun P ⟨m, h1, _, hP⟩ => hz P ⟨m, h1, hP⟩⟩) ?_
      intro heq
      let w := segrePt (x := ![1, 0, 0]) (y := ![1, 0, 1, 0])
        (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))
        (by simp [IsIncidence])
      have hw1 : w ∈ IC1.carrier := by
        refine ⟨w.2, ?_⟩
        rintro _ ⟨m, hm0, hm2, rfl⟩
        exact mk_eval_X_eq_zero (by
          obtain ⟨r, a, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases a <;> simp_all [segreVec_sIdx])
      have hw0 : w ∈ IC0.carrier := (congrArg TopologicalSpace.IrreducibleCloseds.carrier heq) ▸ hw1
      have hne : sIdx 0 2 ≠ sIdx 0 0 := fun h =>
        absurd (congrArg Fin.val (sIdx_injective h).2) (by norm_num)
      have h0 : w.1.rep (sIdx 0 2) = 0 := by simpa using hw0.2 _ ⟨sIdx 0 2, hne, rfl⟩
      exact hne_rep _ _ _ 0 2 one_ne_zero one_ne_zero h0
    have h12 : IC1 < IC2 := by
      refine lt_of_le_of_ne
        (fun z ⟨hzX, hz⟩ => ⟨hzX, fun P ⟨m, h1, h2, _, hP⟩ => hz P ⟨m, h1, h2, hP⟩⟩) ?_
      intro heq
      let w := segrePt (x := ![1, 0, 0]) (y := ![1, 0, 0, 1])
        (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))
        (by simp [IsIncidence])
      have hw2 : w ∈ IC2.carrier := by
        refine ⟨w.2, ?_⟩
        rintro _ ⟨m, hm0, hm2, hm3, rfl⟩
        exact mk_eval_X_eq_zero (by
          obtain ⟨r, a, rfl⟩ := sIdx_surj m
          fin_cases r <;> fin_cases a <;> simp_all [segreVec_sIdx])
      have hw1 : w ∈ IC1.carrier := (congrArg TopologicalSpace.IrreducibleCloseds.carrier heq) ▸ hw2
      have hn0 : sIdx 0 3 ≠ sIdx 0 0 := fun h =>
        absurd (congrArg Fin.val (sIdx_injective h).2) (by norm_num)
      have hn2 : sIdx 0 3 ≠ sIdx 0 2 := fun h =>
        absurd (congrArg Fin.val (sIdx_injective h).2) (by norm_num)
      have h0 : w.1.rep (sIdx 0 3) = 0 := by simpa using hw1.2 _ ⟨sIdx 0 3, hn0, hn2, rfl⟩
      exact hne_rep _ _ _ 0 3 one_ne_zero one_ne_zero h0
    have h23 : IC2 < IC3 := by
      refine lt_of_le_of_ne (fun z ⟨hzX, hz⟩ => ⟨hzX, fun P ⟨a, hP⟩ => hz P ⟨sIdx 2 a,
        fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num),
        fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num),
        fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num), hP⟩⟩) ?_
      intro heq
      let w := segrePt (x := ![1, 1, 0]) (y := ![1, 0, 0, 0])
        (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))
        (by simp [IsIncidence])
      have hw3 : w ∈ IC3.carrier := by
        refine ⟨w.2, ?_⟩
        rintro _ ⟨a, rfl⟩
        exact mk_eval_X_eq_zero (by simp [segreVec_sIdx])
      have hw2 : w ∈ IC2.carrier := (congrArg TopologicalSpace.IrreducibleCloseds.carrier heq) ▸ hw3
      have h0 : w.1.rep (sIdx 1 0) = 0 := by
        have hmem := hw2.2 (MvPolynomial.X (sIdx 1 0)) ⟨sIdx 1 0,
          fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num),
          fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num),
          fun h => absurd (congrArg Fin.val (sIdx_injective h).1) (by norm_num), rfl⟩
        simpa using hmem
      exact hne_rep _ _ _ 1 0 one_ne_zero one_ne_zero h0
    have h34 : IC3 < IC4 := by
      refine lt_of_le_of_ne (fun z hz => hz.1) ?_
      intro heq
      let w := segrePt (x := ![1, 0, 1]) (y := ![1, 0, 0, 0])
        (fun h => one_ne_zero (congrFun h 0)) (fun h => one_ne_zero (congrFun h 0))
        (by simp [IsIncidence])
      have hw4 : w ∈ IC4.carrier := w.2
      have hw3 : w ∈ IC3.carrier := (congrArg TopologicalSpace.IrreducibleCloseds.carrier heq) ▸ hw4
      have h0 : w.1.rep (sIdx 2 0) = 0 := by simpa using hw3.2 _ ⟨0, rfl⟩
      exact hne_rep _ _ _ 2 0 one_ne_zero one_ne_zero h0
    let chain : LTSeries (TopologicalSpace.IrreducibleCloseds varX) :=
      { length := 4
        toFun := ![IC0, IC1, IC2, IC3, IC4]
        step := fun i => by fin_cases i <;> assumption }
    have _ : Nonempty (TopologicalSpace.IrreducibleCloseds varX) := ⟨IC0⟩
    dsimp only [zariskiDim]
    rw [Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup
      (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds varX) => (t.length : ℕ∞)) chain)

lemma varX_isSmooth : IsSmoothProjVariety varX 4 varTX :=
  ⟨varX_isClosed, varX_isIrreducible, varX_zariskiDim, rfl⟩

end FanoFourfold

/-! ### Very ampleness of `-K_X = O_X(2, 3)` and `IsFanoVariety varX 4 varTX` -/

section FanoProof

abbrev SVDom : Type := (Fin 3 × Fin 3) × (Fin 4 × Fin 4 × Fin 4)

def svEquiv : SVDom ≃ Fin 576 :=
  ((finProdFinEquiv.prodCongr
    ((Equiv.prodAssoc (Fin 4) (Fin 4) (Fin 4)).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv))).trans
    finProdFinEquiv)

def svIdx (a b : Fin 3) (α β γ : Fin 4) : Fin 576 := svEquiv ((a, b), (α, β, γ))

def pureSV (i : Fin 3) (α : Fin 4) : Fin 576 := svIdx i i α α α

noncomputable def svVec (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) : Fin 576 → ℂ := fun m =>
  let p := svEquiv.symm m
  x p.1.1 * x p.1.2 * (y p.2.1 * y p.2.2.1 * y p.2.2.2)

lemma svVec_svIdx (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) (a b : Fin 3) (α β γ : Fin 4) :
    svVec x y (svIdx a b α β γ) = x a * x b * (y α * y β * y γ) := by
  simp [svVec, svIdx]

lemma svVec_ne_zero {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    svVec x y ≠ 0 := by
  have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have ⟨α, hα⟩ : ∃ α, y α ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
  intro h0
  have := congrFun h0 (pureSV i α)
  rw [pureSV, svVec_svIdx] at this
  exact mul_ne_zero (mul_ne_zero hi hi) (mul_ne_zero (mul_ne_zero hα hα) hα) this

noncomputable def svMap (z : varX) : ProjSpace (Fin 576) :=
  let h := mem_varX_factor z.2
  let x := h.choose
  let y := h.choose_spec.choose
  let hx := h.choose_spec.choose_spec.choose
  let hy := h.choose_spec.choose_spec.choose_spec.choose
  Projectivization.mk ℂ (svVec x y) (svVec_ne_zero hx hy)

lemma svMap_eq_of_factor (z : varX) {x : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z.1 = Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy)) :
    svMap z = Projectivization.mk ℂ (svVec x y) (svVec_ne_zero hx hy) := by
  set h := mem_varX_factor z.2
  set x₀ := h.choose
  set y₀ := h.choose_spec.choose
  set hx₀ := h.choose_spec.choose_spec.choose
  set hy₀ := h.choose_spec.choose_spec.choose_spec.choose
  have hz₀ : z.1 = Projectivization.mk ℂ (segreVec x₀ y₀) (segreVec_ne_zero hx₀ hy₀) :=
    h.choose_spec.choose_spec.choose_spec.choose_spec.2
  have hmk : Projectivization.mk ℂ (segreVec x₀ y₀) (segreVec_ne_zero hx₀ hy₀) =
      Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy) := hz₀.symm.trans hz
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨u, hu⟩ := hmk
  have hrel : ∀ i α, x i * y α = (u : ℂ)⁻¹ * (x₀ i * y₀ α) := fun i α => by
    have h0 := congrFun hu (sIdx i α)
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, segreVec_sIdx] at h0
    rw [← h0, inv_mul_cancel_left₀ u.ne_zero]
  have ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by by_contra hn; push Not at hn; exact hx (funext hn)
  have ⟨α₀, hα₀⟩ : ∃ α₀, y α₀ ≠ 0 := by by_contra hn; push Not at hn; exact hy (funext hn)
  have h00 : (u : ℂ)⁻¹ * (x₀ i₀ * y₀ α₀) ≠ 0 := (hrel i₀ α₀) ▸ mul_ne_zero hi₀ hα₀
  have hx₀i : x₀ i₀ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul h00)
  have hy₀α : y₀ α₀ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul h00)
  let lx : ℂ := x i₀ / x₀ i₀
  let ly : ℂ := y α₀ / y₀ α₀
  have hlx : lx ≠ 0 := div_ne_zero hi₀ hx₀i
  have hly : ly ≠ 0 := div_ne_zero hα₀ hy₀α
  have hxsc : ∀ i, x i = lx * x₀ i := fun i => by
    dsimp only [lx]; rw [div_mul_eq_mul_div, eq_div_iff hx₀i]
    apply mul_right_cancel₀ hα₀
    linear_combination x₀ i₀ * hrel i α₀ - x₀ i * hrel i₀ α₀
  have hysc : ∀ α, y α = ly * y₀ α := fun α => by
    dsimp only [ly]; rw [div_mul_eq_mul_div, eq_div_iff hy₀α]
    apply mul_left_cancel₀ hi₀
    linear_combination y₀ α₀ * hrel i₀ α - y₀ α * hrel i₀ α₀
  symm
  refine mk_eq_mk_of_smul (mul_ne_zero (pow_ne_zero 2 hlx) (pow_ne_zero 3 hly)) fun m => ?_
  simp only [svVec, hxsc, hysc]; ring

noncomputable def svForwardPoly (i : Fin 3) (m : Fin 576) : MvPolynomial (Fin 12) ℂ :=
  let p := svEquiv.symm m
  MvPolynomial.X (sIdx i p.2.1) * MvPolynomial.X (sIdx p.1.1 p.2.2.1) *
    MvPolynomial.X (sIdx p.1.2 p.2.2.2)

lemma svForwardPoly_homog (i : Fin 3) (m : Fin 576) : (svForwardPoly i m).IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).mul
    (MvPolynomial.isHomogeneous_X ℂ _)

lemma svMap_isRegular : IsRegularMap varX Set.univ (fun z => ⟨svMap z, trivial⟩) := by
  intro z
  obtain ⟨c, hc⟩ := chart9_covers z
  refine ⟨coordOpen (chartPivot c), 3, svForwardPoly c.1, isOpen_coordOpen _, hc,
    svForwardPoly_homog c.1, fun w hw => ?_⟩
  obtain ⟨x, y, hx, hy, _, hwmk⟩ := mem_varX_factor w.2
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq hwmk.symm
  have hwp : w.1.rep (chartPivot c) ≠ 0 := hw
  have hxi : x c.1 ≠ 0 := by
    intro h0; apply hwp
    rw [hu, Pi.smul_apply, smul_eq_mul, chartPivot, segreVec_sIdx, h0, zero_mul, mul_zero]
  have hsc : (fun m => MvPolynomial.eval w.1.rep (svForwardPoly c.1 m)) =
      ((u : ℂ) ^ 3 * x c.1) • svVec x y := by
    ext m
    simp only [svForwardPoly, map_mul, MvPolynomial.eval_X, hu, Pi.smul_apply, smul_eq_mul,
      segreVec_sIdx, svVec]
    ring
  have hcoef : (u : ℂ) ^ 3 * x c.1 ≠ 0 := mul_ne_zero (pow_ne_zero 3 u.ne_zero) hxi
  have hne : (fun m => MvPolynomial.eval w.1.rep (svForwardPoly c.1 m)) ≠ 0 := by
    rw [hsc]; intro h0
    exact svVec_ne_zero hx hy <| funext fun m =>
      (mul_eq_zero.mp (congrFun h0 m)).resolve_left hcoef
  refine ⟨hne, ?_⟩
  dsimp only
  rw [svMap_eq_of_factor w hx hy hwmk]; symm
  exact mk_eq_mk_of_smul hcoef fun m => congrFun hsc m

def svEqs : Set (MvPolynomial (Fin 576) ℂ) :=
  {P | ∃ p p' : Fin 3 × Fin 3, ∃ q q' : Fin 4 × Fin 4 × Fin 4,
    P = MvPolynomial.X (svEquiv (p, q)) * MvPolynomial.X (svEquiv (p', q')) -
        MvPolynomial.X (svEquiv (p, q')) * MvPolynomial.X (svEquiv (p', q))} ∪
  {P | ∃ (a b c d : Fin 3) (q : Fin 4 × Fin 4 × Fin 4),
    P = MvPolynomial.X (svEquiv ((a, b), q)) * MvPolynomial.X (svEquiv ((c, d), q)) -
        MvPolynomial.X (svEquiv ((a, c), q)) * MvPolynomial.X (svEquiv ((b, d), q))} ∪
  {P | ∃ (p : Fin 3 × Fin 3) (α β γ : Fin 4),
    P = MvPolynomial.X (svIdx p.1 p.2 α β γ) - MvPolynomial.X (svIdx p.1 p.2 β α γ) ∨
    P = MvPolynomial.X (svIdx p.1 p.2 α β γ) - MvPolynomial.X (svIdx p.1 p.2 α γ β)} ∪
  {P | ∃ (p : Fin 3 × Fin 3) (α β γ δ ε ζ : Fin 4),
    P = MvPolynomial.X (svIdx p.1 p.2 α β γ) * MvPolynomial.X (svIdx p.1 p.2 δ ε ζ) -
        MvPolynomial.X (svIdx p.1 p.2 δ β γ) * MvPolynomial.X (svIdx p.1 p.2 α ε ζ)} ∪
  {P | ∃ (i : Fin 3) (α : Fin 4),
    P = MvPolynomial.X (svIdx i 0 α α 1) + MvPolynomial.X (svIdx i 1 α α 2) +
        MvPolynomial.X (svIdx i 2 α α 3)}

lemma range_svMap_eq : Set.range svMap = projZeroLocus svEqs := by
  ext w; constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, y, hx, hy, hinc, hzmk⟩ := mem_varX_factor z.2
    have hsw := svMap_eq_of_factor z hx hy hzmk
    have h2 : ∀ a b : Fin 576,
        (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 576) ℂ).IsHomogeneous 2 :=
      fun a b => (MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)
    have h1 : ∀ a : Fin 576, (MvPolynomial.X a : MvPolynomial (Fin 576) ℂ).IsHomogeneous 1 :=
      fun a => MvPolynomial.isHomogeneous_X ℂ a
    intro P hP
    rcases hP with (((⟨p, p', q, q', rfl⟩ | ⟨a, b, c, d, q, rfl⟩) |
        ⟨p, α, β, γ, rfl | rfl⟩) | ⟨p, α, β, γ, δ, ε, ζ, rfl⟩) | ⟨i, α, rfl⟩
    · rw [eval_rep_eq_zero_iff ((h2 _ _).sub (h2 _ _)) hsw.symm]
      simp only [map_sub, map_mul, MvPolynomial.eval_X, svVec, Equiv.symm_apply_apply]; ring
    · rw [eval_rep_eq_zero_iff ((h2 _ _).sub (h2 _ _)) hsw.symm]
      simp only [map_sub, map_mul, MvPolynomial.eval_X, svVec, Equiv.symm_apply_apply]; ring
    · rw [eval_rep_eq_zero_iff ((h1 _).sub (h1 _)) hsw.symm]
      simp only [map_sub, MvPolynomial.eval_X, svVec_svIdx]; ring
    · rw [eval_rep_eq_zero_iff ((h1 _).sub (h1 _)) hsw.symm]
      simp only [map_sub, MvPolynomial.eval_X, svVec_svIdx]; ring
    · rw [eval_rep_eq_zero_iff ((h2 _ _).sub (h2 _ _)) hsw.symm]
      simp only [map_sub, map_mul, MvPolynomial.eval_X, svVec_svIdx]; ring
    · rw [eval_rep_eq_zero_iff (((h1 _).add (h1 _)).add (h1 _)) hsw.symm]
      simp only [map_add, MvPolynomial.eval_X, svVec_svIdx]
      unfold IsIncidence at hinc
      linear_combination x i * y α ^ 2 * hinc
  · intro hw
    have he1 : ∀ p p' q q',
        w.rep (svEquiv (p, q)) * w.rep (svEquiv (p', q')) =
          w.rep (svEquiv (p, q')) * w.rep (svEquiv (p', q)) := fun p p' q q' =>
      sub_eq_zero.mp <| by
        simpa using hw _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, p', q, q', rfl⟩))))
    have he2 : ∀ a b c d q,
        w.rep (svEquiv ((a, b), q)) * w.rep (svEquiv ((c, d), q)) =
          w.rep (svEquiv ((a, c), q)) * w.rep (svEquiv ((b, d), q)) := fun a b c d q =>
      sub_eq_zero.mp <| by
        simpa using hw _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b, c, d, q, rfl⟩))))
    have hs12 : ∀ a b α β γ, w.rep (svIdx a b α β γ) = w.rep (svIdx a b β α γ) :=
      fun a b α β γ => sub_eq_zero.mp <| by
        simpa using hw _ (Or.inl (Or.inl (Or.inr ⟨(a, b), α, β, γ, Or.inl rfl⟩)))
    have hs23 : ∀ a b α β γ, w.rep (svIdx a b α β γ) = w.rep (svIdx a b α γ β) :=
      fun a b α β γ => sub_eq_zero.mp <| by
        simpa using hw _ (Or.inl (Or.inl (Or.inr ⟨(a, b), α, β, γ, Or.inr rfl⟩)))
    have he4 : ∀ a b α β γ δ ε ζ,
        w.rep (svIdx a b α β γ) * w.rep (svIdx a b δ ε ζ) =
          w.rep (svIdx a b δ β γ) * w.rep (svIdx a b α ε ζ) := fun a b α β γ δ ε ζ =>
      sub_eq_zero.mp <| by
        simpa using hw _ (Or.inl (Or.inr ⟨(a, b), α, β, γ, δ, ε, ζ, rfl⟩))
    have he5 : ∀ i α,
        w.rep (svIdx i 0 α α 1) + w.rep (svIdx i 1 α α 2) + w.rep (svIdx i 2 α α 3) = 0 :=
      fun i α => by simpa using hw _ (Or.inr ⟨i, α, rfl⟩)
    have ⟨m₀, hm₀⟩ : ∃ m₀, w.rep m₀ ≠ 0 := by
      by_contra h; push Not at h; exact w.rep_nonzero (funext h)
    rcases hsym : svEquiv.symm m₀ with ⟨⟨a₀, b₀⟩, ⟨α₀, β₀, γ₀⟩⟩
    have hm₀' : w.rep (svIdx a₀ b₀ α₀ β₀ γ₀) ≠ 0 := by
      have : svIdx a₀ b₀ α₀ β₀ γ₀ = m₀ := by
        simp [svIdx, ← hsym]
      rwa [this]
    have hdiagX : w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) ≠ 0 :=
      left_ne_zero_of_mul (by
        have := he2 a₀ b₀ a₀ b₀ (α₀, β₀, γ₀)
        simp only [svIdx] at hm₀' ⊢
        rw [← this]; exact mul_ne_zero hm₀' hm₀')
    have hcube : w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) ^ 3 =
        w.rep (pureSV a₀ α₀) * w.rep (pureSV a₀ β₀) * w.rep (pureSV a₀ γ₀) := by
      have hA : w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) * w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) =
          w.rep (svIdx a₀ a₀ α₀ α₀ γ₀) * w.rep (svIdx a₀ a₀ β₀ β₀ γ₀) := by
        have htmp := he4 a₀ a₀ β₀ α₀ γ₀ α₀ β₀ γ₀
        rw [← hs12 a₀ a₀ α₀ β₀ γ₀] at htmp
        exact htmp
      have hB : w.rep (svIdx a₀ a₀ α₀ α₀ γ₀) * w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) =
          w.rep (pureSV a₀ α₀) * w.rep (svIdx a₀ a₀ γ₀ β₀ γ₀) := by
        rw [hs23 a₀ a₀ α₀ α₀ γ₀, hs12 a₀ a₀ α₀ γ₀ α₀, he4 a₀ a₀ γ₀ α₀ α₀ α₀ β₀ γ₀, pureSV]
      have hC : w.rep (svIdx a₀ a₀ β₀ β₀ γ₀) * w.rep (svIdx a₀ a₀ γ₀ β₀ γ₀) =
          w.rep (pureSV a₀ β₀) * w.rep (pureSV a₀ γ₀) := by
        rw [hs23 a₀ a₀ β₀ β₀ γ₀, hs12 a₀ a₀ β₀ γ₀ β₀, hs12 a₀ a₀ γ₀ β₀ γ₀,
          he4 a₀ a₀ γ₀ β₀ β₀ β₀ γ₀ γ₀, pureSV, pureSV, mul_comm]
      have hpow : w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) ^ 3 =
          w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) * w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) *
            w.rep (svIdx a₀ a₀ α₀ β₀ γ₀) := by ring
      rw [hpow, hA, mul_right_comm, hB]
      calc
        w.rep (pureSV a₀ α₀) * w.rep (svIdx a₀ a₀ γ₀ β₀ γ₀) * w.rep (svIdx a₀ a₀ β₀ β₀ γ₀) =
            w.rep (pureSV a₀ α₀) *
              (w.rep (svIdx a₀ a₀ β₀ β₀ γ₀) * w.rep (svIdx a₀ a₀ γ₀ β₀ γ₀)) := by ring
        _ = w.rep (pureSV a₀ α₀) * w.rep (pureSV a₀ β₀) * w.rep (pureSV a₀ γ₀) := by
          rw [hC]; ring
    set c₀ := w.rep (pureSV a₀ α₀)
    have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
      (hcube ▸ pow_ne_zero 3 hdiagX))
    let x : Fin 3 → ℂ := fun k => w.rep (svIdx a₀ k α₀ α₀ α₀)
    let y : Fin 4 → ℂ := fun δ => w.rep (svIdx a₀ a₀ α₀ α₀ δ)
    have hx : x ≠ 0 := fun h => hc₀ (congrFun h a₀)
    have hy : y ≠ 0 := fun h => hc₀ (congrFun h α₀)
    have hxy : ∀ r δ, x r * y δ = c₀ * w.rep (svIdx a₀ r α₀ α₀ δ) := fun r δ => by
      dsimp only [x, y, c₀, pureSV, svIdx]
      rw [he1 (a₀, r) (a₀, a₀) (α₀, α₀, α₀) (α₀, α₀, δ), mul_comm]
    have hinc : IsIncidence x y := by
      unfold IsIncidence
      rw [hxy 0 1, hxy 1 2, hxy 2 3]
      linear_combination c₀ * he5 a₀ α₀
    refine ⟨segrePt hx hy hinc, ?_⟩
    rw [svMap_eq_of_factor _ hx hy rfl, ← Projectivization.mk_rep w]
    refine mk_eq_mk_of_smul (pow_ne_zero 4 hc₀) fun m => ?_
    rcases hm : svEquiv.symm m with ⟨⟨a, b⟩, ⟨α, β, γ⟩⟩
    have hmeq : m = svIdx a b α β γ := by simp [svIdx, ← hm]
    rw [hmeq, svVec_svIdx]
    have hxx : x a * x b = c₀ * w.rep (svIdx a b α₀ α₀ α₀) := by
      dsimp only [x, c₀, pureSV, svIdx]
      exact he2 a₀ a a₀ b (α₀, α₀, α₀)
    have hyyy : y α * y β * y γ = c₀ ^ 2 * w.rep (svIdx a₀ a₀ α β γ) := by
      dsimp only [y, c₀, pureSV]
      have h1 : w.rep (svIdx a₀ a₀ α₀ α₀ α) * w.rep (svIdx a₀ a₀ α₀ α₀ β) =
          w.rep (svIdx a₀ a₀ α₀ α₀ α₀) * w.rep (svIdx a₀ a₀ α₀ α β) := by
        rw [hs23 a₀ a₀ α₀ α₀ α, hs12 a₀ a₀ α₀ α α₀, he4 a₀ a₀ α α₀ α₀ α₀ α₀ β,
          hs12 a₀ a₀ α α₀ β]
      have h2 : w.rep (svIdx a₀ a₀ α₀ α β) * w.rep (svIdx a₀ a₀ α₀ α₀ γ) =
          w.rep (svIdx a₀ a₀ α₀ α₀ α₀) * w.rep (svIdx a₀ a₀ α β γ) := by
        rw [hs23 a₀ a₀ α₀ α₀ γ, hs12 a₀ a₀ α₀ γ α₀, mul_comm,
          he4 a₀ a₀ γ α₀ α₀ α₀ α β, hs12 a₀ a₀ γ α β, hs23 a₀ a₀ α γ β, mul_comm]
      rw [h1, mul_assoc, h2]; ring
    have hcomb : w.rep (svIdx a b α₀ α₀ α₀) * w.rep (svIdx a₀ a₀ α β γ) =
        c₀ * w.rep (svIdx a b α β γ) := by
      dsimp only [c₀, pureSV, svIdx]
      rw [he1 (a, b) (a₀, a₀) (α₀, α₀, α₀) (α, β, γ), mul_comm]
    symm
    calc
      c₀ ^ 4 * w.rep (svIdx a b α β γ) =
          c₀ ^ 3 * (c₀ * w.rep (svIdx a b α β γ)) := by ring
      _ = c₀ ^ 3 * (w.rep (svIdx a b α₀ α₀ α₀) * w.rep (svIdx a₀ a₀ α β γ)) := by rw [← hcomb]
      _ = (c₀ * w.rep (svIdx a b α₀ α₀ α₀)) * (c₀ ^ 2 * w.rep (svIdx a₀ a₀ α β γ)) := by ring
      _ = x a * x b * (y α * y β * y γ) := by rw [← hxx, ← hyyy]

lemma range_svMap_isClosed :
    @IsClosed (ProjSpace (Fin 576)) (projZariski (Fin 576)) (Set.range svMap) := by
  rw [range_svMap_eq]
  have h2 : ∀ a b : Fin 576,
      (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 576) ℂ).IsHomogeneous 2 :=
    fun a b => (MvPolynomial.isHomogeneous_X ℂ a).mul (MvPolynomial.isHomogeneous_X ℂ b)
  have h1 : ∀ a : Fin 576, (MvPolynomial.X a : MvPolynomial (Fin 576) ℂ).IsHomogeneous 1 :=
    fun a => MvPolynomial.isHomogeneous_X ℂ a
  refine isClosed_projZeroLocus svEqs fun P hP => ?_
  rcases hP with (((⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, rfl | rfl⟩) | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact ⟨2, (h2 _ _).sub (h2 _ _)⟩
  · exact ⟨2, (h2 _ _).sub (h2 _ _)⟩
  · exact ⟨1, (h1 _).sub (h1 _)⟩
  · exact ⟨1, (h1 _).sub (h1 _)⟩
  · exact ⟨2, (h2 _ _).sub (h2 _ _)⟩
  · exact ⟨1, ((h1 _).add (h1 _)).add (h1 _)⟩

lemma svMap_injective : Function.Injective svMap := by
  intro z₁ z₂ h
  obtain ⟨x₁, y₁, hx₁, hy₁, _, hz₁⟩ := mem_varX_factor z₁.2
  obtain ⟨x₂, y₂, hx₂, hy₂, _, hz₂⟩ := mem_varX_factor z₂.2
  rw [svMap_eq_of_factor z₁ hx₁ hy₁ hz₁, svMap_eq_of_factor z₂ hx₂ hy₂ hz₂,
    Projectivization.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  let v : ℂ := (u⁻¹ : ℂˣ)
  have hv_ne : v ≠ 0 := (u⁻¹ : ℂˣ).ne_zero
  have hval : ∀ a b α β γ,
      x₂ a * x₂ b * (y₂ α * y₂ β * y₂ γ) = v * (x₁ a * x₁ b * (y₁ α * y₁ β * y₁ γ)) :=
    fun a b α β γ => by
      have h0 := congrFun hu (svIdx a b α β γ)
      simp only [svVec_svIdx, Units.smul_def, Pi.smul_apply, smul_eq_mul] at h0
      have huv : (u : ℂ) * v = 1 := u.mul_inv
      exact mul_left_cancel₀ u.ne_zero
        (by linear_combination h0 - (x₁ a * x₁ b * (y₁ α * y₁ β * y₁ γ)) * huv)
  have ⟨i, hi⟩ : ∃ i, x₁ i ≠ 0 := by by_contra hn; push Not at hn; exact hx₁ (funext hn)
  have ⟨α, hα⟩ : ∃ α, y₁ α ≠ 0 := by by_contra hn; push Not at hn; exact hy₁ (funext hn)
  have hpure : x₂ i * x₂ i * (y₂ α * y₂ α * y₂ α) ≠ 0 := by
    rw [hval i i α α α]
    exact mul_ne_zero hv_ne
      (mul_ne_zero (mul_ne_zero hi hi) (mul_ne_zero (mul_ne_zero hα hα) hα))
  have hxi2 : x₂ i ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hpure)
  have hyα2 : y₂ α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hpure))
  have hc : v ^ 2 * (x₁ i ^ 3 * y₁ α ^ 5) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hv_ne) (mul_ne_zero (pow_ne_zero 3 hi) (pow_ne_zero 5 hα))
  have hc2 : x₂ i ^ 3 * y₂ α ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero 3 hxi2) (pow_ne_zero 5 hyα2)
  apply Subtype.ext; rw [hz₁, hz₂]; symm
  refine mk_eq_mk_of_smul (div_ne_zero hc hc2) fun m => ?_
  obtain ⟨r, β, rfl⟩ := sIdx_surj m
  simp only [segreVec_sIdx]
  rw [div_mul_eq_mul_div, eq_div_iff hc2]
  symm
  calc
    v ^ 2 * (x₁ i ^ 3 * y₁ α ^ 5) * (x₁ r * y₁ β) =
        (v * (x₁ i * x₁ r * (y₁ α * y₁ α * y₁ α))) *
          (v * (x₁ i * x₁ i * (y₁ α * y₁ α * y₁ β))) := by ring
    _ = (x₂ i * x₂ r * (y₂ α * y₂ α * y₂ α)) *
          (x₂ i * x₂ i * (y₂ α * y₂ α * y₂ β)) := by rw [← hval, ← hval]
    _ = x₂ r * y₂ β * (x₂ i ^ 3 * y₂ α ^ 5) := by ring

noncomputable def svInvPoly (i : Fin 3) (α : Fin 4) (m : Fin 12) : MvPolynomial (Fin 576) ℂ :=
  let p := segreEquiv.symm m
  MvPolynomial.X (svIdx i p.1 α α α) * MvPolynomial.X (svIdx i i α α p.2)

lemma svMap_isClosedImmersion : IsClosedImmersion varX svMap := by
  refine ⟨svMap_isRegular, range_svMap_isClosed, fun w => w.2.choose, ?_,
    fun z => svMap_injective (⟨svMap z, ⟨z, rfl⟩⟩ : Set.range svMap).2.choose_spec,
    fun w => w.2.choose_spec⟩
  intro w
  let z₀ : varX := w.2.choose
  have hz₀w : svMap z₀ = w.1 := w.2.choose_spec
  obtain ⟨x₀, y₀, hx₀, hy₀, _, hz₀⟩ := mem_varX_factor z₀.2
  have ⟨i, hi⟩ : ∃ i, x₀ i ≠ 0 := by by_contra hn; push Not at hn; exact hx₀ (funext hn)
  have ⟨α, hα⟩ : ∃ α, y₀ α ≠ 0 := by by_contra hn; push Not at hn; exact hy₀ (funext hn)
  have hw_open : w.1 ∈ coordOpen (pureSV i α) := by
    have hsw := (svMap_eq_of_factor z₀ hx₀ hy₀ hz₀).symm.trans hz₀w
    have hne : svVec x₀ y₀ (pureSV i α) ≠ 0 := by
      simp [pureSV, svVec_svIdx, hi, hα]
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (pureSV i α))
      (MvPolynomial.isHomogeneous_X ℂ _) hsw).mpr (by simpa using hne)
    simpa [coordOpen] using h
  refine ⟨coordOpen (pureSV i α), 2, svInvPoly i α, isOpen_coordOpen _, hw_open,
    fun _ => (MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _),
    fun w' hw' => ?_⟩
  let z' : varX := w'.2.choose
  have hz'w : svMap z' = w'.1 := w'.2.choose_spec
  obtain ⟨x, y, hx, hy, _, hz'⟩ := mem_varX_factor z'.2
  have hsw := (svMap_eq_of_factor z' hx hy hz').symm.trans hz'w
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq hsw
  have hpure : w'.1.rep (pureSV i α) ≠ 0 := hw'
  rw [hu, Pi.smul_apply, smul_eq_mul, pureSV, svVec_svIdx] at hpure
  have hxi : x i ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hpure))
  have hyα : y α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul
    (right_ne_zero_of_mul (right_ne_zero_of_mul hpure)))
  have hcoef : (u : ℂ) ^ 2 * (x i ^ 3 * y α ^ 5) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 u.ne_zero) (mul_ne_zero (pow_ne_zero 3 hxi) (pow_ne_zero 5 hyα))
  have hsc : (fun m => MvPolynomial.eval w'.1.rep (svInvPoly i α m)) =
      ((u : ℂ) ^ 2 * (x i ^ 3 * y α ^ 5)) • segreVec x y := by
    ext m
    simp only [svInvPoly, map_mul, MvPolynomial.eval_X, hu, Pi.smul_apply, smul_eq_mul,
      svVec_svIdx, segreVec]
    ring
  have hne : (fun m => MvPolynomial.eval w'.1.rep (svInvPoly i α m)) ≠ 0 := by
    rw [hsc]; intro h0
    exact segreVec_ne_zero hx hy <| funext fun m =>
      (mul_eq_zero.mp (congrFun h0 m)).resolve_left hcoef
  refine ⟨hne, ?_⟩
  change z'.1 = _
  rw [hz']; symm
  exact mk_eq_mk_of_smul hcoef fun m => congrFun hsc m

/-! ### The pulled-back very ample line bundle `antiL = svMap^* O_{P^575}(1)` -/

abbrev AntiFib (z : varX) : Type := SerreFiber (Fin 576) 1 ⟨svMap z, trivial⟩

def chartPureSV (c : Chart9) : Fin 576 := pureSV c.1 (availY c.1 c.2)

lemma svMap_mem_chartPureSV (c : Chart9) {z : varX} (hz : z.1 ∈ coordOpen (chartPivot c)) :
    svMap z ∈ coordOpen (chartPureSV c) := by
  obtain ⟨x, y, hx, hy, _, hzmk⟩ := mem_varX_factor z.2
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq hzmk.symm
  have hzp : z.1.rep (chartPivot c) ≠ 0 := hz
  rw [hu, Pi.smul_apply, smul_eq_mul, chartPivot, segreVec_sIdx] at hzp
  have hxi : x c.1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hzp)
  have hyα : y (availY c.1 c.2) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hzp)
  have hsw := (svMap_eq_of_factor z hx hy hzmk).symm
  have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (chartPureSV c))
    (MvPolynomial.isHomogeneous_X ℂ _) hsw).mpr
    (by simp [chartPureSV, pureSV, svVec_svIdx, hxi, hyα])
  simpa [coordOpen] using h

noncomputable def antiTriv (c : Chart9) : LocalTriv varX 1 AntiFib where
  baseOpen := coordOpen (chartPivot c)
  isOpen_base := isOpen_coordOpen (chartPivot c)
  frame z hz := (serreLocalTriv (Fin 576) 1 (chartPureSV c)).frame ⟨svMap z, trivial⟩
    (svMap_mem_chartPureSV c hz)

lemma antiTriv_transition (c₁ c₂ : Chart9) {z : varX}
    (h₁ : z.1 ∈ coordOpen (chartPivot c₁)) (h₂ : z.1 ∈ coordOpen (chartPivot c₂)) :
    transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z =
      (svMap z).rep (chartPureSV c₁) / (svMap z).rep (chartPureSV c₂) := by
  rw [transitionEntry_eq _ _ 0 0 h₁ h₂]
  change (1 : ℂ) * (svMap z).rep (chartPureSV c₁) ^ (1 : ℤ) *
    (svMap z).rep (chartPureSV c₂) ^ (-(1 : ℤ)) = _
  simp [div_eq_mul_inv]

lemma antiTriv_transition_factor (c₁ c₂ : Chart9) {z : varX}
    (h₁ : z.1 ∈ coordOpen (chartPivot c₁)) (h₂ : z.1 ∈ coordOpen (chartPivot c₂))
    {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hzmk : z.1 = Projectivization.mk ℂ (segreVec x y) (segreVec_ne_zero hx hy)) :
    transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z =
      (x c₁.1 / x c₂.1) ^ 2 * (y (availY c₁.1 c₁.2) / y (availY c₂.1 c₂.2)) ^ 3 := by
  rw [antiTriv_transition c₁ c₂ h₁ h₂,
    rep_div_eq_of_mk_eq (svMap_eq_of_factor z hx hy hzmk).symm]
  simp only [chartPureSV, pureSV, svVec_svIdx]
  ring

noncomputable def antiL : AlgVecBundle varX 1 AntiFib where
  trivs := {t | ∃ c : Chart9, t = antiTriv c}
  covers z := by
    obtain ⟨c, hc⟩ := chart9_covers z
    exact ⟨antiTriv c, ⟨c, rfl⟩, hc⟩
  compat t₁ ht₁ t₂ ht₂ i j z hz := by
    rcases ht₁ with ⟨c₁, rfl⟩; rcases ht₂ with ⟨c₂, rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    have hreg := isRegularAt_comp_map svMap_isRegular
      (isRegularAt_coord_div (X := (Set.univ : Set (ProjSpace (Fin 576))))
        (chartPureSV c₁) (chartPureSV c₂) (x := ⟨svMap z, trivial⟩)
        (svMap_mem_chartPureSV c₂ hz.2))
    refine isRegularAt_congr hreg
      (@IsOpen.inter _ (projZariski (Fin 12)) _ _ (isOpen_coordOpen _) (isOpen_coordOpen _))
      hz fun w hw => antiTriv_transition c₁ c₂ hw.1 hw.2

lemma antiL_isAmple : IsAmpleLineBundle varX antiL := by
  refine ⟨1, AntiFib, inferInstance, inferInstance, le_rfl, antiL, ?_, ?_⟩
  · refine ⟨fun _ v => v, fun _ c v => by simp, fun _ _ hv => hv,
      fun t₁ ht₁ t₂ ht₂ z hz => ?_⟩
    have hreg := antiL.compat t₁ ht₁ t₂ ht₂ 0 0 z hz
    refine isRegularAt_congr hreg
      (@IsOpen.inter _ (projZariski (Fin 12)) _ _ t₁.isOpen_base t₂.isOpen_base) hz fun w hw => ?_
    rw [transitionEntry_eq t₁ t₂ 0 0 hw.1 hw.2]
    dsimp only; rw [dif_pos (⟨hw.1, hw.2⟩ : w.1 ∈ t₁.baseOpen ∧ w.1 ∈ t₂.baseOpen), pi_single_dec]
  · refine ⟨575, svMap, serreBundle (Fin 576) 1, fun _ => LinearEquiv.refl ℂ _,
      svMap_isClosedImmersion, serreBundle_isSerre (Fin 576) 1, ?_⟩
    refine isPullbackBundleIso_of_cover svMap_isRegular (serreBundle (Fin 576) 1) antiL
      (fun _ => LinearEquiv.refl ℂ _)
      (fun c : Chart9 => serreLocalTriv (Fin 576) 1 (chartPureSV c))
      (fun c => serreLocalTriv_mem (Fin 576) 1 (chartPureSV c))
      (fun c => coordOpen (chartPivot c))
      (fun c => isOpen_coordOpen _)
      (fun c z hz => svMap_mem_chartPureSV c hz)
      antiTriv (fun c => ⟨c, rfl⟩)
      (fun z => let ⟨c, hc⟩ := chart9_covers z; ⟨c, c, hc, hc⟩)
      (fun c₁ c₂ i j z hz => ?_) (fun c₁ c₂ i j z hz => ?_)
    · have hi : i = 0 := Subsingleton.elim i 0; have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      have hreg :=
        antiL.compat (antiTriv c₁) ⟨c₁, rfl⟩ (antiTriv c₂) ⟨c₂, rfl⟩ 0 0 z hz
      refine isRegularAt_congr hreg
        (@IsOpen.inter _ (projZariski (Fin 12)) _ _ (isOpen_coordOpen _) (isOpen_coordOpen _))
        hz fun w hw => ?_
      rw [transitionEntry_eq (antiTriv c₁) (antiTriv c₂) 0 0 hw.1 hw.2]
      dsimp only
      rw [dif_pos (⟨hw.1, hw.2⟩ : w.1 ∈ coordOpen (chartPivot c₁) ∧ w.1 ∈ (antiTriv c₂).baseOpen),
        pi_single_dec]; rfl
    · have hi : i = 0 := Subsingleton.elim i 0; have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      have hreg :=
        antiL.compat (antiTriv c₂) ⟨c₂, rfl⟩ (antiTriv c₁) ⟨c₁, rfl⟩ 0 0 z ⟨hz.2, hz.1⟩
      refine isRegularAt_congr hreg
        (@IsOpen.inter _ (projZariski (Fin 12)) _ _ (isOpen_coordOpen _) (isOpen_coordOpen _))
        hz fun w hw => ?_
      rw [transitionEntry_eq (antiTriv c₂) (antiTriv c₁) 0 0 hw.2 hw.1]
      dsimp only
      rw [dif_pos (⟨hw.1, hw.2⟩ : w.1 ∈ coordOpen (chartPivot c₁) ∧ w.1 ∈ (antiTriv c₂).baseOpen),
        pi_single_dec]; rfl

/-! ### The 9 Jacobian determinants to chart `(0, 0)` and `IsAnticanonicalBundle` -/

noncomputable def chartEps (c : Chart9) : ℂ :=
  if c.2 = 1 then -1 else 1

lemma chartEps_ne_zero (c : Chart9) : chartEps c ≠ 0 := by
  rcases c with ⟨_, k⟩; fin_cases k <;> norm_num [chartEps]

lemma chartEps_sq (c : Chart9) : chartEps c * chartEps c = 1 := by
  rcases c with ⟨_, k⟩; fin_cases k <;> norm_num [chartEps]

lemma det4_eq (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]; ring

noncomputable def chart9Nmat (i k : Fin 3) (u : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let xv : Fin 3 → ℂ := fun r => MvPolynomial.eval u (chartXPoly i r)
  let yv : Fin 4 → ℂ := fun a => MvPolynomial.eval u (chartYPoly i k a)
  Matrix.of fun p q =>
    (MvPolynomial.eval u (MvPolynomial.pderiv q (chartXPoly i (![1, 2, 0, 0] p))) *
        yv (![0, 0, 2, 3] p) +
      xv (![1, 2, 0, 0] p) *
        MvPolynomial.eval u (MvPolynomial.pderiv q (chartYPoly i k (![0, 0, 2, 3] p)))) *
      (xv 0 * yv 0) -
    (xv (![1, 2, 0, 0] p) * yv (![0, 0, 2, 3] p)) *
      (MvPolynomial.eval u (MvPolynomial.pderiv q (chartXPoly i 0)) * yv 0 +
        xv 0 * MvPolynomial.eval u (MvPolynomial.pderiv q (chartYPoly i k 0)))

lemma pderiv_X_eval4 (u : Fin 4 → ℂ) (a q : Fin 4) :
    MvPolynomial.eval u (MvPolynomial.pderiv q (MvPolynomial.X a)) = if a = q then 1 else 0 := by
  rw [MvPolynomial.pderiv_X]
  by_cases h : a = q
  · subst h; simp [Pi.single_eq_same]
  · rw [if_neg h, Pi.single_eq_of_ne (M := fun _ : Fin 4 => MvPolynomial (Fin 4) ℂ) h, map_zero]

lemma chart9_Nmat_det_0 (k : Fin 3) (u : Fin 4 → ℂ) :
    (chart9Nmat 0 k u).det =
      chartEps (0, k) * MvPolynomial.eval u (chartXPoly 0 0) ^ 2 *
        MvPolynomial.eval u (chartYPoly 0 k (availY 0 k)) ^ 3 *
        MvPolynomial.eval u (chartXPoly 0 0) ^ 6 *
        MvPolynomial.eval u (chartYPoly 0 k 0) ^ 5 := by
  fin_cases k <;> (
    rw [det4_eq]
    dsimp only [chart9Nmat, Matrix.of_apply, chartEps, chartXPoly, chartYPoly, chartYBase,
      otherX, availY, otherY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    simp; try ring)

lemma chart9_Nmat_det_1 (k : Fin 3) (u : Fin 4 → ℂ) :
    (chart9Nmat 1 k u).det =
      chartEps (1, k) * MvPolynomial.eval u (chartXPoly 1 1) ^ 2 *
        MvPolynomial.eval u (chartYPoly 1 k (availY 1 k)) ^ 3 *
        MvPolynomial.eval u (chartXPoly 1 0) ^ 6 *
        MvPolynomial.eval u (chartYPoly 1 k 0) ^ 5 := by
  fin_cases k <;> (
    rw [det4_eq]
    dsimp only [chart9Nmat, Matrix.of_apply, chartEps, chartXPoly, chartYPoly, chartYBase,
      otherX, availY, otherY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    simp; ring)

lemma chart9_Nmat_det_2 (k : Fin 3) (u : Fin 4 → ℂ) :
    (chart9Nmat 2 k u).det =
      chartEps (2, k) * MvPolynomial.eval u (chartXPoly 2 2) ^ 2 *
        MvPolynomial.eval u (chartYPoly 2 k (availY 2 k)) ^ 3 *
        MvPolynomial.eval u (chartXPoly 2 0) ^ 6 *
        MvPolynomial.eval u (chartYPoly 2 k 0) ^ 5 := by
  fin_cases k <;> (
    rw [det4_eq]
    dsimp only [chart9Nmat, Matrix.of_apply, chartEps, chartXPoly, chartYPoly, chartYBase,
      otherX, availY, otherY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    simp; ring)

lemma chart9_Nmat_det (c : Chart9) (u : Fin 4 → ℂ) :
    (chart9Nmat c.1 c.2 u).det =
      chartEps c * MvPolynomial.eval u (chartXPoly c.1 c.1) ^ 2 *
        MvPolynomial.eval u (chartYPoly c.1 c.2 (availY c.1 c.2)) ^ 3 *
        MvPolynomial.eval u (chartXPoly c.1 0) ^ 6 *
        MvPolynomial.eval u (chartYPoly c.1 c.2 0) ^ 5 := by
  rcases c with ⟨i, k⟩
  fin_cases i
  · exact chart9_Nmat_det_0 k u
  · exact chart9_Nmat_det_1 k u
  · exact chart9_Nmat_det_2 k u

lemma chart9_det_to_00 (c : Chart9) {z : varX}
    (hc : z.1 ∈ coordOpen (chartPivot c)) (h0 : z.1 ∈ coordOpen (chartPivot (0, 0))) :
    (Matrix.of (fun p q =>
        transitionEntry (chart9 c).toLocalTriv (chart9 (0, 0)).toLocalTriv p q z)).det =
      chartEps c * transitionEntry (antiTriv c) (antiTriv (0, 0)) 0 0 z := by
  set u := (chart9 c).coords z
  let xv : Fin 3 → ℂ := fun r => MvPolynomial.eval u (chartXPoly c.1 r)
  let yv : Fin 4 → ℂ := fun a => MvPolynomial.eval u (chartYPoly c.1 c.2 a)
  have hxv : xv ≠ 0 := fun h => by
    have h0 := congrFun h c.1; simp [xv, chartXPoly] at h0
  have hyv : yv ≠ 0 := fun h => by
    have h0 := congrFun h (availY c.1 c.2)
    rcases c with ⟨i, k⟩
    have h1 : MvPolynomial.eval u (chartYPoly i k (availY i k)) = 1 := by
      fin_cases i <;> fin_cases k <;> simp [chartYPoly, chartYBase, availY]
    exact one_ne_zero (h1.symm.trans h0)
  have hzmk : z.1 = Projectivization.mk ℂ (segreVec xv yv) (segreVec_ne_zero hxv hyv) := by
    have hr := congrArg (fun w => w.1.1) ((chart9 c).right_inv ⟨z, hc⟩)
    have hvec : (fun m => MvPolynomial.eval u (chartPoly c m)) = segreVec xv yv := by
      ext m; simp [chartPoly, segreVec, xv, yv]
    change Projectivization.mk ℂ (fun m => MvPolynomial.eval u (chartPoly c m)) _ = z.1 at hr
    rw [← hr]; congr 1
  have hx0y0 : xv 0 * yv 0 ≠ 0 := by
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx 0 0))
      (MvPolynomial.isHomogeneous_X ℂ _) hzmk.symm).mp
      (by simpa [coordOpen, chartPivot, availY] using h0)
    simpa [segreVec_sIdx] using h
  have hx0 : xv 0 ≠ 0 := left_ne_zero_of_mul hx0y0
  have hy0 : yv 0 ≠ 0 := right_ne_zero_of_mul hx0y0
  rw [antiTriv_transition_factor c (0, 0) hc h0 hxv hyv hzmk]
  have htr : ∀ p q : Fin 4,
      transitionEntry (chart9 c).toLocalTriv (chart9 (0, 0)).toLocalTriv p q z =
        ratPDeriv q (chartPoly c (chartIdx (0, 0) p)) (chartPoly c (sIdx 0 0)) u :=
    fun p q => (chart9 c).transition_apply (chart9 (0, 0)) p q hc h0
  simp_rw [htr]
  -- Evaluate each of the 9 explicit 4x4 rational Jacobian determinants
  have hrat_eval : ∀ (q : Fin 4) (f g : MvPolynomial (Fin 4) ℂ),
      ratPDeriv q (f * g) (chartXPoly c.1 0 * chartYPoly c.1 c.2 0) u =
        ((MvPolynomial.eval u (MvPolynomial.pderiv q f) * MvPolynomial.eval u g +
          MvPolynomial.eval u f * MvPolynomial.eval u (MvPolynomial.pderiv q g)) * (xv 0 * yv 0) -
         (MvPolynomial.eval u f * MvPolynomial.eval u g) *
          (MvPolynomial.eval u (MvPolynomial.pderiv q (chartXPoly c.1 0)) * yv 0 +
           xv 0 * MvPolynomial.eval u (MvPolynomial.pderiv q (chartYPoly c.1 c.2 0)))) /
        (xv 0 * yv 0) ^ 2 := by
    intro q f g
    simp only [ratPDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, xv, yv]
  have hsimp_idx : ∀ p : Fin 4, chartPoly c (chartIdx (0, 0) p) =
      chartXPoly c.1 (![1, 2, 0, 0] p) * chartYPoly c.1 c.2 (![0, 0, 2, 3] p) := by
    intro p; fin_cases p <;> simp [chartPoly, chartIdx, sIdx, otherX, availY, otherY]
  have hsimp_piv : chartPoly c (sIdx 0 0) = chartXPoly c.1 0 * chartYPoly c.1 c.2 0 := by
    simp [chartPoly, sIdx]
  simp_rw [hsimp_idx, hsimp_piv, hrat_eval]
  -- Pull common factor `((xv 0 * yv 0) ^ 2)⁻¹ ^ 4` out of the 4x4 determinant
  let Nmat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun p q =>
    (MvPolynomial.eval u (MvPolynomial.pderiv q (chartXPoly c.1 (![1, 2, 0, 0] p))) *
        yv (![0, 0, 2, 3] p) +
      xv (![1, 2, 0, 0] p) *
        MvPolynomial.eval u (MvPolynomial.pderiv q (chartYPoly c.1 c.2 (![0, 0, 2, 3] p)))) *
      (xv 0 * yv 0) -
    (xv (![1, 2, 0, 0] p) * yv (![0, 0, 2, 3] p)) *
      (MvPolynomial.eval u (MvPolynomial.pderiv q (chartXPoly c.1 0)) * yv 0 +
        xv 0 * MvPolynomial.eval u (MvPolynomial.pderiv q (chartYPoly c.1 c.2 0)))
  have hscale : (Matrix.of fun p q => Nmat p q / (xv 0 * yv 0) ^ 2) =
      (((xv 0 * yv 0) ^ 2)⁻¹) • Nmat := by
    ext p q; simp [div_eq_inv_mul]
  change (Matrix.of fun p q => Nmat p q / (xv 0 * yv 0) ^ 2).det = _
  rw [hscale, Matrix.det_smul, Fintype.card_fin, inv_pow, ← pow_mul, ← div_eq_inv_mul,
    div_eq_iff (pow_ne_zero 8 hx0y0)]
  have hgoal : Nmat.det =
      chartEps c * xv c.1 ^ 2 * yv (availY c.1 c.2) ^ 3 * xv 0 ^ 6 * yv 0 ^ 5 :=
    chart9_Nmat_det c u
  rw [hgoal, show availY 0 0 = 0 from rfl]
  field_simp [hx0, hy0]

/-- Exact Jacobian determinant cocycle across all 81 pairs of charts `(c₁, c₂)`. -/
lemma chart9_det_cocycle (c₁ c₂ : Chart9) {z : varX}
    (h₁ : z.1 ∈ coordOpen (chartPivot c₁)) (h₂ : z.1 ∈ coordOpen (chartPivot c₂)) :
    (Matrix.of (fun p q =>
        transitionEntry (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv p q z)).det =
      chartEps c₁ * chartEps c₂ * transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z := by
  -- Both sides are rational functions of `u = (chart9 c₁).coords z` agreeing on the nonempty open
  -- where `(chart9 c₁).param u` also lies in `coordOpen (chartPivot c₂) ∩ coordOpen (sIdx 0 0)`.
  have htriple : ∀ w : varX,
      w.1 ∈ coordOpen (chartPivot c₁) → w.1 ∈ coordOpen (chartPivot c₂) →
      w.1 ∈ coordOpen (chartPivot (0, 0)) →
      (Matrix.of (fun p q =>
          transitionEntry (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv p q w)).det =
        chartEps c₁ * chartEps c₂ * transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 w := by
    intro w hw₁ hw₂ hw₀
    have hmul := congrArg Matrix.det (transitionMatrix_mul
      (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv (chart9 (0, 0)).toLocalTriv hw₁ hw₂ hw₀)
    rw [Matrix.det_mul, chart9_det_to_00 c₁ hw₁ hw₀, chart9_det_to_00 c₂ hw₂ hw₀] at hmul
    have hanti : transitionEntry (antiTriv c₁) (antiTriv (0, 0)) 0 0 w =
        transitionEntry (antiTriv c₂) (antiTriv (0, 0)) 0 0 w *
          transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 w := by
      simpa using transitionEntry_cocycle (antiTriv c₁) (antiTriv c₂) (antiTriv (0, 0))
        hw₁ hw₂ hw₀ 0 0
    have hne₂ : transitionEntry (antiTriv c₂) (antiTriv (0, 0)) 0 0 w ≠ 0 := by
      have := transitionMatrix_det_ne_zero (antiTriv c₂) (antiTriv (0, 0)) hw₂ hw₀
      simpa [Matrix.det_unique] using this
    apply mul_left_cancel₀ (mul_ne_zero (chartEps_ne_zero c₂) hne₂)
    calc
      chartEps c₂ * transitionEntry (antiTriv c₂) (antiTriv (0, 0)) 0 0 w *
          (Matrix.of fun p q =>
            transitionEntry (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv p q w).det =
        chartEps c₁ * transitionEntry (antiTriv c₁) (antiTriv (0, 0)) 0 0 w := hmul.symm
      _ = chartEps c₂ * transitionEntry (antiTriv c₂) (antiTriv (0, 0)) 0 0 w *
          (chartEps c₁ * chartEps c₂ * transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 w) := by
        rw [hanti]
        linear_combination -(chartEps c₁ * transitionEntry (antiTriv c₂) (antiTriv (0, 0)) 0 0 w *
          transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 w) * chartEps_sq c₂
  -- Continuity / identity principle on the irreducible open U = {u | param u ∈ coordOpen c₂}:
  let φ₁ : varX → ℂ := fun w =>
    (Matrix.of fun p q =>
      transitionEntry (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv p q w).det
  let φ₂ : varX → ℂ := fun w =>
    chartEps c₁ * chartEps c₂ * transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 w
  have hreg : IsRegularAt varX (φ₁ - φ₂) z := by
    refine isRegularAt_sub (isRegularAt_det fun p q =>
      varTX.compat _ (chart9 c₁).mem_tangentTrivs _ (chart9 c₂).mem_tangentTrivs p q z ⟨h₁, h₂⟩) ?_
    have hsm : φ₂ = (chartEps c₁ * chartEps c₂) • transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 :=
      rfl
    rw [hsm]
    exact isRegularAt_smul _
      (antiL.compat (antiTriv c₁) ⟨c₁, rfl⟩ (antiTriv c₂) ⟨c₂, rfl⟩ 0 0 z ⟨h₁, h₂⟩)
  obtain ⟨U, m, A, B, hU, hzU, hA, hB, hAB⟩ := hreg
  let U' : Set (ProjSpace (Fin 12)) := U ∩ (coordOpen (chartPivot c₁) ∩ coordOpen (chartPivot c₂))
  have hU' : @IsOpen (ProjSpace (Fin 12)) (projZariski (Fin 12)) U' :=
    @IsOpen.inter _ (projZariski (Fin 12)) _ _ hU
      (@IsOpen.inter _ (projZariski (Fin 12)) _ _ (isOpen_coordOpen _) (isOpen_coordOpen _))
  let _ : TopologicalSpace (ProjSpace (Fin 12)) := projZariski (Fin 12)
  have hne : (varX ∩ (U' ∩ coordOpen (chartPivot (0, 0)))).Nonempty :=
    varX_isIrreducible.isPreirreducible U' (coordOpen (chartPivot (0, 0))) hU'
      (isOpen_coordOpen _) ⟨z.1, z.2, hzU, h₁, h₂⟩
      ⟨((chart9 (0, 0)).param 0).1.1, ((chart9 (0, 0)).param 0).1.2, ((chart9 (0, 0)).param 0).2⟩
  let W : Set (Fin 4 → ℂ) :=
    {u | ((chart9 c₁).param u).1.1 ∈ U' ∩ coordOpen (chartPivot (0, 0))}
  have hW : @IsOpen (Fin 4 → ℂ) (affZariski 4) W :=
    (chart9 c₁).param_preimage_open (hU :=
      @IsOpen.inter _ (projZariski (Fin 12)) _ _ hU' (isOpen_coordOpen _))
  have hWne : W.Nonempty := by
    obtain ⟨w, hwX, hwU', hw0⟩ := hne
    refine ⟨(chart9 c₁).coords ⟨w, hwX⟩, ?_⟩
    have hr := congrArg (fun q => q.1.1)
      ((chart9 c₁).right_inv (⟨⟨w, hwX⟩, hwU'.2.1⟩ :
        {y : varX // y.1 ∈ coordOpen (chart9 c₁).pivot}))
    show ((chart9 c₁).param ((chart9 c₁).coords ⟨w, hwX⟩)).1.1 ∈ U' ∩ coordOpen (chartPivot (0, 0))
    rw [hr]; exact ⟨hwU', hw0⟩
  have hA0 : MvPolynomial.aeval (chartPoly c₁) A = 0 := by
    refine mvPoly_eq_zero_of_open hW hWne fun u ⟨⟨huU, hu₁, hu₂⟩, hu₀⟩ => ?_
    set w := ((chart9 c₁).param u).1
    have hdiff : (φ₁ - φ₂) w = 0 := sub_eq_zero.mpr (htriple w hu₁ hu₂ hu₀)
    obtain ⟨hq, hrat⟩ := (chart9 c₁).ratio_eq_aeval hA hB hu₁ (hAB w huU).1
    have h0 : MvPolynomial.eval ((chart9 c₁).coords w) (MvPolynomial.aeval (chartPoly c₁) A) /
        MvPolynomial.eval ((chart9 c₁).coords w) (MvPolynomial.aeval (chartPoly c₁) B) = 0 :=
      hrat.symm.trans ((hAB w huU).2.symm.trans hdiff)
    rw [(chart9 c₁).left_inv u] at h0 hq
    exact (div_eq_zero_iff.mp h0).resolve_right hq
  obtain ⟨_, hratz⟩ := (chart9 c₁).ratio_eq_aeval hA hB h₁ (hAB z hzU).1
  have hsub0 : (φ₁ - φ₂) z = 0 := by
    rw [(hAB z hzU).2, hratz]
    change MvPolynomial.eval _ (MvPolynomial.aeval (chartPoly c₁) A) / _ = 0
    rw [hA0, map_zero, zero_div]
  exact sub_eq_zero.mp hsub0

/-- The global nowhere-vanishing anticanonical volume form `vol : ∧^4 TX -> antiL`. -/
noncomputable def antiVolOnChart (c : Chart9) (z : varX)
    (hc : z.1 ∈ coordOpen (chartPivot c)) :
    AlternatingMap ℂ (ZariskiTangent varX z) (AntiFib z) (Fin 4) :=
  ((Matrix.detRowAlternating : AlternatingMap ℂ (Fin 4 → ℂ) ℂ (Fin 4)).compLinearMap
    ((chart9 c).toLocalTriv.frame z hc).symm.toLinearMap).smulRight
    (chartEps c • (antiTriv c).frame z hc (Pi.single 0 1))

lemma antiVolOnChart_apply (c : Chart9) (z : varX) (hc : z.1 ∈ coordOpen (chartPivot c))
    (v : Fin 4 → ZariskiTangent varX z) :
    antiVolOnChart c z hc v =
      (chartEps c *
        (Matrix.of fun p q => ((chart9 c).toLocalTriv.frame z hc).symm (v q) p).det) •
      (antiTriv c).frame z hc (Pi.single 0 1) := by
  have htr : (Matrix.of fun q p => ((chart9 c).toLocalTriv.frame z hc).symm (v q) p).det =
      (Matrix.of fun p q => ((chart9 c).toLocalTriv.frame z hc).symm (v q) p).det := by
    rw [← Matrix.det_transpose]; rfl
  change ((Matrix.of fun q p => ((chart9 c).toLocalTriv.frame z hc).symm (v q) p).det) •
    (chartEps c • (antiTriv c).frame z hc (Pi.single 0 1)) = _
  rw [htr, smul_smul, mul_comm]

lemma antiVolOnChart_indep (c₁ c₂ : Chart9) (z : varX)
    (h₁ : z.1 ∈ coordOpen (chartPivot c₁)) (h₂ : z.1 ∈ coordOpen (chartPivot c₂))
    (v : Fin 4 → ZariskiTangent varX z) :
    antiVolOnChart c₁ z h₁ v = antiVolOnChart c₂ z h₂ v := by
  rw [antiVolOnChart_apply, antiVolOnChart_apply]
  let V₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun p q => ((chart9 c₁).toLocalTriv.frame z h₁).symm (v q) p
  let V₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun p q => ((chart9 c₂).toLocalTriv.frame z h₂).symm (v q) p
  let T : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun p q => transitionEntry (chart9 c₁).toLocalTriv (chart9 c₂).toLocalTriv p q z
  have hV : V₂ = T * V₁ := by
    ext p q
    simp only [V₁, V₂, T, Matrix.mul_apply, Matrix.of_apply]
    have hexp : v q = ∑ k : Fin 4, (((chart9 c₁).toLocalTriv.frame z h₁).symm (v q) k) •
        (chart9 c₁).toLocalTriv.frame z h₁ (Pi.single k 1) := by
      apply ((chart9 c₁).toLocalTriv.frame z h₁).symm.injective
      rw [map_sum]; ext m
      simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Fintype.sum_eq_single m fun k hk => by simp [Pi.single_eq_of_ne' hk]]; simp
    conv_lhs => rw [hexp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [transitionEntry_eq _ _ p k h₁ h₂, mul_comm]
  have hdet : V₂.det = chartEps c₁ * chartEps c₂ *
      transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z * V₁.det := by
    rw [hV, Matrix.det_mul, chart9_det_cocycle c₁ c₂ h₁ h₂]
  have hfr : (antiTriv c₁).frame z h₁ (Pi.single 0 1) =
      transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z •
        (antiTriv c₂).frame z h₂ (Pi.single 0 1) := by
    apply ((antiTriv c₂).frame z h₂).symm.injective
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    rw [map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, transitionEntry_eq _ _ 0 0 h₁ h₂]
  change (chartEps c₁ * V₁.det) • (antiTriv c₁).frame z h₁ (Pi.single 0 1) =
    (chartEps c₂ * V₂.det) • (antiTriv c₂).frame z h₂ (Pi.single 0 1)
  rw [hfr, hdet, smul_smul]
  congr 1
  linear_combination -(chartEps c₁ * transitionEntry (antiTriv c₁) (antiTriv c₂) 0 0 z * V₁.det) *
    chartEps_sq c₂

lemma antiL_isAnticanonical : IsAnticanonicalBundle varX 4 varTX antiL := by
  let vol : ∀ z : varX, AlternatingMap ℂ (ZariskiTangent varX z) (AntiFib z) (Fin 4) :=
    fun z => antiVolOnChart (chart9_covers z).choose z (chart9_covers z).choose_spec
  have hvol_coord : ∀ (t : LocalTriv varX 4 (ZariskiTangent varX)) (c c' : Chart9) (z : varX)
      (hzt : z.1 ∈ t.baseOpen) (hzc : z.1 ∈ coordOpen (chartPivot c))
      (hzc' : z.1 ∈ coordOpen (chartPivot c')),
      (((antiTriv c').frame z hzc').symm (vol z (fun j => t.frame z hzt (Pi.single j 1)))) 0 =
        chartEps c *
          (Matrix.of fun p q => transitionEntry t (chart9 c).toLocalTriv p q z).det *
          transitionEntry (antiTriv c) (antiTriv c') 0 0 z := by
    intro t c c' z hzt hzc hzc'
    have heq := antiVolOnChart_indep (chart9_covers z).choose c z
      (chart9_covers z).choose_spec hzc (fun j => t.frame z hzt (Pi.single j 1))
    change (((antiTriv c').frame z hzc').symm
      (antiVolOnChart (chart9_covers z).choose z _ _)) 0 = _
    rw [heq, antiVolOnChart_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      ← transitionEntry_eq (antiTriv c) (antiTriv c') 0 0 hzc hzc']
    have hM : (Matrix.of fun p q =>
        ((chart9 c).toLocalTriv.frame z hzc).symm (t.frame z hzt (Pi.single q 1)) p) =
        Matrix.of fun p q => transitionEntry t (chart9 c).toLocalTriv p q z := by
      ext p q; simp only [Matrix.of_apply, transitionEntry_eq t (chart9 c).toLocalTriv p q hzt hzc]
    rw [hM]
  refine ⟨vol, ?_, ?_⟩
  · intro t _ z hzt h0
    obtain ⟨c, hzc⟩ := chart9_covers z
    have hc0 := hvol_coord t c c z hzt hzc hzc
    rw [h0, map_zero, Pi.zero_apply, transitionEntry_self (antiTriv c) hzc 0 0, if_pos rfl,
      mul_one] at hc0
    exact mul_ne_zero (chartEps_ne_zero c)
      (transitionMatrix_det_ne_zero t (chart9 c).toLocalTriv hzt hzc) hc0.symm
  · intro t ht s hs z ⟨hzt, hzc'⟩
    rcases hs with ⟨c', rfl⟩
    have hreg : IsRegularAt varX (fun w =>
        chartEps c' *
          (Matrix.of fun p q => transitionEntry t (chart9 c').toLocalTriv p q w).det) z := by
      have hsm : (fun w => chartEps c' *
          (Matrix.of fun p q => transitionEntry t (chart9 c').toLocalTriv p q w).det) =
          chartEps c' • fun w =>
            (Matrix.of fun p q => transitionEntry t (chart9 c').toLocalTriv p q w).det := rfl
      rw [hsm]
      exact isRegularAt_smul _ (isRegularAt_det fun p q =>
        varTX.compat t ht _ (chart9 c').mem_tangentTrivs p q z ⟨hzt, hzc'⟩)
    refine isRegularAt_congr hreg
      (@IsOpen.inter _ (projZariski (Fin 12)) _ _ t.isOpen_base (isOpen_coordOpen _))
      ⟨hzt, hzc'⟩ fun w ⟨hwt, hwc'⟩ => ?_
    have hif : (let _ := Classical.propDecidable
        if hx : w.1 ∈ t.baseOpen ∧ w.1 ∈ (antiTriv c').baseOpen then
          (((antiTriv c').frame w hx.2).symm
            (vol w (fun j => t.frame w hx.1 (Pi.single j 1)))) 0
        else 0) =
        (((antiTriv c').frame w hwc').symm
          (vol w (fun j => t.frame w hwt (Pi.single j 1)))) 0 := by
      dsimp only
      rw [dif_pos (⟨hwt, hwc'⟩ : w.1 ∈ t.baseOpen ∧ w.1 ∈ (antiTriv c').baseOpen)]
      have hfn :
          (fun j : Fin 4 => t.frame w hwt
            (@Pi.single (Fin 4) (fun _ => ℂ) _ (fun a b => Classical.propDecidable (a = b)) j 1)) =
          (fun j : Fin 4 => t.frame w hwt (Pi.single j 1)) :=
        funext fun j => by rw [pi_single_dec]
      rw [hfn]
    rw [hif, hvol_coord t c' c' w hwt hwc' hwc',
      transitionEntry_self (antiTriv c') hwc' 0 0, if_pos rfl, mul_one]

lemma varX_isFano : IsFanoVariety varX 4 varTX :=
  ⟨AntiFib, inferInstance, inferInstance, antiL, antiL_isAnticanonical, antiL_isAmple⟩

end FanoProof

/-! ## Section 5. Contragredient GL_3(C) symmetry and pullback tangent bundle splittings -/

section BundleSplittings

noncomputable def yTail (y : Fin 4 → ℂ) : Fin 3 → ℂ := fun i => y i.succ

noncomputable def liftY (h : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b =>
    if ha : a = 0 then (if b = 0 then 1 else 0)
    else if hb : b = 0 then 0
    else h (a.pred ha) (b.pred hb)

lemma liftY_mulVec_zero (h : Matrix (Fin 3) (Fin 3) ℂ) (y : Fin 4 → ℂ) :
    (liftY h).mulVec y 0 = y 0 := by
  simp [liftY, Matrix.mulVec, dotProduct]

lemma liftY_mulVec_succ (h : Matrix (Fin 3) (Fin 3) ℂ) (y : Fin 4 → ℂ) (i : Fin 3) :
    (liftY h).mulVec y i.succ = h.mulVec (yTail y) i := by
  fin_cases i <;>
    (simp [liftY, yTail, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_four, Fin.sum_univ_three];
     simp [Fin.succ])

lemma liftY_mul (h₁ h₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    liftY (h₁ * h₂) = liftY h₁ * liftY h₂ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [liftY, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

lemma liftY_one : liftY (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [liftY, Matrix.one_apply]

lemma incidence_contragredient {g h : Matrix (Fin 3) (Fin 3) ℂ}
    (hgh : g.transpose * h = 1) {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hinc : IsIncidence x y) :
    IsIncidence (g.mulVec x) ((liftY h).mulVec y) := by
  have hdot : dotProduct (g.mulVec x) (h.mulVec (yTail y)) = dotProduct x (yTail y) := by
    have hent : ∀ r s : Fin 3, ∑ i : Fin 3, g i r * h i s = if r = s then 1 else 0 := fun r s => by
      have := congrArg (fun M => M r s) hgh
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hstep : dotProduct (g.mulVec x) (h.mulVec (yTail y)) =
        ∑ a : Fin 3, ∑ b : Fin 3, x a * yTail y b * (∑ i : Fin 3, g i a * h i b) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hstep]; simp [hent, dotProduct]
  have h1 : dotProduct x (yTail y) = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, yTail, IsIncidence, add_assoc] using hinc
  have h2 : dotProduct (g.mulVec x) (h.mulVec (yTail y)) = 0 := hdot.trans h1
  unfold IsIncidence
  have hs := liftY_mulVec_succ h y
  change (g.mulVec x) 0 * (liftY h).mulVec y (0 : Fin 3).succ +
      (g.mulVec x) 1 * (liftY h).mulVec y (1 : Fin 3).succ +
      (g.mulVec x) 2 * (liftY h).mulVec y (2 : Fin 3).succ = 0
  rw [hs 0, hs 1, hs 2]
  simpa [dotProduct, Fin.sum_univ_three, add_assoc] using h2

noncomputable def actLinPoly (g h : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 12) :
    MvPolynomial (Fin 12) ℂ :=
  let i := (segreEquiv.symm m).1
  let a := (segreEquiv.symm m).2
  ∑ r : Fin 3, ∑ b : Fin 4,
    MvPolynomial.C (g i r * liftY h a b) * MvPolynomial.X (sIdx r b)

lemma actLinPoly_homog (g h : Matrix (Fin 3) (Fin 3) ℂ) (m : Fin 12) :
    (actLinPoly g h m).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun r _ =>
    MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun b _ =>
      (MvPolynomial.isHomogeneous_X ℂ (sIdx r b)).C_mul _

lemma eval_actLinPoly_segre (g h : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → ℂ) (y : Fin 4 → ℂ) :
    (fun m => MvPolynomial.eval (segreVec x y) (actLinPoly g h m)) =
      segreVec (g.mulVec x) ((liftY h).mulVec y) := by
  ext m
  obtain ⟨r, a, rfl⟩ := sIdx_surj m
  simp only [actLinPoly, symm_sIdx, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    segreVec_sIdx, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  ring

lemma actLin_eval_ne_zero {g ginv h hinv : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : ginv * g = 1) (hh : hinv * h = 1) (z : varX) :
    (fun m => MvPolynomial.eval z.1.rep (actLinPoly g h m)) ≠ 0 := by
  obtain ⟨x, y, hx, hy, _, hzmk⟩ := mem_varX_factor z.2
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq hzmk.symm
  have hgx : g.mulVec x ≠ 0 := fun h0 => hx (by
    rw [← Matrix.one_mulVec x, ← hg, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
  have hhy : (liftY h).mulVec y ≠ 0 := fun h0 => hy (by
    rw [← Matrix.one_mulVec y, ← liftY_one, ← hh, liftY_mul, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero])
  intro h0
  apply segreVec_ne_zero hgx hhy
  rw [← eval_actLinPoly_segre]
  ext m
  have := congrFun h0 m
  rw [hu, eval_smul_homogeneous (actLinPoly_homog g h m), pow_one] at this
  exact (mul_eq_zero.mp this).resolve_left u.ne_zero

noncomputable def actVarX {g ginv h hinv : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : ginv * g = 1) (hh : hinv * h = 1) (hgh : g.transpose * h = 1) (z : varX) : varX :=
  ⟨Projectivization.mk ℂ (fun m => MvPolynomial.eval z.1.rep (actLinPoly g h m))
    (actLin_eval_ne_zero hg hh z), by
    obtain ⟨x, y, hx, hy, hinc, hzmk⟩ := mem_varX_factor z.2
    obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq hzmk.symm
    have hgx : g.mulVec x ≠ 0 := fun h0 => hx (by
      rw [← Matrix.one_mulVec x, ← hg, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero])
    have hhy : (liftY h).mulVec y ≠ 0 := fun h0 => hy (by
      rw [← Matrix.one_mulVec y, ← liftY_one, ← hh, liftY_mul, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero])
    have hmk : Projectivization.mk ℂ (fun m => MvPolynomial.eval z.1.rep (actLinPoly g h m))
        (actLin_eval_ne_zero hg hh z) =
        Projectivization.mk ℂ (segreVec (g.mulVec x) ((liftY h).mulVec y))
          (segreVec_ne_zero hgx hhy) := by
      refine mk_eq_mk_of_smul u.ne_zero fun m => ?_
      rw [hu, eval_smul_homogeneous (actLinPoly_homog g h m), pow_one,
        congrFun (eval_actLinPoly_segre g h x y) m]
    rw [hmk]
    exact mk_segreVec_mem_varX hgx hhy (incidence_contragredient hgh hinc)⟩

lemma actVarX_segre {g ginv h hinv : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : ginv * g = 1) (hh : hinv * h = 1) (hgh : g.transpose * h = 1)
    {x : Fin 3 → ℂ} {y : Fin 4 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hinc : IsIncidence x y) :
    actVarX hg hh hgh (segrePt hx hy hinc) =
      segrePt (x := g.mulVec x) (y := (liftY h).mulVec y)
        (fun h0 => hx (by rw [← Matrix.one_mulVec x, ← hg, ← Matrix.mulVec_mulVec, h0,
          Matrix.mulVec_zero]))
        (fun h0 => hy (by rw [← Matrix.one_mulVec y, ← liftY_one, ← hh, liftY_mul,
          ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]))
        (incidence_contragredient hgh hinc) := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq (x := (segrePt hx hy hinc).1) rfl
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  refine mk_eq_mk_of_smul u.ne_zero fun m => ?_
  rw [hu, eval_smul_homogeneous (actLinPoly_homog g h m), pow_one,
    congrFun (eval_actLinPoly_segre g h x y) m]

lemma actVarX_isRegular {g ginv h hinv : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : ginv * g = 1) (hh : hinv * h = 1) (hgh : g.transpose * h = 1) :
    IsRegularMap varX varX (actVarX hg hh hgh) :=
  isRegularMap_of_global 1 (actLinPoly g h) (actLinPoly_homog g h)
    fun z => ⟨actLin_eval_ne_zero hg hh z, rfl⟩

lemma actVarX_left_inv {g ginv : Matrix (Fin 3) (Fin 3) ℂ}
    (h1 : ginv * g = 1) (h2 : g * ginv = 1) (z : varX) :
    actVarX (g := ginv) (ginv := g) (h := g.transpose) (hinv := ginv.transpose)
      h2 (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
      (actVarX (g := g) (ginv := ginv) (h := ginv.transpose) (hinv := g.transpose)
        h1 (by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one])
        (by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]) z) = z := by
  obtain ⟨x, y, hx, hy, hinc, hzmk⟩ := mem_varX_factor z.2
  have hzeq : z = segrePt hx hy hinc := Subtype.ext hzmk
  rw [hzeq, actVarX_segre, actVarX_segre]
  apply Subtype.ext
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  congr 1
  have htr : g.transpose * ginv.transpose = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  simp [h1, ← liftY_mul, htr, liftY_one]

/-! ### General two-chart splitting builder for curves in `varX` -/

lemma mk_hasSplittingType_two_charts
    (f : ProjSpace (Fin 2) → varX)
    (hf : IsRegularMap (Set.univ : Set (ProjSpace (Fin 2))) varX (fun p => f p.1))
    (c₀ c₁ : Chart9)
    (hfc₀ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen (0 : Fin 2) →
      (f p).1 ∈ coordOpen (chartPivot c₀))
    (hfc₁ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen (1 : Fin 2) →
      (f p).1 ∈ coordOpen (chartPivot c₁))
    (b : Fin 4 → ℤ)
    (A₀ A₀inv A₁ A₁inv : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hA₀_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 0)
      (fun p => A₀ (p.1.rep 1 / p.1.rep 0) i j))
    (hA₀inv_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 0)
      (fun p => A₀inv (p.1.rep 1 / p.1.rep 0) i j))
    (hA₁_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 1)
      (fun p => A₁ (p.1.rep 0 / p.1.rep 1) i j))
    (hA₁inv_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 1)
      (fun p => A₁inv (p.1.rep 0 / p.1.rep 1) i j))
    (hA₀_mul : ∀ z, A₀ z * A₀inv z = 1 ∧ A₀inv z * A₀ z = 1)
    (hA₁_mul : ∀ w, A₁ w * A₁inv w = 1 ∧ A₁inv w * A₁ w = 1)
    (hcocycle : ∀ (p : ProjSpace (Fin 2)) , p ∈ coordOpen 0 → p ∈ coordOpen 1 →
      A₁inv (p.rep 0 / p.rep 1) *
        (Matrix.of fun r s =>
          transitionEntry (chart9 c₀).toLocalTriv (chart9 c₁).toLocalTriv r s (f p)) *
        A₀ (p.rep 1 / p.rep 0) =
      Matrix.diagonal (fun i => (p.rep 0 / p.rep 1) ^ b i)) :
    HasSplittingType varX 4 varTX f b := by
  let E := splitP1Bundle 4 b
  let s : Fin 2 → LocalTriv (Set.univ : Set (ProjSpace (Fin 2))) 4 (SplitP1Fiber 4 b) :=
    splitP1LocalTriv 4 b
  let t : Fin 2 → LocalTriv varX 4 (ZariskiTangent varX) :=
    ![(chart9 c₀).toLocalTriv, (chart9 c₁).toLocalTriv]
  -- Linear equivalence induced by an invertible matrix
  let matEquiv : ∀ (M Minv : Matrix (Fin 4) (Fin 4) ℂ),
      M * Minv = 1 ∧ Minv * M = 1 → ((Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ)) :=
    fun M Minv h =>
      { toFun := M.mulVec
        map_add' := Matrix.mulVec_add M
        map_smul' := fun r v => Matrix.mulVec_smul M r v
        invFun := Minv.mulVec
        left_inv := fun v => by simp [h.2]
        right_inv := fun v => by simp [h.1] }
  -- Local isomorphisms on coordOpen 0 (via A₀inv) and coordOpen 1 (via A₁inv)
  let iso₀ : ∀ (p : (Set.univ : Set (ProjSpace (Fin 2)))) (hp : p.1 ∈ coordOpen 0),
      ZariskiTangent varX (f p.1) ≃ₗ[ℂ] SplitP1Fiber 4 b p := fun p hp =>
    (((t 0).frame (f p.1) (hfc₀ p.1 hp)).symm.trans
      (matEquiv (A₀inv (p.1.rep 1 / p.1.rep 0)) (A₀ (p.1.rep 1 / p.1.rep 0))
        (hA₀_mul _).symm)).trans ((s 0).frame p hp)
  let iso₁ : ∀ (p : (Set.univ : Set (ProjSpace (Fin 2)))) (hp : p.1 ∈ coordOpen 1),
      ZariskiTangent varX (f p.1) ≃ₗ[ℂ] SplitP1Fiber 4 b p := fun p hp =>
    (((t 1).frame (f p.1) (hfc₁ p.1 hp)).symm.trans
      (matEquiv (A₁inv (p.1.rep 0 / p.1.rep 1)) (A₁ (p.1.rep 0 / p.1.rep 1))
        (hA₁_mul _).symm)).trans ((s 1).frame p hp)
  have hglue : ∀ (p : (Set.univ : Set (ProjSpace (Fin 2))))
      (hp₀ : p.1 ∈ coordOpen 0) (hp₁ : p.1 ∈ coordOpen 1),
      iso₀ p hp₀ = iso₁ p hp₁ := by
    intro p hp₀ hp₁
    -- Equivalently: (iso₁ p hp₁).symm ∘ (iso₀ p hp₀) = id, checked on `t 0` basis after A₀
    apply LinearEquiv.ext; intro D
    apply ((s 1).frame p hp₁).symm.injective
    set v₀ : Fin 4 → ℂ := ((t 0).frame (f p.1) (hfc₀ p.1 hp₀)).symm D
    set z := p.1.rep 1 / p.1.rep 0
    set w := p.1.rep 0 / p.1.rep 1
    let T : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun r q =>
      transitionEntry (chart9 c₀).toLocalTriv (chart9 c₁).toLocalTriv r q (f p.1)
    let Δ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => w ^ b i
    have hv₁ : ((t 1).frame (f p.1) (hfc₁ p.1 hp₁)).symm D = T.mulVec v₀ := by
      have hD : D = ∑ q : Fin 4, v₀ q • (t 0).frame (f p.1) (hfc₀ p.1 hp₀) (Pi.single q 1) := by
        apply ((t 0).frame (f p.1) (hfc₀ p.1 hp₀)).symm.injective
        rw [map_sum]; ext m
        simp only [Finset.sum_apply, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Fintype.sum_eq_single m fun q hq => by simp [Pi.single_eq_of_ne' hq]]; simp [v₀]
      ext r
      conv_lhs => rw [hD, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, T, Matrix.mulVec,
        dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hte := transitionEntry_eq (chart9 c₀).toLocalTriv (chart9 c₁).toLocalTriv r q
        (hfc₀ p.1 hp₀) (hfc₁ p.1 hp₁)
      dsimp only [t, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hte, mul_comm]
    have hs01 : ∀ u : Fin 4 → ℂ,
        ((s 1).frame p hp₁).symm ((s 0).frame p hp₀ u) = Δ.mulVec u := by
      intro u; ext i
      have hp0' : p.1.rep 0 ≠ 0 := hp₀; have hp1' : p.1.rep 1 ≠ 0 := hp₁
      change u i * p.1.rep 0 ^ b i * p.1.rep 1 ^ (-b i) = (Δ.mulVec u) i
      rw [show (Δ.mulVec u) i = w ^ b i * u i from Matrix.mulVec_diagonal _ u i]
      simp only [w, div_zpow, zpow_neg, inv_eq_one_div]
      rw [div_eq_mul_inv (p.1.rep 0 ^ b i), inv_eq_one_div]; ring
    have hlhs : ((s 1).frame p hp₁).symm (iso₀ p hp₀ D) = (Δ * A₀inv z).mulVec v₀ := by
      rw [show iso₀ p hp₀ D = (s 0).frame p hp₀ ((A₀inv z).mulVec v₀) from rfl,
        hs01, Matrix.mulVec_mulVec]
    have hrhs : ((s 1).frame p hp₁).symm (iso₁ p hp₁ D) = (A₁inv w * T).mulVec v₀ := by
      have hiso1 : ((s 1).frame p hp₁).symm (iso₁ p hp₁ D) =
          (A₁inv w).mulVec (((t 1).frame (f p.1) (hfc₁ p.1 hp₁)).symm D) :=
        ((s 1).frame p hp₁).symm_apply_apply _
      rw [hiso1,
        hv₁, Matrix.mulVec_mulVec]
    have hmat : Δ * A₀inv z = A₁inv w * T := by
      calc
        Δ * A₀inv z = (A₁inv w * T * A₀ z) * A₀inv z := by rw [hcocycle p.1 hp₀ hp₁]
        _ = A₁inv w * T * (A₀ z * A₀inv z) := by rw [Matrix.mul_assoc]
        _ = A₁inv w * T := by rw [(hA₀_mul z).1, Matrix.mul_one]
    rw [hlhs, hrhs, hmat]
  let _ := Classical.propDecidable
  let iso : ∀ p : (Set.univ : Set (ProjSpace (Fin 2))),
      ZariskiTangent varX (f p.1) ≃ₗ[ℂ] SplitP1Fiber 4 b p := fun p =>
    if hp₀ : p.1 ∈ coordOpen 0 then iso₀ p hp₀
    else iso₁ p (by
      exact fun hp₁ => p.1.rep_nonzero (by ext a; fin_cases a; exact not_not.mp hp₀; exact hp₁))
  have hiso_eq0 : ∀ p (hp : p.1 ∈ coordOpen 0), iso p = iso₀ p hp := fun p hp => dif_pos hp
  have hiso_eq1 : ∀ p (hp : p.1 ∈ coordOpen 1), iso p = iso₁ p hp := fun p hp => by
    by_cases hp₀ : p.1 ∈ coordOpen 0
    · exact (dif_pos hp₀).trans (hglue p hp₀ hp)
    · exact dif_neg hp₀
  let W₀ : Fin 2 → Set (ProjSpace (Fin 2)) := coordOpen
  have hW₀_sub : ∀ (a : Fin 2) (p : (Set.univ : Set (ProjSpace (Fin 2)))),
      p.1 ∈ W₀ a → (f p.1).1 ∈ (t a).baseOpen := by
    intro a p hpa; fin_cases a
    · exact hfc₀ p.1 hpa
    · exact hfc₁ p.1 hpa
  -- Choose a single matched cover index `a : Fin 2` for both `W₀ a` and `s a`.
  refine ⟨E, iso, splitP1Bundle_isSplit 4 b, ?_⟩
  refine isPullbackBundleIso_of_cover hf varTX E iso
    t (fun a => by fin_cases a <;> exact (chart9 _).mem_tangentTrivs)
    W₀ isOpen_coordOpen hW₀_sub
    s (splitP1LocalTriv_mem 4 b)
    (fun p => by
      by_cases hp₀ : p.1 ∈ coordOpen 0
      · exact ⟨0, 0, hp₀, hp₀⟩
      · have hp₁ : p.1 ∈ coordOpen 1 := fun h1 =>
          p.1.rep_nonzero (by ext a; fin_cases a; exact not_not.mp hp₀; exact h1)
        exact ⟨1, 1, hp₁, hp₁⟩)
    (fun a₁ a₂ i j p ⟨hp₁, hp₂⟩ => ?_) (fun a₁ a₂ i j p ⟨hp₁, hp₂⟩ => ?_)
  · -- Forward matrix regularity on `coordOpen a₁ ∩ coordOpen a₂`
    have hU := @IsOpen.inter _ (projZariski (Fin 2)) _ _ (isOpen_coordOpen a₁) (isOpen_coordOpen a₂)
    have hdif : ∀ (q : (Set.univ : Set (ProjSpace (Fin 2))))
        (hq₁ : q.1 ∈ W₀ a₁) (hq₂ : q.1 ∈ (s a₂).baseOpen),
        (let _ := Classical.propDecidable
         if hy : q.1 ∈ W₀ a₁ ∧ q.1 ∈ (s a₂).baseOpen then
           (((s a₂).frame q hy.2).symm (iso q ((t a₁).frame (f q.1) (hW₀_sub a₁ q hy.1)
             (Pi.single j 1)))) i else 0) =
        (((s a₂).frame q hq₂).symm (iso q ((t a₁).frame (f q.1) (hW₀_sub a₁ q hq₁)
          (Pi.single j 1)))) i := fun q hq₁ hq₂ => by
      dsimp only; rw [dif_pos (⟨hq₁, hq₂⟩ : q.1 ∈ W₀ a₁ ∧ q.1 ∈ (s a₂).baseOpen), pi_single_dec]
    fin_cases a₁ <;> fin_cases a₂
    · refine isRegularAt_congr (hA₀inv_reg i j p hp₁) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      rw [hdif q hq₁ hq₂]; simp only [Fin.isValue]; rw [hiso_eq0 q hq₁]
      simp [iso₀, matEquiv]
    · have hreg := isRegularAt_mul
        (E.compat (s 0) (splitP1LocalTriv_mem 4 b 0) (s 1) (splitP1LocalTriv_mem 4 b 1)
          i i p ⟨hp₁, hp₂⟩)
        (hA₀inv_reg i j p hp₁)
      refine isRegularAt_congr hreg hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      dsimp only [Pi.mul_apply]
      rw [hdif q hq₁ hq₂, transitionEntry_eq (s 0) (s 1) i i hq₁ hq₂]
      simp only [Fin.isValue]; rw [hiso_eq0 q hq₁]
      have hstep : ∀ v, iso₀ q hq₁ ((t 0).frame (f q.1) (hfc₀ q.1 hq₁) v) =
          (s 0).frame q hq₁ ((A₀inv (q.1.rep 1 / q.1.rep 0)).mulVec v) := fun v => by
        change (s 0).frame q hq₁ ((A₀inv (q.1.rep 1 / q.1.rep 0)).mulVec
          (((t 0).frame (f q.1) (hfc₀ q.1 hq₁)).symm
            ((t 0).frame (f q.1) (hfc₀ q.1 hq₁) v))) = _
        rw [LinearEquiv.symm_apply_apply]
      change ((s 1).frame q hq₂).symm
        (iso₀ q hq₁ ((t 0).frame (f q.1) (hfc₀ q.1 hq₁) (Pi.single j 1))) i = _
      have hmv : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ), M.mulVec (Pi.single j 1) = fun k => M k j :=
        fun M => by ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hstep, hmv]
      have lhs_eq : ((s 1).frame q hq₂).symm ((s 0).frame q hq₁
          (fun k => A₀inv (q.1.rep 1 / q.1.rep 0) k j)) i =
          A₀inv (q.1.rep 1 / q.1.rep 0) i j * q.1.rep 0 ^ b i * q.1.rep 1 ^ (-b i) := rfl
      have hps : ∀ (k : Fin 4) (inst : DecidableEq (Fin 4)),
          @Pi.single (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1 k = 1 :=
        fun k inst => @Pi.single_eq_same (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1
      have rhs_eq : ∀ v : Fin 4 → ℂ, ((s 1).frame q hq₂).symm ((s 0).frame q hq₁ v) i =
          v i * q.1.rep 0 ^ b i * q.1.rep 1 ^ (-b i) := fun _ => rfl
      rw [lhs_eq, rhs_eq, hps]; ring
    · have hreg := isRegularAt_mul
        (E.compat (s 1) (splitP1LocalTriv_mem 4 b 1) (s 0) (splitP1LocalTriv_mem 4 b 0)
          i i p ⟨hp₁, hp₂⟩)
        (hA₁inv_reg i j p hp₁)
      refine isRegularAt_congr hreg hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      dsimp only [Pi.mul_apply]
      rw [hdif q hq₁ hq₂, transitionEntry_eq (s 1) (s 0) i i hq₁ hq₂]
      simp only [Fin.isValue]; rw [hiso_eq1 q hq₁]
      have hstep : ∀ v, iso₁ q hq₁ ((t 1).frame (f q.1) (hfc₁ q.1 hq₁) v) =
          (s 1).frame q hq₁ ((A₁inv (q.1.rep 0 / q.1.rep 1)).mulVec v) := fun v => by
        change (s 1).frame q hq₁ ((A₁inv (q.1.rep 0 / q.1.rep 1)).mulVec
          (((t 1).frame (f q.1) (hfc₁ q.1 hq₁)).symm
            ((t 1).frame (f q.1) (hfc₁ q.1 hq₁) v))) = _
        rw [LinearEquiv.symm_apply_apply]
      change ((s 0).frame q hq₂).symm
        (iso₁ q hq₁ ((t 1).frame (f q.1) (hfc₁ q.1 hq₁) (Pi.single j 1))) i = _
      have hmv : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ), M.mulVec (Pi.single j 1) = fun k => M k j :=
        fun M => by ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hstep, hmv]
      have lhs_eq : ((s 0).frame q hq₂).symm ((s 1).frame q hq₁
          (fun k => A₁inv (q.1.rep 0 / q.1.rep 1) k j)) i =
          A₁inv (q.1.rep 0 / q.1.rep 1) i j * q.1.rep 1 ^ b i * q.1.rep 0 ^ (-b i) := rfl
      have hps : ∀ (k : Fin 4) (inst : DecidableEq (Fin 4)),
          @Pi.single (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1 k = 1 :=
        fun k inst => @Pi.single_eq_same (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1
      have rhs_eq : ∀ v : Fin 4 → ℂ, ((s 0).frame q hq₂).symm ((s 1).frame q hq₁ v) i =
          v i * q.1.rep 1 ^ b i * q.1.rep 0 ^ (-b i) := fun _ => rfl
      rw [lhs_eq, rhs_eq, hps]; ring
    · refine isRegularAt_congr (hA₁inv_reg i j p hp₁) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      rw [hdif q hq₁ hq₂]; simp only [Fin.isValue]; rw [hiso_eq1 q hq₁]
      simp [iso₁, matEquiv]
  · -- Inverse matrix regularity on `coordOpen a₁ ∩ coordOpen a₂`
    have hU := @IsOpen.inter _ (projZariski (Fin 2)) _ _ (isOpen_coordOpen a₁) (isOpen_coordOpen a₂)
    have hdif : ∀ (q : (Set.univ : Set (ProjSpace (Fin 2))))
        (hq₁ : q.1 ∈ W₀ a₁) (hq₂ : q.1 ∈ (s a₂).baseOpen),
        (let _ := Classical.propDecidable
         if hy : q.1 ∈ W₀ a₁ ∧ q.1 ∈ (s a₂).baseOpen then
           (((t a₁).frame (f q.1) (hW₀_sub a₁ q hy.1)).symm ((iso q).symm
             ((s a₂).frame q hy.2 (Pi.single j 1)))) i else 0) =
        (((t a₁).frame (f q.1) (hW₀_sub a₁ q hq₁)).symm ((iso q).symm
          ((s a₂).frame q hq₂ (Pi.single j 1)))) i := fun q hq₁ hq₂ => by
      dsimp only; rw [dif_pos (⟨hq₁, hq₂⟩ : q.1 ∈ W₀ a₁ ∧ q.1 ∈ (s a₂).baseOpen), pi_single_dec]
    fin_cases a₁ <;> fin_cases a₂
    · refine isRegularAt_congr (hA₀_reg i j p hp₂) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      rw [hdif q hq₁ hq₂]; simp only [Fin.isValue]; rw [hiso_eq0 q hq₂]
      simp [iso₀, matEquiv]
    · refine isRegularAt_congr (isRegularAt_mul (hA₀_reg i j p hp₁)
        (E.compat (s 1) (splitP1LocalTriv_mem 4 b 1) (s 0) (splitP1LocalTriv_mem 4 b 0)
          j j p ⟨hp₂, hp₁⟩)) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      dsimp only [Pi.mul_apply]
      rw [hdif q hq₁ hq₂, transitionEntry_eq (s 1) (s 0) j j hq₂ hq₁]
      simp only [Fin.isValue]; rw [hiso_eq0 q hq₁]
      have hsc : ((s 0).frame q hq₁).symm ((s 1).frame q hq₂ (Pi.single j 1)) =
          (((s 0).frame q hq₁).symm ((s 1).frame q hq₂ (Pi.single j 1)) j) • Pi.single j 1 := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [s, splitP1LocalTriv, Pi.single_eq_of_ne hk]
      have hstep : ∀ v, ((t 0).frame (f q.1) (hfc₀ q.1 hq₁)).symm ((iso₀ q hq₁).symm v) =
          (A₀ (q.1.rep 1 / q.1.rep 0)).mulVec (((s 0).frame q hq₁).symm v) :=
        fun v => ((t 0).frame (f q.1) (hfc₀ q.1 hq₁)).symm_apply_apply _
      change ((t 0).frame (f q.1) (hfc₀ q.1 hq₁)).symm
        ((iso₀ q hq₁).symm ((s 1).frame q hq₂ (Pi.single j 1))) i = _
      have hmv : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ), M.mulVec (Pi.single j 1) = fun k => M k j :=
        fun M => by ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hps : ∀ (k : Fin 4) (inst : DecidableEq (Fin 4)),
          @Pi.single (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1 k = 1 :=
        fun k inst => @Pi.single_eq_same (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1
      rw [hstep, hsc, Matrix.mulVec_smul, hmv, Pi.smul_apply, smul_eq_mul, mul_comm]
      have htr_eq : ∀ v : Fin 4 → ℂ, ((s 0).frame q hq₁).symm ((s 1).frame q hq₂ v) j =
          v j * q.1.rep 1 ^ b j * q.1.rep 0 ^ (-b j) := fun _ => rfl
      rw [htr_eq, htr_eq, hps, hps]
    · refine isRegularAt_congr (isRegularAt_mul (hA₁_reg i j p hp₁)
        (E.compat (s 0) (splitP1LocalTriv_mem 4 b 0) (s 1) (splitP1LocalTriv_mem 4 b 1)
          j j p ⟨hp₂, hp₁⟩)) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      dsimp only [Pi.mul_apply]
      rw [hdif q hq₁ hq₂, transitionEntry_eq (s 0) (s 1) j j hq₂ hq₁]
      simp only [Fin.isValue]; rw [hiso_eq1 q hq₁]
      have hsc : ((s 1).frame q hq₁).symm ((s 0).frame q hq₂ (Pi.single j 1)) =
          (((s 1).frame q hq₁).symm ((s 0).frame q hq₂ (Pi.single j 1)) j) • Pi.single j 1 := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [s, splitP1LocalTriv, Pi.single_eq_of_ne hk]
      have hstep : ∀ v, ((t 1).frame (f q.1) (hfc₁ q.1 hq₁)).symm ((iso₁ q hq₁).symm v) =
          (A₁ (q.1.rep 0 / q.1.rep 1)).mulVec (((s 1).frame q hq₁).symm v) :=
        fun v => ((t 1).frame (f q.1) (hfc₁ q.1 hq₁)).symm_apply_apply _
      change ((t 1).frame (f q.1) (hfc₁ q.1 hq₁)).symm
        ((iso₁ q hq₁).symm ((s 0).frame q hq₂ (Pi.single j 1))) i = _
      have hmv : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ), M.mulVec (Pi.single j 1) = fun k => M k j :=
        fun M => by ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hps : ∀ (k : Fin 4) (inst : DecidableEq (Fin 4)),
          @Pi.single (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1 k = 1 :=
        fun k inst => @Pi.single_eq_same (Fin 4) (fun _ => ℂ) (fun _ => inferInstance) inst k 1
      rw [hstep, hsc, Matrix.mulVec_smul, hmv, Pi.smul_apply, smul_eq_mul, mul_comm]
      have htr_eq : ∀ v : Fin 4 → ℂ, ((s 1).frame q hq₁).symm ((s 0).frame q hq₂ v) j =
          v j * q.1.rep 0 ^ b j * q.1.rep 1 ^ (-b j) := fun _ => rfl
      rw [htr_eq, htr_eq, hps, hps]
    · refine isRegularAt_congr (hA₁_reg i j p hp₂) hU ⟨hp₁, hp₂⟩ fun q ⟨hq₁, hq₂⟩ => ?_
      rw [hdif q hq₁ hq₂]; simp only [Fin.isValue]; rw [hiso_eq1 q hq₂]
      simp [iso₁, matEquiv]

/-! ### Model non-free curve `f([s:t]) = ([s:t:0], [1:0:0:0])` (`O(2)+O(1)+O(0)+O(-1)`) -/

noncomputable def modelLineCurve (y : Fin 4 → ℂ) (hy : y ≠ 0) (hy1 : y 1 = 0) (hy2 : y 2 = 0)
    (p : ProjSpace (Fin 2)) : varX :=
  segrePt (x := ![p.rep 0, p.rep 1, 0]) (y := y)
    (fun h => p.rep_nonzero (by
      ext a; fin_cases a
      · exact congrFun h 0
      · exact congrFun h 1))
    hy (by simp [IsIncidence, hy1, hy2])

lemma modelLineCurve_isRegular (y : Fin 4 → ℂ) (hy : y ≠ 0) (hy1 : y 1 = 0) (hy2 : y 2 = 0) :
    IsRegularMap (Set.univ : Set (ProjSpace (Fin 2))) varX
      (fun p => modelLineCurve y hy hy1 hy2 p.1) := by
  let xG : Fin 3 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
  refine isRegularMap_of_global 1
    (fun m => MvPolynomial.C (y (segreEquiv.symm m).2) * xG (segreEquiv.symm m).1)
    (fun m => by
      obtain ⟨r, _, rfl⟩ := sIdx_surj m; simp only [symm_sIdx]
      fin_cases r
      · exact (MvPolynomial.isHomogeneous_X ℂ 0).C_mul _
      · exact (MvPolynomial.isHomogeneous_X ℂ 1).C_mul _
      · simpa [xG] using (MvPolynomial.isHomogeneous_zero (Fin 2) ℂ 1))
    fun p => ?_
  have heq : (fun m => MvPolynomial.eval p.1.rep
      (MvPolynomial.C (y (segreEquiv.symm m).2) * xG (segreEquiv.symm m).1)) =
      segreVec ![p.1.rep 0, p.1.rep 1, 0] y := by
    ext m; obtain ⟨r, _, rfl⟩ := sIdx_surj m
    fin_cases r <;> simp [symm_sIdx, xG, segreVec, mul_comm]
  have hpx : (![p.1.rep 0, p.1.rep 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h =>
    p.1.rep_nonzero (by ext a; fin_cases a; exact congrFun h 0; exact congrFun h 1)
  exact ⟨by rw [heq]; exact segreVec_ne_zero hpx hy, by
    change (segrePt _ hy _).1 = _; dsimp only [segrePt]; congr 1; exact heq.symm⟩

noncomputable def modelNF : ProjSpace (Fin 2) → varX :=
  modelLineCurve ![1, 0, 0, 0] (fun h => one_ne_zero (congrFun h 0)) rfl rfl

lemma modelNF_splitting : HasSplittingType varX 4 varTX modelNF ![2, 1, 0, -1] := by
  let B0 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  let B1 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  let B1inv : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  have hfc₀ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen 0 →
      (modelNF p).1 ∈ coordOpen (chartPivot (0, 0)) := fun p hp => by
    have hp0 : p.rep 0 ≠ 0 := hp
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx 0 0))
      (MvPolynomial.isHomogeneous_X ℂ _) (x := (modelNF p).1) rfl).mpr
      (by simp [segreVec_sIdx, hp0])
    simpa [coordOpen, chartPivot, availY] using h
  have hfc₁ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen 1 →
      (modelNF p).1 ∈ coordOpen (chartPivot (1, 0)) := fun p hp => by
    have hp1 : p.rep 1 ≠ 0 := hp
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx 1 0))
      (MvPolynomial.isHomogeneous_X ℂ _) (x := (modelNF p).1) rfl).mpr
      (by simp [segreVec_sIdx, hp1])
    simpa [coordOpen, chartPivot, availY] using h
  refine mk_hasSplittingType_two_charts modelNF
    (modelLineCurve_isRegular _ _ rfl rfl) (0, 0) (1, 0) hfc₀ hfc₁ ![2, 1, 0, -1]
    (fun _ => B0) (fun _ => B0) (fun _ => B1) (fun _ => B1inv)
    (fun i j p _ => isRegularAt_const _ _ p) (fun i j p _ => isRegularAt_const _ _ p)
    (fun i j p _ => isRegularAt_const _ _ p) (fun i j p _ => isRegularAt_const _ _ p)
    (fun _ => by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [B0, Matrix.mul_apply, Fin.sum_univ_four]))
    (fun _ => by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [B1, B1inv, Matrix.mul_apply, Fin.sum_univ_four]))
    fun p hp₀ hp₁ => ?_
  have hp0 : p.rep 0 ≠ 0 := hp₀; have hp1 : p.rep 1 ≠ 0 := hp₁
  set z := p.rep 1 / p.rep 0
  have hz : z ≠ 0 := div_ne_zero hp1 hp0
  have hw : p.rep 0 / p.rep 1 = z⁻¹ := by simp [z]
  have hcoords : (chart9 (0, 0)).coords (modelNF p) = ![z, 0, 0, 0] := by
    ext t
    change (modelNF p).1.rep (chartIdx (0, 0) t) / (modelNF p).1.rep (sIdx 0 0) = _
    rw [rep_div_eq_of_mk_eq (x := (modelNF p).1) rfl]
    fin_cases t <;>
      (simp [chartIdx, otherX, availY, otherY, segreVec_sIdx, z];
       try exact mul_div_cancel_left₀ c hp0)
  have hT : (Matrix.of fun r q =>
      transitionEntry (chart9 (0, 0)).toLocalTriv (chart9 (1, 0)).toLocalTriv r q (modelNF p)) =
      !![-(z ^ 2)⁻¹, 0, 0, 0; 0, z⁻¹, 0, 0; 0, 0, -z, 0; 0, 0, 0, 1] := by
    ext r q
    rw [Matrix.of_apply, (chart9 (0, 0)).transition_apply (chart9 (1, 0)) r q (hfc₀ p hp₀)
      (hfc₁ p hp₁), hcoords]
    fin_cases r <;> fin_cases q <;>
      (have hcp : ∀ (a : Fin 3) (b : Fin 4),
          (chart9 (0, 0)).poly (sIdx a b) = chartXPoly 0 a * chartYPoly 0 0 b :=
          fun a b => by simp [chart9, chartPoly, symm_sIdx];
       have hpv : (chart9 (0, 0)).poly (chart9 (1, 0)).pivot =
          chartXPoly 0 1 * chartYPoly 0 0 0 := hcp 1 0;
       have hnum : ∀ r₀ : Fin 4, (chart9 (0, 0)).poly ((chart9 (1, 0)).idx r₀) =
          chartXPoly 0 (![0, 2, 1, 1] r₀) * chartYPoly 0 0 (![0, 0, 1, 3] r₀) := by
          intro r₀; fin_cases r₀ <;> exact hcp _ _;
       rw [hpv, hnum];
       simp [ratPDeriv, chartXPoly, chartYPoly, chartYBase, otherX, availY, otherY];
       (try field_simp [hz]); try ring)
  rw [hT, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B0, B1inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]

/-! ### Model free curves `f_c([s:t]) = ([s:t:0], [c:0:0:1])` (`O(2)+O(0)+O(0)+O(0)`) -/

noncomputable def modelFree (c : ℂ) : ProjSpace (Fin 2) → varX :=
  modelLineCurve ![c, 0, 0, 1] (fun h => one_ne_zero (congrFun h 3)) rfl rfl

lemma modelFree_splitting (c : ℂ) :
    HasSplittingType varX 4 varTX (modelFree c) ![2, 0, 0, 0] := by
  let B0 : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun z =>
    !![1, 0, 0, 0; 0, z, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0]
  let B0inv : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun z =>
    !![1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, z]
  let B1 : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun w =>
    !![-1, 0, 0, 0; 0, 1, 0, w; 0, 0, 1, 0; 0, 0, 0, -1]
  have hfc₀ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen 0 →
      (modelFree c p).1 ∈ coordOpen (chartPivot (0, 2)) := fun p hp => by
    have hp0 : p.rep 0 ≠ 0 := hp
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx 0 3))
      (MvPolynomial.isHomogeneous_X ℂ _) (x := (modelFree c p).1) rfl).mpr
      (by simp [segreVec_sIdx, hp0])
    simpa [coordOpen, chartPivot, availY] using h
  have hfc₁ : ∀ p : ProjSpace (Fin 2), p ∈ coordOpen 1 →
      (modelFree c p).1 ∈ coordOpen (chartPivot (1, 2)) := fun p hp => by
    have hp1 : p.rep 1 ≠ 0 := hp
    have h := (eval_rep_ne_zero_iff (P := MvPolynomial.X (sIdx 1 3))
      (MvPolynomial.isHomogeneous_X ℂ _) (x := (modelFree c p).1) rfl).mpr
      (by simp [segreVec_sIdx, hp1])
    simpa [coordOpen, chartPivot, availY] using h
  have hB0_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 0)
      (fun p => B0 (p.1.rep 1 / p.1.rep 0) i j) := fun i j p hp => by
    fin_cases i <;> fin_cases j <;>
      dsimp [B0] <;>
      first | exact isRegularAt_const _ _ p | exact isRegularAt_coord_div 1 0 hp
  have hB0inv_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 0)
      (fun p => B0inv (p.1.rep 1 / p.1.rep 0) i j) := fun i j p hp => by
    fin_cases i <;> fin_cases j <;>
      dsimp [B0inv] <;>
      first | exact isRegularAt_const _ _ p | exact isRegularAt_coord_div 1 0 hp
  have hB1_reg : ∀ i j, IsRegularOn (Set.univ : Set (ProjSpace (Fin 2))) (coordOpen 1)
      (fun p => B1 (p.1.rep 0 / p.1.rep 1) i j) := fun i j p hp => by
    fin_cases i <;> fin_cases j <;>
      dsimp [B1] <;>
      first | exact isRegularAt_const _ _ p | exact isRegularAt_coord_div 0 1 hp
  refine mk_hasSplittingType_two_charts (modelFree c)
    (modelLineCurve_isRegular _ _ rfl rfl) (0, 2) (1, 2) hfc₀ hfc₁ ![2, 0, 0, 0]
    B0 B0inv B1 B1 hB0_reg hB0inv_reg hB1_reg hB1_reg
    (fun z => by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [B0, B0inv, Matrix.mul_apply, Fin.sum_univ_four]))
    (fun w => by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [B1, Matrix.mul_apply, Fin.sum_univ_four]))
    fun p hp₀ hp₁ => ?_
  have hp0 : p.rep 0 ≠ 0 := hp₀; have hp1 : p.rep 1 ≠ 0 := hp₁
  set z := p.rep 1 / p.rep 0
  have hz : z ≠ 0 := div_ne_zero hp1 hp0
  have hw : p.rep 0 / p.rep 1 = z⁻¹ := by simp [z]
  have hcoords : (chart9 (0, 2)).coords (modelFree c p) = ![z, 0, c, 0] := by
    ext t
    change (modelFree c p).1.rep (chartIdx (0, 2) t) / (modelFree c p).1.rep (sIdx 0 3) = _
    rw [rep_div_eq_of_mk_eq (x := (modelFree c p).1) rfl]
    fin_cases t <;>
      (simp [chartIdx, otherX, availY, otherY, segreVec_sIdx, z];
       try exact mul_div_cancel_left₀ c hp0)
  have hT : (Matrix.of fun r q =>
      transitionEntry (chart9 (0, 2)).toLocalTriv (chart9 (1, 2)).toLocalTriv r q
        (modelFree c p)) =
      !![-(z ^ 2)⁻¹, 0, 0, 0; 0, z⁻¹, 0, 0; 0, 0, 1, 0; 0, -1, 0, -z] := by
    ext r q
    rw [Matrix.of_apply, (chart9 (0, 2)).transition_apply (chart9 (1, 2)) r q (hfc₀ p hp₀)
      (hfc₁ p hp₁), hcoords]
    fin_cases r <;> fin_cases q <;>
      (have hcp : ∀ (a : Fin 3) (b : Fin 4),
          (chart9 (0, 2)).poly (sIdx a b) = chartXPoly 0 a * chartYPoly 0 2 b :=
          fun a b => by simp [chart9, chartPoly, symm_sIdx];
       have hpv : (chart9 (0, 2)).poly (chart9 (1, 2)).pivot =
          chartXPoly 0 1 * chartYPoly 0 2 3 := hcp 1 3;
       have hnum : ∀ r₀ : Fin 4, (chart9 (0, 2)).poly ((chart9 (1, 2)).idx r₀) =
          chartXPoly 0 (![0, 2, 1, 1] r₀) * chartYPoly 0 2 (![3, 3, 0, 1] r₀) := by
          intro r₀; fin_cases r₀ <;> exact hcp _ _;
       rw [hpv, hnum];
       simp [ratPDeriv, chartXPoly, chartYPoly, chartYBase, otherX, availY, otherY];
       (try exact Or.inl (by ring)); (try field_simp [hz]); try ring)
  rw [hT, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [B0, B1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal];
     try (field_simp [hz]; try ring))

/-! ### Splitting dichotomy for all bidegree-`(1, 0)` rational curves in `varX` -/

noncomputable def cross3 (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cross3_ne_zero_iff (u v : Fin 3 → ℂ) :
    cross3 u v ≠ 0 ↔ ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  constructor
  · intro hcr a b hab
    have h0 : a * u 0 + b * v 0 = 0 := by simpa using congrFun hab 0
    have h1 : a * u 1 + b * v 1 = 0 := by simpa using congrFun hab 1
    have h2 : a * u 2 + b * v 2 = 0 := by simpa using congrFun hab 2
    have ⟨i, hi⟩ : ∃ i, cross3 u v i ≠ 0 := by
      by_contra h; push Not at h; exact hcr (funext h)
    fin_cases i
    · have hi' : u 1 * v 2 - u 2 * v 1 ≠ 0 := hi
      exact ⟨mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination v 2 * h1 - v 1 * h2),
             mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination u 1 * h2 - u 2 * h1)⟩
    · have hi' : u 2 * v 0 - u 0 * v 2 ≠ 0 := hi
      exact ⟨mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination v 0 * h2 - v 2 * h0),
             mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination u 2 * h0 - u 0 * h2)⟩
    · have hi' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hi
      exact ⟨mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination v 1 * h0 - v 0 * h1),
             mul_right_cancel₀ hi' (by rw [zero_mul]; linear_combination u 0 * h1 - u 1 * h0)⟩
  · intro hlin hcr
    have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun hcr 0
    have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun hcr 1
    have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun hcr 2
    have hu : u ≠ 0 := fun hu => one_ne_zero (hlin 1 0 (by simp [hu])).1
    have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    fin_cases i
    · refine hi (hlin (-v 0) (u 0) ?_).2
      ext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      fin_cases r
      · change -v 0 * u 0 + u 0 * v 0 = 0; ring
      · change -v 0 * u 1 + u 0 * v 1 = 0; linear_combination hc2
      · change -v 0 * u 2 + u 0 * v 2 = 0; linear_combination -hc1
    · refine hi (hlin (-v 1) (u 1) ?_).2
      ext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      fin_cases r
      · change -v 1 * u 0 + u 1 * v 0 = 0; linear_combination -hc2
      · change -v 1 * u 1 + u 1 * v 1 = 0; ring
      · change -v 1 * u 2 + u 1 * v 2 = 0; linear_combination hc0
    · refine hi (hlin (-v 2) (u 2) ?_).2
      ext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      fin_cases r
      · change -v 2 * u 0 + u 2 * v 0 = 0; linear_combination hc1
      · change -v 2 * u 1 + u 2 * v 1 = 0; linear_combination -hc0
      · change -v 2 * u 2 + u 2 * v 2 = 0; ring

lemma cols_matrix_det (u v w : Fin 3 → ℂ) :
    (Matrix.of fun i j : Fin 3 => ![u, v, w] j i).det = dotProduct (cross3 u v) w := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, dotProduct, Fin.sum_univ_three, cross3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma bideg10_curve_dichotomy (u v : Fin 3 → ℂ) (y : Fin 4 → ℂ)
    (hcr : cross3 u v ≠ 0) (hy : y ≠ 0)
    (hu_inc : IsIncidence u y) (hv_inc : IsIncidence v y)
    (f : ProjSpace (Fin 2) → varX)
    (hf : ∀ p : ProjSpace (Fin 2),
      ∃ hlin : p.rep 0 • u + p.rep 1 • v ≠ 0,
        (f p).1 = Projectivization.mk ℂ (segreVec (p.rep 0 • u + p.rep 1 • v) y)
          (segreVec_ne_zero hlin hy)) :
    (yTail y = 0 ∧ HasMinusOneSplitting varX 4 varTX f ∧ ¬ IsFreeRationalCurve varX 4 varTX f) ∨
    (yTail y ≠ 0 ∧ IsFreeRationalCurve varX 4 varTX f) := by
  have make_g : ∀ (w : Fin 3 → ℂ), dotProduct (cross3 u v) w ≠ 0 →
      ∃ g ginv : Matrix (Fin 3) (Fin 3) ℂ,
        ginv * g = 1 ∧ g * ginv = 1 ∧
        (∀ i, g i 0 = u i ∧ g i 1 = v i ∧ g i 2 = w i) := by
    intro w hdw
    let g : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => ![u, v, w] j i
    have hdet : g.det ≠ 0 := (cols_matrix_det u v w).trans_ne hdw
    let ginv : Matrix (Fin 3) (Fin 3) ℂ := (g.det)⁻¹ • g.adjugate
    exact ⟨g, ginv, by simp [ginv, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet],
      by simp [ginv, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet],
      fun i => ⟨rfl, rfl, rfl⟩⟩
  by_cases hyt : yTail y = 0
  · left
    -- Choose w = cross3 u v (complex conjugate so dotProduct ≠ 0.)
    let w : Fin 3 → ℂ := fun i => starRingEnd ℂ (cross3 u v i)
    have hdw : dotProduct (cross3 u v) w ≠ 0 := by
      have ⟨i₀, hi₀⟩ : ∃ i₀, cross3 u v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hcr (funext h)
      have hpos : 0 < ∑ i : Fin 3, Complex.normSq (cross3 u v i) :=
        Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
      intro h0
      have hre : (dotProduct (cross3 u v) w).re = ∑ i : Fin 3, Complex.normSq (cross3 u v i) := by
        simp [dotProduct, w, Complex.mul_conj, Complex.normSq_apply]
      rw [h0, Complex.zero_re] at hre
      exact hpos.ne hre
    obtain ⟨g, ginv, h1, h2, hcols⟩ := make_g w hdw
    have hh1 : g.transpose * ginv.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    let aut := actVarX (g := g) (ginv := ginv) (h := ginv.transpose) (hinv := g.transpose)
      h1 hh1 hh1
    let autInv := actVarX (g := ginv) (ginv := g) (h := g.transpose) (hinv := ginv.transpose)
      h2 (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
    have hy0 : y 0 ≠ 0 := fun hy0 => hy (by
      ext a; fin_cases a
      · exact hy0
      · exact congrFun hyt 0
      · exact congrFun hyt 1
      · exact congrFun hyt 2)
    have hfeq : f = aut ∘ modelNF := by
      ext p
      obtain ⟨hlin, hfp⟩ := hf p
      change (f p).1 = (aut (modelNF p)).1
      rw [hfp]; dsimp only [aut, modelNF, modelLineCurve]
      symm
      refine (congrArg Subtype.val (actVarX_segre h1 hh1 hh1 _ _ _)).trans ?_
      symm
      change _ = Projectivization.mk ℂ _ _
      refine mk_eq_mk_of_smul hy0 fun m => ?_
      have hgx : g.mulVec ![p.rep 0, p.rep 1, 0] = p.rep 0 • u + p.rep 1 • v := by
        ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hcols i).1, (hcols i).2.1,
          mul_comm]
      have hhy : (liftY ginv.transpose).mulVec ![1, 0, 0, 0] = (y 0)⁻¹ • y := by
        have ht : yTail (![1, 0, 0, 0] : Fin 4 → ℂ) = 0 := by ext j; fin_cases j <;> rfl
        ext a; fin_cases a
        · simp [liftY_mulVec_zero, inv_mul_cancel₀ hy0]
        · change (liftY ginv.transpose).mulVec ![1, 0, 0, 0] (0 : Fin 3).succ = (y 0)⁻¹ * y 1
          rw [liftY_mulVec_succ, ht, Matrix.mulVec_zero, show y 1 = 0 from congrFun hyt 0]; simp
        · change (liftY ginv.transpose).mulVec ![1, 0, 0, 0] (1 : Fin 3).succ = (y 0)⁻¹ * y 2
          rw [liftY_mulVec_succ, ht, Matrix.mulVec_zero, show y 2 = 0 from congrFun hyt 1]; simp
        · change (liftY ginv.transpose).mulVec ![1, 0, 0, 0] (2 : Fin 3).succ = (y 0)⁻¹ * y 3
          rw [liftY_mulVec_succ, ht, Matrix.mulVec_zero, show y 3 = 0 from congrFun hyt 2]; simp
      simp only [segreVec, hgx, hhy, Pi.smul_apply, smul_eq_mul]
      field_simp [hy0]
    have hsp : HasSplittingType varX 4 varTX f ![2, 1, 0, -1] := by
      rw [hfeq]
      exact hasSplittingType_comp_aut rfl aut autInv
        (actVarX_isRegular _ _ _) (actVarX_isRegular _ _ _)
        (actVarX_left_inv h1 h2) (actVarX_left_inv h2 h1)
        (modelLineCurve_isRegular _ _ rfl rfl) modelNF_splitting
    have hm1 : HasMinusOneSplitting varX 4 varTX f :=
      ⟨![2, 1, 0, -1], 3, rfl,
       fun i hi => by fin_cases i <;> first | exact (hi rfl).elim | norm_num,
        hsp⟩
    have hf_reg : IsRegularMap (Set.univ : Set (ProjSpace (Fin 2))) varX (fun p => f p.1) := by
      exact hfeq ▸
        isRegularMap_comp (modelLineCurve_isRegular _ _ rfl rfl) (actVarX_isRegular _ _ _)
    exact ⟨hyt, hm1, not_free_of_hasMinusOneSplitting hf_reg hm1⟩
  · right
    -- `yTail y ≠ 0` is orthogonal to `u` and `v`, hence a nonzero scalar multiple of `cross3 u v`.
    have ⟨i₀, hi₀⟩ : ∃ i₀, yTail y i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hyt (funext h)
    let w : Fin 3 → ℂ := Pi.single i₀ (yTail y i₀)⁻¹
    have hyw : dotProduct (yTail y) w = 1 := by
      simp only [dotProduct, w]
      rw [Fintype.sum_eq_single i₀ fun j hj => by simp [Pi.single_eq_of_ne hj]]
      simp [mul_inv_cancel₀ hi₀]
    have hdw : dotProduct (cross3 u v) w ≠ 0 := by
      intro h0
      -- `yTail y` is proportional to `cross3 u v` since both are orthogonal to indep `u, v`
      have hdet0 : (Matrix.of fun i j : Fin 3 => ![u, v, w] j i).det = 0 :=
        (cols_matrix_det u v w).trans h0
      have hgT : (Matrix.of fun j i : Fin 3 => ![u, v, w] j i).mulVec (yTail y) = ![0, 0, 1] := by
        ext j; fin_cases j
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, yTail, IsIncidence, add_assoc]
            using hu_inc
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, yTail, IsIncidence, add_assoc]
            using hv_inc
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hyw
      -- Wait: `gᵀ * yTail y = e_2` and `det(gᵀ) = 0` contradicts `adjugate(gᵀ) * e_2`? No: use
      -- linear dependence of columns `(u, v, w)`. If `det = 0`, `∃ c ≠ 0, g * c = 0`, then
      -- `0 = (yTail y) · (g * c) = c 2`, hence `c 0 • u + c 1 • v = 0` and `c = 0`.
      obtain ⟨c, hcne, hgc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hc2 : c 2 = 0 := by
        have h1 :
            dotProduct (yTail y) ((Matrix.of fun i j : Fin 3 => ![u, v, w] j i).mulVec c) = 0 :=
          by rw [hgc, dotProduct_zero]
        rw [Matrix.dotProduct_mulVec] at h1
        have hvm : Matrix.vecMul (yTail y) (Matrix.of fun i j : Fin 3 => ![u, v, w] j i) =
            ![0, 0, 1] := by
          rw [← Matrix.mulVec_transpose]; exact hgT
        rw [hvm] at h1
        simpa [dotProduct, Fin.sum_univ_three] using h1
      have huv : c 0 • u + c 1 • v = 0 := by
        ext i
        have := congrFun hgc i
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc2, mul_comm] using this
      obtain ⟨hc0, hc1⟩ := (cross3_ne_zero_iff u v).mp hcr (c 0) (c 1) huv
      exact hcne (by ext j; fin_cases j <;> assumption)
    obtain ⟨g, ginv, h1, h2, hcols⟩ := make_g w hdw
    have hh1 : g.transpose * ginv.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    let aut := actVarX (g := g) (ginv := ginv) (h := ginv.transpose) (hinv := g.transpose)
      h1 hh1 hh1
    let autInv := actVarX (g := ginv) (ginv := g) (h := g.transpose) (hinv := ginv.transpose)
      h2 (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
      (by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one])
    have hgTy : g.transpose.mulVec (yTail y) = ![0, 0, 1] := by
      ext j; fin_cases j
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hcols _).1, yTail, IsIncidence,
          add_assoc] using hu_inc
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hcols _).2.1, yTail, IsIncidence,
          add_assoc] using hv_inc
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hcols _).2.2, mul_comm] using hyw
    have hginv_e2 : ginv.transpose.mulVec ![0, 0, 1] = yTail y := by
      rw [← hgTy, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hfeq : f = aut ∘ modelFree (y 0) := by
      ext p
      obtain ⟨hlin, hfp⟩ := hf p
      change (f p).1 = (aut (modelFree (y 0) p)).1
      rw [hfp]; dsimp only [aut, modelFree, modelLineCurve]
      symm
      refine (congrArg Subtype.val (actVarX_segre h1 hh1 hh1 _ _ _)).trans ?_
      symm
      change _ = Projectivization.mk ℂ _ _
      congr 1
      have hgx : g.mulVec ![p.rep 0, p.rep 1, 0] = p.rep 0 • u + p.rep 1 • v := by
        ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, (hcols i).1, (hcols i).2.1,
          mul_comm]
      have hhy : (liftY ginv.transpose).mulVec ![y 0, 0, 0, 1] = y := by
        have ht : yTail (![y 0, 0, 0, 1] : Fin 4 → ℂ) = ![0, 0, 1] := by
          ext j; fin_cases j <;> rfl
        ext a; fin_cases a
        · simp [liftY_mulVec_zero]
        · change (liftY ginv.transpose).mulVec ![y 0, 0, 0, 1] (0 : Fin 3).succ = y 1
          rw [liftY_mulVec_succ, ht]; exact congrFun hginv_e2 0
        · change (liftY ginv.transpose).mulVec ![y 0, 0, 0, 1] (1 : Fin 3).succ = y 2
          rw [liftY_mulVec_succ, ht]; exact congrFun hginv_e2 1
        · change (liftY ginv.transpose).mulVec ![y 0, 0, 0, 1] (2 : Fin 3).succ = y 3
          rw [liftY_mulVec_succ, ht]; exact congrFun hginv_e2 2
      simp only [hgx, hhy]
    have hsp : HasSplittingType varX 4 varTX f ![2, 0, 0, 0] := by
      rw [hfeq]
      exact hasSplittingType_comp_aut rfl aut autInv
        (actVarX_isRegular _ _ _) (actVarX_isRegular _ _ _)
        (actVarX_left_inv h1 h2) (actVarX_left_inv h2 h1)
        (modelLineCurve_isRegular _ _ rfl rfl) (modelFree_splitting (y 0))
    exact ⟨hyt, ![2, 0, 0, 0], fun i => by fin_cases i <;> norm_num, hsp⟩

end BundleSplittings

/-! ## Section 6. `Mor^1(P^1, X)`, the non-free locus `V`, `im(F)`, and main disproof -/

section MorAndDisproof

lemma evalBinForm_deg1 {n : ℕ} (c : Fin (n + 1) × Fin 2 → ℂ) (v : Fin 2 → ℂ)
    (j : Fin (n + 1)) :
    evalBinForm (d := 1) c v j = c (j, 1) * v 0 + c (j, 0) * v 1 := by
  simp [evalBinForm, Fin.sum_univ_two]; ring

/-- A point of `Mor^1(P^1, varX)` has bidegree `(1, 0)` if its rows are proportional in `s, t`. -/
def Y10Set : Set (MorDeg varX 1) :=
  {f | ∀ (i i' : Fin 3) (a b : Fin 4),
    f.1.rep (sIdx i a, 1) * f.1.rep (sIdx i' b, 0) =
      f.1.rep (sIdx i b, 1) * f.1.rep (sIdx i' a, 0)}

/-- A point of `Mor^1(P^1, varX)` has bidegree `(0, 1)` if its columns are proportional. -/
def Y01Set : Set (MorDeg varX 1) :=
  {f | ∀ (i i' : Fin 3) (a b : Fin 4),
    f.1.rep (sIdx i a, 1) * f.1.rep (sIdx i' b, 0) =
      f.1.rep (sIdx i' a, 1) * f.1.rep (sIdx i b, 0)}

lemma Y10Set_isClosed :
    @IsClosed (MorDeg varX 1) (subspaceZariski (MorDeg varX 1)) Y10Set := by
  let _ : TopologicalSpace (ProjSpace (Fin 12 × Fin 2)) := projZariski (Fin 12 × Fin 2)
  let _ : TopologicalSpace (MorDeg varX 1) := subspaceZariski (MorDeg varX 1)
  let S : Set (MvPolynomial (Fin 12 × Fin 2) ℂ) :=
    {P | ∃ (i i' : Fin 3) (a b : Fin 4),
      P = MvPolynomial.X (sIdx i a, 1) * MvPolynomial.X (sIdx i' b, 0) -
          MvPolynomial.X (sIdx i b, 1) * MvPolynomial.X (sIdx i' a, 0)}
  have hcl : IsClosed (projZeroLocus S) := isClosed_projZeroLocus S fun P ⟨_, _, _, _, hP⟩ =>
    ⟨2, hP ▸ (((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)))⟩
  have heq : Y10Set = Subtype.val ⁻¹' projZeroLocus S := by
    ext f; simp only [Y10Set, Set.mem_preimage, projZeroLocus]
    constructor
    · rintro hf P ⟨i, i', a, b, rfl⟩
      simp [hf i i' a b]
    · intro hf i i' a b
      exact sub_eq_zero.mp (by simpa using hf _ ⟨i, i', a, b, rfl⟩)
  rw [heq]; exact hcl.preimage continuous_subtype_val

lemma Y01Set_isClosed :
    @IsClosed (MorDeg varX 1) (subspaceZariski (MorDeg varX 1)) Y01Set := by
  let _ : TopologicalSpace (ProjSpace (Fin 12 × Fin 2)) := projZariski (Fin 12 × Fin 2)
  let _ : TopologicalSpace (MorDeg varX 1) := subspaceZariski (MorDeg varX 1)
  let S : Set (MvPolynomial (Fin 12 × Fin 2) ℂ) :=
    {P | ∃ (i i' : Fin 3) (a b : Fin 4),
      P = MvPolynomial.X (sIdx i a, 1) * MvPolynomial.X (sIdx i' b, 0) -
          MvPolynomial.X (sIdx i' a, 1) * MvPolynomial.X (sIdx i b, 0)}
  have hcl : IsClosed (projZeroLocus S) := isClosed_projZeroLocus S fun P ⟨_, _, _, _, hP⟩ =>
    ⟨2, hP ▸ (((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)))⟩
  have heq : Y01Set = Subtype.val ⁻¹' projZeroLocus S := by
    ext f; simp only [Y01Set, Set.mem_preimage, projZeroLocus]
    constructor
    · rintro hf P ⟨i, i', a, b, rfl⟩
      simp [hf i i' a b]
    · intro hf i i' a b
      exact sub_eq_zero.mp (by simpa using hf _ ⟨i, i', a, b, rfl⟩)
  rw [heq]; exact hcl.preimage continuous_subtype_val

lemma morDeg1_pointwise (f : MorDeg varX 1) {s t : ℂ} (hst : ![s, t] ≠ 0) :
    evalBinForm (d := 1) f.1.rep ![s, t] ≠ 0 ∧
    (∀ i i' a b,
      (f.1.rep (sIdx i a, 1) * s + f.1.rep (sIdx i a, 0) * t) *
        (f.1.rep (sIdx i' b, 1) * s + f.1.rep (sIdx i' b, 0) * t) =
      (f.1.rep (sIdx i b, 1) * s + f.1.rep (sIdx i b, 0) * t) *
        (f.1.rep (sIdx i' a, 1) * s + f.1.rep (sIdx i' a, 0) * t)) ∧
    ((f.1.rep (sIdx 0 1, 1) * s + f.1.rep (sIdx 0 1, 0) * t) +
      (f.1.rep (sIdx 1 2, 1) * s + f.1.rep (sIdx 1 2, 0) * t) +
      (f.1.rep (sIdx 2 3, 1) * s + f.1.rep (sIdx 2 3, 0) * t) = 0) := by
  let p : ProjSpace (Fin 2) := Projectivization.mk ℂ ![s, t] hst
  obtain ⟨hp_ne, hp_mem⟩ := f.2 p
  obtain ⟨u, hu⟩ := rep_eq_smul_of_mk_eq (x := p) rfl
  have hev : evalBinForm (d := 1) f.1.rep p.rep =
      (u : ℂ) • evalBinForm (d := 1) f.1.rep ![s, t] := by
    ext m; simp only [evalBinForm_deg1, hu, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hne : evalBinForm (d := 1) f.1.rep ![s, t] ≠ 0 := fun h0 =>
    hp_ne (by rw [hev, h0, smul_zero])
  refine ⟨hne, fun i i' a b => ?_, ?_⟩
  ·
    have h :=
      (eval_rep_eq_zero_iff (minorPoly_homog i i' a b) (v := evalBinForm f.1.rep p.rep) rfl).mp
      (hp_mem (minorPoly i i' a b) (Or.inr ⟨i, i', a, b, rfl⟩))
    simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X, hev, Pi.smul_apply,
      smul_eq_mul, evalBinForm_deg1, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact mul_left_cancel₀ (mul_ne_zero u.ne_zero u.ne_zero) (by
      linear_combination sub_eq_zero.mp h)
  · have h := (eval_rep_eq_zero_iff incPoly_homog (v := evalBinForm f.1.rep p.rep) rfl).mp
      (hp_mem incPoly (Or.inl rfl))
    simp only [incPoly, map_add, MvPolynomial.eval_X, hev, Pi.smul_apply, smul_eq_mul,
      evalBinForm_deg1, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact mul_left_cancel₀ u.ne_zero (by rw [mul_zero]; linear_combination h)

/-- Classification of rank-1 linear pencils: `MorDeg varX 1 = Y10Set ∪ Y01Set` and disjoint! -/
lemma morDeg1_dichotomy (f : MorDeg varX 1) :
    (f ∈ Y10Set ∧ ∃ (u v : Fin 3 → ℂ) (y : Fin 4 → ℂ),
      cross3 u v ≠ 0 ∧ y ≠ 0 ∧ IsIncidence u y ∧ IsIncidence v y ∧
      (∀ i a, f.1.rep (sIdx i a, 1) = u i * y a ∧ f.1.rep (sIdx i a, 0) = v i * y a)) ∨
    (f ∈ Y01Set ∧ f ∉ Y10Set) := by
  let A (i : Fin 3) (a : Fin 4) : ℂ := f.1.rep (sIdx i a, 1)
  let B (i : Fin 3) (a : Fin 4) : ℂ := f.1.rep (sIdx i a, 0)
  have h10 := morDeg1_pointwise f (s := 1) (t := 0) (fun h => one_ne_zero (congrFun h 0))
  have ⟨m₀, hm₀⟩ : ∃ m₀, evalBinForm (d := 1) f.1.rep ![1, 0] m₀ ≠ 0 := by
    by_contra h; push Not at h; exact h10.1 (funext h)
  let i₀ := (segreEquiv.symm m₀).1
  let a₀ := (segreEquiv.symm m₀).2
  have hc₀ : A i₀ a₀ ≠ 0 := by
    have hm : m₀ = sIdx i₀ a₀ := by simp [sIdx, i₀, a₀]
    rw [hm, evalBinForm_deg1] at hm₀; simpa [A] using hm₀
  have hpoly : ∀ (i : Fin 3) (a : Fin 4) (t : ℂ),
      (A i a + B i a * t) * (A i₀ a₀ + B i₀ a₀ * t) =
        (A i a₀ + B i a₀ * t) * (A i₀ a + B i₀ a * t) := fun i a t => by
    have h := (morDeg1_pointwise f (s := 1) (t := t) (fun h => one_ne_zero (congrFun h 0))).2.1
      i i₀ a a₀
    simpa [A, B] using h
  -- Either all rows are proportional (bidegree (1, 0)) or all columns are proportional ((0, 1))
  have hfactor :
      (∃ (u v : Fin 3 → ℂ) (y : Fin 4 → ℂ),
        ∀ i a, A i a = u i * y a ∧ B i a = v i * y a) ∨
      (∃ (x : Fin 3 → ℂ) (y w : Fin 4 → ℂ),
        ∀ i a, A i a = x i * y a ∧ B i a = x i * w a) := by
    by_cases hb₀ : B i₀ a₀ = 0
    · -- Leading t^2 coeff gives B i a₀ * B i₀ a = 0 for all i, a
      have hlead : ∀ i a, B i a₀ * B i₀ a = 0 := fun i a => by
        have hP : (Polynomial.C (A i a) + Polynomial.C (B i a) * Polynomial.X) *
            Polynomial.C (A i₀ a₀) =
            (Polynomial.C (A i a₀) + Polynomial.C (B i a₀) * Polynomial.X) *
            (Polynomial.C (A i₀ a) + Polynomial.C (B i₀ a) * Polynomial.X) :=
          Polynomial.funext fun t => by simpa [hb₀] using hpoly i a t
        have hc2 := congrArg (fun q => Polynomial.coeff q 2) hP
        have hl : Polynomial.coeff ((Polynomial.C (A i a) + Polynomial.C (B i a) * Polynomial.X) *
            Polynomial.C (A i₀ a₀)) 2 = 0 := by
          have hex : (Polynomial.C (A i a) + Polynomial.C (B i a) * Polynomial.X) *
              Polynomial.C (A i₀ a₀) = Polynomial.C (A i a * A i₀ a₀) +
              Polynomial.C (B i a * A i₀ a₀) * Polynomial.X := by simp only [map_mul]; ring
          rw [hex, Polynomial.coeff_add, Polynomial.coeff_C_mul_X]; simp
        have hr : Polynomial.coeff ((Polynomial.C (A i a₀) + Polynomial.C (B i a₀) * Polynomial.X) *
            (Polynomial.C (A i₀ a) + Polynomial.C (B i₀ a) * Polynomial.X)) 2 =
            B i a₀ * B i₀ a := by
          have hexp : (Polynomial.C (A i a₀) + Polynomial.C (B i a₀) * Polynomial.X) *
              (Polynomial.C (A i₀ a) + Polynomial.C (B i₀ a) * Polynomial.X) =
              Polynomial.C (A i a₀ * A i₀ a) +
              (Polynomial.C (A i a₀ * B i₀ a) + Polynomial.C (B i a₀ * A i₀ a)) * Polynomial.X +
              Polynomial.C (B i a₀ * B i₀ a) * Polynomial.X ^ 2 := by
            simp only [map_mul]; ring
          rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; simp
        exact (hr.symm.trans hc2.symm).trans hl
      by_cases hallB : ∀ a, B i₀ a = 0
      · left
        refine ⟨fun i => A i a₀, fun i => B i a₀, fun a => A i₀ a / A i₀ a₀, fun i a => ?_⟩
        have h0 := hpoly i a 0; have h1 := hpoly i a 1
        simp only [hb₀, hallB a, mul_zero, add_zero, mul_one] at h0 h1
        have hA : A i a = A i a₀ * (A i₀ a / A i₀ a₀) := by
          rw [← mul_div_assoc, eq_div_iff hc₀]; exact h0
        have hB : B i a = B i a₀ * (A i₀ a / A i₀ a₀) := by
          rw [← mul_div_assoc, eq_div_iff hc₀]; linear_combination h1 - h0
        exact ⟨hA, hB⟩
      · right; push Not at hallB; obtain ⟨a₁, ha₁⟩ := hallB
        have hallI : ∀ i, B i a₀ = 0 := fun i => (mul_eq_zero.mp (hlead i a₁)).resolve_right ha₁
        refine ⟨fun i => A i a₀ / A i₀ a₀, fun a => A i₀ a, fun a => B i₀ a, fun i a => ?_⟩
        have h0 := hpoly i a 0; have h1 := hpoly i a 1
        simp only [hb₀, hallI i, mul_zero, add_zero, mul_one] at h0 h1
        exact ⟨by rw [div_mul_eq_mul_div, eq_div_iff hc₀]; exact h0,
               by rw [div_mul_eq_mul_div, eq_div_iff hc₀]; linear_combination h1 - h0⟩
    · -- Set t₀ = -A i₀ a₀ / B i₀ a₀: root of A i₀ a₀ + B i₀ a₀ * t
      let t₀ : ℂ := -(A i₀ a₀ / B i₀ a₀)
      have hrt : A i₀ a₀ + B i₀ a₀ * t₀ = 0 := by simp [t₀, mul_div_cancel₀ _ hb₀]
      have hvan : ∀ i a, (A i a₀ + B i a₀ * t₀) * (A i₀ a + B i₀ a * t₀) = 0 := fun i a => by
        have := (hpoly i a t₀).symm; rwa [hrt, mul_zero] at this
      have hlin_cancel : ∀ (c₀ c₁ d₀ d₁ : ℂ),
          (∀ t : ℂ, (c₀ + c₁ * t) * (A i₀ a₀ + B i₀ a₀ * t) =
            (d₀ + d₁ * t) * (A i₀ a₀ + B i₀ a₀ * t)) → c₀ = d₀ ∧ c₁ = d₁ := by
        intro c₀ c₁ d₀ d₁ hall
        have hfac : Polynomial.C (A i₀ a₀) + Polynomial.C (B i₀ a₀) * Polynomial.X ≠ 0 :=
          fun h => hc₀ (by simpa using congrArg (fun q => Polynomial.coeff q 0) h)
        have hP : Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X =
            Polynomial.C d₀ + Polynomial.C d₁ * Polynomial.X :=
          mul_right_cancel₀ hfac (Polynomial.funext fun t => by
            simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_X]
            exact hall t)
        exact ⟨by simpa using congrArg (fun q => Polynomial.coeff q 0) hP,
               by simpa [Polynomial.coeff_X] using congrArg (fun q => Polynomial.coeff q 1) hP⟩
      by_cases hallA : ∀ a, A i₀ a + B i₀ a * t₀ = 0
      · left
        refine ⟨fun i => A i a₀, fun i => B i a₀, fun a => B i₀ a / B i₀ a₀, fun i a => ?_⟩
        have hprop : ∀ t, A i₀ a + B i₀ a * t = (B i₀ a / B i₀ a₀) * (A i₀ a₀ + B i₀ a₀ * t) := by
          intro t
          have ha := hallA a; dsimp only [t₀] at ha
          field_simp [hb₀] at ha ⊢; linear_combination ha
        exact hlin_cancel _ _ _ _ fun t => by
          rw [hpoly i a t, hprop t]; ring
      · right; push Not at hallA; obtain ⟨a₁, ha₁⟩ := hallA
        have hallI : ∀ i, A i a₀ + B i a₀ * t₀ = 0 := fun i =>
          (mul_eq_zero.mp (hvan i a₁)).resolve_right ha₁
        refine ⟨fun i => B i a₀ / B i₀ a₀, fun a => A i₀ a, fun a => B i₀ a, fun i a => ?_⟩
        have hprop : ∀ t, A i a₀ + B i a₀ * t = (B i a₀ / B i₀ a₀) * (A i₀ a₀ + B i₀ a₀ * t) := by
          intro t
          have hi := hallI i; dsimp only [t₀] at hi
          field_simp [hb₀] at hi ⊢; linear_combination hi
        exact hlin_cancel _ _ _ _ fun t => by
          rw [hpoly i a t, hprop t]; ring
  rcases hfactor with ⟨u, v, y, huv⟩ | ⟨x, y, w, hxw⟩
  · left
    have hf10 : f ∈ Y10Set := fun i i' a b => by
      change A i a * B i' b = A i b * B i' a
      rw [(huv i a).1, (huv i' b).2, (huv i b).1, (huv i' a).2]; ring
    have hy : y ≠ 0 := fun hy0 => hc₀ (by rw [(huv i₀ a₀).1, hy0]; simp)
    have hcr : cross3 u v ≠ 0 := by
      rw [cross3_ne_zero_iff]
      intro s t hst
      by_contra hne
      have hst_ne : ![s, t] ≠ 0 := fun h0 => hne ⟨congrFun h0 0, congrFun h0 1⟩
      refine (morDeg1_pointwise f hst_ne).1 ?_
      ext m
      have hm : m = sIdx (segreEquiv.symm m).1 (segreEquiv.symm m).2 := by simp [sIdx]
      rw [hm, evalBinForm_deg1]
      change A _ _ * s + B _ _ * t = 0
      rw [(huv _ _).1, (huv _ _).2]
      have hi : s * u (segreEquiv.symm m).1 + t * v (segreEquiv.symm m).1 = 0 := by
        simpa using congrFun hst (segreEquiv.symm m).1
      linear_combination y (segreEquiv.symm m).2 * hi
    have hu_inc : IsIncidence u y := by
      have h := h10.2.2
      simp only [mul_one, mul_zero, add_zero] at h
      change A 0 1 + A 1 2 + A 2 3 = 0 at h
      rw [(huv 0 1).1, (huv 1 2).1, (huv 2 3).1] at h
      exact h
    have hv_inc : IsIncidence v y := by
      have h := (morDeg1_pointwise f (s := 0) (t := 1) (fun h => one_ne_zero (congrFun h 1))).2.2
      simp only [mul_one, mul_zero, zero_add] at h
      change B 0 1 + B 1 2 + B 2 3 = 0 at h
      rw [(huv 0 1).2, (huv 1 2).2, (huv 2 3).2] at h
      exact h
    exact ⟨hf10, u, v, y, hcr, hy, hu_inc, hv_inc, huv⟩
  · right
    have hf01 : f ∈ Y01Set := fun i i' a b => by
      change A i a * B i' b = A i' a * B i b
      rw [(hxw i a).1, (hxw i' b).2, (hxw i' a).1, (hxw i b).2]; ring
    have hnot10 : f ∉ Y10Set := by
      intro hf10
      have hxi₀ : x i₀ ≠ 0 := left_ne_zero_of_mul ((hxw i₀ a₀).1 ▸ hc₀)
      have hya₀ : y a₀ ≠ 0 := right_ne_zero_of_mul ((hxw i₀ a₀).1 ▸ hc₀)
      have hprop : ∀ b, y a₀ * w b = w a₀ * y b := fun b => by
        have h := hf10 i₀ i₀ a₀ b
        change A i₀ a₀ * B i₀ b = A i₀ b * B i₀ a₀ at h
        rw [(hxw i₀ a₀).1, (hxw i₀ b).2, (hxw i₀ b).1, (hxw i₀ a₀).2] at h
        exact mul_left_cancel₀ (mul_ne_zero hxi₀ hxi₀) (by linear_combination h)
      have hst : ![-w a₀, y a₀] ≠ 0 := fun h => hya₀ (congrFun h 1)
      refine (morDeg1_pointwise f hst).1 ?_
      ext m
      have hm : m = sIdx (segreEquiv.symm m).1 (segreEquiv.symm m).2 := by simp [sIdx]
      rw [hm, evalBinForm_deg1]
      change A _ _ * (-w a₀) + B _ _ * y a₀ = 0
      rw [(hxw _ _).1, (hxw _ _).2]
      linear_combination x (segreEquiv.symm m).1 * hprop (segreEquiv.symm m).2
    exact ⟨hf01, hnot10⟩

/-! ### Constructing and parametrizing `Y10Set` and its non-free locus `V0` -/

noncomputable def mkY10Vec (u v : Fin 3 → ℂ) (y : Fin 4 → ℂ) : Fin 12 × Fin 2 → ℂ := fun p =>
  let i := (segreEquiv.symm p.1).1
  let a := (segreEquiv.symm p.1).2
  (if p.2 = 1 then u i else v i) * y a

lemma mkY10_mem_morDeg {u v : Fin 3 → ℂ} {y : Fin 4 → ℂ}
    (hcr : cross3 u v ≠ 0) (hy : y ≠ 0)
    (hu : IsIncidence u y) (hv : IsIncidence v y) :
    ∃ (hne : mkY10Vec u v y ≠ 0)
      (hmem : Projectivization.mk ℂ (mkY10Vec u v y) hne ∈ MorDeg varX 1),
      (⟨Projectivization.mk ℂ (mkY10Vec u v y) hne, hmem⟩ : MorDeg varX 1) ∈ Y10Set := by
  have hu_ne : u ≠ 0 := fun hu0 => one_ne_zero
    ((cross3_ne_zero_iff u v).mp hcr 1 0 (by simp [hu0])).1
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
  have ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
  have hne : mkY10Vec u v y ≠ 0 := fun h0 =>
    mul_ne_zero hi ha (by simpa [mkY10Vec, sIdx] using congrFun h0 (sIdx i a, 1))
  have hmem : Projectivization.mk ℂ (mkY10Vec u v y) hne ∈ MorDeg varX 1 := by
    intro p
    have hlin : p.rep 0 • u + p.rep 1 • v ≠ 0 := fun h0 =>
      p.rep_nonzero (by
        have ⟨h0', h1'⟩ := (cross3_ne_zero_iff u v).mp hcr (p.rep 0) (p.rep 1) h0
        ext b; fin_cases b <;> assumption)
    obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq (v := mkY10Vec u v y) (hv := hne) rfl
    have hev : evalBinForm (d := 1) (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep p.rep =
        (c : ℂ) • segreVec (p.rep 0 • u + p.rep 1 • v) y := by
      ext m; simp only [evalBinForm_deg1, hc, Pi.smul_apply, smul_eq_mul, mkY10Vec,
        segreVec, Pi.add_apply]; norm_num; ring
    have hne_ev :
        evalBinForm (d := 1) (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep p.rep ≠ 0 := by
      rw [hev]; intro h0
      exact segreVec_ne_zero hlin hy <| funext fun m =>
        (mul_eq_zero.mp (congrFun h0 m)).resolve_left c.ne_zero
    refine ⟨hne_ev, ?_⟩
    have hmk : Projectivization.mk ℂ _ hne_ev =
        Projectivization.mk ℂ (segreVec (p.rep 0 • u + p.rep 1 • v) y)
          (segreVec_ne_zero hlin hy) :=
      mk_eq_mk_of_smul c.ne_zero fun m => congrFun hev m
    rw [hmk]
    exact mk_segreVec_mem_varX hlin hy (by
      unfold IsIncidence at hu hv ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination p.rep 0 * hu + p.rep 1 * hv)
  refine ⟨hne, hmem, fun i₁ i₂ a₁ a₂ => ?_⟩
  obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq (v := mkY10Vec u v y) (hv := hne) rfl
  change (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep (sIdx i₁ a₁, 1) *
      (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep (sIdx i₂ a₂, 0) =
    (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep (sIdx i₁ a₂, 1) *
      (Projectivization.mk ℂ (mkY10Vec u v y) hne).rep (sIdx i₂ a₁, 0)
  simp only [hc, Pi.smul_apply, smul_eq_mul, mkY10Vec, symm_sIdx]
  norm_num; ring

lemma Y10Set_isIrreducible :
    @IsIrreducible (MorDeg varX 1) (subspaceZariski (MorDeg varX 1)) Y10Set := by
  -- Surjective polynomial map from open `U8 ⊆ C^8` (`(u_0..u_2, v_0..v_2, λ, μ)`) onto `Y10Set`.
  let uP : Fin 3 → MvPolynomial (Fin 8) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  let vP : Fin 3 → MvPolynomial (Fin 8) ℂ := ![MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5]
  let crP : Fin 3 → MvPolynomial (Fin 8) ℂ :=
    ![uP 1 * vP 2 - uP 2 * vP 1, uP 2 * vP 0 - uP 0 * vP 2, uP 0 * vP 1 - uP 1 * vP 0]
  let yP : Fin 4 → MvPolynomial (Fin 8) ℂ :=
    ![MvPolynomial.X 6, MvPolynomial.X 7 * crP 0, MvPolynomial.X 7 * crP 1,
      MvPolynomial.X 7 * crP 2]
  let G : Fin 12 × Fin 2 → MvPolynomial (Fin 8) ℂ := fun p =>
    (if p.2 = 1 then uP (segreEquiv.symm p.1).1 else vP (segreEquiv.symm p.1).1) *
      yP (segreEquiv.symm p.1).2
  let U8 : Set (Fin 8 → ℂ) :=
    (affBasicOpen (crP 0) ∪ (affBasicOpen (crP 1) ∪ affBasicOpen (crP 2))) ∩
      (affBasicOpen (MvPolynomial.X 6) ∪ affBasicOpen (MvPolynomial.X 7))
  let _ : TopologicalSpace (Fin 8 → ℂ) := affZariski 8
  have hU8_open : IsOpen U8 :=
    ((isOpen_affBasicOpen _).union ((isOpen_affBasicOpen _).union (isOpen_affBasicOpen _))).inter
      ((isOpen_affBasicOpen _).union (isOpen_affBasicOpen _))
  let w₀ : Fin 8 → ℂ := ![1, 0, 0, 0, 1, 0, 1, 0]
  have hw₀ : w₀ ∈ U8 := ⟨Or.inr (Or.inr (by simp [affBasicOpen, crP, uP, vP, w₀])),
    Or.inl (by simp [affBasicOpen, w₀])⟩
  have hU8_irr : IsIrreducible U8 := isIrreducible_aff_open hU8_open ⟨w₀, hw₀⟩
  have hU8_data : ∀ w : U8,
      let u : Fin 3 → ℂ := ![w.1 0, w.1 1, w.1 2]
      let v : Fin 3 → ℂ := ![w.1 3, w.1 4, w.1 5]
      let y : Fin 4 → ℂ := ![w.1 6, w.1 7 * cross3 u v 0, w.1 7 * cross3 u v 1,
        w.1 7 * cross3 u v 2]
      cross3 u v ≠ 0 ∧ y ≠ 0 ∧ IsIncidence u y ∧ IsIncidence v y ∧
      (fun p => MvPolynomial.eval w.1 (G p)) = mkY10Vec u v y := by
    intro w
    set u : Fin 3 → ℂ := ![w.1 0, w.1 1, w.1 2]
    set v : Fin 3 → ℂ := ![w.1 3, w.1 4, w.1 5]
    set y : Fin 4 → ℂ := ![w.1 6, w.1 7 * cross3 u v 0, w.1 7 * cross3 u v 1, w.1 7 * cross3 u v 2]
    have hcr : cross3 u v ≠ 0 := by
      intro h0
      rcases w.2.1 with h | h | h
      · exact h (by simpa [crP, uP, vP, cross3, u, v] using congrFun h0 0)
      · exact h (by simpa [crP, uP, vP, cross3, u, v] using congrFun h0 1)
      · exact h (by simpa [crP, uP, vP, cross3, u, v] using congrFun h0 2)
    have hy : y ≠ 0 := by
      intro h0
      rcases w.2.2 with h6 | h7
      · exact h6 (by simpa [y] using congrFun h0 0)
      · have h7' : w.1 7 ≠ 0 := by simpa [affBasicOpen] using h7
        apply hcr; ext i; fin_cases i
        · exact (mul_eq_zero.mp (congrFun h0 1)).resolve_left h7'
        · exact (mul_eq_zero.mp (congrFun h0 2)).resolve_left h7'
        · exact (mul_eq_zero.mp (congrFun h0 3)).resolve_left h7'
    refine ⟨hcr, hy, by simp [IsIncidence, y, cross3]; ring,
      by simp [IsIncidence, y, cross3]; ring, ?_⟩
    ext p
    rcases p with ⟨m, k⟩; obtain ⟨r, a, rfl⟩ := sIdx_surj m
    fin_cases r <;> fin_cases a <;> fin_cases k <;>
      simp [symm_sIdx, G, uP, vP, yP, crP, mkY10Vec, cross3, u, v, y]
  let Φ : U8 → ProjSpace (Fin 12 × Fin 2) := fun w =>
    let d := hU8_data w
    have hne : (fun p => MvPolynomial.eval w.1 (G p)) ≠ 0 :=
      d.2.2.2.2.symm ▸ (mkY10_mem_morDeg d.1 d.2.1 d.2.2.1 d.2.2.2.1).choose
    Projectivization.mk ℂ (fun p => MvPolynomial.eval w.1 (G p)) hne
  have hcont := continuous_aff_to_proj G Φ fun w => ⟨_, rfl⟩
  have hrange : Set.range Φ = Subtype.val '' Y10Set := by
    ext c; constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨hcr, hy, hu, hv, hGeq⟩ := hU8_data w
      obtain ⟨hne, hmem, h10⟩ := mkY10_mem_morDeg hcr hy hu hv
      refine ⟨⟨Projectivization.mk ℂ (mkY10Vec _ _ _) hne, hmem⟩, h10, ?_⟩
      dsimp only [Φ]; congr 1; exact hGeq.symm
    · rintro ⟨f, hf10, rfl⟩
      rcases morDeg1_dichotomy f with ⟨_, u, v, y, hcr, hy, hu, hv, huv⟩ | ⟨_, hn⟩
      · -- Since `yTail y` is orthogonal to `u` and `v`, `yTail y = μ • cross3 u v`!
        have ⟨i₀, hi₀⟩ : ∃ i₀, cross3 u v i₀ ≠ 0 := by
          by_contra h; push Not at h; exact hcr (funext h)
        let μ : ℂ := yTail y i₀ / cross3 u v i₀
        have hyt_eq : yTail y = μ • cross3 u v := by
          have hu' : u 0 * y 1 + u 1 * y 2 + u 2 * y 3 = 0 := hu
          have hv' : v 0 * y 1 + v 1 * y 2 + v 2 * y 3 = 0 := hv
          ext j; dsimp only [Pi.smul_apply, smul_eq_mul, μ, yTail]
          rw [div_mul_eq_mul_div, eq_div_iff hi₀]
          have h12 : y 2 * (u 1 * v 2 - u 2 * v 1) = y 1 * (u 2 * v 0 - u 0 * v 2) := by
            linear_combination v 2 * hu' - u 2 * hv'
          have h13 : y 3 * (u 1 * v 2 - u 2 * v 1) = y 1 * (u 0 * v 1 - u 1 * v 0) := by
            linear_combination u 1 * hv' - v 1 * hu'
          have h23 : y 3 * (u 2 * v 0 - u 0 * v 2) = y 2 * (u 0 * v 1 - u 1 * v 0) := by
            linear_combination v 0 * hu' - u 0 * hv'
          fin_cases i₀ <;> fin_cases j
          · rfl
          · exact h12
          · exact h13
          · exact h12.symm
          · rfl
          · exact h23
          · exact h13.symm
          · exact h23.symm
          · rfl
        let w : Fin 8 → ℂ := ![u 0, u 1, u 2, v 0, v 1, v 2, y 0, μ]
        have hwU : w ∈ U8 := by
          refine ⟨?_, ?_⟩
          · fin_cases i₀
            · exact Or.inl (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi₀)
            · exact Or.inr (Or.inl (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi₀))
            · exact Or.inr (Or.inr (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi₀))
          · by_cases hy0 : y 0 ≠ 0
            · exact Or.inl (by simpa [affBasicOpen, w] using hy0)
            · right
              have hμ : μ ≠ 0 := fun hμ0 => hy (by
                ext a; fin_cases a
                · exact not_not.mp hy0
                · simpa [yTail, hμ0] using congrFun hyt_eq 0
                · simpa [yTail, hμ0] using congrFun hyt_eq 1
                · simpa [yTail, hμ0] using congrFun hyt_eq 2)
              simpa [affBasicOpen, w] using hμ
        refine ⟨⟨w, hwU⟩, ?_⟩
        rw [← Projectivization.mk_rep f.1]
        dsimp only [Φ]
        congr 1
        ext p
        have hG := congrFun (hU8_data ⟨w, hwU⟩).2.2.2.2 p
        rw [hG]
        have huw : (![w 0, w 1, w 2] : Fin 3 → ℂ) = u := by ext r; fin_cases r <;> rfl
        have hvw : (![w 3, w 4, w 5] : Fin 3 → ℂ) = v := by ext r; fin_cases r <;> rfl
        have hyw : (![w 6, w 7 * cross3 u v 0, w 7 * cross3 u v 1, w 7 * cross3 u v 2] :
            Fin 4 → ℂ) = y := by
          ext a; fin_cases a
          · rfl
          · exact (congrFun hyt_eq 0).symm
          · exact (congrFun hyt_eq 1).symm
          · exact (congrFun hyt_eq 2).symm
        rcases p with ⟨m, k⟩
        obtain ⟨r, a, rfl⟩ := sIdx_surj m
        simp only [mkY10Vec, symm_sIdx, huw, hvw, hyw]
        fin_cases k
        · exact (huv r a).2.symm
        · exact (huv r a).1.symm
      · exact (hn hf10).elim
  let _ : TopologicalSpace (ProjSpace (Fin 12 × Fin 2)) := projZariski (Fin 12 × Fin 2)
  have hirr_proj : IsIrreducible (Subtype.val '' Y10Set) := by
    rw [← hrange]
    have hirr_sub : @IsIrreducible U8 (TopologicalSpace.induced Subtype.val (affZariski 8))
        Set.univ := by
      refine ⟨⟨⟨w₀, hw₀⟩, trivial⟩, fun V₁ V₂ hV₁ hV₂ ⟨a₁, _, ha₁⟩ ⟨a₂, _, ha₂⟩ => ?_⟩
      rw [isOpen_induced_iff] at hV₁ hV₂
      obtain ⟨W₁, hW₁, rfl⟩ := hV₁; obtain ⟨W₂, hW₂, rfl⟩ := hV₂
      obtain ⟨b, hbU, hb₁, hb₂⟩ := hU8_irr.isPreirreducible W₁ W₂ hW₁ hW₂
        ⟨a₁.1, a₁.2, ha₁⟩ ⟨a₂.1, a₂.2, ha₂⟩
      exact ⟨⟨b, hbU⟩, trivial, hb₁, hb₂⟩
    have heq : Set.range Φ = Φ '' Set.univ := by ext; simp
    rw [heq]; exact hirr_sub.image Φ hcont.continuousOn
  have hset : Y10Set = {f : MorDeg varX 1 | f.1 ∈ Subtype.val '' Y10Set} := by
    ext f; simp
  rw [hset]
  exact isIrreducible_subspace_of_proj (by rintro _ ⟨f, _, rfl⟩; exact f.2) hirr_proj

lemma Y10Set_mem_irreducibleComponents :
    Y10Set ∈ @irreducibleComponents (MorDeg varX 1) (subspaceZariski (MorDeg varX 1)) := by
  let _ : TopologicalSpace (MorDeg varX 1) := subspaceZariski (MorDeg varX 1)
  refine ⟨Y10Set_isIrreducible, fun Z hZ hsub => ?_⟩
  have hunion : Z ⊆ Y10Set ∪ Y01Set := fun f _ => by
    rcases morDeg1_dichotomy f with ⟨h10, _⟩ | ⟨h01, _⟩
    · exact Or.inl h10
    · exact Or.inr h01
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hZ.isPreirreducible
      Y10Set Y01Set Y10Set_isClosed Y01Set_isClosed hunion with h1 | h2
  · exact h1
  · obtain ⟨f₀, hf₀⟩ := Y10Set_isIrreducible.nonempty
    have hf01 : f₀ ∈ Y01Set := h2 (hsub hf₀)
    rcases morDeg1_dichotomy f₀ with ⟨_, u, v, y, hcr, hy, hu, hv, huv⟩ | ⟨_, hn⟩
    · -- Impossible: `Y10Set` and `Y01Set` are disjoint!
      have hu_ne : u ≠ 0 := fun h0 => one_ne_zero
        ((cross3_ne_zero_iff u v).mp hcr 1 0 (by simp [h0])).1
      have ⟨i₀, hi₀⟩ : ∃ i₀, u i₀ ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
      have ⟨a₀, ha₀⟩ : ∃ a₀, y a₀ ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
      refine (hi₀ ((cross3_ne_zero_iff u v).mp hcr (-v i₀) (u i₀) ?_).2).elim
      ext i
      have h := hf01 i i₀ a₀ a₀
      rw [(huv i a₀).1, (huv i₀ a₀).2, (huv i₀ a₀).1, (huv i a₀).2] at h
      have h' : u i * v i₀ = u i₀ * v i :=
        mul_right_cancel₀ (mul_ne_zero ha₀ ha₀) (by linear_combination h)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
      linear_combination -h'
    · exact (hn hf₀).elim

/-! ### Exact identification and irreducibility of `NonFreeLocus varX 4 varTX Y10Set` -/

abbrev V0Set : Set (ProjSpace (Fin 12 × Fin 2)) :=
  NonFreeLocus varX 4 varTX Y10Set

def V0Explicit : Set (ProjSpace (Fin 12 × Fin 2)) :=
  {c | ∃ (u v : Fin 3 → ℂ), cross3 u v ≠ 0 ∧
    ∃ hne : mkY10Vec u v ![1, 0, 0, 0] ≠ 0,
      c = Projectivization.mk ℂ (mkY10Vec u v ![1, 0, 0, 0]) hne}

lemma V0Set_eq : V0Set = V0Explicit ∧
    ∀ c ∈ V0Set, ∀ hc : c ∈ MorDeg varX 1,
      HasMinusOneSplitting varX 4 varTX (morEval varX ⟨c, hc⟩) := by
  have hchar : ∀ f : MorDeg varX 1, f ∈ Y10Set →
      ((¬ IsFreeRationalCurve varX 4 varTX (morEval varX f) ↔ f.1 ∈ V0Explicit) ∧
       (¬ IsFreeRationalCurve varX 4 varTX (morEval varX f) →
         HasMinusOneSplitting varX 4 varTX (morEval varX f))) := by
    intro f hf10
    rcases morDeg1_dichotomy f with ⟨_, u, v, y, hcr, hy, hu, hv, huv⟩ | ⟨_, hn⟩
    · have hfev : ∀ p : ProjSpace (Fin 2),
          ∃ hlin : p.rep 0 • u + p.rep 1 • v ≠ 0,
            (morEval varX f p).1 =
              Projectivization.mk ℂ (segreVec (p.rep 0 • u + p.rep 1 • v) y)
                (segreVec_ne_zero hlin hy) := by
        intro p
        have hlin : p.rep 0 • u + p.rep 1 • v ≠ 0 := fun h0 =>
          p.rep_nonzero (by
            have ⟨h0', h1'⟩ := (cross3_ne_zero_iff u v).mp hcr (p.rep 0) (p.rep 1) h0
            ext b; fin_cases b <;> assumption)
        refine ⟨hlin, ?_⟩
        change Projectivization.mk ℂ (evalBinForm f.1.rep p.rep) _ = _
        congr 1; ext m
        have hm : m = sIdx (segreEquiv.symm m).1 (segreEquiv.symm m).2 := by simp [sIdx]
        rw [hm, evalBinForm_deg1, (huv _ _).1, (huv _ _).2, segreVec_sIdx]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rcases bideg10_curve_dichotomy u v y hcr hy hu hv (morEval varX f) hfev with
        ⟨hyt, hm1, hnf⟩ | ⟨hyt, hfree⟩
      · have hmem : f.1 ∈ V0Explicit := by
          have hy0 : y 0 ≠ 0 := fun h0 => hy (by
            ext a; fin_cases a
            · exact h0
            · exact congrFun hyt 0
            · exact congrFun hyt 1
            · exact congrFun hyt 2)
          have hsc : f.1.rep = y 0 • mkY10Vec u v ![1, 0, 0, 0] := by
            ext ⟨m, k⟩
            obtain ⟨r, a, rfl⟩ := sIdx_surj m
            have hya : y a = y 0 * (![1, 0, 0, 0] : Fin 4 → ℂ) a := by
              fin_cases a
              · simp
              · simpa [yTail] using congrFun hyt 0
              · simpa [yTail] using congrFun hyt 1
              · simpa [yTail] using congrFun hyt 2
            fin_cases k
            · change f.1.rep (sIdx r a, 0) = y 0 * mkY10Vec u v ![1, 0, 0, 0] (sIdx r a, 0)
              rw [(huv r a).2, hya]; simp [mkY10Vec, symm_sIdx]; ring
            · change f.1.rep (sIdx r a, 1) = y 0 * mkY10Vec u v ![1, 0, 0, 0] (sIdx r a, 1)
              rw [(huv r a).1, hya]; simp [mkY10Vec, symm_sIdx]; ring
          have hne : mkY10Vec u v ![1, 0, 0, 0] ≠ 0 := fun h0 =>
            f.1.rep_nonzero (by rw [hsc, h0, smul_zero])
          exact ⟨u, v, hcr, hne, by
            rw [← Projectivization.mk_rep f.1]
            exact mk_eq_mk_of_smul hy0 fun q => congrFun hsc q⟩
        exact ⟨⟨fun _ => hmem, fun _ => hnf⟩, fun _ => hm1⟩
      · have hnmem : f.1 ∉ V0Explicit := by
          rintro ⟨u', v', _, hne', hmk⟩
          obtain ⟨c, hc⟩ := rep_eq_smul_of_mk_eq hmk.symm
          have hu_ne : u ≠ 0 := fun h0 => one_ne_zero
            ((cross3_ne_zero_iff u v).mp hcr 1 0 (by simp [h0])).1
          have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
          apply hyt; ext j
          have := congrFun hc (sIdx i j.succ, 1)
          rw [(huv i j.succ).1] at this
          simp only [Pi.smul_apply, smul_eq_mul, mkY10Vec, sIdx, Equiv.symm_apply_apply] at this
          have h0 : (![1, 0, 0, 0] : Fin 4 → ℂ) j.succ = 0 := by fin_cases j <;> rfl
          rw [h0, mul_zero, mul_zero] at this
          exact (mul_eq_zero.mp this).resolve_left hi
        exact ⟨⟨fun h => (h hfree).elim, fun h => (hnmem h).elim⟩, fun h => (h hfree).elim⟩
    · exact (hn hf10).elim
  refine ⟨?_, fun c ⟨hc', h10, hnf⟩ hc => (hchar ⟨c, hc⟩ h10).2 hnf⟩
  ext c; constructor
  · rintro ⟨hc, h10, hnf⟩
    exact ((hchar ⟨c, hc⟩ h10).1).mp hnf
  · rintro ⟨u, v, hcr, hne, rfl⟩
    have hy : (![1, 0, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    obtain ⟨_, hmem, h10⟩ := mkY10_mem_morDeg hcr hy (by simp [IsIncidence]) (by simp [IsIncidence])
    exact ⟨hmem, h10, ((hchar ⟨_, hmem⟩ h10).1).mpr ⟨u, v, hcr, hne, rfl⟩⟩

lemma V0Set_isIrreducible :
    @IsIrreducible V0Set (subspaceZariski V0Set) Set.univ := by
  let uP : Fin 3 → MvPolynomial (Fin 6) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  let vP : Fin 3 → MvPolynomial (Fin 6) ℂ := ![MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5]
  let crP : Fin 3 → MvPolynomial (Fin 6) ℂ :=
    ![uP 1 * vP 2 - uP 2 * vP 1, uP 2 * vP 0 - uP 0 * vP 2, uP 0 * vP 1 - uP 1 * vP 0]
  let G : Fin 12 × Fin 2 → MvPolynomial (Fin 6) ℂ := fun p =>
    if (segreEquiv.symm p.1).2 = 0 then
      (if p.2 = 1 then uP (segreEquiv.symm p.1).1 else vP (segreEquiv.symm p.1).1)
    else 0
  let U6 : Set (Fin 6 → ℂ) :=
    affBasicOpen (crP 0) ∪ (affBasicOpen (crP 1) ∪ affBasicOpen (crP 2))
  let _ : TopologicalSpace (Fin 6 → ℂ) := affZariski 6
  have hU6_open : IsOpen U6 :=
    (isOpen_affBasicOpen _).union ((isOpen_affBasicOpen _).union (isOpen_affBasicOpen _))
  let w₀ : Fin 6 → ℂ := ![1, 0, 0, 0, 1, 0]
  have hw₀ : w₀ ∈ U6 := Or.inr (Or.inr (by simp [affBasicOpen, crP, uP, vP, w₀]))
  have hU6_irr : IsIrreducible U6 := isIrreducible_aff_open hU6_open ⟨w₀, hw₀⟩
  have hGeq : ∀ w : U6,
      cross3 ![w.1 0, w.1 1, w.1 2] ![w.1 3, w.1 4, w.1 5] ≠ 0 ∧
      (fun p => MvPolynomial.eval w.1 (G p)) =
        mkY10Vec ![w.1 0, w.1 1, w.1 2] ![w.1 3, w.1 4, w.1 5] ![1, 0, 0, 0] := fun w => by
    refine ⟨fun h0 => ?_, ?_⟩
    · rcases w.2 with h | h | h
      · exact h (by simpa [crP, uP, vP, cross3] using congrFun h0 0)
      · exact h (by simpa [crP, uP, vP, cross3] using congrFun h0 1)
      · exact h (by simpa [crP, uP, vP, cross3] using congrFun h0 2)
    · ext ⟨m, k⟩
      obtain ⟨r, a, rfl⟩ := sIdx_surj m
      fin_cases r <;> fin_cases a <;> fin_cases k <;> simp [symm_sIdx, G, uP, vP, mkY10Vec]
  have hy0 : (![1, 0, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let Ψ : U6 → ProjSpace (Fin 12 × Fin 2) := fun w =>
    have hne : (fun p => MvPolynomial.eval w.1 (G p)) ≠ 0 :=
      (hGeq w).2.symm ▸ (mkY10_mem_morDeg (hGeq w).1 hy0
        (by simp [IsIncidence]) (by simp [IsIncidence])).choose
    Projectivization.mk ℂ (fun p => MvPolynomial.eval w.1 (G p)) hne
  have hcont := continuous_aff_to_proj G Ψ fun w => ⟨_, rfl⟩
  have hrange : Set.range Ψ = V0Set := by
    rw [V0Set_eq.1]
    ext c; constructor
    · rintro ⟨w, rfl⟩
      refine ⟨_, _, (hGeq w).1, (mkY10_mem_morDeg (hGeq w).1 hy0
        (by simp [IsIncidence]) (by simp [IsIncidence])).choose, ?_⟩
      dsimp only [Ψ]; congr 1; exact (hGeq w).2
    · rintro ⟨u, v, hcr, hne, rfl⟩
      let w : Fin 6 → ℂ := ![u 0, u 1, u 2, v 0, v 1, v 2]
      have hwU : w ∈ U6 := by
        have ⟨i, hi⟩ : ∃ i, cross3 u v i ≠ 0 := by
          by_contra h; push Not at h; exact hcr (funext h)
        fin_cases i
        · exact Or.inl (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi)
        · exact Or.inr (Or.inl (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi))
        · exact Or.inr (Or.inr (by simpa [affBasicOpen, crP, uP, vP, w, cross3] using hi))
      refine ⟨⟨w, hwU⟩, ?_⟩
      dsimp only [Ψ]; congr 1
      rw [(hGeq ⟨w, hwU⟩).2]
      congr 1 <;> (ext r; fin_cases r <;> rfl)
  let _ : TopologicalSpace (ProjSpace (Fin 12 × Fin 2)) := projZariski (Fin 12 × Fin 2)
  have hirr_proj : IsIrreducible V0Set := by
    rw [← hrange]
    have hirr_sub : @IsIrreducible U6 (TopologicalSpace.induced Subtype.val (affZariski 6))
        Set.univ := by
      refine ⟨⟨⟨w₀, hw₀⟩, trivial⟩, fun V₁ V₂ hV₁ hV₂ ⟨a₁, _, ha₁⟩ ⟨a₂, _, ha₂⟩ => ?_⟩
      rw [isOpen_induced_iff] at hV₁ hV₂
      obtain ⟨W₁, hW₁, rfl⟩ := hV₁; obtain ⟨W₂, hW₂, rfl⟩ := hV₂
      obtain ⟨b, hbU, hb₁, hb₂⟩ := hU6_irr.isPreirreducible W₁ W₂ hW₁ hW₂
        ⟨a₁.1, a₁.2, ha₁⟩ ⟨a₂.1, a₂.2, ha₂⟩
      exact ⟨⟨b, hbU⟩, trivial, hb₁, hb₂⟩
    have heq : Set.range Ψ = Ψ '' Set.univ := by ext; simp
    rw [heq]; exact hirr_sub.image Ψ hcont.continuousOn
  have huniv : (Set.univ : Set V0Set) = {x : V0Set | x.1 ∈ V0Set} := by ext x; simp
  rw [huniv]
  exact isIrreducible_subspace_of_proj Set.Subset.rfl hirr_proj

lemma V0_univ_mem_irreducibleComponents :
    (Set.univ : Set V0Set) ∈ @irreducibleComponents V0Set (subspaceZariski V0Set) :=
  ⟨V0Set_isIrreducible, fun _ _ _ => Set.subset_univ _⟩

/-! ### Evaluation image `P^2 x {[1:0:0:0]}` has Krull dimension `<= 2`, so `dim + 1 != 4` -/

def evalSlice : Set (ProjSpace (Fin 12)) :=
  projZeroLocus {P | ∃ (i : Fin 3) (j : Fin 3), P = MvPolynomial.X (sIdx i j.succ)}

lemma evalSlice_isClosed : @IsClosed (ProjSpace (Fin 12)) (projZariski (Fin 12)) evalSlice :=
  isClosed_projZeroLocus _ fun _ ⟨_, _, hP⟩ => ⟨1, hP ▸ MvPolynomial.isHomogeneous_X ℂ _⟩

lemma evalSlice_subset_varX : evalSlice ⊆ varX := by
  intro z hz
  have h0 : ∀ (i : Fin 3) (j : Fin 3), z.rep (sIdx i j.succ) = 0 := fun i j =>
    by simpa using hz _ ⟨i, j, rfl⟩
  intro P hP
  rcases hP with rfl | ⟨i, i', a, b, rfl⟩
  · simp only [incPoly, map_add, MvPolynomial.eval_X]
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        h0 0 0, h0 1 1, h0 2 2]
    ring
  · have h1 : ∀ r, z.rep (sIdx r 1) = 0 := fun r => h0 r 0
    have h2 : ∀ r, z.rep (sIdx r 2) = 0 := fun r => h0 r 1
    have h3 : ∀ r, z.rep (sIdx r 3) = 0 := fun r => h0 r 2
    simp only [minorPoly, map_sub, map_mul, MvPolynomial.eval_X]
    have hnz : ∀ c : Fin 4, c ≠ 0 → ∀ r, z.rep (sIdx r c) = 0 := by
      intro c hc r; fin_cases c
      · exact (hc rfl).elim
      · exact h1 r
      · exact h2 r
      · exact h3 r
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha; subst hb; ring
      · rw [hnz b hb i, hnz b hb i']; ring
    · rw [hnz a ha i, hnz a ha i']; ring

lemma closure_evalMap_eq_evalSlice :
    Subtype.val '' (@closure varX (subspaceZariski varX)
      (Set.range (evalMap varX (TX := varTX) (Y := Y10Set) (Set.univ : Set V0Set)))) =
      evalSlice := by
  let _ : TopologicalSpace (ProjSpace (Fin 12)) := projZariski (Fin 12)
  let _ : TopologicalSpace varX := subspaceZariski varX
  let target : Set varX := {z : varX | z.1 ∈ evalSlice}
  have hcl : IsClosed target := evalSlice_isClosed.preimage continuous_subtype_val
  have hrange : Set.range (evalMap varX (TX := varTX) (Y := Y10Set) (Set.univ : Set V0Set)) =
      target := by
    ext z; constructor
    · rintro ⟨⟨p, ⟨c, hcV⟩, _⟩, rfl⟩
      have hcE : c ∈ V0Explicit := V0Set_eq.1 ▸ hcV
      obtain ⟨u, v, _, hne, rfl⟩ := hcE
      obtain ⟨α, hα⟩ := rep_eq_smul_of_mk_eq (v := mkY10Vec u v ![1, 0, 0, 0]) (hv := hne) rfl
      rintro _ ⟨i, j, rfl⟩
      dsimp only [evalMap, morEval]
      rw [eval_rep_eq_zero_iff (P := MvPolynomial.X (sIdx i j.succ))
        (MvPolynomial.isHomogeneous_X ℂ _) rfl]
      simp only [MvPolynomial.eval_X, evalBinForm_deg1, hα, Pi.smul_apply, smul_eq_mul,
        mkY10Vec, sIdx, Equiv.symm_apply_apply]
      have h0 : (![1, 0, 0, 0] : Fin 4 → ℂ) j.succ = 0 := by fin_cases j <;> rfl
      simp [h0]
    · intro hz
      have h0 : ∀ (i : Fin 3) (j : Fin 3), z.1.rep (sIdx i j.succ) = 0 := fun i j =>
        by simpa using hz _ ⟨i, j, rfl⟩
      let u : Fin 3 → ℂ := fun i => z.1.rep (sIdx i 0)
      have hu : u ≠ 0 := fun hu0 => z.1.rep_nonzero <| funext fun m => by
        obtain ⟨r, a, rfl⟩ := sIdx_surj m
        fin_cases a
        · exact congrFun hu0 _
        · exact h0 _ 0
        · exact h0 _ 1
        · exact h0 _ 2
      let v : Fin 3 → ℂ := if u 0 ≠ 0 then ![0, 1, 0] else ![1, 0, 0]
      have hcr : cross3 u v ≠ 0 := by
        by_cases hu0 : u 0 ≠ 0
        · intro h; apply hu0; simpa [v, if_pos hu0, cross3] using congrFun h 2
        · have h12 : u 1 ≠ 0 ∨ u 2 ≠ 0 := by
            by_contra hn; push Not at hn
            exact hu (by ext r; fin_cases r; exact not_not.mp hu0; exact hn.1; exact hn.2)
          intro h; rcases h12 with h1 | h2
          · exact h1 (neg_eq_zero.mp (by simpa [v, if_neg hu0, cross3] using congrFun h 2))
          · exact h2 (by simpa [v, if_neg hu0, cross3] using congrFun h 1)
      have hy : (![1, 0, 0, 0] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      obtain ⟨hne, _, _⟩ := mkY10_mem_morDeg hcr hy (by simp [IsIncidence]) (by simp [IsIncidence])
      let c := Projectivization.mk ℂ (mkY10Vec u v ![1, 0, 0, 0]) hne
      have hcV : c ∈ V0Set := V0Set_eq.1.symm ▸ ⟨u, v, hcr, hne, rfl⟩
      let p : ProjSpace (Fin 2) := Projectivization.mk ℂ ![1, 0]
        (fun h => one_ne_zero (congrFun h 0))
      refine ⟨(p, ⟨⟨c, hcV⟩, trivial⟩), ?_⟩
      apply Subtype.ext
      dsimp only [evalMap, morEval]
      obtain ⟨α, hα⟩ := rep_eq_smul_of_mk_eq (x := c) rfl
      obtain ⟨β, hβ⟩ := rep_eq_smul_of_mk_eq (x := p) rfl
      rw [← Projectivization.mk_rep z.1]
      refine mk_eq_mk_of_smul (mul_ne_zero α.ne_zero β.ne_zero) fun m => ?_
      obtain ⟨r, a, rfl⟩ := sIdx_surj m
      simp only [evalBinForm_deg1, hα, hβ, Pi.smul_apply, smul_eq_mul,
        mkY10Vec, symm_sIdx, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases ha : a = 0
      · subst ha; simp only [u, Matrix.cons_val_zero, Fin.isValue]; norm_num; ring
      · have hzr : z.1.rep (sIdx r a) = 0 := by
          fin_cases a
          · exact (ha rfl).elim
          · exact h0 r 0
          · exact h0 r 1
          · exact h0 r 2
        have hya : (![1, 0, 0, 0] : Fin 4 → ℂ) a = 0 := by
          fin_cases a
          · exact (ha rfl).elim
          · rfl
          · rfl
          · rfl
        rw [hzr, hya]; ring
  rw [hrange, hcl.closure_eq]
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hw; exact ⟨⟨w, evalSlice_subset_varX hw⟩, hw, rfl⟩

noncomputable def sliceChart (i : Fin 3) : AffineChartData evalSlice 2 where
  pivot := sIdx i 0
  idx := ![sIdx (otherX i 0) 0, sIdx (otherX i 1) 0]
  poly m :=
    if (segreEquiv.symm m).2 = 0 then
      (if (segreEquiv.symm m).1 = i then 1
       else if (segreEquiv.symm m).1 = otherX i 0 then MvPolynomial.X 0
       else MvPolynomial.X 1)
    else 0
  poly_pivot := by fin_cases i <;> simp [sIdx]
  poly_idx t := by fin_cases i <;> fin_cases t <;> simp [sIdx, otherX]
  param_mem u := by
    have hne : (fun m : Fin 12 => MvPolynomial.eval u
        (if (segreEquiv.symm m).2 = 0 then
          (if (segreEquiv.symm m).1 = i then (1 : MvPolynomial (Fin 2) ℂ)
           else if (segreEquiv.symm m).1 = otherX i 0 then MvPolynomial.X 0
           else MvPolynomial.X 1) else 0)) ≠ 0 := fun h0 =>
      (@one_ne_zero ℂ _ _) (by simpa [symm_sIdx] using congrFun h0 (sIdx i 0))
    refine ⟨hne, ?_⟩
    rintro _ ⟨r, j, rfl⟩
    rw [eval_rep_eq_zero_iff (MvPolynomial.isHomogeneous_X ℂ _) rfl]
    simp [sIdx, Fin.succ_ne_zero]
  coord_recover z hzp m := by
    have hpiv : z.1.rep (sIdx i 0) ≠ 0 := hzp
    have h0 : ∀ (r : Fin 3) (j : Fin 3), z.1.rep (sIdx r j.succ) = 0 := fun r j =>
      by simpa using z.2 _ ⟨r, j, rfl⟩
    obtain ⟨r, a, rfl⟩ := sIdx_surj m; simp only [symm_sIdx]
    by_cases ha : a = 0
    · subst ha
      by_cases hri : r = i
      · subst hri; simp [div_self hpiv]
      · fin_cases i <;> fin_cases r <;>
          first | exact (hri rfl).elim | simp [otherX]
    · have hzr : z.1.rep (sIdx r a) = 0 := by
        fin_cases a
        · exact (ha rfl).elim
        · exact h0 r 0
        · exact h0 r 1
        · exact h0 r 2
      rw [if_neg ha, hzr]; simp

lemma evalSlice_zariskiDim_le : zariskiDim evalSlice ≤ (2 : WithBot ℕ∞) :=
  zariskiDim_le_of_affine_cover evalSlice 2 (fun i : Fin 3 => coordOpen (sliceChart i).pivot)
    (fun _ => isOpen_coordOpen _)
    (fun z hz => by
      have h0 : ∀ (r : Fin 3) (j : Fin 3), z.rep (sIdx r j.succ) = 0 := fun r j =>
        by simpa using hz _ ⟨r, j, rfl⟩
      by_contra hall; push Not at hall
      refine z.rep_nonzero <| funext fun m => ?_
      obtain ⟨r, a, rfl⟩ := sIdx_surj m
      fin_cases a
      · exact not_not.mp (hall r)
      · exact h0 _ 0
      · exact h0 _ 1
      · exact h0 _ 2)
    (fun i => (sliceChart i).homeomorph)

end MorAndDisproof

end Mo492282

/-- Disproof of MathOverflow 492282: for the smooth projective complex Fano fourfold
`X = {x_0 y_1 + x_1 y_2 + x_2 y_3 = 0}` in `P^2 x P^3` (Segre-embedded in `P^11`), the
irreducible component `Y = Mor^{(1, 0)}(P^1, X)` of `Mor^1(P^1, X)`, and its irreducible closed
non-free locus `V = Mor^1(P^1, P^2) x {[1 : 0 : 0 : 0]}` (where every `f` in `V` satisfies
`f^* TX = O(2) + O(1) + O(0) + O(-1)`), the image of the evaluation map `F : P^1 x V -> X` has
dimension `2` and codimension `2`, not codimension `1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492282.main) := by
  intro hmain
  have hgen : ∃ U : Set (Set.univ : Set Mo492282.V0Set),
      @IsOpen (Set.univ : Set Mo492282.V0Set)
        (@TopologicalSpace.induced (Set.univ : Set Mo492282.V0Set) Mo492282.V0Set Subtype.val
          (OMA.S_mo_492282.subspaceZariski Mo492282.V0Set)) U ∧
      U.Nonempty ∧
      ∀ f ∈ U, OMA.S_mo_492282.HasMinusOneSplitting Mo492282.varX 4 Mo492282.varTX
        (OMA.S_mo_492282.morEval Mo492282.varX ⟨f.1.1, f.1.2.choose⟩) := by
    let _ : TopologicalSpace Mo492282.V0Set :=
      OMA.S_mo_492282.subspaceZariski Mo492282.V0Set
    obtain ⟨v₀, _⟩ := Mo492282.V0Set_isIrreducible.nonempty
    exact ⟨Set.univ, @isOpen_univ _ _, ⟨⟨v₀, trivial⟩, trivial⟩,
      fun f _ => Mo492282.V0Set_eq.2 f.1.1 f.1.2 f.1.2.choose⟩
  have heq := hmain 11 4 1 (by norm_num) le_rfl Mo492282.varX Mo492282.varTX
    Mo492282.varX_isSmooth Mo492282.varX_isFano Mo492282.Y10Set
    Mo492282.Y10Set_mem_irreducibleComponents (Set.univ : Set Mo492282.V0Set)
    Mo492282.V0_univ_mem_irreducibleComponents hgen
  rw [Mo492282.closure_evalMap_eq_evalSlice] at heq
  have hle : OMA.S_mo_492282.zariskiDim Mo492282.evalSlice + 1 ≤ (3 : WithBot ℕ∞) := by
    have h3 : (2 : WithBot ℕ∞) + 1 = 3 := rfl
    rw [← h3]
    exact add_le_add_left Mo492282.evalSlice_zariskiDim_le 1
  rw [heq] at hle
  have hlt : (3 : WithBot ℕ∞) < (4 : WithBot ℕ∞) :=
    WithBot.coe_lt_coe.mpr (by norm_num)
  exact (not_le_of_gt hlt) hle
