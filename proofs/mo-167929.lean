import OMAStatements.S_mo_167929

namespace MO167929Proof

open OMA.S_mo_167929
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open MvPolynomial
open scoped Classical DirectSum

abbrev P5 := MvPolynomial (Fin 5) ℂ
abbrev P3 := MvPolynomial (Fin 3) ℂ

/-- Degree of a monomial in `P5 = ℂ[x₀, x₁, y₀, y₁, y₂]` for the graded ring `A`. -/
def degOf (s : Fin 5 →₀ ℕ) : ℕ := s 2 + s 3 + s 4

/-- Exponents belonging to the graded subring `A ⊆ ℂ[x₀, x₁, y₀, y₁, y₂]` of bi-degree `(d, d)`. -/
def isGood (s : Fin 5 →₀ ℕ) : Prop := s 0 + s 1 = s 2 + 2 * s 3 + 2 * s 4

lemma isGood_zero : isGood 0 := by simp [isGood]

lemma isGood_add {s t : Fin 5 →₀ ℕ} (hs : isGood s) (ht : isGood t) : isGood (s + t) := by
  simp only [isGood, Finsupp.add_apply] at hs ht ⊢
  omega

lemma degOf_zero : degOf 0 = 0 := by simp [degOf]

lemma degOf_add (s t : Fin 5 →₀ ℕ) : degOf (s + t) = degOf s + degOf t := by
  simp only [degOf, Finsupp.add_apply]
  omega

lemma eq_zero_of_isGood_of_degOf_eq_zero {s : Fin 5 →₀ ℕ} (hs : isGood s) (hd : degOf s = 0) :
    s = 0 := by
  ext i
  simp only [isGood, degOf] at hs hd
  fin_cases i <;> simp <;> omega

lemma eq_zero_of_mem_support_C {c : ℂ} {s : Fin 5 →₀ ℕ}
    (hs : s ∈ (MvPolynomial.C c : P5).support) : s = 0 := by
  by_contra hne
  have h0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at h0
  exact h0 rfl

/-- The homogeneous coordinate ring `A` of `X = ℙ(O ⊕ O(1) ⊕ O(1))` embedded by `O(H + F)`. -/
def ringA : Subalgebra ℂ P5 where
  carrier := {p : P5 | ∀ s ∈ p.support, isGood s}
  mul_mem' {p q} hp hq s hs := by
    obtain ⟨t, ht, u, hu, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
    exact isGood_add (hp t ht) (hq u hu)
  one_mem' s hs := by
    have : s = 0 := by simpa [MvPolynomial.support_one] using hs
    rw [this]
    exact isGood_zero
  add_mem' {p q} hp hq s hs := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact hp s h
    · exact hq s h
  zero_mem' s hs := by simp at hs
  algebraMap_mem' c s hs := by
    rw [eq_zero_of_mem_support_C hs]
    exact isGood_zero

abbrev A := ↥ringA

/-- The degree-`d` graded piece `𝒜 d` of `A`. -/
def 𝒜 (d : ℕ) : Submodule ℂ A where
  carrier := {p : A | ∀ s ∈ p.1.support, degOf s = d}
  add_mem' {p q} hp hq s hs := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · exact hp s h
    · exact hq s h
  zero_mem' s hs := by simp at hs
  smul_mem' c {p} hp s hs := by
    have hsub : (c • p.1).support ⊆ p.1.support := by
      intro t ht
      rw [MvPolynomial.mem_support_iff] at ht ⊢
      rw [MvPolynomial.coeff_smul] at ht
      intro h0
      exact ht (by simp [h0])
    exact hp s (hsub hs)

/-- The degree-`d` homogeneous component of `p : A`. -/
noncomputable def compA (d : ℕ) (p : A) : 𝒜 d :=
  ⟨⟨∑ s ∈ p.1.support.filter (fun s => degOf s = d), MvPolynomial.monomial s (p.1.coeff s), by
    intro t ht
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
    obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [MvPolynomial.coeff_monomial] at hst
    split_ifs at hst with h
    · subst h
      exact p.2 s (Finset.mem_filter.mp hs).1
    · contradiction⟩, by
    intro t ht
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at ht
    obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [MvPolynomial.coeff_monomial] at hst
    split_ifs at hst with h
    · subst h
      exact (Finset.mem_filter.mp hs).2
    · contradiction⟩

lemma coeff_compA (d : ℕ) (p : A) (t : Fin 5 →₀ ℕ) :
    (compA d p : A).1.coeff t = if degOf t = d then p.1.coeff t else 0 := by
  simp only [compA, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases htd : degOf t = d
  · rw [if_pos htd]
    by_cases ht : t ∈ p.1.support
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        simp [hst]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨ht, htd⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp ht]
      apply Finset.sum_eq_zero
      intro s hs
      have hst : s ≠ t := fun h => ht (h ▸ (Finset.mem_filter.mp hs).1)
      simp [hst]
  · rw [if_neg htd]
    apply Finset.sum_eq_zero
    intro s hs
    have hst : s ≠ t := fun h => htd (h ▸ (Finset.mem_filter.mp hs).2)
    simp [hst]

noncomputable def decomposeFun (p : A) : ⨁ d : ℕ, 𝒜 d :=
  DirectSum.mk (fun d => ↥(𝒜 d)) (p.1.support.image degOf) (fun d => compA d p)

lemma coeff_decomposeFun (p : A) (e : ℕ) (t : Fin 5 →₀ ℕ) :
    ((decomposeFun p e : 𝒜 e) : A).1.coeff t = if degOf t = e then p.1.coeff t else 0 := by
  unfold decomposeFun
  by_cases he : e ∈ p.1.support.image degOf
  · rw [DirectSum.mk_apply_of_mem he, coeff_compA]
  · rw [DirectSum.mk_apply_of_notMem he]
    simp only [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero]
    split_ifs with hte
    · by_contra hne
      exact he (Finset.mem_image.mpr ⟨t, MvPolynomial.mem_support_iff.mpr (Ne.symm hne), hte⟩)
    · rfl

lemma coeAddMonoidHom_decomposeFun (p : A) :
    DirectSum.coeAddMonoidHom 𝒜 (decomposeFun p) = p := by
  have hmk : ∀ (s : Finset ℕ) (f : ∀ i : s, 𝒜 i),
      DirectSum.mk (fun d => ↥(𝒜 d)) s f =
        ∑ d ∈ s.attach, DirectSum.of (fun i => ↥(𝒜 i)) d.1 (f d) := by
    intro s f
    apply DirectSum.ext; intro e
    rw [DFinsupp.finsetSum_apply]
    by_cases he : e ∈ s
    · rw [DirectSum.mk_apply_of_mem he, Finset.sum_eq_single ⟨e, he⟩]
      · rw [DirectSum.of_eq_same]
      · intro d _ hde
        have hne : e ≠ d.1 := fun h => hde (Subtype.ext h.symm)
        rw [DirectSum.of_eq_of_ne _ _ _ hne]
      · intro hnot
        exact absurd (Finset.mem_attach _ _) hnot
    · rw [DirectSum.mk_apply_of_notMem he]
      symm
      apply Finset.sum_eq_zero
      intro d _
      have hne : e ≠ d.1 := fun h => he (h ▸ d.2)
      rw [DirectSum.of_eq_of_ne _ _ _ hne]
  have hsum : ∀ (s : Finset ℕ) (f : ∀ i : s, 𝒜 i),
      (DirectSum.coeAddMonoidHom 𝒜 (DirectSum.mk (fun d => ↥(𝒜 d)) s f)).1 =
        ∑ d ∈ s.attach, ((f d : 𝒜 d) : A).1 := by
    intro s f
    rw [hmk, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  apply Subtype.ext
  ext t
  rw [decomposeFun, hsum, MvPolynomial.coeff_sum]
  by_cases ht : t ∈ p.1.support
  · have hmem : degOf t ∈ p.1.support.image degOf := Finset.mem_image_of_mem degOf ht
    rw [Finset.sum_eq_single ⟨degOf t, hmem⟩]
    · rw [coeff_compA, if_pos rfl]
    · intro d _ hdt
      have hne : degOf t ≠ d.1 := fun h => hdt (Subtype.ext h.symm)
      rw [coeff_compA, if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  · rw [MvPolynomial.notMem_support_iff.mp ht]
    apply Finset.sum_eq_zero
    intro d _
    rw [coeff_compA, MvPolynomial.notMem_support_iff.mp ht, ite_self]

instance instGradedMonoidA : SetLike.GradedMonoid 𝒜 where
  one_mem := by
    intro s hs
    have : s = 0 := by simpa [MvPolynomial.support_one] using hs
    rw [this]
    exact degOf_zero
  mul_mem d e p q hp hq := by
    intro s hs
    obtain ⟨t, ht, u, hu, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p.1 q.1 hs)
    rw [degOf_add, hp t ht, hq u hu]

noncomputable instance instDecompositionA : DirectSum.Decomposition 𝒜 where
  decompose' := decomposeFun
  left_inv := coeAddMonoidHom_decomposeFun
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      apply DirectSum.ext; intro e
      apply Subtype.ext; apply Subtype.ext; ext t
      rw [coeff_decomposeFun, map_zero]
      simp
    | of d p =>
      apply DirectSum.ext; intro e
      apply Subtype.ext; apply Subtype.ext; ext t
      rw [coeff_decomposeFun, DirectSum.coeAddMonoidHom_of]
      by_cases hed : e = d
      · subst hed
        rw [DirectSum.of_eq_same]
        split_ifs with hte
        · rfl
        · by_contra hne
          exact hte (p.2 t (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
      · rw [DirectSum.of_eq_of_ne _ _ _ hed]
        simp only [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero]
        split_ifs with hte
        · by_contra hne
          exact hed (hte.symm.trans (p.2 t (MvPolynomial.mem_support_iff.mpr hne)))
        · rfl
    | add x y hx hy =>
      apply DirectSum.ext; intro e
      apply Subtype.ext; apply Subtype.ext; ext t
      rw [coeff_decomposeFun, map_add, Subalgebra.coe_add, MvPolynomial.coeff_add]
      have hx' := congrArg (fun w : ⨁ i, 𝒜 i => ((w e : 𝒜 e) : A).1.coeff t) hx
      have hy' := congrArg (fun w : ⨁ i, 𝒜 i => ((w e : 𝒜 e) : A).1.coeff t) hy
      rw [coeff_decomposeFun] at hx' hy'
      change _ = (((x e : 𝒜 e) : A).1 + ((y e : 𝒜 e) : A).1).coeff t
      rw [MvPolynomial.coeff_add, ← hx', ← hy']
      split_ifs <;> simp

noncomputable instance instGradedRingA : GradedRing 𝒜 where

/-- `𝒜 0 ≃+* ℂ` via the constant polynomial map. -/
noncomputable def eZero : ℂ ≃+* ↥(𝒜 0) where
  toFun c := ⟨⟨MvPolynomial.C c, ringA.algebraMap_mem' c⟩, fun s hs => by
    rw [eq_zero_of_mem_support_C hs]; exact degOf_zero⟩
  invFun p := p.1.1.coeff 0
  left_inv c := by simp
  right_inv p := by
    apply Subtype.ext; apply Subtype.ext; ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with hs
    · subst hs; rfl
    · by_contra hne
      have hmem : s ∈ p.1.1.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
      exact hs (eq_zero_of_isGood_of_degOf_eq_zero (p.1.2 s hmem) (p.2 s hmem)).symm
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul MvPolynomial.C x y))
  map_add' x y := Subtype.ext (Subtype.ext (map_add MvPolynomial.C x y))

/-- Helper to construct a homogeneous monomial element of `A`. -/
noncomputable def monA (s : Fin 5 →₀ ℕ) (hs : isGood s) (c : ℂ) : A :=
  ⟨MvPolynomial.monomial s c, fun t ht => by
    have hts : t = s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
    rw [hts]; exact hs⟩

lemma monA_mem_𝒜 {s : Fin 5 →₀ ℕ} (hs : isGood s) (c : ℂ) :
    monA s hs c ∈ 𝒜 (degOf s) := by
  intro t ht
  have hts : t = s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  rw [hts]

/-- The 8 degree-1 generators of `A` as exponent vectors in `Fin 5 →₀ ℕ`. -/
noncomputable def gen8Exp : Fin 8 → (Fin 5 →₀ ℕ)
  | 0 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 1 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 0 2 + Finsupp.single 3 1
  | 3 => Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
  | 4 => Finsupp.single 1 2 + Finsupp.single 3 1
  | 5 => Finsupp.single 0 2 + Finsupp.single 4 1
  | 6 => Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 4 1
  | 7 => Finsupp.single 1 2 + Finsupp.single 4 1

lemma gen8Exp_isGood (k : Fin 8) : isGood (gen8Exp k) := by
  fin_cases k <;> simp [gen8Exp, isGood]

lemma gen8Exp_degOf (k : Fin 8) : degOf (gen8Exp k) = 1 := by
  fin_cases k <;> simp [gen8Exp, degOf]

/-- The 8 degree-1 generators of `A`. -/
noncomputable def gen8 (k : Fin 8) : A :=
  monA (gen8Exp k) (gen8Exp_isGood k) 1

lemma gen8_mem (k : Fin 8) : gen8 k ∈ 𝒜 1 := by
  simpa [gen8, gen8Exp_degOf k] using monA_mem_𝒜 (gen8Exp_isGood k) 1

lemma monA_mem_adjoin_gen8 :
    ∀ (d : ℕ) (s : Fin 5 →₀ ℕ) (hs : isGood s), degOf s = d →
      monA s hs 1 ∈ Algebra.adjoin ↥(𝒜 0) (Set.range gen8) := by
  intro d
  induction d with
  | zero =>
    intro s hs hd
    have hs0 : s = 0 := eq_zero_of_isGood_of_degOf_eq_zero hs hd
    have h1 : monA s hs 1 = (1 : A) := by
      apply Subtype.ext
      simp [monA, hs0]
    rw [h1]
    exact one_mem _
  | succ d ih =>
    intro s hs hd
    have hstep : ∃ (k : Fin 8) (s' : Fin 5 →₀ ℕ),
        isGood s' ∧ degOf s' = d ∧ s' + gen8Exp k = s := by
      simp only [isGood, degOf] at hs hd
      have hsub : ∀ (k : Fin 8), (∀ i, gen8Exp k i ≤ s i) →
          isGood (s - gen8Exp k) ∧ degOf (s - gen8Exp k) = d ∧
            (s - gen8Exp k) + gen8Exp k = s := by
        intro k hk
        have hsum : (s - gen8Exp k) + gen8Exp k = s := by
          ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; exact Nat.sub_add_cancel (hk i)
        have hg := gen8Exp_isGood k
        have hdg := gen8Exp_degOf k
        refine ⟨?_, ?_, hsum⟩
        · simp only [isGood, Finsupp.tsub_apply] at hg ⊢
          have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
          omega
        · simp only [degOf, Finsupp.tsub_apply] at hdg ⊢
          have h2 := hk 2; have h3 := hk 3; have h4 := hk 4
          omega
      by_cases h2 : 1 ≤ s 2
      · by_cases h0 : 1 ≤ s 0
        · refine ⟨0, s - gen8Exp 0, hsub 0 fun i => ?_⟩
          fin_cases i <;> simp [gen8Exp] <;> omega
        · refine ⟨1, s - gen8Exp 1, hsub 1 fun i => ?_⟩
          fin_cases i <;> simp [gen8Exp] <;> omega
      · by_cases h3 : 1 ≤ s 3
        · by_cases h02 : 2 ≤ s 0
          · refine ⟨2, s - gen8Exp 2, hsub 2 fun i => ?_⟩
            fin_cases i <;> simp [gen8Exp] <;> omega
          · by_cases h01 : 1 ≤ s 0
            · refine ⟨3, s - gen8Exp 3, hsub 3 fun i => ?_⟩
              fin_cases i <;> simp [gen8Exp] <;> omega
            · refine ⟨4, s - gen8Exp 4, hsub 4 fun i => ?_⟩
              fin_cases i <;> simp [gen8Exp] <;> omega
        · have h4 : 1 ≤ s 4 := by omega
          by_cases h02 : 2 ≤ s 0
          · refine ⟨5, s - gen8Exp 5, hsub 5 fun i => ?_⟩
            fin_cases i <;> simp [gen8Exp] <;> omega
          · by_cases h01 : 1 ≤ s 0
            · refine ⟨6, s - gen8Exp 6, hsub 6 fun i => ?_⟩
              fin_cases i <;> simp [gen8Exp] <;> omega
            · refine ⟨7, s - gen8Exp 7, hsub 7 fun i => ?_⟩
              fin_cases i <;> simp [gen8Exp] <;> omega
    obtain ⟨k, s', hs', hd', hsum⟩ := hstep
    have hmul : monA s hs 1 = monA s' hs' 1 * gen8 k := by
      apply Subtype.ext
      change MvPolynomial.monomial s 1 =
        MvPolynomial.monomial s' 1 * MvPolynomial.monomial (gen8Exp k) 1
      rw [MvPolynomial.monomial_mul, one_mul, hsum]
    rw [hmul]
    exact mul_mem (ih s' hs' hd') (Algebra.subset_adjoin ⟨k, rfl⟩)

lemma adjoin_gen8_eq_top : Algebra.adjoin ↥(𝒜 0) (Set.range gen8) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : p = ∑ s ∈ p.1.support.attach,
      algebraMap ↥(𝒜 0) A (eZero (p.1.coeff s.1)) * monA s.1 (p.2 s.1 s.2) 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [p.1.as_sum]
    rw [← Finset.sum_attach p.1.support]
    refine Finset.sum_congr rfl fun s _ => ?_
    change MvPolynomial.monomial s.1 (p.1.coeff s.1) =
      MvPolynomial.C (p.1.coeff s.1) * MvPolynomial.monomial s.1 1
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hp]
  refine sum_mem fun s _ => mul_mem (Subalgebra.algebraMap_mem _ _) ?_
  exact monA_mem_adjoin_gen8 (degOf s.1) s.1 (p.2 s.1 s.2) rfl

instance instFiniteTypeA : Algebra.FiniteType ↥(𝒜 0) A :=
  Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨8,
    ⟨MvPolynomial.aeval gen8, by
      rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, adjoin_gen8_eq_top]⟩⟩

/-- Mapping the 6 charts `Fin 2 × Fin 3` into the 8 degree-1 generators. -/
def chartIdx : Fin 2 × Fin 3 → Fin 8
  | (0, 0) => 0
  | (0, 1) => 2
  | (0, 2) => 5
  | (1, 0) => 1
  | (1, 1) => 4
  | (1, 2) => 7

/-- The homogeneous degree-1 element `f_{a,b}` defining chart `U_{a,b} = D_+(f_{a,b})`. -/
noncomputable def chartGen (c : Fin 2 × Fin 3) : A := gen8 (chartIdx c)

lemma chartGen_mem (c : Fin 2 × Fin 3) : chartGen c ∈ 𝒜 1 := gen8_mem (chartIdx c)

/-- The 6 basic opens `D_+(chartGen c)` cover `Proj 𝒜`. -/
lemma iSup_chartOpen_eq_top : ⨆ c : Fin 2 × Fin 3, Proj.basicOpen 𝒜 (chartGen c) = ⊤ := by
  have h8 : ⨆ k : Fin 8, Proj.basicOpen 𝒜 (gen8 k) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 gen8 (fun k => ⟨1, gen8_mem k⟩) adjoin_gen8_eq_top
  rw [eq_top_iff, ← h8, iSup_le_iff]
  intro k
  fin_cases k
  · exact le_iSup_of_le (0, 0) le_rfl
  · exact le_iSup_of_le (1, 0) le_rfl
  · exact le_iSup_of_le (0, 1) le_rfl
  · have hsq : gen8 3 ^ 2 = chartGen (0, 1) * chartGen (1, 1) := by
      apply Subtype.ext
      change MvPolynomial.monomial (gen8Exp 3) 1 ^ 2 =
        MvPolynomial.monomial (gen8Exp 2) 1 * MvPolynomial.monomial (gen8Exp 4) 1
      rw [sq, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      refine congrArg (fun t => MvPolynomial.monomial t (1 * 1 : ℂ)) ?_
      apply Finsupp.ext; intro i; fin_cases i <;> simp [gen8Exp]
    have hle : Proj.basicOpen 𝒜 (gen8 3) ≤ Proj.basicOpen 𝒜 (chartGen (0, 1)) := by
      rw [← Proj.basicOpen_pow 𝒜 (gen8 3) 2 (by norm_num), hsq, Proj.basicOpen_mul]
      exact inf_le_left
    exact le_trans hle (le_iSup (fun c => Proj.basicOpen 𝒜 (chartGen c)) (0, 1))
  · exact le_iSup_of_le (1, 1) le_rfl
  · exact le_iSup_of_le (0, 2) le_rfl
  · have hsq : gen8 6 ^ 2 = chartGen (0, 2) * chartGen (1, 2) := by
      apply Subtype.ext
      change MvPolynomial.monomial (gen8Exp 6) 1 ^ 2 =
        MvPolynomial.monomial (gen8Exp 5) 1 * MvPolynomial.monomial (gen8Exp 7) 1
      rw [sq, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      refine congrArg (fun t => MvPolynomial.monomial t (1 * 1 : ℂ)) ?_
      apply Finsupp.ext; intro i; fin_cases i <;> simp [gen8Exp]
    have hle : Proj.basicOpen 𝒜 (gen8 6) ≤ Proj.basicOpen 𝒜 (chartGen (0, 2)) := by
      rw [← Proj.basicOpen_pow 𝒜 (gen8 6) 2 (by norm_num), hsq, Proj.basicOpen_mul]
      exact inf_le_left
    exact le_trans hle (le_iSup (fun c => Proj.basicOpen 𝒜 (chartGen c)) (0, 2))
  · exact le_iSup_of_le (1, 2) le_rfl

/-- Evaluation of the 5 ambient variables into `P3 = ℂ[X 0, X 1, X 2]` on chart `c`. -/
noncomputable def chartEvalVars : Fin 2 × Fin 3 → Fin 5 → P3
  | (0, 0) => ![1, X 0, 1, X 1, X 2]
  | (0, 1) => ![1, X 0, X 1, 1, X 2]
  | (0, 2) => ![1, X 0, X 2, X 1, 1]
  | (1, 0) => ![X 0, 1, 1, X 1, X 2]
  | (1, 1) => ![X 0, 1, X 1, 1, X 2]
  | (1, 2) => ![X 0, 1, X 2, X 1, 1]

noncomputable def chartEval (c : Fin 2 × Fin 3) : P5 →ₐ[ℂ] P3 :=
  MvPolynomial.aeval (chartEvalVars c)

/-- Exponent of `X i` in `chartEval c (monomial s 1)`. -/
def chartExp : Fin 2 × Fin 3 → (Fin 5 →₀ ℕ) → Fin 3 → ℕ
  | (0, 0), s => ![s 1, s 3, s 4]
  | (0, 1), s => ![s 1, s 2, s 4]
  | (0, 2), s => ![s 1, s 3, s 2]
  | (1, 0), s => ![s 0, s 3, s 4]
  | (1, 1), s => ![s 0, s 2, s 4]
  | (1, 2), s => ![s 0, s 3, s 2]

lemma chartEval_monomial_one (c : Fin 2 × Fin 3) (s : Fin 5 →₀ ℕ) :
    chartEval c (MvPolynomial.monomial s 1) =
      X 0 ^ chartExp c s 0 * X 1 ^ chartExp c s 1 * X 2 ^ chartExp c s 2 := by
  have hprod : ∀ (v : Fin 5 → P3),
      (s.prod fun i e => v i ^ e) =
        v 0 ^ s 0 * v 1 ^ s 1 * v 2 ^ s 2 * v 3 ^ s 3 * v 4 ^ s 4 := by
    intro v
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp [Fin.prod_univ_five, mul_assoc]
  rw [chartEval, MvPolynomial.aeval_monomial, map_one, one_mul, hprod]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [chartEvalVars, chartExp] <;> ring

lemma chartEval_chartGen (c : Fin 2 × Fin 3) : chartEval c (chartGen c).1 = 1 := by
  change chartEval c (MvPolynomial.monomial (gen8Exp (chartIdx c)) 1) = 1
  rw [chartEval_monomial_one]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [chartExp, chartIdx, gen8Exp]

/-- The 3 numerator degree-1 generators giving the `P3` coordinates on chart `c`. -/
def chartVarNumIdx : Fin 2 × Fin 3 → Fin 3 → Fin 8
  | (0, 0), 0 => 1
  | (0, 0), 1 => 2
  | (0, 0), 2 => 5
  | (0, 1), 0 => 3
  | (0, 1), 1 => 0
  | (0, 1), 2 => 5
  | (0, 2), 0 => 6
  | (0, 2), 1 => 2
  | (0, 2), 2 => 0
  | (1, 0), 0 => 0
  | (1, 0), 1 => 4
  | (1, 0), 2 => 7
  | (1, 1), 0 => 3
  | (1, 1), 1 => 1
  | (1, 1), 2 => 7
  | (1, 2), 0 => 6
  | (1, 2), 1 => 4
  | (1, 2), 2 => 1

noncomputable def chartVarNum (c : Fin 2 × Fin 3) (i : Fin 3) : A :=
  gen8 (chartVarNumIdx c i)

lemma chartEval_chartVarNum (c : Fin 2 × Fin 3) (i : Fin 3) :
    chartEval c (chartVarNum c i).1 = X i := by
  change chartEval c (MvPolynomial.monomial (gen8Exp (chartVarNumIdx c i)) 1) = X i
  rw [chartEval_monomial_one]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [chartExp, chartVarNumIdx, gen8Exp]

/-- The 3 coordinate elements in `Away 𝒜 (chartGen c)`. -/
noncomputable def chartVar (c : Fin 2 × Fin 3) (i : Fin 3) : Away 𝒜 (chartGen c) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨chartVarNum c i, gen8_mem _⟩
      den := ⟨chartGen c, chartGen_mem c⟩
      den_mem := ⟨1, pow_one _⟩ }

/-- `HomogeneousLocalization.val` packaged as a `RingHom`. -/
noncomputable def awayValRingHom (f : A) : Away 𝒜 f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

/-- Backward ring hom `Away 𝒜 (chartGen c) →+* P3`. -/
noncomputable def chartBwd (c : Fin 2 × Fin 3) : Away 𝒜 (chartGen c) →+* P3 :=
  (IsLocalization.lift (M := Submonoid.powers (chartGen c)) (S := Localization.Away (chartGen c))
    (g := (chartEval c).toRingHom.comp ringA.val.toRingHom)
    (fun ⟨_, ⟨n, hn⟩⟩ => by
      subst hn
      change IsUnit (chartEval c ((chartGen c ^ n : A) : P5))
      rw [SubmonoidClass.coe_pow, map_pow, chartEval_chartGen c, one_pow]
      exact isUnit_one)).comp (awayValRingHom (chartGen c))

lemma chartBwd_mk (c : Fin 2 × Fin 3) (z : NumDenSameDeg 𝒜 (Submonoid.powers (chartGen c))) :
    chartBwd c (HomogeneousLocalization.mk z) = chartEval c z.num.1.1 := by
  obtain ⟨n, hn⟩ := z.den_mem
  have hden : ((chartEval c).toRingHom.comp ringA.val.toRingHom) z.den.1 = 1 := by
    change chartEval c z.den.1.1 = 1
    rw [← hn, SubmonoidClass.coe_pow, map_pow, chartEval_chartGen c, one_pow]
  have hspec := (IsLocalization.lift_mk'_spec (M := Submonoid.powers (chartGen c))
    (S := Localization.Away (chartGen c))
    (g := (chartEval c).toRingHom.comp ringA.val.toRingHom)
    (fun ⟨_, ⟨k, hk⟩⟩ => by
      subst hk
      change IsUnit (chartEval c ((chartGen c ^ k : A) : P5))
      rw [SubmonoidClass.coe_pow, map_pow, chartEval_chartGen c, one_pow]
      exact isUnit_one)
    z.num.1 (chartEval c z.num.1.1) ⟨z.den.1, z.den_mem⟩).mpr (by rw [hden, one_mul]; rfl)
  change IsLocalization.lift _ (Localization.mk z.num.1 ⟨z.den.1, z.den_mem⟩) = _
  rw [Localization.mk_eq_mk']
  exact hspec

/-- Forward ring hom `P3 →+* Away 𝒜 (chartGen c)`. -/
noncomputable def chartFwd (c : Fin 2 × Fin 3) : P3 →+* Away 𝒜 (chartGen c) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom 𝒜 _).comp eZero.toRingHom)
    (chartVar c)

lemma chartBwd_fromZero (c : Fin 2 × Fin 3) (a : ℂ) :
    chartBwd c (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (chartGen c))
      (eZero a)) = MvPolynomial.C a := by
  have heq : HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (chartGen c)) (eZero a) =
      HomogeneousLocalization.mk ⟨0, eZero a, 1, one_mem _⟩ := rfl
  rw [heq, chartBwd_mk]
  exact MvPolynomial.aeval_C (chartEvalVars c) a

lemma chartBwd_comp_chartFwd (c : Fin 2 × Fin 3) (p : P3) :
    chartBwd c (chartFwd c p) = p := by
  have hhom : (chartBwd c).comp (chartFwd c) = RingHom.id P3 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, chartFwd, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact chartBwd_fromZero c a
    · intro i
      rw [RingHom.comp_apply, chartFwd, MvPolynomial.eval₂Hom_X', chartVar, chartBwd_mk,
        chartEval_chartVarNum, RingHom.id_apply]
  exact RingHom.congr_fun hhom p

lemma chartExp_balance (c : Fin 2 × Fin 3) {s : Fin 5 →₀ ℕ} (hs : isGood s) :
    s + (chartExp c s 0 + chartExp c s 1 + chartExp c s 2) • gen8Exp (chartIdx c) =
      chartExp c s 0 • gen8Exp (chartVarNumIdx c 0) +
      chartExp c s 1 • gen8Exp (chartVarNumIdx c 1) +
      chartExp c s 2 • gen8Exp (chartVarNumIdx c 2) +
      degOf s • gen8Exp (chartIdx c) := by
  simp only [isGood, degOf] at hs ⊢
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;>
    simp [chartExp, chartIdx, chartVarNumIdx, gen8Exp] <;> omega

lemma chartFwd_comp_chartBwd (c : Fin 2 × Fin 3) (z : Away 𝒜 (chartGen c)) :
    chartFwd c (chartBwd c z) = z := by
  obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective z
  obtain ⟨n, hn⟩ := z.den_mem
  have hdeg : z.deg = n := by
    have hpow : chartGen c ^ n ∈ 𝒜 n := by
      simpa using SetLike.pow_mem_graded n (chartGen_mem c)
    have hne : chartGen c ^ n ≠ 0 := by
      intro h0
      have h1 := congrArg (fun x : A => chartEval c x.1) h0
      simp [chartEval_chartGen c] at h1
    exact DirectSum.degree_eq_of_mem_mem 𝒜 z.den.2 (hn ▸ hpow) (hn ▸ hne)
  rw [chartBwd_mk]
  let mkMon : ∀ (s : Fin 5 →₀ ℕ) (hs : isGood s), degOf s = n → ℂ →
      NumDenSameDeg 𝒜 (Submonoid.powers (chartGen c)) :=
    fun s hs hd r =>
      { deg := n
        num := ⟨monA s hs r, by simpa [hd] using monA_mem_𝒜 hs r⟩
        den := ⟨chartGen c ^ n, by simpa using SetLike.pow_mem_graded n (chartGen_mem c)⟩
        den_mem := ⟨n, rfl⟩ }
  have hmon : ∀ (s : Fin 5 →₀ ℕ) (hs : isGood s) (hd : degOf s = n) (r : ℂ),
      chartFwd c (chartEval c (MvPolynomial.monomial s r)) =
        HomogeneousLocalization.mk (mkMon s hs hd r) := by
    intro s hs hd r
    have hsm : MvPolynomial.monomial s r = MvPolynomial.C r * MvPolynomial.monomial s 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hsm, map_mul, map_mul, chartEval_monomial_one]
    have hC : chartFwd c (chartEval c (MvPolynomial.C r)) =
        HomogeneousLocalization.fromZeroRingHom 𝒜 _ (eZero r) := by
      simp [chartFwd, chartEval]
    rw [hC, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp only [chartFwd, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    have hfz : ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (chartGen c)))
        (eZero r)).val = Localization.mk (eZero r : A) (1 : Submonoid.powers (chartGen c)) := rfl
    have hvar : ∀ i : Fin 3, (chartVar c i).val =
        Localization.mk (chartVarNum c i)
          (⟨chartGen c, ⟨1, pow_one _⟩⟩ : Submonoid.powers (chartGen c)) := fun _ => rfl
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_mk, hfz, hvar 0, hvar 1, hvar 2,
      Localization.mk_pow, Localization.mk_pow, Localization.mk_pow,
      Localization.mk_mul, Localization.mk_mul, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    have hA : (eZero r : A) * (chartVarNum c 0 ^ chartExp c s 0 *
        chartVarNum c 1 ^ chartExp c s 1 * chartVarNum c 2 ^ chartExp c s 2) *
        (chartGen c ^ n) =
      monA s hs r * (chartGen c ^ chartExp c s 0 *
        chartGen c ^ chartExp c s 1 * chartGen c ^ chartExp c s 2) := by
      apply Subtype.ext
      have hpow_mon : ∀ (k : Fin 8) (m : ℕ),
          (MvPolynomial.monomial (gen8Exp k) (1 : ℂ)) ^ m =
            MvPolynomial.monomial (m • gen8Exp k) 1 := by
        intro k m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, MvPolynomial.monomial_mul, mul_one, succ_nsmul]
      have he0 : ((eZero r : ↥(𝒜 0)) : A).1 = MvPolynomial.C r := rfl
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, he0, monA, chartVarNum, chartGen,
        gen8, hpow_mon, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun e => MvPolynomial.monomial e r) ?_
      have hbal := chartExp_balance c hs
      rw [hd] at hbal
      have hsum : chartExp c s 0 • gen8Exp (chartIdx c) +
          chartExp c s 1 • gen8Exp (chartIdx c) +
          chartExp c s 2 • gen8Exp (chartIdx c) =
          (chartExp c s 0 + chartExp c s 1 + chartExp c s 2) • gen8Exp (chartIdx c) := by
        simp [add_nsmul]
      calc chartExp c s 0 • gen8Exp (chartVarNumIdx c 0) +
            chartExp c s 1 • gen8Exp (chartVarNumIdx c 1) +
            chartExp c s 2 • gen8Exp (chartVarNumIdx c 2) +
            n • gen8Exp (chartIdx c)
        _ = s + (chartExp c s 0 + chartExp c s 1 + chartExp c s 2) •
              gen8Exp (chartIdx c) := hbal.symm
        _ = s + (chartExp c s 0 • gen8Exp (chartIdx c) +
              chartExp c s 1 • gen8Exp (chartIdx c) +
              chartExp c s 2 • gen8Exp (chartIdx c)) := by rw [hsum]
    rw [mul_comm (mkMon s hs hd r).den.1, mul_comm _ (mkMon s hs hd r).num.1]
    simp only [mkMon, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact hA
  have hsum_num : z.num.1.1 = ∑ s ∈ z.num.1.1.support.attach,
      MvPolynomial.monomial s.1 (z.num.1.1.coeff s.1) := by
    conv_lhs => rw [z.num.1.1.as_sum]
    exact (Finset.sum_attach z.num.1.1.support
      (fun s => MvPolynomial.monomial s (z.num.1.1.coeff s))).symm
  rw [hsum_num, map_sum, map_sum]
  have hterm : ∀ s ∈ z.num.1.1.support.attach,
      chartFwd c (chartEval c (MvPolynomial.monomial s.1 (z.num.1.1.coeff s.1))) =
        HomogeneousLocalization.mk
          (mkMon s.1 (z.num.1.2 s.1 s.2) ((z.num.2 s.1 s.2).trans hdeg) (z.num.1.1.coeff s.1)) :=
    fun s _ => hmon s.1 (z.num.1.2 s.1 s.2) ((z.num.2 s.1 s.2).trans hdeg) (z.num.1.1.coeff s.1)
  rw [Finset.sum_congr rfl hterm]
  apply HomogeneousLocalization.val_injective
  change (awayValRingHom (chartGen c)) _ = _
  rw [map_sum]
  have hval : ∀ s ∈ z.num.1.1.support.attach,
      awayValRingHom (chartGen c) (HomogeneousLocalization.mk
          (mkMon s.1 (z.num.1.2 s.1 s.2) ((z.num.2 s.1 s.2).trans hdeg) (z.num.1.1.coeff s.1))) =
        IsLocalization.mk' (Localization (Submonoid.powers (chartGen c)))
          (monA s.1 (z.num.1.2 s.1 s.2) (z.num.1.1.coeff s.1))
          (⟨chartGen c ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (chartGen c)) := fun s _ => by
    change Localization.mk _ _ = _
    rw [Localization.mk_eq_mk']
  rw [Finset.sum_congr rfl hval]
  have hsum_mk : (∑ s ∈ z.num.1.1.support.attach,
      IsLocalization.mk' (Localization (Submonoid.powers (chartGen c)))
        (monA s.1 (z.num.1.2 s.1 s.2) (z.num.1.1.coeff s.1))
        (⟨chartGen c ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (chartGen c))) =
      IsLocalization.mk' (Localization (Submonoid.powers (chartGen c)))
        (∑ s ∈ z.num.1.1.support.attach, monA s.1 (z.num.1.2 s.1 s.2) (z.num.1.1.coeff s.1))
        (⟨chartGen c ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (chartGen c)) := by
    induction z.num.1.1.support.attach using Finset.induction_on with
    | empty => simp [IsLocalization.mk'_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
        IsLocalization.mk'_add_eq_iff_add_mul_eq_mul,
        IsLocalization.mk'_spec, IsLocalization.mk'_spec, map_add]
  rw [hsum_mk, HomogeneousLocalization.val_mk, ← Localization.mk_eq_mk',
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  apply Subtype.ext
  have hnum_eq : (∑ s ∈ z.num.1.1.support.attach,
      monA s.1 (z.num.1.2 s.1 s.2) (z.num.1.1.coeff s.1)).1 = z.num.1.1 := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum_num.symm
  simp [hnum_eq, hn]

/-- Ring isomorphism `Away 𝒜 (chartGen c) ≃+* ℂ[X 0, X 1, X 2]` on each of the 6 charts. -/
noncomputable def chartEquiv (c : Fin 2 × Fin 3) : Away 𝒜 (chartGen c) ≃+* P3 where
  toFun := chartBwd c
  invFun := chartFwd c
  left_inv := chartFwd_comp_chartBwd c
  right_inv := chartBwd_comp_chartFwd c
  map_mul' := map_mul (chartBwd c)
  map_add' := map_add (chartBwd c)

lemma chartEquiv_comp_fromZero (c : Fin 2 × Fin 3) :
    (chartEquiv c).toRingHom.comp
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (chartGen c))).comp
        eZero.toRingHom) = (MvPolynomial.C : ℂ →+* P3) :=
  RingHom.ext fun a => chartBwd_fromZero c a

/-! ### Section 2: Scheme properties of `X0 = Proj 𝒜` -/

noncomputable abbrev X0 : Scheme.{0} := Proj 𝒜

noncomputable def eZeroHom : CommRingCat.of ℂ ⟶ CommRingCat.of ↥(𝒜 0) :=
  CommRingCat.ofHom
    { toFun := eZero
      map_one' := map_one eZero
      map_mul' := map_mul eZero
      map_zero' := map_zero eZero
      map_add' := map_add eZero }

noncomputable def eZeroInv : CommRingCat.of ↥(𝒜 0) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom
    { toFun := eZero.symm
      map_one' := map_one eZero.symm
      map_mul' := map_mul eZero.symm
      map_zero' := map_zero eZero.symm
      map_add' := map_add eZero.symm }

noncomputable def eZeroIso : CommRingCat.of ℂ ≅ CommRingCat.of ↥(𝒜 0) where
  hom := eZeroHom
  inv := eZeroInv
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x => eZero.symm_apply_apply x)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => eZero.apply_symm_apply x)

noncomputable def eZeroSpecIso : Spec (CommRingCat.of ↥(𝒜 0)) ≅ Spec (CommRingCat.of ℂ) where
  hom := Spec.map eZeroHom
  inv := Spec.map eZeroInv
  hom_inv_id := by
    rw [← Spec.map_comp, show eZeroInv ≫ eZeroHom = 𝟙 _ from eZeroIso.inv_hom_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, show eZeroHom ≫ eZeroInv = 𝟙 _ from eZeroIso.hom_inv_id, Spec.map_id]

noncomputable def π : X0 ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero 𝒜 ≫ eZeroSpecIso.hom

noncomputable def chartOpen (c : Fin 2 × Fin 3) : X0.Opens :=
  Proj.basicOpen 𝒜 (chartGen c)

lemma isAffineOpen_chartOpen (c : Fin 2 × Fin 3) : IsAffineOpen (chartOpen c) :=
  Proj.isAffineOpen_basicOpen 𝒜 (chartGen c) (chartGen_mem c) Nat.one_pos

noncomputable def chartEquivHom (c : Fin 2 × Fin 3) :
    CommRingCat.of (Away 𝒜 (chartGen c)) ⟶ CommRingCat.of P3 :=
  CommRingCat.ofHom (chartEquiv c).toRingHom

noncomputable def chartEquivInv (c : Fin 2 × Fin 3) :
    CommRingCat.of P3 ⟶ CommRingCat.of (Away 𝒜 (chartGen c)) :=
  CommRingCat.ofHom (chartEquiv c).symm.toRingHom

noncomputable def chartEquivIso (c : Fin 2 × Fin 3) :
    CommRingCat.of (Away 𝒜 (chartGen c)) ≅ CommRingCat.of P3 where
  hom := chartEquivHom c
  inv := chartEquivInv c
  hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun x => (chartEquiv c).symm_apply_apply x)
  inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => (chartEquiv c).apply_symm_apply x)

/-- Isomorphism `Spec (Away 𝒜 (chartGen c)) ≅ Spec P3`. -/
noncomputable def chartSpecIso (c : Fin 2 × Fin 3) :
    Spec (CommRingCat.of (Away 𝒜 (chartGen c))) ≅ Spec (CommRingCat.of P3) where
  hom := Spec.map (chartEquivInv c)
  inv := Spec.map (chartEquivHom c)
  hom_inv_id := by
    rw [← Spec.map_comp, show chartEquivHom c ≫ chartEquivInv c = 𝟙 _ from
      (chartEquivIso c).hom_inv_id, Spec.map_id]
  inv_hom_id := by
    rw [← Spec.map_comp, show chartEquivInv c ≫ chartEquivHom c = 𝟙 _ from
      (chartEquivIso c).inv_hom_id, Spec.map_id]

/-- Isomorphism `(chartOpen c).toScheme ≅ Spec P3` for each of the 6 charts. -/
noncomputable def chartIsoSpecP3 (c : Fin 2 × Fin 3) :
    (chartOpen c).toScheme ≅ Spec (CommRingCat.of P3) :=
  Proj.basicOpenIsoSpec 𝒜 (chartGen c) (chartGen_mem c) Nat.one_pos ≪≫ chartSpecIso c

/-- Open immersion `Spec P3 ⟶ X0` onto the `c`-th chart `chartOpen c`. -/
noncomputable def chartι (c : Fin 2 × Fin 3) : Spec (CommRingCat.of P3) ⟶ X0 :=
  (chartIsoSpecP3 c).inv ≫ (chartOpen c).ι

instance instIsOpenImmersion_chartι (c : Fin 2 × Fin 3) : IsOpenImmersion (chartι c) := by
  unfold chartι; infer_instance

lemma opensRange_chartι (c : Fin 2 × Fin 3) : (chartι c).opensRange = chartOpen c := by
  unfold chartι
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (chartOpen c).opensRange_ι

lemma chartι_comp_π (c : Fin 2 × Fin 3) :
    chartι c ≫ π = Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P3)) := by
  simp only [chartι, chartIsoSpecP3, chartSpecIso, chartOpen, π, eZeroSpecIso,
    Iso.trans_inv, Category.assoc]
  rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a => chartBwd_fromZero c a

lemma exists_chart_mem (x : X0) : ∃ c : Fin 2 × Fin 3, x ∈ chartOpen c := by
  have hx : x ∈ (⊤ : X0.Opens) := trivial
  rw [← iSup_chartOpen_eq_top] at hx
  exact Opens.mem_iSup.mp hx

lemma exists_chartι_eq (x : X0) :
    ∃ (c : Fin 2 × Fin 3) (p : Spec (CommRingCat.of P3)), chartι c p = x := by
  obtain ⟨c, hc⟩ := exists_chart_mem x
  rw [← opensRange_chartι c] at hc
  exact ⟨c, hc⟩

/-- Stalk isomorphism `X0.presheaf.stalk (chartι c p) ≃+* Localization.AtPrime p.asIdeal`. -/
noncomputable def stalkEquivAtPrime (c : Fin 2 × Fin 3) (p : Spec (CommRingCat.of P3)) :
    X0.presheaf.stalk (chartι c p) ≃+*
      @Localization.AtPrime P3 _ p.asIdeal p.isPrime :=
  letI : p.asIdeal.IsPrime := p.isPrime
  ((asIso ((chartι c).stalkMap p)) ≪≫
    Spec.stalkIso (CommRingCat.of P3) p).commRingCatIsoToRingEquiv

instance instIsReducedX0 : IsReduced X0 := by
  have : ∀ x : X0, _root_.IsReduced (X0.presheaf.stalk x) := fun x => by
    obtain ⟨c, p, rfl⟩ := exists_chartι_eq x
    let : p.asIdeal.IsPrime := p.isPrime
    exact isReduced_of_injective (stalkEquivAtPrime c p).toRingHom (stalkEquivAtPrime c p).injective
  exact isReduced_of_isReduced_stalk X0

/-- The generic point `⊥` of `X0 = Proj 𝒜`. -/
noncomputable def genericPt : X0 where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hmem : gen8 0 ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne 𝒜 (gen8_mem 0) (by norm_num : (1 : ℕ) ≠ 0)
    have h0 : gen8 0 = 0 := Ideal.mem_bot.mp (h hmem)
    have h1 := congrArg (fun x : A => chartEval (0, 0) x.1) h0
    have h2 : chartEval (0, 0) (gen8 0).1 = 1 := chartEval_chartGen (0, 0)
    rw [h2] at h1
    exact one_ne_zero h1

instance instIrreducibleSpaceX0 : IrreducibleSpace X0 where
  toNonempty := ⟨genericPt⟩
  isPreirreducible_univ := by
    intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    have hgen : ∀ (W : Set X0), IsOpen W → ∀ z ∈ W, genericPt ∈ W := by
      intro W hW z hz
      obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfW⟩ :=
        (Proj.isBasis_basicOpen 𝒜).exists_subset_of_mem_open hz hW
      apply hfW
      change f ∉ (⊥ : Ideal A)
      intro hf0
      exact hzf (Ideal.mem_bot.mp hf0 ▸ zero_mem _)
    exact ⟨genericPt, trivial, hgen U hU x hxU, hgen V hV y hyV⟩

instance instIsIntegralX0 : IsIntegral X0 := isIntegral_of_irreducibleSpace_of_isReduced X0

instance instLocallyOfFiniteType_π : LocallyOfFiniteType π := by
  unfold π; infer_instance

instance instIsLocallyNoetherianX0 : IsLocallyNoetherian X0 :=
  LocallyOfFiniteType.isLocallyNoetherian π

instance instIsSeparatedX0 : Scheme.IsSeparated X0 := inferInstance

instance instIsProper_π : IsProper π := by
  unfold π; infer_instance

instance instSmooth_π : Smooth π := by
  let 𝒰 := X0.openCoverOfIsOpenCover chartOpen iSup_chartOpen_eq_top
  have : ∀ c : 𝒰.I₀, IsAffine (𝒰.X c) := fun c => isAffineOpen_chartOpen c
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) 𝒰 fun c => ?_
  rw [← HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0})]
  have h1 : Smooth (chartι c ≫ π) := by
    rw [chartι_comp_π c, HasRingHomProperty.Spec_iff (P := @Smooth.{0}), CommRingCat.hom_ofHom]
    rw [show (MvPolynomial.C : ℂ →+* P3) = algebraMap ℂ P3 from rfl, RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  have h2 : (chartOpen c).ι ≫ π = (chartIsoSpecP3 c).hom ≫ (chartι c ≫ π) := by
    simp [chartι]
  change Smooth ((chartOpen c).ι ≫ π)
  rw [h2]
  exact smooth_comp (chartIsoSpecP3 c).hom (chartι c ≫ π)

/-- Surjective graded ring hom `ℂ[Z₀, …, Z₇] →+*ᵍ A` sending `Z_k ↦ gen8 k`. -/
noncomputable def projHom :
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) :=
      MvPolynomial.gradedAlgebra (σ := Fin 8) (R := ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) →+*ᵍ 𝒜 where
  toRingHom := MvPolynomial.eval₂Hom (algebraMap ℂ A) gen8
  map_mem {d p} hp := by
    rw [p.as_sum, map_sum]
    refine sum_mem fun s hs => ?_
    have hdeg : (∑ i ∈ s.support, s i) = d := by
      have h := hp (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    have hmon : MvPolynomial.eval₂Hom (algebraMap ℂ A) gen8 (MvPolynomial.monomial s (p.coeff s)) =
        algebraMap ℂ A (p.coeff s) * s.prod (fun i e => gen8 i ^ e) := by
      simp [MvPolynomial.eval₂Hom_monomial]
    rw [hmon]
    have hc : algebraMap ℂ A (p.coeff s) ∈ 𝒜 0 := (eZero (p.coeff s)).2
    have hprod : s.prod (fun i e => gen8 i ^ e) ∈ 𝒜 (∑ i ∈ s.support, s i) := by
      rw [Finsupp.prod]
      induction s.support using Finset.induction_on with
      | empty => simpa using (SetLike.GradedOne.one_mem (A := 𝒜))
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_mem : gen8 a ^ s a ∈ 𝒜 (s a) := by
          simpa using SetLike.pow_mem_graded (s a) (gen8_mem a)
        exact SetLike.mul_mem_graded ha_mem ih
    simpa [hdeg, zero_add] using SetLike.mul_mem_graded hc hprod

lemma projHom_surjective : Function.Surjective projHom.toRingHom := by
  intro x
  have hx : x ∈ Algebra.adjoin ↥(𝒜 0) (Set.range gen8) := by
    rw [adjoin_gen8_eq_top]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact ⟨MvPolynomial.X k, by simp [projHom]⟩
  | algebraMap r =>
    refine ⟨MvPolynomial.C (eZero.symm r), ?_⟩
    rw [projHom, MvPolynomial.eval₂Hom_C]
    apply Subtype.ext
    change MvPolynomial.C (eZero.symm r) = r.1.1
    exact congrArg (fun z : ↥(𝒜 0) => z.1.1) (eZero.apply_symm_apply r)
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ a b⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy; obtain ⟨b, rfl⟩ := hz
    exact ⟨a * b, map_mul _ a b⟩

lemma projHom_surjective_homogeneous {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) :
    ∃ p : MvPolynomial (Fin 8) ℂ, p ∈ MvPolynomial.homogeneousSubmodule (Fin 8) ℂ d ∧
      projHom p = x := by
  obtain ⟨q, hq⟩ := projHom_surjective x
  refine ⟨MvPolynomial.homogeneousComponent d q, MvPolynomial.homogeneousComponent_mem d q, ?_⟩
  let : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) :=
    MvPolynomial.gradedAlgebra (σ := Fin 8) (R := ℂ)
  have hdec := DirectSum.sum_support_decompose
    (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q
  have hmap : projHom q = ∑ i ∈ (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q).support,
      projHom (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q i : _) := by
    conv_lhs => rw [← hdec]
    rw [map_sum]
  have hcomp : ∀ i, projHom (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q i : _) ∈ 𝒜 i :=
    fun i => projHom.map_mem (DirectSum.decompose _ q i).2
  have hproj := congrArg (fun z : A => (DirectSum.decomposeAddEquiv 𝒜 z d : A)) (hq.symm.trans hmap)
  rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum] at hproj
  have hlhs : (DirectSum.decomposeAddEquiv 𝒜 x d : A) = x := by
    change (DirectSum.decompose 𝒜 x d : A) = x
    rw [DirectSum.decompose_of_mem_same 𝒜 hx]
  rw [hlhs] at hproj
  have hsum : (∑ i ∈ (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q).support,
      (DirectSum.decomposeAddEquiv 𝒜 (projHom (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q i : _)) d : A)) =
      projHom (MvPolynomial.homogeneousComponent d q) := by
    by_cases hd : d ∈ (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q).support
    · rw [Finset.sum_eq_single d]
      · change (DirectSum.decompose 𝒜 _ d : A) = _
        rw [DirectSum.decompose_of_mem_same 𝒜 (hcomp d)]
        congr 1
        exact MvPolynomial.decomposition.decompose'_apply q d
      · intro i _ hid
        change (DirectSum.decompose 𝒜 _ d : A) = 0
        exact DirectSum.decompose_of_mem_ne 𝒜 (hcomp i) hid
      · intro hnot; exact absurd hd hnot
    · have h0 : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q d = 0 :=
        DFinsupp.notMem_support_iff.mp hd
      have hc0 : MvPolynomial.homogeneousComponent d q = 0 := by
        rw [← MvPolynomial.decomposition.decompose'_apply q d]
        change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) q d :
          ↥(MvPolynomial.homogeneousSubmodule (Fin 8) ℂ d)) : MvPolynomial (Fin 8) ℂ) = 0
        rw [h0]; rfl
      rw [hc0, map_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hid : i ≠ d := fun h => hd (h ▸ hi)
      change (DirectSum.decompose 𝒜 _ d : A) = 0
      exact DirectSum.decompose_of_mem_ne 𝒜 (hcomp i) hid
  exact (hproj.trans hsum).symm

lemma isProjectiveOverC_π : OMA.S_mo_167929.IsProjectiveOverC π := by
  refine ⟨7, ?_⟩
  let : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) :=
    MvPolynomial.gradedAlgebra (σ := Fin 8) (R := ℂ)
  have hirr : HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ)).map projHom := by
    change (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ _
    refine (HomogeneousIdeal.toIdeal_irrelevant_le 𝒜).mpr fun d hd x hx => ?_
    obtain ⟨p, hp, rfl⟩ := projHom_surjective_homogeneous hx
    have hpirr : p ∈ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne _ hp (Nat.ne_of_gt hd)
    exact Ideal.mem_map_of_mem _ hpirr
  let ι : X0 ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) := Proj.map projHom hirr
  refine ⟨ι, ?_, ?_⟩
  · -- IsClosedImmersion ι
    have hcov : ⨆ k : Fin 8,
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) (X k) = ⊤ := by
      refine Proj.iSup_basicOpen_eq_top' _ (fun k => X k)
        (fun k => ⟨1, MvPolynomial.isHomogeneous_X ℂ k⟩) ?_
      rw [eq_top_iff]
      intro p hp_top
      clear hp_top
      induction p using MvPolynomial.induction_on with
      | C a =>
        exact Subalgebra.algebraMap_mem _
          (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 8) ℂ 0))
      | add p q hp hq => exact add_mem hp hq
      | mul_X p k hp => exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion.{0}) (f := ι) _ hcov]
    intro k
    have hk1 : (X k : MvPolynomial (Fin 8) ℂ) ∈ MvPolynomial.homogeneousSubmodule (Fin 8) ℂ 1 :=
      MvPolynomial.isHomogeneous_X ℂ k
    have hfk1 : projHom (X k) ∈ 𝒜 1 := projHom.map_mem hk1
    have hpre : ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) (X k) =
        Proj.basicOpen 𝒜 (projHom (X k)) := rfl
    have hsq := Proj.awayι_comp_map projHom hirr Nat.one_pos (X k) hk1
    have hsurj : Function.Surjective (Away.map projHom (X k)) := by
      intro z
      obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective _ hfk1
      obtain ⟨p, hp, hpx⟩ := projHom_surjective_homogeneous hx
      refine ⟨Away.mk (MvPolynomial.homogeneousSubmodule (Fin 8) ℂ) hk1 n p hp, ?_⟩
      rw [Away.map_mk]
      congr 1
    have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map projHom (X k)))) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    have hres : (Proj.basicOpenIsoSpec 𝒜 (projHom (X k)) hfk1 Nat.one_pos).inv ≫
        (Scheme.isoOfEq X0 hpre).inv ≫ (ι ∣_ Proj.basicOpen _ (X k)) ≫
        (Proj.basicOpenIsoSpec _ (X k) hk1 Nat.one_pos).hom =
        Spec.map (CommRingCat.ofHom (Away.map projHom (X k))) := by
      rw [← cancel_mono (Proj.basicOpenIsoSpec _ (X k) hk1 Nat.one_pos).inv,
        ← cancel_mono (Proj.basicOpen _ (X k)).ι]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, morphismRestrict_ι,
        Scheme.isoOfEq_inv_ι_assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
        Proj.basicOpenIsoSpec_inv_ι]
      exact hsq
    have hcl' : IsClosedImmersion
        ((Proj.basicOpenIsoSpec 𝒜 (projHom (X k)) hfk1 Nat.one_pos).inv ≫
          (Scheme.isoOfEq X0 hpre).inv ≫ (ι ∣_ Proj.basicOpen _ (X k)) ≫
          (Proj.basicOpenIsoSpec _ (X k) hk1 Nat.one_pos).hom) := by
      rw [hres]; exact hcl
    have hcl'' := (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion.{0})
      (Proj.basicOpenIsoSpec 𝒜 (projHom (X k)) hfk1 Nat.one_pos).inv _).mp hcl'
    have hcl''' := (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion.{0})
      (Scheme.isoOfEq X0 hpre).inv _).mp hcl''
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion.{0})
      _ (Proj.basicOpenIsoSpec _ (X k) hk1 Nat.one_pos).hom).mp hcl'''
  · -- Commutativity over Spec ℂ
    have hfk : ∀ c : Fin 2 × Fin 3, projHom (X (chartIdx c)) = chartGen c :=
      fun c => by simp [projHom, chartGen]
    have hcov' : ⨆ c : Fin 2 × Fin 3, Proj.basicOpen 𝒜 (projHom (X (chartIdx c))) = ⊤ := by
      simpa [hfk] using iSup_chartOpen_eq_top
    apply (X0.openCoverOfIsOpenCover
      (fun c : Fin 2 × Fin 3 => Proj.basicOpen 𝒜 (projHom (X (chartIdx c)))) hcov').hom_ext
    intro (c : Fin 2 × Fin 3)
    have hk1 : (X (chartIdx c) : MvPolynomial (Fin 8) ℂ) ∈
        MvPolynomial.homogeneousSubmodule (Fin 8) ℂ 1 := MvPolynomial.isHomogeneous_X ℂ _
    have hfk1 : projHom (X (chartIdx c)) ∈ 𝒜 1 := projHom.map_mem hk1
    change (Proj.basicOpen 𝒜 (projHom (X (chartIdx c)))).ι ≫ _ =
      (Proj.basicOpen 𝒜 (projHom (X (chartIdx c)))).ι ≫ π
    rw [← cancel_epi (Proj.basicOpenIsoSpec 𝒜 (projHom (X (chartIdx c))) hfk1 Nat.one_pos).inv,
      ← Category.assoc, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι,
      Proj.basicOpenIsoSpec_inv_ι_assoc]
    rw [Category.assoc, Proj.awayι_comp_map_assoc projHom hirr Nat.one_pos (X (chartIdx c)) hk1,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
      π, eZeroSpecIso, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    congr 1
    ext a
    change (HomogeneousLocalization.map projHom
        (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp⟩)
        (HomogeneousLocalization.mk
          { deg := 0
            num := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C (Fin 8) a⟩
            den := 1
            den_mem := Submonoid.one_mem _ })).val =
      (HomogeneousLocalization.mk
        { deg := 0
          num := eZero a
          den := 1
          den_mem := Submonoid.one_mem _ }).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk]
    congr 1
    · exact MvPolynomial.eval₂Hom_C (algebraMap ℂ A) gen8 a
    · exact Subtype.ext (map_one projHom)

lemma topologicalKrullDim_X0 : topologicalKrullDim X0 = (3 : WithBot ℕ∞) := by
  have hdimP3 : topologicalKrullDim (Spec (CommRingCat.of P3)) = (3 : WithBot ℕ∞) := by
    change topologicalKrullDim (PrimeSpectrum P3) = 3
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  have hdimChart : ∀ c : Fin 2 × Fin 3, topologicalKrullDim (chartOpen c) = (3 : WithBot ℕ∞) := by
    intro c
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (chartIsoSpecP3 c).hom.homeomorph.isHomeomorph]
    exact hdimP3
  apply le_antisymm
  · rw [topologicalKrullDim, Order.krullDim]
    refine iSup_le fun p => ?_
    obtain ⟨x, hx⟩ := p 0 |>.isIrreducible.nonempty
    obtain ⟨c, hxc⟩ := exists_chart_mem x
    have hmap : ∀ i,
        IsIrreducible ((Subtype.val : ↥(chartOpen c : Set X0) → X0) ⁻¹' (p i : Set X0)) := by
      intro i
      refine ⟨⟨⟨x, hxc⟩, p.monotone (Fin.zero_le i) hx⟩, fun U V hU hV hU' hV' => ?_⟩
      rw [isOpen_induced_iff] at hU hV
      obtain ⟨U', hU'o, rfl⟩ := hU
      obtain ⟨V', hV'o, rfl⟩ := hV
      obtain ⟨⟨u, hu1⟩, hu2, hu3⟩ := hU'
      obtain ⟨⟨v, hv1⟩, hv2, hv3⟩ := hV'
      obtain ⟨w, hw1, hw2, hw3⟩ := (p i).isIrreducible.isPreirreducible
        (U' ∩ (chartOpen c : Set X0)) (V' ∩ (chartOpen c : Set X0))
        (hU'o.inter (chartOpen c).2) (hV'o.inter (chartOpen c).2)
        ⟨u, hu2, hu3, hu1⟩ ⟨v, hv2, hv3, hv1⟩
      exact ⟨⟨w, hw2.2⟩, hw1, hw2.1, hw3.1⟩
    let q : LTSeries (IrreducibleCloseds (chartOpen c)) :=
      { length := p.length
        toFun := fun i =>
          { carrier := (Subtype.val : ↥(chartOpen c : Set X0) → X0) ⁻¹' (p i : Set X0)
            isIrreducible' := hmap i
            isClosed' := (p i).isClosed.preimage continuous_subtype_val }
        step := fun i => by
          have hlt : p i.castSucc < p i.succ := p.step i
          refine lt_of_le_of_ne (Set.preimage_mono hlt.le) fun heq => hlt.ne ?_
          apply IrreducibleCloseds.ext
          have heq_mem : ∀ z : chartOpen c,
              (z : X0) ∈ (p i.castSucc : Set X0) ↔ (z : X0) ∈ (p i.succ : Set X0) := fun z =>
            iff_of_eq (congrArg (fun S : Set (chartOpen c) => z ∈ S) heq)
          have hcl : ∀ j, closure ((p j : Set X0) ∩ (chartOpen c : Set X0)) = (p j : Set X0) := by
            intro j
            have hne : ((p j : Set X0) ∩ (chartOpen c : Set X0)).Nonempty :=
              ⟨x, p.monotone (Fin.zero_le j) hx, hxc⟩
            apply subset_antisymm
            · exact closure_minimal Set.inter_subset_left (p j).isClosed
            · intro y hy
              rw [mem_closure_iff]
              intro o ho hyo
              have hne1 : ((p j : Set X0) ∩ o).Nonempty := ⟨y, hy, hyo⟩
              obtain ⟨z, hz1, hz2, hz3⟩ :=
                (p j).isIrreducible.isPreirreducible o (chartOpen c) ho (chartOpen c).2 hne1 hne
              exact ⟨z, hz2, hz1, hz3⟩
          have hinter : (p i.castSucc : Set X0) ∩ (chartOpen c : Set X0) =
              (p i.succ : Set X0) ∩ (chartOpen c : Set X0) := by
            ext y
            constructor <;> rintro ⟨hy1, hy2⟩
            · exact ⟨(heq_mem ⟨y, hy2⟩).mp hy1, hy2⟩
            · exact ⟨(heq_mem ⟨y, hy2⟩).mpr hy1, hy2⟩
          rw [← hcl i.castSucc, ← hcl i.succ, hinter] }
    have hq_le : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim (chartOpen c) :=
      le_iSup (fun r : LTSeries (IrreducibleCloseds (chartOpen c)) => (r.length : WithBot ℕ∞)) q
    simpa [q, hdimChart c] using hq_le
  · rw [← hdimChart (0, 0)]
    exact topologicalKrullDim_subspace_le X0 (chartOpen (0, 0))

/-- Localization of any UFD at a height-1 prime ideal is a DVR. -/
lemma isDiscreteValuationRing_atPrime_of_height_one {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : Ideal R) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hp_ne_bot : p ≠ ⊥ := by
    intro h0
    have : (⊥ : Ideal R).height = 0 := Ideal.height_bot
    rw [h0, this] at hp
    exact zero_ne_one hp
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp_ne_bot
  obtain ⟨ϖ, hϖ_prime, hϖp⟩ : ∃ ϖ : R, Prime ϖ ∧ ϖ ∈ p := by
    obtain ⟨f, hf_prime, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha0
    have hprod : f.prod ∈ p := by
      obtain ⟨u, hu⟩ := hfa
      have : (u : R) * f.prod = a := by simpa [mul_comm] using hu
      rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹_›).mp (this.symm ▸ hap) with hu' | hf'
      · exact absurd (Ideal.eq_top_of_isUnit_mem p hu' u.isUnit) (Ideal.IsPrime.ne_top ‹_›)
      · exact hf'
    have hex : ∀ (g : Multiset R), g.prod ∈ p → ∃ ϖ ∈ g, ϖ ∈ p := by
      intro g
      induction g using Multiset.induction_on with
      | empty =>
        intro h1
        exact absurd (Ideal.eq_top_of_isUnit_mem p (by simpa using h1) isUnit_one)
          (Ideal.IsPrime.ne_top ‹_›)
      | cons b s ih =>
        intro h1
        rw [Multiset.prod_cons] at h1
        rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹_›).mp h1 with hb | hs
        · exact ⟨b, Multiset.mem_cons_self b s, hb⟩
        · obtain ⟨ϖ, hϖs, hϖp⟩ := ih hs
          exact ⟨ϖ, Multiset.mem_cons_of_mem hϖs, hϖp⟩
    obtain ⟨ϖ, hϖf, hϖp⟩ := hex f hprod
    exact ⟨ϖ, hf_prime ϖ hϖf, hϖp⟩
  have hspan_prime : (Ideal.span {ϖ}).IsPrime :=
    (Ideal.span_singleton_prime hϖ_prime.ne_zero).mpr hϖ_prime
  have hspan_eq : Ideal.span {ϖ} = p := by
    have hle : Ideal.span {ϖ} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖp)
    have hne : Ideal.span {ϖ} ≠ ⊥ := by
      intro h0
      exact hϖ_prime.ne_zero (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (Set.mem_singleton ϖ)))
    by_contra hneq
    have hlt1 : (⊥ : Ideal R) < Ideal.span {ϖ} := lt_of_le_of_ne bot_le hne.symm
    have hlt2 : Ideal.span {ϖ} < p := lt_of_le_of_ne hle hneq
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {ϖ}).height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt1
      simpa [Ideal.height_bot] using this
    have h2 : (2 : ℕ∞) ≤ p.height := by
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt2
      have h1' : (1 : ℕ∞) + 1 ≤ (Ideal.span {ϖ}).height + 1 := add_le_add h1 le_rfl
      exact le_trans (by norm_num) (le_trans h1' this)
    rw [hp] at h2
    norm_num at h2
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  let ϖL : Localization.AtPrime p := algebraMap R (Localization.AtPrime p) ϖ
  have hϖL_nu : ¬ IsUnit ϖL := by
    rintro ⟨u, hu⟩
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective p.primeCompl
      ((u⁻¹ : (Localization.AtPrime p)ˣ) : Localization.AtPrime p)
    change IsLocalization.mk' (Localization.AtPrime p) b s = ↑u⁻¹ at hbs
    have hmul : ϖL * IsLocalization.mk' (Localization.AtPrime p) b s = 1 := by
      rw [hbs, ← hu, Units.mul_inv]
    rw [show ϖL = IsLocalization.mk' (Localization.AtPrime p) ϖ (1 : p.primeCompl) from
        (IsLocalization.mk'_one _ ϖ).symm,
      ← IsLocalization.mk'_mul, one_mul,
      show (1 : Localization.AtPrime p) =
        IsLocalization.mk' (Localization.AtPrime p) (1 : R) (1 : p.primeCompl) from by
        rw [IsLocalization.mk'_one, map_one],
      IsLocalization.mk'_eq_iff_eq (M := p.primeCompl) (S := Localization.AtPrime p)] at hmul
    have heq := IsLocalization.injective (Localization.AtPrime p)
      p.primeCompl_le_nonZeroDivisors hmul
    simp only [Submonoid.coe_one, one_mul, mul_one] at heq
    have hsp : (s : R) ∈ p := heq ▸ Ideal.mul_mem_right b p hϖp
    exact s.2 hsp
  have hϖL_ne0 : ϖL ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).mpr
      hϖ_prime.ne_zero
  have hϖL_prime : Prime ϖL := by
    refine ⟨hϖL_ne0, hϖL_nu, fun x y hxy => ?_⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨⟨c, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    change IsLocalization.mk' (Localization.AtPrime p) a s *
        IsLocalization.mk' (Localization.AtPrime p) b t =
        ϖL * IsLocalization.mk' (Localization.AtPrime p) c u at hz
    rw [← IsLocalization.mk'_mul,
      show ϖL = IsLocalization.mk' (Localization.AtPrime p) ϖ (1 : p.primeCompl) from
        (IsLocalization.mk'_one _ ϖ).symm,
      ← IsLocalization.mk'_mul,
      IsLocalization.mk'_eq_iff_eq (M := p.primeCompl) (S := Localization.AtPrime p)] at hz
    have heq := IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors hz
    simp only [Submonoid.coe_mul, one_mul] at heq
    have hdvd : ϖ ∣ (u : R) * (a * b) := ⟨(s : R) * (t : R) * c, by rw [heq]; ring⟩
    rcases hϖ_prime.dvd_or_dvd hdvd with hu | hab
    · exfalso
      obtain ⟨r, hr⟩ := hu
      exact u.2 (hr ▸ Ideal.mul_mem_right r p hϖp)
    · rcases hϖ_prime.dvd_or_dvd hab with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · left
        refine ⟨IsLocalization.mk' (Localization.AtPrime p) a' s, ?_⟩
        change IsLocalization.mk' (Localization.AtPrime p) (ϖ * a') s = _
        rw [show ϖL = IsLocalization.mk' (Localization.AtPrime p) ϖ (1 : p.primeCompl) from
          (IsLocalization.mk'_one _ ϖ).symm, ← IsLocalization.mk'_mul, one_mul]
      · right
        refine ⟨IsLocalization.mk' (Localization.AtPrime p) b' t, ?_⟩
        change IsLocalization.mk' (Localization.AtPrime p) (ϖ * b') t = _
        rw [show ϖL = IsLocalization.mk' (Localization.AtPrime p) ϖ (1 : p.primeCompl) from
          (IsLocalization.mk'_one _ ϖ).symm, ← IsLocalization.mk'_mul, one_mul]
  refine ⟨ϖL, hϖL_prime.irreducible, fun {x} hx => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  have ha0' : a ≠ 0 := by
    intro h0; subst h0; exact hx (IsLocalization.mk'_zero s)
  have hfac : ∀ (r : R), r ≠ 0 → ∃ (k : ℕ) (b : R), ¬ ϖ ∣ b ∧ r = ϖ ^ k * b := by
    intro r
    induction r using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h0; exact absurd rfl h0
    | unit u hu =>
      intro _
      refine ⟨0, u, ?_, by simp⟩
      intro hd; exact hϖ_prime.not_isUnit (isUnit_of_dvd_unit hd hu)
    | mul r' q _ hq ih =>
      intro hrq
      have hr0 : r' ≠ 0 := right_ne_zero_of_mul hrq
      obtain ⟨k, b, hb, rfl⟩ := ih hr0
      by_cases hqϖ : ϖ ∣ q
      · obtain ⟨u, rfl⟩ := hqϖ
        have hu : IsUnit u := (hq.isUnit_or_isUnit rfl).resolve_left hϖ_prime.not_isUnit
        refine ⟨k + 1, u * b, ?_, by rw [pow_succ]; ring⟩
        intro hd
        rcases hϖ_prime.dvd_or_dvd hd with h1 | h2
        · exact hϖ_prime.not_isUnit (isUnit_of_dvd_unit h1 hu)
        · exact hb h2
      · refine ⟨k, q * b, ?_, by ring⟩
        intro hd
        rcases hϖ_prime.dvd_or_dvd hd with h1 | h2
        · exact hqϖ h1
        · exact hb h2
  obtain ⟨k, b, hb, rfl⟩ := hfac a ha0'
  have hbp : b ∉ p := by
    rw [← hspan_eq, Ideal.mem_span_singleton]
    exact hb
  have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime p) b s) := by
    refine ⟨⟨IsLocalization.mk' (Localization.AtPrime p) b s,
      IsLocalization.mk' (Localization.AtPrime p) (s : R) (⟨b, hbp⟩ : p.primeCompl), ?_, ?_⟩, rfl⟩
    · rw [← IsLocalization.mk'_mul,
        show (1 : Localization.AtPrime p) =
          IsLocalization.mk' (Localization.AtPrime p) (1 : R) (1 : p.primeCompl) from by
          rw [IsLocalization.mk'_one, map_one],
        IsLocalization.mk'_eq_iff_eq (M := p.primeCompl) (S := Localization.AtPrime p)]
      congr 1; simp [mul_comm]
    · rw [← IsLocalization.mk'_mul,
        show (1 : Localization.AtPrime p) =
          IsLocalization.mk' (Localization.AtPrime p) (1 : R) (1 : p.primeCompl) from by
          rw [IsLocalization.mk'_one, map_one],
        IsLocalization.mk'_eq_iff_eq (M := p.primeCompl) (S := Localization.AtPrime p)]
      congr 1; simp [mul_comm]
  refine ⟨k, hu.unit, ?_⟩
  change ϖL ^ k * IsLocalization.mk' (Localization.AtPrime p) b s =
    IsLocalization.mk' (Localization.AtPrime p) (ϖ ^ k * b) s
  rw [show ϖL = IsLocalization.mk' (Localization.AtPrime p) ϖ (1 : p.primeCompl) from
      (IsLocalization.mk'_one _ ϖ).symm,
    ← IsLocalization.mk'_pow, ← IsLocalization.mk'_mul, one_pow, one_mul]

lemma hDVR_X0 : ∀ z : X0, Order.coheight z = 1 → IsDiscreteValuationRing (X0.presheaf.stalk z) := by
  intro z hz
  obtain ⟨c, p, rfl⟩ := exists_chartι_eq z
  let : p.asIdeal.IsPrime := p.isPrime
  have hp : p.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight (CommRingCat.of P3) p, ← coheight_eq_of_isOpenImmersion (chartι c)]
    exact hz
  have : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
    isDiscreteValuationRing_atPrime_of_height_one p.asIdeal hp
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (stalkEquivAtPrime c p).symm

/-! ### Section 3: Function field, orders of vanishing, and the 5 prime divisors -/

lemma chartGen_ne_zero (c : Fin 2 × Fin 3) : chartGen c ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x : A => chartEval c x.1) h0
  rw [chartEval_chartGen c] at h1
  exact one_ne_zero h1

lemma genericPt_mem_chartOpen (c : Fin 2 × Fin 3) : genericPt ∈ chartOpen c := by
  change chartGen c ∉ (⊥ : Ideal A)
  rw [Ideal.mem_bot]
  exact chartGen_ne_zero c

instance instNonempty_chartOpen (c : Fin 2 × Fin 3) : Nonempty (chartOpen c) :=
  ⟨⟨genericPt, genericPt_mem_chartOpen c⟩⟩

/-- Canonical isomorphism `P3 ≅ Γ(X0, chartOpen c)`. -/
noncomputable def chartSecIso (c : Fin 2 × Fin 3) :
    CommRingCat.of P3 ≅ Γ(X0, chartOpen c) :=
  (chartEquivIso c).symm ≪≫ Proj.basicOpenIsoAway 𝒜 (chartGen c) (chartGen_mem c) Nat.one_pos

noncomputable def chartSec (c : Fin 2 × Fin 3) : P3 ≃+* Γ(X0, chartOpen c) :=
  (chartSecIso c).commRingCatIsoToRingEquiv

/-- Canonical embedding `P3 →+* X0.functionField` from the `c`-th chart. -/
noncomputable def chartToFF (c : Fin 2 × Fin 3) : P3 →+* X0.functionField :=
  (X0.germToFunctionField (chartOpen c)).hom.comp (chartSec c).toRingHom

lemma chartToFF_injective (c : Fin 2 × Fin 3) : Function.Injective (chartToFF c) :=
  (X0.germToFunctionField_injective (chartOpen c)).comp (chartSec c).injective

lemma chartToFF_ne_zero (c : Fin 2 × Fin 3) {r : P3} (hr : r ≠ 0) : chartToFF c r ≠ 0 :=
  (map_ne_zero_iff (chartToFF c) (chartToFF_injective c)).mpr hr

/-- Compatibility of `chartSec` with `stalkEquivAtPrime`: the germ of `chartSec c r` at
`chartι c p` maps to `algebraMap P3 (Localization.AtPrime p.asIdeal) r`. -/
lemma stalkEquivAtPrime_germ_chartSec (c : Fin 2 × Fin 3) (p : Spec (CommRingCat.of P3)) (r : P3) :
    letI : p.asIdeal.IsPrime := p.isPrime
    stalkEquivAtPrime c p
      (X0.presheaf.germ (chartOpen c) (chartι c p)
        (by rw [← opensRange_chartι c]; exact Set.mem_range_self p) (chartSec c r)) =
    algebraMap P3 (Localization.AtPrime p.asIdeal) r := by
  let : p.asIdeal.IsPrime := p.isPrime
  have hle : ⊤ ≤ chartι c ⁻¹ᵁ chartOpen c := by
    rw [← opensRange_chartι c]
    exact fun x _ => Set.mem_range_self x
  have happ : (chartSecIso c).hom ≫ (chartι c).appLE (chartOpen c) ⊤ hle =
      (Scheme.ΓSpecIso (CommRingCat.of P3)).inv := by
    have h1 : (chartι c).appLE (chartOpen c) ⊤ hle =
        (chartOpen c).topIso.inv ≫ (chartIsoSpecP3 c).inv.appTop := by
      have hle' : ⊤ ≤ ((chartIsoSpecP3 c).inv ≫ (chartOpen c).ι) ⁻¹ᵁ chartOpen c := hle
      change ((chartIsoSpecP3 c).inv ≫ (chartOpen c).ι).appLE (chartOpen c) ⊤ hle' = _
      rw [← Scheme.Hom.appLE_comp_appLE (chartIsoSpecP3 c).inv (chartOpen c).ι
        (chartOpen c) ⊤ ⊤ (by simp) (by simp)]
      have hL : (chartOpen c).ι.appLE (chartOpen c) ⊤ (by simp) = (chartOpen c).topIso.inv := by
        rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
        exact congrArg (fun φ : (chartOpen c).ι ''ᵁ ⊤ ⟶ chartOpen c => X0.presheaf.map φ.op)
          (Subsingleton.elim _ _)
      have hR : (chartIsoSpecP3 c).inv.appLE ⊤ ⊤ (by simp) = (chartIsoSpecP3 c).inv.appTop := by
        simpa [Scheme.Hom.appTop] using
          Scheme.Hom.appLE_eq_app (chartIsoSpecP3 c).inv (U := ⊤)
      rw [hL, hR]
    have h2 : (chartIsoSpecP3 c).hom.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of P3)).hom ≫ (chartSecIso c).hom ≫
          (chartOpen c).topIso.inv := by
      have hcomp : (chartIsoSpecP3 c).hom =
          Proj.basicOpenToSpec 𝒜 (chartGen c) ≫ Spec.map (chartEquivInv c) := rfl
      have hspec : (Spec.map (chartEquivInv c)).appTop =
          ((Scheme.ΓSpecIso (CommRingCat.of P3)).hom ≫ chartEquivInv c) ≫
            (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 (chartGen c)))).inv :=
        (Iso.eq_comp_inv _).mpr (Scheme.ΓSpecIso_naturality (chartEquivInv c))
      rw [hcomp, Scheme.Hom.comp_appTop, hspec, Category.assoc, Category.assoc]
      have hbt : (Proj.basicOpenToSpec 𝒜 (chartGen c)).appTop =
          (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 (chartGen c)))).hom ≫
            Proj.awayToSection 𝒜 (chartGen c) ≫
              (Proj.basicOpen 𝒜 (chartGen c)).topIso.inv :=
        Proj.basicOpenToSpec_app_top 𝒜 (chartGen c)
      rw [hbt, Iso.inv_hom_id_assoc]
      rfl
    have h3 : (chartIsoSpecP3 c).hom.appTop ≫ (chartIsoSpecP3 c).inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
    rw [h1, ← Category.assoc]
    have h4 : (chartSecIso c).hom ≫ (chartOpen c).topIso.inv =
        (Scheme.ΓSpecIso (CommRingCat.of P3)).inv ≫ (chartIsoSpecP3 c).hom.appTop := by
      rw [h2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h4, Category.assoc, h3, Category.comp_id]
  have hx : chartι c p ∈ chartOpen c := by
    rw [← opensRange_chartι c]; exact Set.mem_range_self p
  have hcomp : (chartSecIso c).hom ≫
      X0.presheaf.germ (chartOpen c) (chartι c p) hx ≫
      (chartι c).stalkMap p ≫ (Spec.stalkIso (CommRingCat.of P3) p).hom =
      CommRingCat.ofHom (algebraMap P3 (Localization.AtPrime p.asIdeal)) := by
    have hgs : X0.presheaf.germ (chartOpen c) (chartι c p) hx ≫
          (chartι c).stalkMap p =
        (chartι c).appLE (chartOpen c) ⊤ hle ≫
          (Spec (CommRingCat.of P3)).presheaf.germ ⊤ p trivial := by
      rw [Scheme.Hom.appLE, Category.assoc,
        (Spec (CommRingCat.of P3)).presheaf.germ_res (homOfLE hle) p trivial,
        Scheme.Hom.germ_stalkMap (chartι c) (chartOpen c) p hx]
    rw [reassoc_of% hgs, ← Category.assoc, happ]
    erw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  exact congrArg (fun f : CommRingCat.of P3 ⟶ CommRingCat.of (Localization.AtPrime p.asIdeal) =>
    f r) hcomp

/-- Helper `NumDenSameDeg` for `f ∈ 𝒜 d` over `chartGen c ^ d`. -/
noncomputable def mkDeg (c : Fin 2 × Fin 3) {d : ℕ} (f : A) (hf : f ∈ 𝒜 d) :
    NumDenSameDeg 𝒜 (Submonoid.powers (chartGen c)) where
  deg := d
  num := ⟨f, hf⟩
  den := ⟨chartGen c ^ d, by simpa using SetLike.pow_mem_graded d (chartGen_mem c)⟩
  den_mem := ⟨d, rfl⟩

/-- The 3 rational coordinate functions `t, u, v ∈ X0.functionField` from chart `(0, 0)`. -/
noncomputable def ft : X0.functionField := chartToFF (0, 0) (X 0)
noncomputable def fu : X0.functionField := chartToFF (0, 0) (X 1)
noncomputable def fv : X0.functionField := chartToFF (0, 0) (X 2)

lemma ft_ne_zero : ft ≠ 0 := chartToFF_ne_zero (0, 0) (MvPolynomial.X_ne_zero 0)
lemma fu_ne_zero : fu ≠ 0 := chartToFF_ne_zero (0, 0) (MvPolynomial.X_ne_zero 1)
lemma fv_ne_zero : fv ≠ 0 := chartToFF_ne_zero (0, 0) (MvPolynomial.X_ne_zero 2)

lemma fu_add_fv_ne_zero : fu + fv ≠ 0 := by
  rw [fu, fv, ← map_add]
  apply chartToFF_ne_zero (0, 0)
  intro h0
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h0
  have h12 : (Finsupp.single (2 : Fin 3) 1) ≠ Finsupp.single 1 1 := fun h => by
    have := congrArg (fun s : Fin 3 →₀ ℕ => s 1) h
    simp at this
  simp [MvPolynomial.coeff_X, h12] at h1

/-- Master chart-transition identity: for any homogeneous `f ∈ 𝒜 d` and any chart `c`,
`(f / f_c^d) * (f_c / f_{0,0})^d = f / f_{0,0}^d` in `X0.functionField`. -/
lemma chartToFF_chartEval_rel (c : Fin 2 × Fin 3) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) :
    chartToFF c (chartEval c f.1) *
      (chartToFF (0, 0) (chartEval (0, 0) (chartGen c).1)) ^ d =
    chartToFF (0, 0) (chartEval (0, 0) f.1) := by
  have hmk : ∀ (c' : Fin 2 × Fin 3) (e : ℕ) (g : A) (hg : g ∈ 𝒜 e),
      chartSec c' (chartEval c' g.1) =
        Proj.awayToSection 𝒜 (chartGen c') (HomogeneousLocalization.mk (mkDeg c' g hg)) := by
    intro c' e g hg
    change Proj.awayToSection 𝒜 (chartGen c') ((chartEquiv c').symm (chartEval c' g.1)) = _
    congr 1
    apply (chartEquiv c').injective
    rw [(chartEquiv c').apply_symm_apply]
    exact (chartBwd_mk c' (mkDeg c' g hg)).symm
  have hpow_eval : (chartToFF (0, 0) (chartEval (0, 0) (chartGen c).1)) ^ d =
      chartToFF (0, 0) (chartEval (0, 0) (chartGen c ^ d : A).1) := by
    rw [SubmonoidClass.coe_pow, map_pow, map_pow]
  rw [hpow_eval]
  change (X0.germToFunctionField (chartOpen c)).hom (chartSec c (chartEval c f.1)) *
      (X0.germToFunctionField (chartOpen (0, 0))).hom
        (chartSec (0, 0) (chartEval (0, 0) (chartGen c ^ d : A).1)) =
    (X0.germToFunctionField (chartOpen (0, 0))).hom (chartSec (0, 0) (chartEval (0, 0) f.1))
  rw [hmk c d f hf,
    hmk (0, 0) d (chartGen c ^ d) (by simpa using SetLike.pow_mem_graded d (chartGen_mem c)),
    hmk (0, 0) d f hf]
  let W : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (chartGen c * chartGen (0, 0))
  have hgenW : genericPt ∈ W := by
    change chartGen c * chartGen (0, 0) ∉ (⊥ : Ideal A)
    rw [Ideal.mem_bot]
    exact mul_ne_zero (chartGen_ne_zero c) (chartGen_ne_zero (0, 0))
  have : Nonempty W := ⟨⟨genericPt, hgenW⟩⟩
  have : Nonempty (Proj.basicOpen 𝒜 (chartGen c)) := instNonempty_chartOpen c
  have : Nonempty (Proj.basicOpen 𝒜 (chartGen (0, 0))) := instNonempty_chartOpen (0, 0)
  have hle1 : W ≤ Proj.basicOpen 𝒜 (chartGen c) :=
    Proj.basicOpen_mono 𝒜 _ _ ⟨chartGen (0, 0), rfl⟩
  have hle2 : W ≤ Proj.basicOpen 𝒜 (chartGen (0, 0)) :=
    Proj.basicOpen_mono 𝒜 _ _ ⟨chartGen c, mul_comm _ _⟩
  have hgerm1 : ∀ (z : Away 𝒜 (chartGen c)),
      (X0.germToFunctionField (chartOpen c)).hom (Proj.awayToSection 𝒜 (chartGen c) z) =
      (X0.germToFunctionField W).hom
        (Proj.awayToSection 𝒜 (chartGen c * chartGen (0, 0))
          (awayMap 𝒜 (chartGen_mem (0, 0)) rfl z)) := by
    intro z
    have h1 := Proj.awayMap_awayToSection 𝒜 (f := chartGen c) (chartGen_mem (0, 0)) rfl
    have h2 : (Proj.awayToSection 𝒜 (chartGen c) ≫
        (Proj 𝒜).presheaf.map (homOfLE hle1).op ≫ (Proj 𝒜).germToFunctionField W) z =
        (Proj.awayToSection 𝒜 (chartGen c) ≫
          (Proj 𝒜).germToFunctionField (Proj.basicOpen 𝒜 (chartGen c))) z := by
      dsimp only [Scheme.germToFunctionField]
      rw [(Proj 𝒜).presheaf.germ_res]
    rw [← Category.assoc, ← h1] at h2
    exact h2.symm
  have hgerm2 : ∀ (z : Away 𝒜 (chartGen (0, 0))),
      (X0.germToFunctionField (chartOpen (0, 0))).hom (Proj.awayToSection 𝒜 (chartGen (0, 0)) z) =
      (X0.germToFunctionField W).hom
        (Proj.awayToSection 𝒜 (chartGen c * chartGen (0, 0))
          (awayMap 𝒜 (chartGen_mem c) (mul_comm _ _) z)) := by
    intro z
    have h1 := Proj.awayMap_awayToSection 𝒜 (f := chartGen (0, 0)) (chartGen_mem c) (mul_comm _ _)
    have h2 : (Proj.awayToSection 𝒜 (chartGen (0, 0)) ≫
        (Proj 𝒜).presheaf.map (homOfLE hle2).op ≫ (Proj 𝒜).germToFunctionField W) z =
        (Proj.awayToSection 𝒜 (chartGen (0, 0)) ≫
          (Proj 𝒜).germToFunctionField (Proj.basicOpen 𝒜 (chartGen (0, 0)))) z := by
      dsimp only [Scheme.germToFunctionField]
      rw [(Proj 𝒜).presheaf.germ_res]
    rw [← Category.assoc, ← h1] at h2
    exact h2.symm
  rw [hgerm1, hgerm2, hgerm2, ← map_mul, ← map_mul]
  congr 2
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  simp only [HomogeneousLocalization.val_awayMap_mk, mkDeg,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, MulMemClass.coe_mul]
  ring

lemma chartEval_00_gen8 : ∀ k : Fin 8,
    chartEval (0, 0) (gen8 k).1 =
      match k with
      | 0 => 1
      | 1 => X 0
      | 2 => X 1
      | 3 => X 0 * X 1
      | 4 => X 0 ^ 2 * X 1
      | 5 => X 2
      | 6 => X 0 * X 2
      | 7 => X 0 ^ 2 * X 2 := by
  intro k
  change chartEval (0, 0) (MvPolynomial.monomial (gen8Exp k) 1) = _
  rw [chartEval_monomial_one]
  fin_cases k <;> simp [chartExp, gen8Exp]

lemma chartToFF_00_chartGen (c : Fin 2 × Fin 3) :
    chartToFF (0, 0) (chartEval (0, 0) (chartGen c).1) =
      match c with
      | (0, 0) => 1
      | (0, 1) => fu
      | (0, 2) => fv
      | (1, 0) => ft
      | (1, 1) => ft ^ 2 * fu
      | (1, 2) => ft ^ 2 * fv := by
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [chartGen, chartIdx, chartEval_00_gen8, ft, fu, fv]

lemma chartToFF_X (c : Fin 2 × Fin 3) (i : Fin 3) :
    chartToFF c (X i) =
      match c, i with
      | (0, 0), 0 => ft
      | (0, 0), 1 => fu
      | (0, 0), 2 => fv
      | (0, 1), 0 => ft
      | (0, 1), 1 => fu⁻¹
      | (0, 1), 2 => fv / fu
      | (0, 2), 0 => ft
      | (0, 2), 1 => fu / fv
      | (0, 2), 2 => fv⁻¹
      | (1, 0), 0 => ft⁻¹
      | (1, 0), 1 => ft * fu
      | (1, 0), 2 => ft * fv
      | (1, 1), 0 => ft⁻¹
      | (1, 1), 1 => (ft * fu)⁻¹
      | (1, 1), 2 => fv / fu
      | (1, 2), 0 => ft⁻¹
      | (1, 2), 1 => fu / fv
      | (1, 2), 2 => (ft * fv)⁻¹ := by
  have ht := ft_ne_zero
  have hu := fu_ne_zero
  have hv := fv_ne_zero
  have hne : chartToFF (0, 0) (chartEval (0, 0) (chartGen c).1) ≠ 0 := by
    rw [chartToFF_00_chartGen c]
    rcases c with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [ht, hu, hv]
  have hrel := chartToFF_chartEval_rel c (gen8_mem (chartVarNumIdx c i))
  simp only [pow_one] at hrel
  have hvar : chartEval c (gen8 (chartVarNumIdx c i)).1 = X i := chartEval_chartVarNum c i
  rw [hvar] at hrel
  apply mul_right_cancel₀ hne
  rw [hrel, chartToFF_00_chartGen c]
  have hft : chartToFF (0, 0) (X 0) = ft := rfl
  have hfu : chartToFF (0, 0) (X 1) = fu := rfl
  have hfv : chartToFF (0, 0) (X 2) = fv := rfl
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    (simp only [chartVarNumIdx, chartEval_00_gen8, map_mul, map_pow, map_one, hft, hfu, hfv] <;>
     field_simp [ht, hu, hv])

/-! ### Section 3b: Primes in `P3`, orders of vanishing, and the 5 prime divisors -/

/-- Set variable `X k` to `0` in `P3`. -/
noncomputable def evalZero (k : Fin 3) : P3 →+* P3 :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = k then 0 else X j)

lemma evalZero_monomial (k : Fin 3) (s : Fin 3 →₀ ℕ) (r : ℂ) :
    evalZero k (MvPolynomial.monomial s r) = if s k = 0 then MvPolynomial.monomial s r else 0 := by
  rw [evalZero, MvPolynomial.eval₂Hom_monomial]
  by_cases hsk : s k = 0
  · rw [if_pos hsk]
    have hprod : (s.prod fun j e => (if j = k then (0 : P3) else X j) ^ e) =
        s.prod fun j e => (X j : P3) ^ e := by
      refine Finsupp.prod_congr fun j hj => ?_
      have hjk : j ≠ k := fun h => by
        subst h; exact (Finsupp.mem_support_iff.mp hj) hsk
      rw [if_neg hjk]
    rw [hprod, ← MvPolynomial.monomial_eq]
  · rw [if_neg hsk]
    have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hsk
    rw [Finsupp.prod, Finset.prod_eq_zero hmem]
    · simp
    · simp [zero_pow hsk]

lemma coeff_evalZero (k : Fin 3) (p : P3) (s : Fin 3 →₀ ℕ) :
    (evalZero k p).coeff s = if s k = 0 then p.coeff s else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases hsk : s k = 0
  · rw [if_pos hsk]
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single s]
      · rw [evalZero_monomial, if_pos hsk, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro t _ hts
        rw [evalZero_monomial]
        split_ifs <;> simp [hts]
      · intro hnot; exact absurd hs hnot
    · rw [MvPolynomial.notMem_support_iff.mp hs]
      apply Finset.sum_eq_zero
      intro t ht
      have hts : t ≠ s := fun h => hs (h ▸ ht)
      rw [evalZero_monomial]
      split_ifs <;> simp [hts]
  · rw [if_neg hsk]
    apply Finset.sum_eq_zero
    intro t _
    rw [evalZero_monomial]
    split_ifs with htk
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hts
      · subst hts; exact absurd htk hsk
      · rfl
    · simp

lemma dvd_X_iff_evalZero (k : Fin 3) (p : P3) : (X k : P3) ∣ p ↔ evalZero k p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    have h0 : evalZero k (X k) = 0 := by simp [evalZero]
    rw [h0, zero_mul]
  · intro h0
    have hpos : ∀ s ∈ p.support, 1 ≤ s k := by
      intro s hs
      have hc := congrArg (MvPolynomial.coeff s) h0
      rw [coeff_evalZero, MvPolynomial.coeff_zero] at hc
      by_contra hlt
      have hsk : s k = 0 := by omega
      rw [if_pos hsk] at hc
      exact MvPolynomial.mem_support_iff.mp hs hc
    refine ⟨∑ s ∈ p.support, MvPolynomial.monomial (s - Finsupp.single k 1) (p.coeff s), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun t => MvPolynomial.monomial t (p.coeff s)) ?_
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hjk : k = j
    · subst hjk; have := hpos s hs; simp; omega
    · simp [hjk]

lemma prime_X (k : Fin 3) : Prime (X k : P3) := by
  refine ⟨MvPolynomial.X_ne_zero k, ?_, ?_⟩
  · intro hu
    have h1 : IsUnit (evalZero k (X k)) := hu.map (evalZero k)
    have h0 : evalZero k (X k) = 0 := by simp [evalZero]
    rw [h0] at h1
    exact not_isUnit_zero h1
  · intro a b hab
    rw [dvd_X_iff_evalZero, map_mul, mul_eq_zero] at hab
    rwa [dvd_X_iff_evalZero, dvd_X_iff_evalZero]

lemma ringEquiv_isUnit_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (x : R) :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

lemma ringEquiv_prime_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (x : R) :
    Prime (e x) ↔ Prime x := by
  constructor
  · rintro ⟨hne, hnu, hmul⟩
    refine ⟨fun h0 => hne (by rw [h0, map_zero]), fun hu => hnu (hu.map e.toRingHom),
      fun a b ⟨q, hq⟩ => ?_⟩
    rcases hmul (e a) (e b) ⟨e q, by rw [← map_mul, ← map_mul, hq]⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; refine ⟨e.symm r, e.injective ?_⟩; rw [map_mul, e.apply_symm_apply, hr]
    · right; refine ⟨e.symm r, e.injective ?_⟩; rw [map_mul, e.apply_symm_apply, hr]
  · rintro ⟨hne, hnu, hmul⟩
    refine ⟨fun h0 => hne (e.injective (by rw [h0, map_zero])),
      fun hu => hnu ((ringEquiv_isUnit_iff e x).mp hu), fun a b ⟨q, hq⟩ => ?_⟩
    have hx : x ∣ e.symm a * e.symm b := ⟨e.symm q, e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, hq])⟩
    rcases hmul (e.symm a) (e.symm b) hx with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; refine ⟨e r, ?_⟩; rw [← map_mul, ← hr, e.apply_symm_apply]
    · right; refine ⟨e r, ?_⟩; rw [← map_mul, ← hr, e.apply_symm_apply]

lemma ringEquiv_irreducible_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (x : R) :
    Irreducible (e x) ↔ Irreducible x := by
  constructor
  · rintro ⟨hnu, hmul⟩
    refine ⟨fun hu => hnu (hu.map e.toRingHom), fun a b hab => ?_⟩
    have h : e x = e a * e b := by rw [← map_mul, hab]
    rcases hmul h with ha | hb
    · left; exact (ringEquiv_isUnit_iff e a).mp ha
    · right; exact (ringEquiv_isUnit_iff e b).mp hb
  · rintro ⟨hnu, hmul⟩
    refine ⟨fun hu => hnu ((ringEquiv_isUnit_iff e x).mp hu), fun a b hab => ?_⟩
    have hx : x = e.symm a * e.symm b := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hab]
    rcases hmul hx with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom

lemma prime_X1_add_X2 : Prime (X 1 + X 2 : P3) := by
  let f : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1 + X 2, X 2]
  let g : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1 - X 2, X 2]
  let e : P3 ≃+* P3 :=
    { toFun := f, invFun := g
      left_inv := fun p => RingHom.congr_fun
        (show g.comp f = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      right_inv := fun p => RingHom.congr_fun
        (show f.comp g = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      map_mul' := map_mul f, map_add' := map_add f }
  have he : e (X 1) = X 1 + X 2 := by simp [e, f]
  rw [← he]
  exact (ringEquiv_prime_iff e (X 1)).mpr (prime_X 1)

lemma prime_one_add_X2 : Prime (1 + X 2 : P3) := by
  let f : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1, 1 + X 2]
  let g : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1, X 2 - 1]
  let e : P3 ≃+* P3 :=
    { toFun := f, invFun := g
      left_inv := fun p => RingHom.congr_fun
        (show g.comp f = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      right_inv := fun p => RingHom.congr_fun
        (show f.comp g = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      map_mul' := map_mul f, map_add' := map_add f }
  have he : e (X 2) = 1 + X 2 := by simp [e, f]
  rw [← he]
  exact (ringEquiv_prime_iff e (X 2)).mpr (prime_X 2)

lemma prime_X1_add_one : Prime (X 1 + 1 : P3) := by
  let f : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1 + 1, X 2]
  let g : P3 →+* P3 := MvPolynomial.eval₂Hom MvPolynomial.C ![X 0, X 1 - 1, X 2]
  let e : P3 ≃+* P3 :=
    { toFun := f, invFun := g
      left_inv := fun p => RingHom.congr_fun
        (show g.comp f = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      right_inv := fun p => RingHom.congr_fun
        (show f.comp g = RingHom.id P3 from
          MvPolynomial.ringHom_ext (fun a => by simp [f, g]) fun i => by
            fin_cases i <;> simp [f, g]) p
      map_mul' := map_mul f, map_add' := map_add f }
  have he : e (X 1) = X 1 + 1 := by simp [e, f]
  rw [← he]
  exact (ringEquiv_prime_iff e (X 1)).mpr (prime_X 1)

/-- In a UFD, every prime element generates a height-1 prime ideal. -/
lemma height_span_prime {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {ϖ : R} (hϖ : Prime ϖ) : (Ideal.span {ϖ}).height = 1 := by
  have hsp : (Ideal.span {ϖ}).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
  have hne_bot : Ideal.span {ϖ} ≠ ⊥ := fun h0 =>
    hϖ.ne_zero (Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (Set.mem_singleton ϖ)))
  have hge : (1 : ℕ∞) ≤ (Ideal.span {ϖ}).height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne bot_le hne_bot.symm)
    simpa [Ideal.height_bot] using this
  have hbelow : ∀ (q : Ideal R) [q.IsPrime], q < Ideal.span {ϖ} → q = ⊥ := by
    intro q hq hlt
    by_contra hq0
    obtain ⟨a, haq, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
    have hfac : ∀ (r : R), r ≠ 0 → ∃ (k : ℕ) (b : R), ¬ ϖ ∣ b ∧ r = ϖ ^ k * b := by
      intro r
      induction r using WfDvdMonoid.induction_on_irreducible with
      | zero => intro h0; exact absurd rfl h0
      | unit u hu =>
        intro _
        exact ⟨0, u, fun hd => hϖ.not_isUnit (isUnit_of_dvd_unit hd hu), by simp⟩
      | mul r' u _ hu ih =>
        intro hru
        obtain ⟨k, b, hb, rfl⟩ := ih (right_ne_zero_of_mul hru)
        by_cases huϖ : ϖ ∣ u
        · obtain ⟨v, rfl⟩ := huϖ
          have hv : IsUnit v := (hu.isUnit_or_isUnit rfl).resolve_left hϖ.not_isUnit
          refine ⟨k + 1, v * b, ?_, by rw [pow_succ]; ring⟩
          intro hd
          rcases hϖ.dvd_or_dvd hd with h1 | h2
          · exact hϖ.not_isUnit (isUnit_of_dvd_unit h1 hv)
          · exact hb h2
        · refine ⟨k, u * b, ?_, by ring⟩
          intro hd
          rcases hϖ.dvd_or_dvd hd with h1 | h2
          · exact huϖ h1
          · exact hb h2
    obtain ⟨k, b, hb, rfl⟩ := hfac a ha0
    have hϖq : ϖ ∉ q := fun hmem =>
      hlt.ne (le_antisymm hlt.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)))
    rcases (Ideal.IsPrime.mul_mem_iff_mem_or_mem hq).mp haq with hpow | hbq
    · exact hϖq (hq.mem_of_pow_mem k hpow)
    · exact hb (Ideal.mem_span_singleton.mp (hlt.le hbq))
  have hle : (Ideal.span {ϖ}).height ≤ 1 := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ideal.height_le_iff]
    intro q hq hlt
    rw [@hbelow q hq hlt, Ideal.height_bot]
    exact zero_lt_one
  exact le_antisymm hle hge

/-- Point of `Spec P3` corresponding to a prime `ϖ ∈ P3`. -/
noncomputable def specPrime (ϖ : P3) (hϖ : Prime ϖ) : Spec (CommRingCat.of P3) :=
  ⟨Ideal.span {ϖ}, (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ⟩

/-- Codimension-1 point of `X0` corresponding to a prime `ϖ ∈ P3` on chart `c`. -/
noncomputable def ptOfPrime (c : Fin 2 × Fin 3) (ϖ : P3) (hϖ : Prime ϖ) : X0 :=
  chartι c (specPrime ϖ hϖ)

lemma ptOfPrime_mem_chartOpen (c : Fin 2 × Fin 3) (ϖ : P3) (hϖ : Prime ϖ) :
    ptOfPrime c ϖ hϖ ∈ chartOpen c := by
  rw [← opensRange_chartι c]
  exact Set.mem_range_self _

lemma coheight_ptOfPrime (c : Fin 2 × Fin 3) (ϖ : P3) (hϖ : Prime ϖ) :
    Order.coheight (ptOfPrime c ϖ hϖ) = 1 := by
  rw [ptOfPrime, coheight_eq_of_isOpenImmersion (chartι c),
    ← idealHeight_eq_coheight (CommRingCat.of P3)]
  exact height_span_prime hϖ

/-- Every nonzero `r ∈ P3` has nonnegative order of vanishing at codim-1 points of chart `c`. -/
lemma ord_chartToFF_ge_zero (c : Fin 2 × Fin 3) {r : P3} (hr : r ≠ 0) {z : X0}
    (hz : z ∈ chartOpen c) : (0 : ℤ) ≤ X0.ord (chartToFF c r) z := by
  have hsec_ne : chartSec c r ≠ 0 := (map_ne_zero_iff _ (chartSec c).injective).mpr hr
  have h1 : X0.ord (1 : X0.functionField) z = 0 := by
    have := @Scheme.ord_of_isUnit X0 _ _ (chartOpen c) (instNonempty_chartOpen c) 1 isUnit_one z hz
    simpa using this
  have hle := Scheme.ord_le_smul (X := X0) (U := chartOpen c) hz hsec_ne (1 : X0.functionField)
  rw [h1] at hle
  simpa [Algebra.smul_def, chartToFF, RingHom.algebraMap_toAlgebra] using hle

/-- If `r ∉ p.asIdeal`, then `X0.ord (chartToFF c r) (chartι c p) = 0`. -/
lemma ord_chartToFF_eq_zero_of_notMem (c : Fin 2 × Fin 3) {r : P3}
    {p : Spec (CommRingCat.of P3)} (hrp : r ∉ p.asIdeal) :
    X0.ord (chartToFF c r) (chartι c p) = 0 := by
  by_cases hco : Order.coheight (chartι c p) = 1
  · let : p.asIdeal.IsPrime := p.isPrime
    have hmem : chartι c p ∈ chartOpen c := by
      rw [← opensRange_chartι c]; exact Set.mem_range_self p
    have hu_loc : IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) r) :=
      IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨r, hrp⟩ : p.asIdeal.primeCompl)
    have hgerm_eq := stalkEquivAtPrime_germ_chartSec c p r
    have hu_stalk : IsUnit (X0.presheaf.germ (chartOpen c) (chartι c p) hmem (chartSec c r)) := by
      have h1 : IsUnit (stalkEquivAtPrime c p
          (X0.presheaf.germ (chartOpen c) (chartι c p) hmem (chartSec c r))) :=
        hgerm_eq.symm ▸ hu_loc
      exact (ringEquiv_isUnit_iff (stalkEquivAtPrime c p) _).mp h1
    have hne : chartToFF c r ≠ 0 :=
      chartToFF_ne_zero c (fun h0 => hrp (h0 ▸ zero_mem _))
    rw [Scheme.ord_eq_iff hco hne]
    change X0.ordHom (chartι c p) hco (X0.germToFunctionField (chartOpen c) (chartSec c r)) = 1
    have : Ring.KrullDimLE 1 (X0.presheaf.stalk (chartι c p)) :=
      krullDimLE_of_coheight_le hco.le
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X0 hmem]
    exact Ring.ordFrac_of_isUnit hu_stalk
  · exact Scheme.ord_eq_zero_of_coheight_neq_one hco _

/-- If `ϖ : P3` is prime, then `X0.ord (chartToFF c ϖ) z = if z = ptOfPrime c ϖ hϖ then 1 else 0`
for every codimension-1 point `z ∈ chartOpen c`. -/
lemma ord_chartToFF_of_prime (c : Fin 2 × Fin 3) {ϖ : P3} (hϖ : Prime ϖ) {z : X0}
    (hz : z ∈ chartOpen c) (hco : Order.coheight z = 1) :
    X0.ord (chartToFF c ϖ) z = if z = ptOfPrime c ϖ hϖ then 1 else 0 := by
  rw [← opensRange_chartι c] at hz
  obtain ⟨p, rfl⟩ := hz
  let : p.asIdeal.IsPrime := p.isPrime
  have hp_ht : p.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight (CommRingCat.of P3) p, ← coheight_eq_of_isOpenImmersion (chartι c)]
    exact hco
  by_cases hpeq : p.asIdeal = Ideal.span {ϖ}
  · have hzeq : chartι c p = ptOfPrime c ϖ hϖ := by
      rw [ptOfPrime]; congr 1; exact PrimeSpectrum.ext hpeq
    rw [if_pos hzeq]
    -- Show `germ (chartSec c ϖ)` is irreducible in the DVR `X0.presheaf.stalk (chartι c p)`
    have hmem : chartι c p ∈ chartOpen c := by
      rw [← opensRange_chartι c]; exact Set.mem_range_self p
    have hϖL_prime : Prime (algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ) := by
      have hϖp : ϖ ∈ p.asIdeal := hpeq.symm ▸ Ideal.subset_span (Set.mem_singleton ϖ)
      have hne0 : algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ ≠ 0 :=
        (map_ne_zero_iff _ (IsLocalization.injective _ p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr
          hϖ.ne_zero
      have hnu : ¬ IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ) := by
        rintro ⟨u, hu⟩
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl
          ((u⁻¹ : (Localization.AtPrime p.asIdeal)ˣ) : Localization.AtPrime p.asIdeal)
        change IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = ↑u⁻¹ at hbs
        have hmul : algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ *
            IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = 1 := by
          rw [hbs, ← hu, Units.mul_inv]
        rw [show algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ =
              IsLocalization.mk' (Localization.AtPrime p.asIdeal) ϖ (1 : p.asIdeal.primeCompl) from
              (IsLocalization.mk'_one _ ϖ).symm,
          ← IsLocalization.mk'_mul, one_mul,
          show (1 : Localization.AtPrime p.asIdeal) =
            IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : P3) (1 : p.asIdeal.primeCompl)
            from by rw [IsLocalization.mk'_one, map_one],
          IsLocalization.mk'_eq_iff_eq (M := p.asIdeal.primeCompl)
            (S := Localization.AtPrime p.asIdeal)] at hmul
        have heq := IsLocalization.injective (Localization.AtPrime p.asIdeal)
          p.asIdeal.primeCompl_le_nonZeroDivisors hmul
        simp only [Submonoid.coe_one, one_mul, mul_one] at heq
        exact s.2 (heq ▸ Ideal.mul_mem_right b p.asIdeal hϖp)
      refine ⟨hne0, hnu, fun x y hxy => ?_⟩
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl x
      obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl y
      obtain ⟨w, hw⟩ := hxy
      obtain ⟨⟨d, u⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl w
      change IsLocalization.mk' (Localization.AtPrime p.asIdeal) a s *
          IsLocalization.mk' (Localization.AtPrime p.asIdeal) b t =
          algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ *
            IsLocalization.mk' (Localization.AtPrime p.asIdeal) d u at hw
      rw [← IsLocalization.mk'_mul,
        show algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ =
            IsLocalization.mk' (Localization.AtPrime p.asIdeal) ϖ (1 : p.asIdeal.primeCompl) from
            (IsLocalization.mk'_one _ ϖ).symm,
        ← IsLocalization.mk'_mul,
        IsLocalization.mk'_eq_iff_eq (M := p.asIdeal.primeCompl)
          (S := Localization.AtPrime p.asIdeal)] at hw
      have heq := IsLocalization.injective (Localization.AtPrime p.asIdeal)
        p.asIdeal.primeCompl_le_nonZeroDivisors hw
      simp only [Submonoid.coe_mul, one_mul] at heq
      have hdvd : ϖ ∣ (u : P3) * (a * b) := ⟨(s : P3) * (t : P3) * d, by rw [heq]; ring⟩
      rcases hϖ.dvd_or_dvd hdvd with hu | hab
      · exfalso; obtain ⟨q, hq⟩ := hu
        exact u.2 (hq ▸ Ideal.mul_mem_right q p.asIdeal hϖp)
      · rcases hϖ.dvd_or_dvd hab with ⟨a', rfl⟩ | ⟨b', rfl⟩
        · left; refine ⟨IsLocalization.mk' (Localization.AtPrime p.asIdeal) a' s, ?_⟩
          change IsLocalization.mk' _ (ϖ * a') s = _
          rw [show algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ =
              IsLocalization.mk' (Localization.AtPrime p.asIdeal) ϖ (1 : p.asIdeal.primeCompl) from
              (IsLocalization.mk'_one _ ϖ).symm, ← IsLocalization.mk'_mul, one_mul]
        · right; refine ⟨IsLocalization.mk' (Localization.AtPrime p.asIdeal) b' t, ?_⟩
          change IsLocalization.mk' _ (ϖ * b') t = _
          rw [show algebraMap P3 (Localization.AtPrime p.asIdeal) ϖ =
              IsLocalization.mk' (Localization.AtPrime p.asIdeal) ϖ (1 : p.asIdeal.primeCompl) from
              (IsLocalization.mk'_one _ ϖ).symm, ← IsLocalization.mk'_mul, one_mul]
    have hgerm_irr :
        Irreducible (X0.presheaf.germ (chartOpen c) (chartι c p) hmem (chartSec c ϖ)) := by
      have h1 : Irreducible (stalkEquivAtPrime c p
          (X0.presheaf.germ (chartOpen c) (chartι c p) hmem (chartSec c ϖ))) := by
        rw [stalkEquivAtPrime_germ_chartSec c p ϖ]
        exact hϖL_prime.irreducible
      exact (ringEquiv_irreducible_iff (stalkEquivAtPrime c p) _).mp h1
    have hne : chartToFF c ϖ ≠ 0 := chartToFF_ne_zero c hϖ.ne_zero
    rw [Scheme.ord_eq_iff hco hne]
    change X0.ordHom (chartι c p) hco (X0.germToFunctionField (chartOpen c) (chartSec c ϖ)) =
      Multiplicative.ofAdd (1 : ℤ)
    have : Ring.KrullDimLE 1 (X0.presheaf.stalk (chartι c p)) :=
      krullDimLE_of_coheight_le hco.le
    have : IsDiscreteValuationRing (X0.presheaf.stalk (chartι c p)) := hDVR_X0 _ hco
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField X0 hmem,
      Scheme.ordHom, Ring.ordFrac_eq_ord _ hgerm_irr.ne_zero]
    have hnz : X0.presheaf.germ (chartOpen c) (chartι c p) hmem (chartSec c ϖ) ∈
        nonZeroDivisors (X0.presheaf.stalk (chartι c p)) :=
      mem_nonZeroDivisors_of_ne_zero hgerm_irr.ne_zero
    rw [← Ring.ordMonoidWithZeroHom_eq_ordMonoidHom ⟨_, hnz⟩]
    simp [Ring.ordMonoidHom, IsDiscreteValuationRing.addVal_uniformizer hgerm_irr]
  · have hzne : chartι c p ≠ ptOfPrime c ϖ hϖ := fun h => by
      have hinj := (chartι c).isOpenEmbedding.injective h
      exact hpeq (congrArg PrimeSpectrum.asIdeal hinj)
    rw [if_neg hzne]
    have hnot : ϖ ∉ p.asIdeal := by
      intro hmem
      have hsp : (Ideal.span {ϖ}).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
      have hlt : Ideal.span {ϖ} < p.asIdeal :=
        lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) (Ne.symm hpeq)
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [height_span_prime hϖ, hp_ht] at h2
      norm_num at h2
    exact ord_chartToFF_eq_zero_of_notMem c hnot

/-- Helper: `chartSec c (chartEval c f.1)` equals `Proj.awayToSection` of `mkDeg c f hf`. -/
lemma chartSec_chartEval (c : Fin 2 × Fin 3) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) :
    chartSec c (chartEval c f.1) =
      Proj.awayToSection 𝒜 (chartGen c) (HomogeneousLocalization.mk (mkDeg c f hf)) := by
  change Proj.awayToSection 𝒜 (chartGen c) ((chartEquiv c).symm (chartEval c f.1)) = _
  congr 1
  apply (chartEquiv c).injective
  rw [(chartEquiv c).apply_symm_apply]
  exact (chartBwd_mk c (mkDeg c f hf)).symm

/-- Exact criterion for a chart point `chartι c p` to lie in a homogeneous basic open `D_+(f)`. -/
lemma mem_basicOpen_chartι_iff (c : Fin 2 × Fin 3) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (p : Spec (CommRingCat.of P3)) :
    chartι c p ∈ Proj.basicOpen 𝒜 f ↔ chartEval c f.1 ∉ p.asIdeal := by
  let : p.asIdeal.IsPrime := p.isPrime
  have hx : chartι c p ∈ chartOpen c := by
    rw [← opensRange_chartι c]; exact Set.mem_range_self p
  have hu1 : IsUnit (X0.presheaf.germ (chartOpen c) (chartι c p) hx
      (chartSec c (chartEval c f.1))) ↔ chartEval c f.1 ∉ p.asIdeal := by
    rw [← ringEquiv_isUnit_iff (stalkEquivAtPrime c p), stalkEquivAtPrime_germ_chartSec c p]
    constructor
    · rintro ⟨u, hu⟩ hmem
      obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl
        ((u⁻¹ : (Localization.AtPrime p.asIdeal)ˣ) : Localization.AtPrime p.asIdeal)
      change IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = ↑u⁻¹ at hbs
      have hmul : algebraMap P3 (Localization.AtPrime p.asIdeal) (chartEval c f.1) *
          IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = 1 := by
        rw [hbs, ← hu, Units.mul_inv]
      rw [show algebraMap P3 (Localization.AtPrime p.asIdeal) (chartEval c f.1) =
            IsLocalization.mk' (Localization.AtPrime p.asIdeal) (chartEval c f.1)
              (1 : p.asIdeal.primeCompl) from (IsLocalization.mk'_one _ _).symm,
        ← IsLocalization.mk'_mul, one_mul,
        show (1 : Localization.AtPrime p.asIdeal) =
          IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : P3)
            (1 : p.asIdeal.primeCompl) from by rw [IsLocalization.mk'_one, map_one],
        IsLocalization.mk'_eq_iff_eq (M := p.asIdeal.primeCompl)
          (S := Localization.AtPrime p.asIdeal)] at hmul
      have heq := IsLocalization.injective (Localization.AtPrime p.asIdeal)
        p.asIdeal.primeCompl_le_nonZeroDivisors hmul
      simp only [Submonoid.coe_one, one_mul, mul_one] at heq
      exact s.2 (heq ▸ Ideal.mul_mem_right b p.asIdeal hmem)
    · intro hnot
      exact IsLocalization.map_units (Localization.AtPrime p.asIdeal)
        (⟨chartEval c f.1, hnot⟩ : p.asIdeal.primeCompl)
  have hu2 : IsUnit (X0.presheaf.germ (chartOpen c) (chartι c p) hx
      (chartSec c (chartEval c f.1))) ↔ chartι c p ∈ Proj.basicOpen 𝒜 f := by
    rw [chartSec_chartEval c hf]
    have hgerm := ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 (chartGen c) (chartι c p) hx
    have hval := congrArg (fun g => g (HomogeneousLocalization.mk (mkDeg c f hf))) hgerm
    let eIso := Proj.stalkIso 𝒜 (chartι c p)
    change X0.presheaf.germ (chartOpen c) (chartι c p) hx
        (Proj.awayToSection 𝒜 (chartGen c) (HomogeneousLocalization.mk (mkDeg c f hf))) =
      eIso.inv.hom
        (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
          (HomogeneousLocalization.mk (mkDeg c f hf))) at hval
    have hiso_unit : ∀ y, IsUnit (eIso.inv.hom y) ↔ IsUnit y := fun y =>
      ⟨fun h => by
         have h' := h.map eIso.hom.hom
         change IsUnit ((eIso.inv ≫ eIso.hom) y) at h'
         rwa [eIso.inv_hom_id] at h',
       fun h => h.map eIso.inv.hom⟩
    rw [hval, hiso_unit]
    let x : ProjectiveSpectrum 𝒜 := chartι c p
    let : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have hx' : Submonoid.powers (chartGen c) ≤ x.asHomogeneousIdeal.toIdeal.primeCompl :=
      Submonoid.powers_le.mpr hx
    have hmap_val : ((HomogeneousLocalization.mapId 𝒜 hx')
        (HomogeneousLocalization.mk (mkDeg c f hf))).val =
        Localization.mk f ⟨chartGen c ^ d, hx' ⟨d, rfl⟩⟩ := rfl
    constructor
    · rintro ⟨u, hu⟩
      change f ∉ x.asHomogeneousIdeal
      intro hfx
      have hmul : (HomogeneousLocalization.mapId 𝒜 hx'
          (HomogeneousLocalization.mk (mkDeg c f hf))).val *
          (u⁻¹ : (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)ˣ).1.val = 1 := by
        rw [← HomogeneousLocalization.val_mul, ← hu, Units.mul_inv,
          HomogeneousLocalization.val_one]
      obtain ⟨w, hw⟩ := HomogeneousLocalization.mk_surjective
        (u⁻¹ : (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)ˣ).1
      rw [← hw, hmap_val, HomogeneousLocalization.val_mk, Localization.mk_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmul
      obtain ⟨s, hs⟩ := hmul
      simp only [OneMemClass.coe_one, one_mul, mul_one, MulMemClass.coe_mul] at hs
      have hmem : (s : A) * (chartGen c ^ d * w.den.1) ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hs]
        exact Ideal.mul_mem_left _ (s : A) (Ideal.mul_mem_right w.num.1 _ hfx)
      have hnot : (s : A) * (chartGen c ^ d * w.den.1) ∉ x.asHomogeneousIdeal.toIdeal := by
        have hcg : chartGen c ^ d ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hx' ⟨d, rfl⟩
        exact (x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem s.2
          (x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hcg w.den_mem))
      exact hnot hmem
    · intro hfx
      have hfx' : f ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := hfx
      let inv_el : HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal :=
        HomogeneousLocalization.mk
          { deg := d
            num := ⟨chartGen c ^ d, by simpa using SetLike.pow_mem_graded d (chartGen_mem c)⟩
            den := ⟨f, hf⟩
            den_mem := hfx' }
      refine ⟨⟨HomogeneousLocalization.mapId 𝒜 hx'
          (HomogeneousLocalization.mk (mkDeg c f hf)), inv_el, ?_, ?_⟩, rfl⟩
      · apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, hmap_val,
          show inv_el.val = Localization.mk (chartGen c ^ d) ⟨f, hfx'⟩ from rfl,
          Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one, MulMemClass.coe_mul]
        ring
      · apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, hmap_val,
          show inv_el.val = Localization.mk (chartGen c ^ d) ⟨f, hfx'⟩ from rfl,
          Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one, MulMemClass.coe_mul]
        ring
  exact hu2.symm.trans hu1

/-- The 5 key prime divisors on `X0`: `S₀ = {y₀=0}`, `S₁ = {y₁=0}`, `S₂ = {y₂=0}`,
`S₃ = {y₁+y₂=0}`, and `F₁ = {x₀=0}`. -/
noncomputable def ptS0 : X0 := ptOfPrime (0, 1) (X 1) (prime_X 1)
noncomputable def ptS1 : X0 := ptOfPrime (0, 0) (X 1) (prime_X 1)
noncomputable def ptS2 : X0 := ptOfPrime (0, 0) (X 2) (prime_X 2)
noncomputable def ptS3 : X0 := ptOfPrime (0, 0) (X 1 + X 2) prime_X1_add_X2
noncomputable def ptF1 : X0 := ptOfPrime (1, 0) (X 0) (prime_X 0)

lemma coheight_ptS0 : Order.coheight ptS0 = 1 := coheight_ptOfPrime _ _ _
lemma coheight_ptS1 : Order.coheight ptS1 = 1 := coheight_ptOfPrime _ _ _
lemma coheight_ptS2 : Order.coheight ptS2 = 1 := coheight_ptOfPrime _ _ _
lemma coheight_ptS3 : Order.coheight ptS3 = 1 := coheight_ptOfPrime _ _ _
lemma coheight_ptF1 : Order.coheight ptF1 = 1 := coheight_ptOfPrime _ _ _

/-- Helper to check `r ∉ Ideal.span {ϖ}` in `P3` via evaluation. -/
lemma notMem_span_of_eval {ϖ r : P3} (ev : P3 →+* ℂ) (hϖ : ev ϖ = 0) (hr : ev r ≠ 0) :
    r ∉ Ideal.span {ϖ} := by
  intro hmem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hmem
  exact hr (by simp [map_mul, hϖ])

lemma chartEval_chartGen_at (c₁ c₂ : Fin 2 × Fin 3) :
    chartEval c₁ (chartGen c₂).1 =
      X 0 ^ chartExp c₁ (gen8Exp (chartIdx c₂)) 0 *
      X 1 ^ chartExp c₁ (gen8Exp (chartIdx c₂)) 1 *
      X 2 ^ chartExp c₁ (gen8Exp (chartIdx c₂)) 2 :=
  chartEval_monomial_one c₁ (gen8Exp (chartIdx c₂))

lemma mem_chartOpen_ptS0 (c : Fin 2 × Fin 3) : ptS0 ∈ chartOpen c ↔ c.2 ≠ 0 := by
  rw [ptS0, ptOfPrime, chartOpen, mem_basicOpen_chartι_iff (0, 1) (chartGen_mem c),
    chartEval_chartGen_at]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [specPrime, chartExp, chartIdx, gen8Exp]
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact Ideal.mem_span_singleton.mpr ⟨X 0, by ring⟩
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)

lemma mem_chartOpen_ptS1 (c : Fin 2 × Fin 3) : ptS1 ∈ chartOpen c ↔ c.2 ≠ 1 := by
  rw [ptS1, ptOfPrime, chartOpen, mem_basicOpen_chartι_iff (0, 0) (chartGen_mem c),
    chartEval_chartGen_at]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [specPrime, chartExp, chartIdx, gen8Exp]
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)
  · exact Ideal.mem_span_singleton.mpr ⟨X 0 ^ 2, by ring⟩
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp)

lemma mem_chartOpen_ptS2 (c : Fin 2 × Fin 3) : ptS2 ∈ chartOpen c ↔ c.2 ≠ 2 := by
  rw [ptS2, ptOfPrime, chartOpen, mem_basicOpen_chartι_iff (0, 0) (chartGen_mem c),
    chartEval_chartGen_at]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [specPrime, chartExp, chartIdx, gen8Exp]
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp)
  · exact Ideal.mem_span_singleton.mpr ⟨X 0 ^ 2, by ring⟩

lemma mem_chartOpen_ptS3 (c : Fin 2 × Fin 3) : ptS3 ∈ chartOpen c := by
  rw [ptS3, ptOfPrime, chartOpen, mem_basicOpen_chartι_iff (0, 0) (chartGen_mem c),
    chartEval_chartGen_at]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [specPrime, chartExp, chartIdx, gen8Exp] <;>
    exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, -1]) (by simp) (by simp)

lemma mem_chartOpen_ptF1 (c : Fin 2 × Fin 3) : ptF1 ∈ chartOpen c ↔ c.1 = 1 := by
  rw [ptF1, ptOfPrime, chartOpen, mem_basicOpen_chartι_iff (1, 0) (chartGen_mem c),
    chartEval_chartGen_at]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [specPrime, chartExp, chartIdx, gen8Exp]
  · exact Ideal.mem_span_singleton.mpr ⟨X 0 * X 1, by ring⟩
  · exact Ideal.mem_span_singleton.mpr ⟨X 0 * X 2, by ring⟩
  · exact notMem_span_of_eval (MvPolynomial.eval ![0, 1, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![0, 1, 1]) (by simp) (by simp)
  · exact notMem_span_of_eval (MvPolynomial.eval ![0, 1, 1]) (by simp) (by simp)

/-- Pairwise distinctness of the 5 prime divisors. -/
lemma ptS1_ne_ptS2 : ptS1 ≠ ptS2 := by
  intro h
  have hinj := congrArg PrimeSpectrum.asIdeal ((chartι (0, 0)).isOpenEmbedding.injective h)
  have h1 : (X 1 : P3) ∈ Ideal.span {X 2} := by
    change (X 1 : P3) ∈ (specPrime (X 2) (prime_X 2)).asIdeal
    rw [← hinj]; exact Ideal.subset_span (Set.mem_singleton _)
  exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp) h1

lemma ptS1_ne_ptS3 : ptS1 ≠ ptS3 := by
  intro h
  have hinj := congrArg PrimeSpectrum.asIdeal ((chartι (0, 0)).isOpenEmbedding.injective h)
  have h1 : (X 1 : P3) ∈ Ideal.span {X 1 + X 2} := by
    change (X 1 : P3) ∈ (specPrime (X 1 + X 2) prime_X1_add_X2).asIdeal
    rw [← hinj]; exact Ideal.subset_span (Set.mem_singleton _)
  exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, -1]) (by simp) (by simp) h1

lemma ptS2_ne_ptS3 : ptS2 ≠ ptS3 := by
  intro h
  have hinj := congrArg PrimeSpectrum.asIdeal ((chartι (0, 0)).isOpenEmbedding.injective h)
  have h1 : (X 2 : P3) ∈ Ideal.span {X 1 + X 2} := by
    change (X 2 : P3) ∈ (specPrime (X 1 + X 2) prime_X1_add_X2).asIdeal
    rw [← hinj]; exact Ideal.subset_span (Set.mem_singleton _)
  exact notMem_span_of_eval (MvPolynomial.eval ![1, 1, -1]) (by simp) (by simp) h1

lemma ptS0_ne_ptS1 : ptS0 ≠ ptS1 := fun h => by
  have := (mem_chartOpen_ptS0 (0, 0)).mp (h ▸ (mem_chartOpen_ptS1 (0, 0)).mpr (by decide))
  exact this rfl

lemma ptS0_ne_ptS2 : ptS0 ≠ ptS2 := fun h => by
  have := (mem_chartOpen_ptS0 (0, 0)).mp (h ▸ (mem_chartOpen_ptS2 (0, 0)).mpr (by decide))
  exact this rfl

lemma ptS0_ne_ptS3 : ptS0 ≠ ptS3 := fun h => by
  have := (mem_chartOpen_ptS0 (0, 0)).mp (h ▸ mem_chartOpen_ptS3 (0, 0))
  exact this rfl

lemma ptF1_ne_ptS0 : ptF1 ≠ ptS0 := fun h => by
  have := (mem_chartOpen_ptS0 (1, 0)).mp (h ▸ (mem_chartOpen_ptF1 (1, 0)).mpr rfl)
  exact this rfl

lemma ptF1_ne_ptS1 : ptF1 ≠ ptS1 := fun h => by
  have := (mem_chartOpen_ptF1 (0, 0)).mp (h ▸ (mem_chartOpen_ptS1 (0, 0)).mpr (by decide))
  exact (by decide : (0 : Fin 2) ≠ 1) this

lemma ptF1_ne_ptS2 : ptF1 ≠ ptS2 := fun h => by
  have := (mem_chartOpen_ptF1 (0, 0)).mp (h ▸ (mem_chartOpen_ptS2 (0, 0)).mpr (by decide))
  exact (by decide : (0 : Fin 2) ≠ 1) this

lemma ptF1_ne_ptS3 : ptF1 ≠ ptS3 := fun h => by
  have := (mem_chartOpen_ptF1 (0, 0)).mp (h ▸ mem_chartOpen_ptS3 (0, 0))
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-- Helper for `ord` of `inv` and `div`. -/
lemma ord_inv {g : X0.functionField} (hg : g ≠ 0) (z : X0) :
    X0.ord g⁻¹ z = -X0.ord g z := by
  have h1 : X0.ord (g * g⁻¹) z = X0.ord g z + X0.ord g⁻¹ z :=
    Scheme.ord_mul hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have h0 : X0.ord (1 : X0.functionField) z = 0 := by
    have := @Scheme.ord_of_isUnit X0 _ _ ⊤ ⟨⟨genericPt, Set.mem_univ _⟩⟩
      1 isUnit_one z (Set.mem_univ z)
    simpa using this
  omega

lemma ord_div {f g : X0.functionField} (hf : f ≠ 0) (hg : g ≠ 0) (z : X0) :
    X0.ord (f / g) z = X0.ord f z - X0.ord g z := by
  rw [div_eq_mul_inv, Scheme.ord_mul hf (inv_ne_zero hg), ord_inv hg, sub_eq_add_neg]

lemma ord_pow_ff {g : X0.functionField} (hg : g ≠ 0) (n : ℕ) (z : X0) :
    X0.ord (g ^ n) z = (n : ℤ) * X0.ord g z := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have := @Scheme.ord_of_isUnit X0 _ _ ⊤ ⟨⟨genericPt, Set.mem_univ _⟩⟩
      1 isUnit_one z (Set.mem_univ z)
    simpa using this
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hg) hg, ih]
    push_cast; ring

/-- Identify `ptOfPrime c ϖ hϖ` using a single `ord = 1` check! -/
lemma eq_ptOfPrime_of_ord_eq_one (c : Fin 2 × Fin 3) {ϖ : P3} (hϖ : Prime ϖ) {z : X0}
    (hz : z ∈ chartOpen c) (hco : Order.coheight z = 1)
    (hord : X0.ord (chartToFF c ϖ) z = 1) : z = ptOfPrime c ϖ hϖ := by
  rw [ord_chartToFF_of_prime c hϖ hz hco] at hord
  split_ifs at hord with h
  · exact h
  · omega

/-- Self-order of a prime on its own chart is 1. -/
lemma ord_ptOfPrime_self (c : Fin 2 × Fin 3) {ϖ : P3} (hϖ : Prime ϖ) :
    X0.ord (chartToFF c ϖ) (ptOfPrime c ϖ hϖ) = 1 := by
  rw [ord_chartToFF_of_prime c hϖ (ptOfPrime_mem_chartOpen c ϖ hϖ) (coheight_ptOfPrime c ϖ hϖ),
    if_pos rfl]

/-- Chart identifications of `ptS0, ptS1, ptS2, ptS3, ptF1` across all 6 affine charts. -/
lemma ord_ft_ptS1 : X0.ord ft ptS1 = 0 := by
  change X0.ord (chartToFF (0, 0) (X 0)) (chartι (0, 0) (specPrime (X 1) (prime_X 1))) = 0
  exact ord_chartToFF_eq_zero_of_notMem (0, 0)
    (notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp))

lemma ord_ft_ptS2 : X0.ord ft ptS2 = 0 := by
  change X0.ord (chartToFF (0, 0) (X 0)) (chartι (0, 0) (specPrime (X 2) (prime_X 2))) = 0
  exact ord_chartToFF_eq_zero_of_notMem (0, 0)
    (notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp))

lemma ord_ft_ptS3 : X0.ord ft ptS3 = 0 := by
  change X0.ord (chartToFF (0, 0) (X 0))
    (chartι (0, 0) (specPrime (X 1 + X 2) prime_X1_add_X2)) = 0
  exact ord_chartToFF_eq_zero_of_notMem (0, 0)
    (notMem_span_of_eval (MvPolynomial.eval ![1, 1, -1]) (by simp) (by simp))

lemma ord_fu_ptS1 : X0.ord fu ptS1 = 1 := ord_ptOfPrime_self (0, 0) (prime_X 1)
lemma ord_fv_ptS2 : X0.ord fv ptS2 = 1 := ord_ptOfPrime_self (0, 0) (prime_X 2)

lemma ord_fu_ptS2 : X0.ord fu ptS2 = 0 := by
  rw [fu, ord_chartToFF_of_prime (0, 0) (prime_X 1)
    ((mem_chartOpen_ptS2 (0, 0)).mpr (by decide)) coheight_ptS2]
  exact if_neg ptS1_ne_ptS2.symm

lemma ord_fv_ptS1 : X0.ord fv ptS1 = 0 := by
  rw [fv, ord_chartToFF_of_prime (0, 0) (prime_X 2)
    ((mem_chartOpen_ptS1 (0, 0)).mpr (by decide)) coheight_ptS1]
  exact if_neg ptS1_ne_ptS2

lemma ord_fu_ptS3 : X0.ord fu ptS3 = 0 := by
  rw [fu, ord_chartToFF_of_prime (0, 0) (prime_X 1) (mem_chartOpen_ptS3 (0, 0)) coheight_ptS3]
  exact if_neg ptS1_ne_ptS3.symm

lemma ord_fv_ptS3 : X0.ord fv ptS3 = 0 := by
  rw [fv, ord_chartToFF_of_prime (0, 0) (prime_X 2) (mem_chartOpen_ptS3 (0, 0)) coheight_ptS3]
  exact if_neg ptS2_ne_ptS3.symm

lemma ord_fu_add_fv_ptS3 : X0.ord (fu + fv) ptS3 = 1 := by
  rw [fu, fv, ← map_add]
  exact ord_ptOfPrime_self (0, 0) prime_X1_add_X2

lemma ptS1_eq_02 : ptS1 = ptOfPrime (0, 2) (X 1) (prime_X 1) := by
  apply eq_ptOfPrime_of_ord_eq_one (0, 2) (prime_X 1)
    ((mem_chartOpen_ptS1 (0, 2)).mpr (by decide)) coheight_ptS1
  rw [chartToFF_X (0, 2) 1, ord_div fu_ne_zero fv_ne_zero, ord_fu_ptS1, ord_fv_ptS1]
  norm_num

lemma ptS1_eq_10 : ptS1 = ptOfPrime (1, 0) (X 1) (prime_X 1) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 0) (prime_X 1)
    ((mem_chartOpen_ptS1 (1, 0)).mpr (by decide)) coheight_ptS1
  rw [chartToFF_X (1, 0) 1, Scheme.ord_mul ft_ne_zero fu_ne_zero, ord_ft_ptS1, ord_fu_ptS1]
  norm_num

lemma ptS1_eq_12 : ptS1 = ptOfPrime (1, 2) (X 1) (prime_X 1) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 2) (prime_X 1)
    ((mem_chartOpen_ptS1 (1, 2)).mpr (by decide)) coheight_ptS1
  rw [chartToFF_X (1, 2) 1, ord_div fu_ne_zero fv_ne_zero, ord_fu_ptS1, ord_fv_ptS1]
  norm_num

lemma ptS2_eq_01 : ptS2 = ptOfPrime (0, 1) (X 2) (prime_X 2) := by
  apply eq_ptOfPrime_of_ord_eq_one (0, 1) (prime_X 2)
    ((mem_chartOpen_ptS2 (0, 1)).mpr (by decide)) coheight_ptS2
  rw [chartToFF_X (0, 1) 2, ord_div fv_ne_zero fu_ne_zero, ord_fv_ptS2, ord_fu_ptS2]
  norm_num

lemma ptS2_eq_10 : ptS2 = ptOfPrime (1, 0) (X 2) (prime_X 2) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 0) (prime_X 2)
    ((mem_chartOpen_ptS2 (1, 0)).mpr (by decide)) coheight_ptS2
  rw [chartToFF_X (1, 0) 2, Scheme.ord_mul ft_ne_zero fv_ne_zero, ord_ft_ptS2, ord_fv_ptS2]
  norm_num

lemma ptS2_eq_11 : ptS2 = ptOfPrime (1, 1) (X 2) (prime_X 2) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 1) (prime_X 2)
    ((mem_chartOpen_ptS2 (1, 1)).mpr (by decide)) coheight_ptS2
  rw [chartToFF_X (1, 1) 2, ord_div fv_ne_zero fu_ne_zero, ord_fv_ptS2, ord_fu_ptS2]
  norm_num

lemma ptS3_eq_01 : ptS3 = ptOfPrime (0, 1) (1 + X 2) prime_one_add_X2 := by
  apply eq_ptOfPrime_of_ord_eq_one (0, 1) prime_one_add_X2
    (mem_chartOpen_ptS3 (0, 1)) coheight_ptS3
  have hu := fu_ne_zero
  rw [map_add, map_one, chartToFF_X (0, 1) 2,
    show (1 : X0.functionField) + fv / fu = (fu + fv) / fu by field_simp [hu],
    ord_div fu_add_fv_ne_zero hu, ord_fu_add_fv_ptS3, ord_fu_ptS3]
  norm_num

lemma ptS3_eq_02 : ptS3 = ptOfPrime (0, 2) (X 1 + 1) prime_X1_add_one := by
  apply eq_ptOfPrime_of_ord_eq_one (0, 2) prime_X1_add_one
    (mem_chartOpen_ptS3 (0, 2)) coheight_ptS3
  have hv := fv_ne_zero
  rw [map_add, map_one, chartToFF_X (0, 2) 1,
    show fu / fv + (1 : X0.functionField) = (fu + fv) / fv by field_simp [hv],
    ord_div fu_add_fv_ne_zero hv, ord_fu_add_fv_ptS3, ord_fv_ptS3]
  norm_num

lemma ptS3_eq_10 : ptS3 = ptOfPrime (1, 0) (X 1 + X 2) prime_X1_add_X2 := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 0) prime_X1_add_X2
    (mem_chartOpen_ptS3 (1, 0)) coheight_ptS3
  rw [map_add, chartToFF_X (1, 0) 1, chartToFF_X (1, 0) 2, ← mul_add,
    Scheme.ord_mul ft_ne_zero fu_add_fv_ne_zero, ord_ft_ptS3, ord_fu_add_fv_ptS3]
  norm_num

lemma ptS3_eq_11 : ptS3 = ptOfPrime (1, 1) (1 + X 2) prime_one_add_X2 := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 1) prime_one_add_X2
    (mem_chartOpen_ptS3 (1, 1)) coheight_ptS3
  have hu := fu_ne_zero
  rw [map_add, map_one, chartToFF_X (1, 1) 2,
    show (1 : X0.functionField) + fv / fu = (fu + fv) / fu by field_simp [hu],
    ord_div fu_add_fv_ne_zero hu, ord_fu_add_fv_ptS3, ord_fu_ptS3]
  norm_num

lemma ptS3_eq_12 : ptS3 = ptOfPrime (1, 2) (X 1 + 1) prime_X1_add_one := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 2) prime_X1_add_one
    (mem_chartOpen_ptS3 (1, 2)) coheight_ptS3
  have hv := fv_ne_zero
  rw [map_add, map_one, chartToFF_X (1, 2) 1,
    show fu / fv + (1 : X0.functionField) = (fu + fv) / fv by field_simp [hv],
    ord_div fu_add_fv_ne_zero hv, ord_fu_add_fv_ptS3, ord_fv_ptS3]
  norm_num

lemma ord_01_X0_ptS0 : X0.ord (chartToFF (0, 1) (X 0)) ptS0 = 0 := by
  change X0.ord (chartToFF (0, 1) (X 0)) (chartι (0, 1) (specPrime (X 1) (prime_X 1))) = 0
  exact ord_chartToFF_eq_zero_of_notMem (0, 1)
    (notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp))

lemma ord_01_X1_ptS0 : X0.ord (chartToFF (0, 1) (X 1)) ptS0 = 1 :=
  ord_ptOfPrime_self (0, 1) (prime_X 1)

lemma ord_01_X2_ptS0 : X0.ord (chartToFF (0, 1) (X 2)) ptS0 = 0 := by
  change X0.ord (chartToFF (0, 1) (X 2)) (chartι (0, 1) (specPrime (X 1) (prime_X 1))) = 0
  exact ord_chartToFF_eq_zero_of_notMem (0, 1)
    (notMem_span_of_eval (MvPolynomial.eval ![1, 0, 1]) (by simp) (by simp))

lemma ptS0_eq_02 : ptS0 = ptOfPrime (0, 2) (X 2) (prime_X 2) := by
  have hu := fu_ne_zero; have hv := fv_ne_zero
  apply eq_ptOfPrime_of_ord_eq_one (0, 2) (prime_X 2)
    ((mem_chartOpen_ptS0 (0, 2)).mpr (by decide)) coheight_ptS0
  have h1 : chartToFF (0, 1) (X 1) = fu⁻¹ := chartToFF_X (0, 1) 1
  have h2 : chartToFF (0, 1) (X 2) = fv / fu := chartToFF_X (0, 1) 2
  rw [chartToFF_X (0, 2) 2, show fv⁻¹ = (fv / fu)⁻¹ * fu⁻¹ by field_simp [hu, hv],
    Scheme.ord_mul (inv_ne_zero (div_ne_zero hv hu)) (inv_ne_zero hu),
    ord_inv (div_ne_zero hv hu), ← h2, ← h1, ord_01_X2_ptS0, ord_01_X1_ptS0]
  norm_num

lemma ptS0_eq_11 : ptS0 = ptOfPrime (1, 1) (X 1) (prime_X 1) := by
  have ht := ft_ne_zero; have hu := fu_ne_zero
  apply eq_ptOfPrime_of_ord_eq_one (1, 1) (prime_X 1)
    ((mem_chartOpen_ptS0 (1, 1)).mpr (by decide)) coheight_ptS0
  have h0 : chartToFF (0, 1) (X 0) = ft := chartToFF_X (0, 1) 0
  have h1 : chartToFF (0, 1) (X 1) = fu⁻¹ := chartToFF_X (0, 1) 1
  rw [chartToFF_X (1, 1) 1, show (ft * fu)⁻¹ = ft⁻¹ * fu⁻¹ by field_simp [ht, hu],
    Scheme.ord_mul (inv_ne_zero ht) (inv_ne_zero hu), ord_inv ht,
    ← h0, ← h1, ord_01_X0_ptS0, ord_01_X1_ptS0]
  norm_num

lemma ptS0_eq_12 : ptS0 = ptOfPrime (1, 2) (X 2) (prime_X 2) := by
  have ht := ft_ne_zero; have hv := fv_ne_zero
  apply eq_ptOfPrime_of_ord_eq_one (1, 2) (prime_X 2)
    ((mem_chartOpen_ptS0 (1, 2)).mpr (by decide)) coheight_ptS0
  have h0 : chartToFF (0, 2) (X 0) = ft := chartToFF_X (0, 2) 0
  have h2 : chartToFF (0, 2) (X 2) = fv⁻¹ := chartToFF_X (0, 2) 2
  have hord2 : X0.ord (chartToFF (0, 2) (X 2)) ptS0 = 1 := by
    rw [ptS0_eq_02]; exact ord_ptOfPrime_self (0, 2) (prime_X 2)
  have hord0 : X0.ord (chartToFF (0, 2) (X 0)) ptS0 = 0 := by
    rw [ptS0_eq_02]
    exact ord_chartToFF_eq_zero_of_notMem (0, 2)
      (notMem_span_of_eval (MvPolynomial.eval ![1, 1, 0]) (by simp) (by simp))
  rw [chartToFF_X (1, 2) 2, show (ft * fv)⁻¹ = ft⁻¹ * fv⁻¹ by field_simp [ht, hv],
    Scheme.ord_mul (inv_ne_zero ht) (inv_ne_zero hv), ord_inv ht, ← h0, ← h2, hord0, hord2]
  norm_num

lemma ptF1_eq_11 : ptF1 = ptOfPrime (1, 1) (X 0) (prime_X 0) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 1) (prime_X 0)
    ((mem_chartOpen_ptF1 (1, 1)).mpr rfl) coheight_ptF1
  have h10 : chartToFF (1, 0) (X 0) = ft⁻¹ := chartToFF_X (1, 0) 0
  rw [chartToFF_X (1, 1) 0, ← h10]
  exact ord_ptOfPrime_self (1, 0) (prime_X 0)

lemma ptF1_eq_12 : ptF1 = ptOfPrime (1, 2) (X 0) (prime_X 0) := by
  apply eq_ptOfPrime_of_ord_eq_one (1, 2) (prime_X 0)
    ((mem_chartOpen_ptF1 (1, 2)).mpr rfl) coheight_ptF1
  have h10 : chartToFF (1, 0) (X 0) = ft⁻¹ := chartToFF_X (1, 0) 0
  rw [chartToFF_X (1, 2) 0, ← h10]
  exact ord_ptOfPrime_self (1, 0) (prime_X 0)

/-- Exact divisor of `fu + fv` everywhere on `X0`: `div(u + v) = S₃ + F₁ - S₀`. -/
lemma ord_fu_add_fv_everywhere (z : X0) (hco : Order.coheight z = 1) :
    X0.ord (fu + fv) z =
      (if z = ptS3 then 1 else 0) + (if z = ptF1 then 1 else 0) - (if z = ptS0 then 1 else 0) := by
  have ht := ft_ne_zero; have hu := fu_ne_zero; have hv := fv_ne_zero
  obtain ⟨⟨a, b⟩, hz⟩ := exists_chart_mem z
  fin_cases a <;> fin_cases b
  · have hzS0 : z ≠ ptS0 := fun h => ((mem_chartOpen_ptS0 (0, 0)).mp (h ▸ hz)) rfl
    have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 0)).mp (h ▸ hz))
    rw [fu, fv, ← map_add, ord_chartToFF_of_prime (0, 0) prime_X1_add_X2 hz hco,
      if_neg hzF1, if_neg hzS0]
    change (if z = ptS3 then (1 : ℤ) else 0) = (if z = ptS3 then 1 else 0) + 0 - 0
    ring
  · have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 1)).mp (h ▸ hz))
    have heq : fu + fv = chartToFF (0, 1) (1 + X 2) / chartToFF (0, 1) (X 1) := by
      rw [map_add, map_one, chartToFF_X (0, 1) 2, chartToFF_X (0, 1) 1]
      field_simp [hu]
    rw [heq, ord_div (chartToFF_ne_zero _ prime_one_add_X2.ne_zero)
        (chartToFF_ne_zero _ (prime_X 1).ne_zero),
      ord_chartToFF_of_prime (0, 1) prime_one_add_X2 hz hco,
      ord_chartToFF_of_prime (0, 1) (prime_X 1) hz hco, ← ptS3_eq_01, if_neg hzF1]
    change (if z = ptS3 then (1 : ℤ) else 0) - (if z = ptS0 then 1 else 0) =
      (if z = ptS3 then 1 else 0) + 0 - (if z = ptS0 then 1 else 0)
    ring
  · have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 2)).mp (h ▸ hz))
    have heq : fu + fv = chartToFF (0, 2) (X 1 + 1) / chartToFF (0, 2) (X 2) := by
      rw [map_add, map_one, chartToFF_X (0, 2) 1, chartToFF_X (0, 2) 2]
      field_simp [hv]
    rw [heq, ord_div (chartToFF_ne_zero _ prime_X1_add_one.ne_zero)
        (chartToFF_ne_zero _ (prime_X 2).ne_zero),
      ord_chartToFF_of_prime (0, 2) prime_X1_add_one hz hco,
      ord_chartToFF_of_prime (0, 2) (prime_X 2) hz hco, ← ptS3_eq_02, ← ptS0_eq_02, if_neg hzF1]
    ring
  · have hzS0 : z ≠ ptS0 := fun h => ((mem_chartOpen_ptS0 (1, 0)).mp (h ▸ hz)) rfl
    have heq : fu + fv = chartToFF (1, 0) (X 0) * chartToFF (1, 0) (X 1 + X 2) := by
      rw [map_add, chartToFF_X (1, 0) 0, chartToFF_X (1, 0) 1, chartToFF_X (1, 0) 2]
      field_simp [ht]
    rw [heq, Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 0).ne_zero)
        (chartToFF_ne_zero _ prime_X1_add_X2.ne_zero),
      ord_chartToFF_of_prime (1, 0) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 0) prime_X1_add_X2 hz hco, ← ptS3_eq_10, if_neg hzS0]
    change (if z = ptF1 then (1 : ℤ) else 0) + (if z = ptS3 then 1 else 0) =
      (if z = ptS3 then 1 else 0) + (if z = ptF1 then 1 else 0) - 0
    ring
  · have heq : fu + fv =
        (chartToFF (1, 1) (X 0) * chartToFF (1, 1) (1 + X 2)) / chartToFF (1, 1) (X 1) := by
      rw [map_add, map_one, chartToFF_X (1, 1) 0, chartToFF_X (1, 1) 2, chartToFF_X (1, 1) 1]
      field_simp [ht, hu]
    rw [heq, ord_div (mul_ne_zero (chartToFF_ne_zero _ (prime_X 0).ne_zero)
          (chartToFF_ne_zero _ prime_one_add_X2.ne_zero))
        (chartToFF_ne_zero _ (prime_X 1).ne_zero),
      Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 0).ne_zero)
        (chartToFF_ne_zero _ prime_one_add_X2.ne_zero),
      ord_chartToFF_of_prime (1, 1) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 1) prime_one_add_X2 hz hco,
      ord_chartToFF_of_prime (1, 1) (prime_X 1) hz hco, ← ptF1_eq_11, ← ptS3_eq_11, ← ptS0_eq_11]
    ring
  · have heq : fu + fv =
        (chartToFF (1, 2) (X 0) * chartToFF (1, 2) (X 1 + 1)) / chartToFF (1, 2) (X 2) := by
      rw [map_add, map_one, chartToFF_X (1, 2) 0, chartToFF_X (1, 2) 1, chartToFF_X (1, 2) 2]
      field_simp [ht, hv]
    rw [heq, ord_div (mul_ne_zero (chartToFF_ne_zero _ (prime_X 0).ne_zero)
          (chartToFF_ne_zero _ prime_X1_add_one.ne_zero))
        (chartToFF_ne_zero _ (prime_X 2).ne_zero),
      Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 0).ne_zero)
        (chartToFF_ne_zero _ prime_X1_add_one.ne_zero),
      ord_chartToFF_of_prime (1, 2) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 2) prime_X1_add_one hz hco,
      ord_chartToFF_of_prime (1, 2) (prime_X 2) hz hco, ← ptF1_eq_12, ← ptS3_eq_12, ← ptS0_eq_12]
    ring

/-! ### Section 3c: UFD coprime fractions and order-to-divisibility lemmas -/

lemma notMem_of_isUnit_atPrime {p : Spec (CommRingCat.of P3)} {r : P3}
    (hu : letI : p.asIdeal.IsPrime := p.isPrime
          IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) r)) :
    r ∉ p.asIdeal := by
  let : p.asIdeal.IsPrime := p.isPrime
  rintro hmem
  rcases hu with ⟨u, hu⟩
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl
    ((u⁻¹ : (Localization.AtPrime p.asIdeal)ˣ) : Localization.AtPrime p.asIdeal)
  change IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = ↑u⁻¹ at hbs
  have hmul : algebraMap P3 (Localization.AtPrime p.asIdeal) r *
      IsLocalization.mk' (Localization.AtPrime p.asIdeal) b s = 1 := by
    rw [hbs, ← hu, Units.mul_inv]
  rw [show algebraMap P3 (Localization.AtPrime p.asIdeal) r =
        IsLocalization.mk' (Localization.AtPrime p.asIdeal) r (1 : p.asIdeal.primeCompl) from
        (IsLocalization.mk'_one _ _).symm,
    ← IsLocalization.mk'_mul, one_mul,
    show (1 : Localization.AtPrime p.asIdeal) =
      IsLocalization.mk' (Localization.AtPrime p.asIdeal) (1 : P3)
        (1 : p.asIdeal.primeCompl) from by rw [IsLocalization.mk'_one, map_one],
    IsLocalization.mk'_eq_iff_eq (M := p.asIdeal.primeCompl)
      (S := Localization.AtPrime p.asIdeal)] at hmul
  have heq := IsLocalization.injective (Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl_le_nonZeroDivisors hmul
  simp only [Submonoid.coe_one, one_mul, mul_one] at heq
  exact s.2 (heq ▸ Ideal.mul_mem_right b p.asIdeal hmem)

/-- Reduce any pair `(a, b)` in the UFD `P3` (`b ≠ 0`) to a coprime pair `(α, β)` with
`a * β = α * b`. -/
lemma exists_coprime_pair (a b : P3) (hb : b ≠ 0) :
    ∃ α β : P3, β ≠ 0 ∧ a * β = α * b ∧
      ∀ ϖ : P3, Prime ϖ → ϖ ∣ β → ¬ ϖ ∣ α := by
  induction b using WfDvdMonoid.induction_on_irreducible generalizing a with
  | zero => exact absurd rfl hb
  | unit u hu =>
    exact ⟨a, u, hu.ne_zero, rfl, fun ϖ hϖ hdvd _ =>
      hϖ.not_isUnit (isUnit_of_dvd_unit hdvd hu)⟩
  | mul b' u _ hu ih =>
    have hb' : b' ≠ 0 := right_ne_zero_of_mul hb
    have hup : Prime u := UniqueFactorizationMonoid.irreducible_iff_prime.mp hu
    by_cases hua : u ∣ a
    · obtain ⟨a', rfl⟩ := hua
      obtain ⟨α, β, hβ, heq, hcop⟩ := ih a' hb'
      exact ⟨α, β, hβ, by rw [mul_assoc, heq]; ring, hcop⟩
    · obtain ⟨α, β, hβ, heq, hcop⟩ := ih a hb'
      refine ⟨α, β * u, mul_ne_zero hβ hu.ne_zero, by rw [← mul_assoc, heq]; ring, ?_⟩
      intro ϖ hϖ hdvd hα
      rcases hϖ.dvd_or_dvd hdvd with hβd | hud
      · exact hcop ϖ hϖ hβd hα
      · obtain ⟨v, hv⟩ := hud
        have hv_unit : IsUnit v := (hu.isUnit_or_isUnit hv).resolve_left hϖ.not_isUnit
        have hu_dvd_ϖ : u ∣ ϖ := by
          obtain ⟨vu, hvu⟩ := hv_unit
          refine ⟨↑vu⁻¹, ?_⟩
          rw [hv, ← hvu, mul_assoc, Units.mul_inv, mul_one]
        have hu_dvd_α : u ∣ α := dvd_trans hu_dvd_ϖ hα
        have hu_dvd_aβ : u ∣ a * β := by
          rw [heq]; exact dvd_mul_of_dvd_left hu_dvd_α b'
        rcases hup.dvd_or_dvd hu_dvd_aβ with ha' | hβ'
        · exact hua ha'
        · exact hcop ϖ hϖ (dvd_trans (⟨v, hv⟩ : ϖ ∣ u) hβ') hα

/-- Represent any nonzero `q : X0.functionField` as a coprime fraction on chart `c`. -/
lemma exists_coprime_chartToFF (c : Fin 2 × Fin 3) {q : X0.functionField} (hq : q ≠ 0) :
    ∃ α β : P3, α ≠ 0 ∧ β ≠ 0 ∧ q = chartToFF c α / chartToFF c β ∧
      ∀ ϖ : P3, Prime ϖ → ϖ ∣ β → ¬ ϖ ∣ α := by
  have hfr := functionField_isFractionRing_of_isAffineOpen X0 (chartOpen c)
    (isAffineOpen_chartOpen c)
  obtain ⟨⟨s, t⟩, hst⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(X0, chartOpen c)) q
  have ht0 : (t : Γ(X0, chartOpen c)) ≠ 0 := nonZeroDivisors.ne_zero t.2
  have ht_ff : X0.germToFunctionField (chartOpen c) (t : Γ(X0, chartOpen c)) ≠ 0 :=
    (map_ne_zero_iff _ (X0.germToFunctionField_injective (chartOpen c))).mpr ht0
  have hq_eq : q = X0.germToFunctionField (chartOpen c) s /
      X0.germToFunctionField (chartOpen c) (t : Γ(X0, chartOpen c)) := by
    dsimp only at hst
    have hspec := IsLocalization.mk'_spec' (S := X0.functionField) s t
    rw [hst] at hspec
    exact eq_div_of_mul_eq ht_ff (by rw [mul_comm]; exact hspec)
  let a : P3 := (chartSec c).symm s
  let b : P3 := (chartSec c).symm (t : Γ(X0, chartOpen c))
  have hb0 : b ≠ 0 := fun h => ht0 (by
    have := congrArg (chartSec c) h
    simp [b] at this)
  have hq_ab : q = chartToFF c a / chartToFF c b := by
    rw [hq_eq]
    simp [chartToFF, a, b]
  obtain ⟨α, β, hβ0, heq, hcop⟩ := exists_coprime_pair a b hb0
  have hq_αβ : q = chartToFF c α / chartToFF c β := by
    rw [hq_ab, div_eq_div_iff (chartToFF_ne_zero c hb0) (chartToFF_ne_zero c hβ0),
      ← map_mul, ← map_mul, heq]
  have hα0 : α ≠ 0 := fun h0 => hq (by rw [hq_αβ, h0, map_zero, zero_div])
  exact ⟨α, β, hα0, hβ0, hq_αβ, hcop⟩

lemma ord_le_neg_one_of_coprime_dvd_den (c : Fin 2 × Fin 3) {α β ϖ : P3}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hϖ : Prime ϖ) (hdβ : ϖ ∣ β) (hndα : ¬ ϖ ∣ α) :
    X0.ord (chartToFF c α / chartToFF c β) (ptOfPrime c ϖ hϖ) ≤ -1 := by
  rw [ord_div (chartToFF_ne_zero c hα) (chartToFF_ne_zero c hβ)]
  have hα0 : X0.ord (chartToFF c α) (ptOfPrime c ϖ hϖ) = 0 :=
    ord_chartToFF_eq_zero_of_notMem c (fun h => hndα (Ideal.mem_span_singleton.mp h))
  obtain ⟨β', rfl⟩ := hdβ
  have hβ' : β' ≠ 0 := right_ne_zero_of_mul hβ
  rw [map_mul, Scheme.ord_mul (chartToFF_ne_zero c hϖ.ne_zero) (chartToFF_ne_zero c hβ'),
    ord_ptOfPrime_self c hϖ, hα0]
  have hge := ord_chartToFF_ge_zero c hβ' (ptOfPrime_mem_chartOpen c ϖ hϖ)
  omega

lemma ord_ge_one_of_coprime_dvd_num (c : Fin 2 × Fin 3) {α β ϖ : P3}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hϖ : Prime ϖ) (hdα : ϖ ∣ α) (hndβ : ¬ ϖ ∣ β) :
    (1 : ℤ) ≤ X0.ord (chartToFF c α / chartToFF c β) (ptOfPrime c ϖ hϖ) := by
  rw [ord_div (chartToFF_ne_zero c hα) (chartToFF_ne_zero c hβ)]
  have hβ0 : X0.ord (chartToFF c β) (ptOfPrime c ϖ hϖ) = 0 :=
    ord_chartToFF_eq_zero_of_notMem c (fun h => hndβ (Ideal.mem_span_singleton.mp h))
  obtain ⟨α', rfl⟩ := hdα
  have hα' : α' ≠ 0 := right_ne_zero_of_mul hα
  rw [map_mul, Scheme.ord_mul (chartToFF_ne_zero c hϖ.ne_zero) (chartToFF_ne_zero c hα'),
    ord_ptOfPrime_self c hϖ, hβ0]
  have hge := ord_chartToFF_ge_zero c hα' (ptOfPrime_mem_chartOpen c ϖ hϖ)
  omega

/-- If `r ∈ p.asIdeal` is nonzero in the UFD `P3` (`p.asIdeal` prime), then some prime factor
of `r` lies in `p.asIdeal`. -/
lemma exists_prime_dvd_mem_of_mem {I : Ideal P3} [hI : I.IsPrime] {r : P3}
    (hr0 : r ≠ 0) (hrI : r ∈ I) : ∃ ϖ : P3, Prime ϖ ∧ ϖ ∣ r ∧ ϖ ∈ I := by
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hr0
  | unit u hu => exact absurd (Ideal.eq_top_of_isUnit_mem I hrI hu) hI.ne_top
  | mul r' u _ hu ih =>
    rcases hI.mem_or_mem hrI with huI | hr'
    · exact ⟨u, UniqueFactorizationMonoid.irreducible_iff_prime.mp hu,
        dvd_mul_right u r', huI⟩
    · obtain ⟨ϖ, hϖ, hd, hm⟩ := ih (right_ne_zero_of_mul hr0) hr'
      exact ⟨ϖ, hϖ, dvd_mul_of_dvd_right hd u, hm⟩

/-- If `X0.ord (chartToFF c p) (ptOfPrime c ϖ hϖ) ≥ k`, then `ϖ ^ k ∣ p` in `P3`. -/
lemma pow_dvd_of_ord_ge (c : Fin 2 × Fin 3) {ϖ p : P3} (hϖ : Prime ϖ) (hp : p ≠ 0) (k : ℕ)
    (hord : (k : ℤ) ≤ X0.ord (chartToFF c p) (ptOfPrime c ϖ hϖ)) : ϖ ^ k ∣ p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hmem : p ∈ Ideal.span {ϖ} := by
      by_contra hnot
      have h0 : X0.ord (chartToFF c p) (ptOfPrime c ϖ hϖ) = 0 :=
        ord_chartToFF_eq_zero_of_notMem c hnot
      omega
    obtain ⟨p', rfl⟩ := Ideal.mem_span_singleton.mp hmem
    have hp' : p' ≠ 0 := right_ne_zero_of_mul hp
    rw [map_mul, Scheme.ord_mul (chartToFF_ne_zero c hϖ.ne_zero) (chartToFF_ne_zero c hp'),
      ord_ptOfPrime_self c hϖ] at hord
    have hkd : ϖ ^ k ∣ p' := ih hp' (by omega)
    obtain ⟨q, rfl⟩ := hkd
    exact ⟨q, by rw [pow_succ]; ring⟩

lemma chartEval_ne_zero_of_ne_zero (c : Fin 2 × Fin 3) {d : ℕ} {f : A} (hf : f ∈ 𝒜 d)
    (hf0 : f ≠ 0) : chartEval c f.1 ≠ 0 := by
  intro h0
  have hmk : chartEquiv c (HomogeneousLocalization.mk (mkDeg c f hf)) = 0 :=
    (chartBwd_mk c (mkDeg c f hf)).trans h0
  have hmk0 : HomogeneousLocalization.mk (mkDeg c f hf) = 0 :=
    (chartEquiv c).injective (by rw [hmk, map_zero])
  have hval : (HomogeneousLocalization.mk (mkDeg c f hf)).val = 0 := by
    rw [hmk0, HomogeneousLocalization.val_zero]
  rw [HomogeneousLocalization.val_mk,
    ← Localization.mk_zero (1 : Submonoid.powers (chartGen c)),
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  obtain ⟨⟨s, k, rfl⟩, hs⟩ := hval
  simp only [mkDeg, OneMemClass.coe_one, one_mul, mul_zero] at hs
  exact mul_ne_zero (pow_ne_zero k (chartGen_ne_zero c)) hf0 hs

lemma chartToFF_C (c : Fin 2 × Fin 3) (r : ℂ) :
    chartToFF c (MvPolynomial.C r) = chartToFF (0, 0) (MvPolynomial.C r) := by
  have hrel := chartToFF_chartEval_rel c (d := 0) (f := algebraMap ℂ A r) (eZero r).2
  simp only [pow_zero, mul_one] at hrel
  have hev : ∀ c' : Fin 2 × Fin 3, chartEval c' (algebraMap ℂ A r).1 = MvPolynomial.C r := by
    intro c'
    change chartEval c' (MvPolynomial.C r) = MvPolynomial.C r
    exact MvPolynomial.aeval_C _ r
  simpa [hev] using hrel

/-! ### Section 4: The ample `ℚ`-divisor `D` and `⌊-D⌋` -/

/-- The `ℚ`-divisor `D = (1/6)(S₁ + S₂ + S₃) + F₁` on `X0`. -/
noncomputable def divD : X0 →₀ ℚ :=
  (1 / 6 : ℚ) • Finsupp.single ptS1 1 +
  (1 / 6 : ℚ) • Finsupp.single ptS2 1 +
  (1 / 6 : ℚ) • Finsupp.single ptS3 1 +
  Finsupp.single ptF1 1

/-- The integral Cartier divisor `E = 6 D = S₁ + S₂ + S₃ + 6 F₁`. -/
noncomputable def divE6 : X0 →₀ ℤ :=
  Finsupp.single ptS1 1 +
  Finsupp.single ptS2 1 +
  Finsupp.single ptS3 1 +
  (6 : ℤ) • Finsupp.single ptF1 1

lemma divE6_apply (z : X0) :
    divE6 z =
      (if z = ptS1 then 1 else 0) + (if z = ptS2 then 1 else 0) +
      (if z = ptS3 then 1 else 0) + (if z = ptF1 then 6 else 0) := by
  simp only [divE6, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (b := z)]

lemma divD_apply (z : X0) :
    divD z =
      (if z = ptS1 then (1 / 6 : ℚ) else 0) + (if z = ptS2 then 1 / 6 else 0) +
      (if z = ptS3 then 1 / 6 else 0) + (if z = ptF1 then 1 else 0) := by
  simp only [divD, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (b := z)]

lemma six_mul_divD (z : X0) : (6 : ℚ) * divD z = (divE6 z : ℚ) := by
  rw [divD_apply, divE6_apply]
  split_ifs <;> norm_num

lemma isQDivisor_divD : IsQDivisor X0 divD := by
  intro z hz
  rw [Finsupp.mem_support_iff, divD_apply] at hz
  by_cases h1 : z = ptS1
  · subst h1; exact coheight_ptS1
  · by_cases h2 : z = ptS2
    · subst h2; exact coheight_ptS2
    · by_cases h3 : z = ptS3
      · subst h3; exact coheight_ptS3
      · by_cases h4 : z = ptF1
        · subst h4; exact coheight_ptF1
        · simp [h1, h2, h3, h4] at hz

lemma floorNeg_divD_apply (z : X0) :
    floorNeg divD z =
      -(if z = ptS1 then 1 else 0) - (if z = ptS2 then 1 else 0) -
      (if z = ptS3 then 1 else 0) - (if z = ptF1 then 1 else 0) := by
  rw [floorNeg, Finsupp.mapRange_apply, divD_apply]
  by_cases h1 : z = ptS1
  · subst h1
    simp [ptS1_ne_ptS2, ptS1_ne_ptS3, ptF1_ne_ptS1.symm]
    norm_num
  · by_cases h2 : z = ptS2
    · subst h2
      simp [h1, ptS2_ne_ptS3, ptF1_ne_ptS2.symm]
      norm_num
    · by_cases h3 : z = ptS3
      · subst h3
        simp [h1, h2, ptF1_ne_ptS3.symm]
        norm_num
      · by_cases h4 : z = ptF1
        · subst h4
          simp [h1, h2, h3]
          norm_num
        · simp [h1, h2, h3, h4]

/-- Degree-3 homogeneous defining section `hA = x₀⁶ y₁ y₂ (y₁ + y₂) ∈ 𝒜 3` of `divE6`. -/
noncomputable def hA : A := gen8 2 * gen8 5 * (gen8 2 + gen8 5)

lemma hA_mem : hA ∈ 𝒜 3 := by
  have h25 : gen8 2 * gen8 5 ∈ 𝒜 2 := by
    simpa using SetLike.mul_mem_graded (gen8_mem 2) (gen8_mem 5)
  have hsum : gen8 2 + gen8 5 ∈ 𝒜 1 := Submodule.add_mem _ (gen8_mem 2) (gen8_mem 5)
  simpa [hA] using SetLike.mul_mem_graded h25 hsum

lemma chartEval_hA (c : Fin 2 × Fin 3) :
    chartEval c hA.1 =
      match c with
      | (0, 0) => X 1 * X 2 * (X 1 + X 2)
      | (0, 1) => X 2 * (1 + X 2)
      | (0, 2) => X 1 * (X 1 + 1)
      | (1, 0) => X 0 ^ 6 * X 1 * X 2 * (X 1 + X 2)
      | (1, 1) => X 0 ^ 6 * X 2 * (1 + X 2)
      | (1, 2) => X 0 ^ 6 * X 1 * (X 1 + 1) := by
  have h2 : chartEval c (gen8 2).1 =
      X 0 ^ chartExp c (gen8Exp 2) 0 * X 1 ^ chartExp c (gen8Exp 2) 1 *
        X 2 ^ chartExp c (gen8Exp 2) 2 := chartEval_monomial_one c (gen8Exp 2)
  have h5 : chartEval c (gen8 5).1 =
      X 0 ^ chartExp c (gen8Exp 5) 0 * X 1 ^ chartExp c (gen8Exp 5) 1 *
        X 2 ^ chartExp c (gen8Exp 5) 2 := chartEval_monomial_one c (gen8Exp 5)
  change chartEval c ((gen8 2).1 * (gen8 5).1 * ((gen8 2).1 + (gen8 5).1)) = _
  rw [map_mul, map_mul, map_add, h2, h5]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> (simp [chartExp, gen8Exp] <;> ring)

lemma chartEval_hA_ne_zero (c : Fin 2 × Fin 3) : chartEval c hA.1 ≠ 0 := by
  rw [chartEval_hA c]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> dsimp only
  · exact mul_ne_zero (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero)
      prime_X1_add_X2.ne_zero
  · exact mul_ne_zero (prime_X 2).ne_zero prime_one_add_X2.ne_zero
  · exact mul_ne_zero (prime_X 1).ne_zero prime_X1_add_one.ne_zero
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 (prime_X 0).ne_zero) (prime_X 1).ne_zero)
        (prime_X 2).ne_zero)
      prime_X1_add_X2.ne_zero
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 (prime_X 0).ne_zero) (prime_X 2).ne_zero)
      prime_one_add_X2.ne_zero
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 (prime_X 0).ne_zero) (prime_X 1).ne_zero)
      prime_X1_add_one.ne_zero

/-- On every chart `c`, `chartToFF c (chartEval c hA.1)` has exact divisor `divE6`. -/
lemma ord_chartToFF_hA (c : Fin 2 × Fin 3) {z : X0} (hz : z ∈ chartOpen c)
    (hco : Order.coheight z = 1) :
    X0.ord (chartToFF c (chartEval c hA.1)) z = divE6 z := by
  rw [chartEval_hA c, divE6_apply]
  rcases c with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> dsimp only at hz ⊢
  · change X0.ord (chartToFF (0, 0) _) z = _
    have hz : z ∈ chartOpen (0, 0) := hz
    have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 0)).mp (h ▸ hz))
    rw [map_mul, map_mul,
      Scheme.ord_mul (mul_ne_zero (chartToFF_ne_zero _ (prime_X 1).ne_zero)
        (chartToFF_ne_zero _ (prime_X 2).ne_zero))
        (chartToFF_ne_zero _ prime_X1_add_X2.ne_zero),
      Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 1).ne_zero)
        (chartToFF_ne_zero _ (prime_X 2).ne_zero),
      ord_chartToFF_of_prime (0, 0) (prime_X 1) hz hco,
      ord_chartToFF_of_prime (0, 0) (prime_X 2) hz hco,
      ord_chartToFF_of_prime (0, 0) prime_X1_add_X2 hz hco, if_neg hzF1]
    change (if z = ptS1 then (1 : ℤ) else 0) + (if z = ptS2 then 1 else 0) +
      (if z = ptS3 then 1 else 0) = _
    ring
  · change X0.ord (chartToFF (0, 1) _) z = _
    have hz : z ∈ chartOpen (0, 1) := hz
    have hzS1 : z ≠ ptS1 := fun h => ((mem_chartOpen_ptS1 (0, 1)).mp (h ▸ hz)) rfl
    have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 1)).mp (h ▸ hz))
    rw [map_mul, Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 2).ne_zero)
        (chartToFF_ne_zero _ prime_one_add_X2.ne_zero),
      ord_chartToFF_of_prime (0, 1) (prime_X 2) hz hco,
      ord_chartToFF_of_prime (0, 1) prime_one_add_X2 hz hco,
      ← ptS2_eq_01, ← ptS3_eq_01, if_neg hzS1, if_neg hzF1]
    ring
  · change X0.ord (chartToFF (0, 2) _) z = _
    have hz : z ∈ chartOpen (0, 2) := hz
    have hzS2 : z ≠ ptS2 := fun h => ((mem_chartOpen_ptS2 (0, 2)).mp (h ▸ hz)) rfl
    have hzF1 : z ≠ ptF1 := fun h =>
      (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 2)).mp (h ▸ hz))
    rw [map_mul, Scheme.ord_mul (chartToFF_ne_zero _ (prime_X 1).ne_zero)
        (chartToFF_ne_zero _ prime_X1_add_one.ne_zero),
      ord_chartToFF_of_prime (0, 2) (prime_X 1) hz hco,
      ord_chartToFF_of_prime (0, 2) prime_X1_add_one hz hco,
      ← ptS1_eq_02, ← ptS3_eq_02, if_neg hzS2, if_neg hzF1]
    ring
  · change X0.ord (chartToFF (1, 0) _) z = _
    have hz : z ∈ chartOpen (1, 0) := hz
    rw [map_mul, map_mul, map_mul, map_pow,
      Scheme.ord_mul
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
          (chartToFF_ne_zero _ (prime_X 1).ne_zero)) (chartToFF_ne_zero _ (prime_X 2).ne_zero))
        (chartToFF_ne_zero _ prime_X1_add_X2.ne_zero),
      Scheme.ord_mul (mul_ne_zero (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 1).ne_zero)) (chartToFF_ne_zero _ (prime_X 2).ne_zero),
      Scheme.ord_mul (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 1).ne_zero),
      ord_pow_ff (chartToFF_ne_zero _ (prime_X 0).ne_zero),
      ord_chartToFF_of_prime (1, 0) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 0) (prime_X 1) hz hco,
      ord_chartToFF_of_prime (1, 0) (prime_X 2) hz hco,
      ord_chartToFF_of_prime (1, 0) prime_X1_add_X2 hz hco,
      ← ptS1_eq_10, ← ptS2_eq_10, ← ptS3_eq_10]
    change (6 : ℤ) * (if z = ptF1 then 1 else 0) + (if z = ptS1 then 1 else 0) +
      (if z = ptS2 then 1 else 0) + (if z = ptS3 then 1 else 0) = _
    split_ifs <;> ring
  · change X0.ord (chartToFF (1, 1) _) z = _
    have hz : z ∈ chartOpen (1, 1) := hz
    have hzS1 : z ≠ ptS1 := fun h => ((mem_chartOpen_ptS1 (1, 1)).mp (h ▸ hz)) rfl
    rw [map_mul, map_mul, map_pow,
      Scheme.ord_mul (mul_ne_zero (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 2).ne_zero)) (chartToFF_ne_zero _ prime_one_add_X2.ne_zero),
      Scheme.ord_mul (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 2).ne_zero),
      ord_pow_ff (chartToFF_ne_zero _ (prime_X 0).ne_zero),
      ord_chartToFF_of_prime (1, 1) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 1) (prime_X 2) hz hco,
      ord_chartToFF_of_prime (1, 1) prime_one_add_X2 hz hco,
      ← ptF1_eq_11, ← ptS2_eq_11, ← ptS3_eq_11, if_neg hzS1]
    split_ifs <;> ring
  · change X0.ord (chartToFF (1, 2) _) z = _
    have hz : z ∈ chartOpen (1, 2) := hz
    have hzS2 : z ≠ ptS2 := fun h => ((mem_chartOpen_ptS2 (1, 2)).mp (h ▸ hz)) rfl
    rw [map_mul, map_mul, map_pow,
      Scheme.ord_mul (mul_ne_zero (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 1).ne_zero)) (chartToFF_ne_zero _ prime_X1_add_one.ne_zero),
      Scheme.ord_mul (pow_ne_zero 6 (chartToFF_ne_zero _ (prime_X 0).ne_zero))
        (chartToFF_ne_zero _ (prime_X 1).ne_zero),
      ord_pow_ff (chartToFF_ne_zero _ (prime_X 0).ne_zero),
      ord_chartToFF_of_prime (1, 2) (prime_X 0) hz hco,
      ord_chartToFF_of_prime (1, 2) (prime_X 1) hz hco,
      ord_chartToFF_of_prime (1, 2) prime_X1_add_one hz hco,
      ← ptF1_eq_12, ← ptS1_eq_12, ← ptS3_eq_12, if_neg hzS2]
    split_ifs <;> ring

lemma isCartierDivisor_divE6 : IsCartierDivisor X0 divE6 := by
  intro x
  obtain ⟨c, hx⟩ := exists_chart_mem x
  refine ⟨chartOpen c, hx, (chartToFF c (chartEval c hA.1))⁻¹,
    inv_ne_zero (chartToFF_ne_zero c (chartEval_hA_ne_zero c)), fun z hz hco => ?_⟩
  rw [ord_inv (chartToFF_ne_zero c (chartEval_hA_ne_zero c)), ord_chartToFF_hA c hz hco]
  ring

/-- For any `m > 0` and nonzero `f ∈ 𝒜 m`, the global section
`s = (f / f_{0,0}^m)^3 / (hA / f_{0,0}^3)^m ∈ Γ(X0, O_X(m • divE6))` has exact nonvanishing locus
`Proj.basicOpen 𝒜 f`. -/
lemma nonvanishingSet_eq_basicOpen {m : ℕ} (_hm : 0 < m) {f : A} (hf : f ∈ 𝒜 m) (hf0 : f ≠ 0) :
    let s : X0.functionField :=
      chartToFF (0, 0) (chartEval (0, 0) f.1) ^ 3 /
        chartToFF (0, 0) (chartEval (0, 0) hA.1) ^ m
    s ≠ 0 ∧
    (∀ z : X0, Order.coheight z = 1 → (0 : ℤ) ≤ X0.ord s z + (m : ℤ) * divE6 z) ∧
    nonvanishingSet X0 ((m : ℤ) • divE6) s = (Proj.basicOpen 𝒜 f : Set X0) := by
  intro s
  have hs_chart : ∀ c : Fin 2 × Fin 3,
      s = chartToFF c (chartEval c f.1 ^ 3) * (chartToFF c (chartEval c hA.1) ^ m)⁻¹ := by
    intro c
    have hfc : chartToFF (0, 0) (chartEval (0, 0) (chartGen c).1) ≠ 0 := by
      rw [chartToFF_00_chartGen c]
      rcases c with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [ft_ne_zero, fu_ne_zero, fv_ne_zero]
    have h1 := chartToFF_chartEval_rel c hf
    have h2 := chartToFF_chartEval_rel c hA_mem
    have hh_c : chartToFF c (chartEval c hA.1) ^ m ≠ 0 :=
      pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c))
    have hh_00 : chartToFF (0, 0) (chartEval (0, 0) hA.1) ^ m ≠ 0 :=
      pow_ne_zero m (chartToFF_ne_zero (0, 0) (chartEval_hA_ne_zero (0, 0)))
    rw [show s = chartToFF (0, 0) (chartEval (0, 0) f.1) ^ 3 /
        chartToFF (0, 0) (chartEval (0, 0) hA.1) ^ m from rfl,
      map_pow, ← div_eq_mul_inv, div_eq_div_iff hh_00 hh_c, ← h1, ← h2]
    ring
  have hs_ne : s ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (chartToFF_ne_zero (0, 0) (chartEval_ne_zero_of_ne_zero _ hf hf0)))
      (pow_ne_zero m (chartToFF_ne_zero (0, 0) (chartEval_hA_ne_zero (0, 0))))
  have hs_ord : ∀ z : X0, Order.coheight z = 1 → (0 : ℤ) ≤ X0.ord s z + (m : ℤ) * divE6 z := by
    intro z hco
    obtain ⟨c, hz⟩ := exists_chart_mem z
    rw [hs_chart c,
      Scheme.ord_mul (chartToFF_ne_zero c (pow_ne_zero 3 (chartEval_ne_zero_of_ne_zero c hf hf0)))
        (inv_ne_zero (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c)))),
      ord_inv (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c))),
      ord_pow_ff (chartToFF_ne_zero c (chartEval_hA_ne_zero c)),
      ord_chartToFF_hA c hz hco]
    have hge := ord_chartToFF_ge_zero c (pow_ne_zero 3 (chartEval_ne_zero_of_ne_zero c hf hf0)) hz
    omega
  refine ⟨hs_ne, hs_ord, Set.Subset.antisymm ?_ ?_⟩
  · -- `nonvanishingSet ⊆ Proj.basicOpen 𝒜 f`
    rintro x ⟨U, hxU, g, hg0, hgord, r, hr_unit, hs_eq⟩
    obtain ⟨c, hxc⟩ := exists_chart_mem x
    rw [← opensRange_chartι c] at hxc
    obtain ⟨p, rfl⟩ := hxc
    let : p.asIdeal.IsPrime := p.isPrime
    have hxc' : chartι c p ∈ chartOpen c := by
      rw [← opensRange_chartι c]; exact Set.mem_range_self p
    let W : X0.Opens := U ⊓ chartOpen c
    have hxW : chartι c p ∈ W := ⟨hxU, hxc'⟩
    let q : X0.functionField := g * chartToFF c (chartEval c hA.1) ^ m
    have hq0 : q ≠ 0 :=
      mul_ne_zero hg0 (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c)))
    have hq_ord : ∀ z ∈ W, Order.coheight z = 1 → X0.ord q z = 0 := by
      intro z hzW hco
      rw [Scheme.ord_mul hg0 (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c))),
        ord_pow_ff (chartToFF_ne_zero c (chartEval_hA_ne_zero c)),
        ord_chartToFF_hA c hzW.2 hco]
      have hg0' := hgord z hzW.1 hco
      simp only [Finsupp.smul_apply, smul_eq_mul] at hg0'
      exact hg0'
    obtain ⟨α, β, hα0, hβ0, hq_eq, hcop⟩ := exists_coprime_chartToFF c hq0
    have hβ_not : β ∉ p.asIdeal := by
      intro hmem
      obtain ⟨ϖ, hϖ, hdvd, hϖp⟩ := exists_prime_dvd_mem_of_mem hβ0 hmem
      have hspec : specPrime ϖ hϖ ⤳ p :=
        (PrimeSpectrum.le_iff_specializes (specPrime ϖ hϖ) p).mp
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖp))
      have hzW : ptOfPrime c ϖ hϖ ∈ W :=
        hspec.mem_open (W.2.preimage (chartι c).continuous) hxW
      have h0 := hq_ord _ hzW (coheight_ptOfPrime c ϖ hϖ)
      rw [hq_eq] at h0
      have hle := ord_le_neg_one_of_coprime_dvd_den c hα0 hβ0 hϖ hdvd (hcop ϖ hϖ hdvd)
      omega
    have hα_not : α ∉ p.asIdeal := by
      intro hmem
      obtain ⟨ϖ, hϖ, hdvd, hϖp⟩ := exists_prime_dvd_mem_of_mem hα0 hmem
      have hspec : specPrime ϖ hϖ ⤳ p :=
        (PrimeSpectrum.le_iff_specializes (specPrime ϖ hϖ) p).mp
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖp))
      have hzW : ptOfPrime c ϖ hϖ ∈ W :=
        hspec.mem_open (W.2.preimage (chartι c).continuous) hxW
      have h0 := hq_ord _ hzW (coheight_ptOfPrime c ϖ hϖ)
      rw [hq_eq] at h0
      have hndβ : ¬ ϖ ∣ β := fun hdβ => hcop ϖ hϖ hdβ hdvd
      have hge := ord_ge_one_of_coprime_dvd_num c hα0 hβ0 hϖ hdvd hndβ
      omega
    -- Compare `chartToFF c (chartEval c f.1 ^ 3) = germToFF U r * q` in the stalk at `chartι c p`
    have : Nonempty U := ⟨⟨chartι c p, hxU⟩⟩
    have hff_eq : chartToFF c (chartEval c f.1 ^ 3) * chartToFF c β =
        X0.germToFunctionField U r * chartToFF c α := by
      have h1 : chartToFF c (chartEval c f.1 ^ 3) = X0.germToFunctionField U r * q := by
        have hch := hs_chart c
        rw [hs_eq] at hch
        have hmul := congrArg (· * chartToFF c (chartEval c hA.1) ^ m) hch
        have hh := pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c))
        simpa [q, mul_assoc, inv_mul_cancel₀ hh] using hmul.symm
      rw [h1, hq_eq, mul_assoc, div_mul_cancel₀ _ (chartToFF_ne_zero c hβ0)]
    have hstalk_eq :
        X0.presheaf.germ (chartOpen c) (chartι c p) hxc' (chartSec c (chartEval c f.1 ^ 3)) *
          X0.presheaf.germ (chartOpen c) (chartι c p) hxc' (chartSec c β) =
        X0.presheaf.germ U (chartι c p) hxU r *
          X0.presheaf.germ (chartOpen c) (chartι c p) hxc' (chartSec c α) := by
      apply IsFractionRing.injective (X0.presheaf.stalk (chartι c p)) X0.functionField
      rw [map_mul, map_mul,
        Scheme.algebraMap_germ_eq_germToFunctionField X0 hxc',
        Scheme.algebraMap_germ_eq_germToFunctionField X0 hxc',
        Scheme.algebraMap_germ_eq_germToFunctionField X0 hxU,
        Scheme.algebraMap_germ_eq_germToFunctionField X0 hxc']
      exact hff_eq
    have hloc_eq := congrArg (stalkEquivAtPrime c p) hstalk_eq
    rw [map_mul, map_mul, stalkEquivAtPrime_germ_chartSec, stalkEquivAtPrime_germ_chartSec,
      stalkEquivAtPrime_germ_chartSec] at hloc_eq
    have hu_r : IsUnit (stalkEquivAtPrime c p (X0.presheaf.germ U (chartι c p) hxU r)) :=
      (hr_unit.map (X0.presheaf.germ U (chartι c p) hxU).hom).map (stalkEquivAtPrime c p).toRingHom
    have hu_α : IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) α) :=
      IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨α, hα_not⟩ : p.asIdeal.primeCompl)
    have hu_β : IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) β) :=
      IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨β, hβ_not⟩ : p.asIdeal.primeCompl)
    have hu_f3 : IsUnit (algebraMap P3 (Localization.AtPrime p.asIdeal) (chartEval c f.1 ^ 3)) := by
      rcases hu_r with ⟨ur, hur⟩
      rcases hu_α with ⟨uα, huα⟩
      rcases hu_β with ⟨uβ, huβ⟩
      refine ⟨ur * uα * uβ⁻¹, ?_⟩
      change (ur : Localization.AtPrime p.asIdeal) * uα * ↑uβ⁻¹ = _
      rw [hur, huα, ← hloc_eq, ← huβ, mul_assoc, Units.mul_inv, mul_one]
    have hf3_not : chartEval c f.1 ^ 3 ∉ p.asIdeal := notMem_of_isUnit_atPrime hu_f3
    have hf_not : chartEval c f.1 ∉ p.asIdeal := fun hmem =>
      hf3_not (by rw [pow_succ]; exact Ideal.mul_mem_left _ _ hmem)
    exact (mem_basicOpen_chartι_iff c hf p).mpr hf_not
  · -- `Proj.basicOpen 𝒜 f ⊆ nonvanishingSet`
    intro x hxf
    obtain ⟨c, hxc⟩ := exists_chart_mem x
    let U : X0.Opens := Proj.basicOpen 𝒜 (chartGen c * f)
    have hU_eq : U = chartOpen c ⊓ Proj.basicOpen 𝒜 f := Proj.basicOpen_mul 𝒜 (chartGen c) f
    have hxU : x ∈ U := by rw [hU_eq]; exact ⟨hxc, hxf⟩
    have hle : U ≤ chartOpen c := by rw [hU_eq]; exact inf_le_left
    let g : X0.functionField := (chartToFF c (chartEval c hA.1) ^ m)⁻¹
    have hg0 : g ≠ 0 := inv_ne_zero (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c)))
    have hgord : ∀ z ∈ U, Order.coheight z = 1 → X0.ord g z + ((m : ℤ) • divE6) z = 0 := by
      intro z hzU hco
      rw [ord_inv (pow_ne_zero m (chartToFF_ne_zero c (chartEval_hA_ne_zero c))),
        ord_pow_ff (chartToFF_ne_zero c (chartEval_hA_ne_zero c)),
        ord_chartToFF_hA c (hle hzU) hco, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hf3_mem : f ^ 3 ∈ 𝒜 (3 * m) := by
      simpa [mul_comm] using SetLike.pow_mem_graded 3 hf
    let r_away : Away 𝒜 (chartGen c * f) :=
      HomogeneousLocalization.awayMap 𝒜 hf rfl
        (HomogeneousLocalization.mk (mkDeg c (f ^ 3) hf3_mem))
    let inv_away : Away 𝒜 (chartGen c * f) :=
      HomogeneousLocalization.mk
        { deg := 3 * (m + 1)
          num := ⟨chartGen c ^ (3 * (m + 1)), by
            simpa using SetLike.pow_mem_graded (3 * (m + 1)) (chartGen_mem c)⟩
          den := ⟨(chartGen c * f) ^ 3, by
            have hcf : chartGen c * f ∈ 𝒜 (1 + m) := SetLike.mul_mem_graded (chartGen_mem c) hf
            have h3 : (chartGen c * f) ^ 3 ∈ 𝒜 (3 * (1 + m)) := by
              simpa [mul_comm] using SetLike.pow_mem_graded 3 hcf
            simpa [add_comm] using h3⟩
          den_mem := ⟨3, rfl⟩ }
    have hr_away_unit : IsUnit r_away := by
      refine ⟨⟨r_away, inv_away, ?_, ?_⟩, rfl⟩
      · apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
        simp only [r_away, inv_away, HomogeneousLocalization.val_awayMap_mk, mkDeg,
          HomogeneousLocalization.val_mk, Localization.mk_mul]
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one, MulMemClass.coe_mul]
        rw [mul_pow, mul_pow]
        ring
      · apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
        simp only [r_away, inv_away, HomogeneousLocalization.val_awayMap_mk, mkDeg,
          HomogeneousLocalization.val_mk, Localization.mk_mul]
        rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, mul_one, MulMemClass.coe_mul]
        rw [mul_pow, mul_pow]
        ring
    let r : Γ(X0, U) := Proj.awayToSection 𝒜 (chartGen c * f) r_away
    have hr_unit : IsUnit r := hr_away_unit.map (Proj.awayToSection 𝒜 (chartGen c * f)).hom
    have hr_eq : r = X0.presheaf.map (homOfLE hle).op (chartSec c (chartEval c f.1 ^ 3)) := by
      have hsec : chartSec c (chartEval c f.1 ^ 3) =
          Proj.awayToSection 𝒜 (chartGen c)
            (HomogeneousLocalization.mk (mkDeg c (f ^ 3) hf3_mem)) := by
        rw [← map_pow, ← SubmonoidClass.coe_pow]
        exact chartSec_chartEval c hf3_mem
      rw [hsec]
      have h1 := Proj.awayMap_awayToSection 𝒜 (f := chartGen c) hf rfl
      exact (congrArg (fun φ => φ (HomogeneousLocalization.mk (mkDeg c (f ^ 3) hf3_mem))) h1)
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    refine ⟨U, hxU, g, hg0, hgord, r, hr_unit, ?_⟩
    rw [hs_chart c, hr_eq]
    have hgerm : (X0.germToFunctionField U).hom
        (X0.presheaf.map (homOfLE hle).op (chartSec c (chartEval c f.1 ^ 3))) =
        chartToFF c (chartEval c f.1 ^ 3) := by
      change (X0.presheaf.map (homOfLE hle).op ≫ X0.germToFunctionField U)
        (chartSec c (chartEval c f.1 ^ 3)) = _
      rw [X0.presheaf.germ_res]
      rfl
    change _ = (X0.germToFunctionField U).hom _ * g
    rw [hgerm]

/-- `divD` is an ample `ℚ`-divisor on `X0` (with multiple `k = 6`, `E = divE6`). -/
lemma isAmpleQDivisor_divD : IsAmpleQDivisor X0 divD := by
  refine ⟨6, divE6, by norm_num, six_mul_divD, isCartierDivisor_divE6, ?_⟩
  let B : Set (Set X0) :=
    {V : Set X0 | ∃ (m : ℕ) (s : X0.functionField) (U : X0.Opens),
      0 < m ∧ s ≠ 0 ∧
      (∀ z : X0, Order.coheight z = 1 → (0 : ℤ) ≤ X0.ord s z + (m : ℤ) * divE6 z) ∧
      IsAffineOpen U ∧ (U : Set X0) = nonvanishingSet X0 ((m : ℤ) • divE6) s ∧ V = (U : Set X0)}
  have hmemB : ∀ {m : ℕ} (hm : 0 < m) {f : A} (hf : f ∈ 𝒜 m) (hf0 : f ≠ 0),
      (Proj.basicOpen 𝒜 f : Set X0) ∈ B := by
    intro m hm f hf hf0
    obtain ⟨hs0, hsord, hnv⟩ := nonvanishingSet_eq_basicOpen hm hf hf0
    refine ⟨m, _, Proj.basicOpen 𝒜 f, hm, hs0, hsord, ?_, hnv.symm, rfl⟩
    exact Proj.isAffineOpen_basicOpen 𝒜 f hf hm
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro V ⟨_, _, U, _, _, _, _, _, rfl⟩
    exact U.2
  · intro x W hxW hW
    have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range fun f : A =>
        (Proj.basicOpen 𝒜 f : Set X0)) := by
      have hb := Proj.isBasis_basicOpen 𝒜
      rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨f, rfl⟩; exact (Proj.basicOpen 𝒜 f).2
      · intro y S hyS hS
        obtain ⟨U, ⟨f, rfl⟩, hyU, hUS⟩ := hb (U := ⟨S, hS⟩) hyS
        exact ⟨_, ⟨f, rfl⟩, hyU, hUS⟩
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgW⟩ := hbasis.exists_subset_of_mem_open hxW hW
    have hx_iSup : x ∈ ⨆ d : ℕ, Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 d g) := by
      rwa [← Proj.basicOpen_eq_iSup_proj 𝒜 g]
    obtain ⟨d, hxd⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_iSup
    have hle_g : (Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 d g) : Set X0) ⊆ W :=
      Set.Subset.trans (by
        intro y hy
        change y ∈ Proj.basicOpen 𝒜 g
        rw [Proj.basicOpen_eq_iSup_proj 𝒜 g]
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨d, hy⟩) hgW
    by_cases hd : 0 < d
    · have hf0 : GradedRing.proj 𝒜 d g ≠ 0 := fun h0 => by
        rw [h0] at hxd; exact hxd (zero_mem _)
      exact ⟨(Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 d g) : Set X0),
        hmemB hd (GradedRing.proj_apply 𝒜 d g ▸ SetLike.coe_mem _) hf0, hxd, hle_g⟩
    · have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨c, hxc⟩ := exists_chart_mem x
      let f1 : A := chartGen c * GradedRing.proj 𝒜 0 g
      have hf1_mem : f1 ∈ 𝒜 1 := by
        simpa using SetLike.mul_mem_graded (chartGen_mem c)
          (GradedRing.proj_apply 𝒜 0 g ▸ SetLike.coe_mem _)
      have hxf1 : x ∈ Proj.basicOpen 𝒜 f1 := by
        rw [show f1 = chartGen c * GradedRing.proj 𝒜 0 g from rfl, Proj.basicOpen_mul]
        exact ⟨hxc, hxd⟩
      have hf1_ne : f1 ≠ 0 := fun h0 => by rw [h0] at hxf1; exact hxf1 (zero_mem _)
      refine ⟨(Proj.basicOpen 𝒜 f1 : Set X0), hmemB Nat.one_pos hf1_mem hf1_ne, hxf1, ?_⟩
      intro y hy
      rw [show f1 = chartGen c * GradedRing.proj 𝒜 0 g from rfl, Proj.basicOpen_mul] at hy
      exact hle_g hy.2

/-! ### Section 5: Laurent `(0, 0, 0)`-coefficient and nontriviality of Čech `H²` -/

/-- Monomial `(0, N, N)` in `Fin 3 →₀ ℕ`. -/
noncomputable def expNN (N : ℕ) : Fin 3 →₀ ℕ := Finsupp.single 1 N + Finsupp.single 2 N

lemma X1X2_pow_eq_monomial (M : ℕ) :
    ((X 1 * X 2 : P3) ^ M) = MvPolynomial.monomial (expNN M) (1 : ℂ) := by
  rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, one_mul, expNN]

lemma coeff_mul_X1X2_pow (p : P3) (M N : ℕ) :
    (p * (X 1 * X 2 : P3) ^ M).coeff (expNN (N + M)) = p.coeff (expNN N) := by
  rw [X1X2_pow_eq_monomial]
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  have hsum_exp : expNN (N + M) = expNN N + expNN M := by
    ext i; fin_cases i <;> simp [expNN]
  have hstep : ∀ t : Fin 3 →₀ ℕ,
      (MvPolynomial.monomial t (p.coeff t) * MvPolynomial.monomial (expNN M) 1).coeff
        (expNN (N + M)) =
      (MvPolynomial.monomial t (p.coeff t)).coeff (expNN N) := by
    intro t
    rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, hsum_exp]
    by_cases h : t = expNN N
    · subst h; simp
    · have h' : t + expNN M ≠ expNN N + expNN M := fun heq => h (add_right_cancel heq)
      simp [h, h']
  simp_rw [hstep]
  rw [← MvPolynomial.coeff_sum, ← p.as_sum]

lemma coeff_eq_zero_of_pow_X_dvd {i : Fin 3} {k : ℕ} {p : P3} (hdvd : (X i : P3) ^ k ∣ p)
    {s : Fin 3 →₀ ℕ} (hs : s i < k) : p.coeff s = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  conv_lhs => rw [q.as_sum]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have hi := congrArg (fun u : Fin 3 →₀ ℕ => u i) h
    simp at hi
    omega
  · rfl

/-- `IsTorus q` means `q ∈ ℂ[t, u±¹, v±¹]` inside `X0.functionField`. -/
def IsTorus (q : X0.functionField) : Prop :=
  ∃ (p : P3) (N : ℕ), q = chartToFF (0, 0) p / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N)

lemma laurentCoeff0_well_defined {p₁ p₂ : P3} {N₁ N₂ : ℕ}
    (heq : chartToFF (0, 0) p₁ / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₁) =
           chartToFF (0, 0) p₂ / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₂)) :
    p₁.coeff (expNN N₁) = p₂.coeff (expNN N₂) := by
  have hd1 : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₁) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero _ (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  have hd2 : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₂) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero _ (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  rw [div_eq_div_iff hd1 hd2, ← map_mul, ← map_mul] at heq
  have hp : p₁ * (X 1 * X 2 : P3) ^ N₂ = p₂ * (X 1 * X 2 : P3) ^ N₁ :=
    chartToFF_injective (0, 0) heq
  have hc := congrArg (MvPolynomial.coeff (expNN (N₁ + N₂))) hp
  rw [coeff_mul_X1X2_pow, add_comm N₁ N₂, coeff_mul_X1X2_pow] at hc
  exact hc

/-- The `(0, 0, 0)`-Laurent coefficient on `ℂ[t, u±¹, v±¹] ⊆ X0.functionField`. -/
noncomputable def laurentCoeff0 (q : X0.functionField) : ℂ :=
  if h : IsTorus q then
    (Classical.choose h).coeff (expNN (Classical.choose (Classical.choose_spec h)))
  else 0

lemma laurentCoeff0_eq (p : P3) (N : ℕ) :
    laurentCoeff0 (chartToFF (0, 0) p / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N)) =
      p.coeff (expNN N) := by
  have h : IsTorus (chartToFF (0, 0) p / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N)) := ⟨p, N, rfl⟩
  rw [laurentCoeff0, dif_pos h]
  exact laurentCoeff0_well_defined (Classical.choose_spec (Classical.choose_spec h)).symm

lemma laurentCoeff0_zero : laurentCoeff0 0 = 0 := by
  have h0 : (0 : X0.functionField) =
      chartToFF (0, 0) 0 / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ 0) := by simp
  rw [h0, laurentCoeff0_eq, MvPolynomial.coeff_zero]

lemma laurentCoeff0_one : laurentCoeff0 1 = 1 := by
  have h1 : (1 : X0.functionField) =
      chartToFF (0, 0) 1 / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ 0) := by simp
  rw [h1, laurentCoeff0_eq, show expNN 0 = 0 by ext i; fin_cases i <;> simp [expNN],
    MvPolynomial.coeff_one, if_pos rfl]

lemma laurentCoeff0_add {q₁ q₂ : X0.functionField} (h₁ : IsTorus q₁) (h₂ : IsTorus q₂) :
    laurentCoeff0 (q₁ + q₂) = laurentCoeff0 q₁ + laurentCoeff0 q₂ := by
  obtain ⟨p₁, N₁, rfl⟩ := h₁
  obtain ⟨p₂, N₂, rfl⟩ := h₂
  have hd1 : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₁) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero _ (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  have hd2 : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₂) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero _ (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  have hsum : chartToFF (0, 0) p₁ / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₁) +
      chartToFF (0, 0) p₂ / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N₂) =
      chartToFF (0, 0) (p₁ * (X 1 * X 2) ^ N₂ + p₂ * (X 1 * X 2) ^ N₁) /
        chartToFF (0, 0) ((X 1 * X 2 : P3) ^ (N₁ + N₂)) := by
    rw [div_add_div _ _ hd1 hd2, map_add, map_mul, map_mul, pow_add, map_mul]
    ring
  rw [hsum, laurentCoeff0_eq, laurentCoeff0_eq, laurentCoeff0_eq, MvPolynomial.coeff_add,
    coeff_mul_X1X2_pow, add_comm N₁ N₂, coeff_mul_X1X2_pow]

/-- Any `q ∈ X0.functionField` regular on `chartOpen (0, 0) \ {ptS1, ptS2}` is a torus element. -/
lemma isTorus_of_ord_ge_zero {q : X0.functionField}
    (hord : ∀ z ∈ chartOpen (0, 0), Order.coheight z = 1 → z ≠ ptS1 → z ≠ ptS2 →
      (0 : ℤ) ≤ X0.ord q z) : IsTorus q := by
  by_cases hq0 : q = 0
  · subst hq0; exact ⟨0, 0, by simp⟩
  obtain ⟨α, β, hα0, hβ0, hq_eq, hcop⟩ := exists_coprime_chartToFF (0, 0) hq0
  have hfac : ∀ b : P3, b ≠ 0 →
      (∀ ϖ : P3, Prime ϖ → ϖ ∣ b → Associated ϖ (X 1) ∨ Associated ϖ (X 2)) →
      ∃ (u : P3ˣ) (k₁ k₂ : ℕ), b = (u : P3) * X 1 ^ k₁ * X 2 ^ k₂ := by
    intro b hb0 hall
    induction b using WfDvdMonoid.induction_on_irreducible with
    | zero => exact absurd rfl hb0
    | unit u hu =>
      rcases hu with ⟨u', rfl⟩
      exact ⟨u', 0, 0, by simp⟩
    | mul b' w _ hw ih =>
      have hw_prime : Prime w := UniqueFactorizationMonoid.irreducible_iff_prime.mp hw
      obtain ⟨u, k₁, k₂, rfl⟩ := ih (right_ne_zero_of_mul hb0)
        (fun ϖ hϖ hd => hall ϖ hϖ (dvd_mul_of_dvd_right hd w))
      rcases hall w hw_prime (dvd_mul_right w _) with ⟨v, hv⟩ | ⟨v, hv⟩
      · have hw_eq : w = (↑v⁻¹ : P3) * X 1 := by
          rw [← hv, mul_comm (↑v⁻¹ : P3), mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, mul_one]
        exact ⟨u * v⁻¹, k₁ + 1, k₂, by rw [hw_eq, Units.val_mul, pow_succ]; ring⟩
      · have hw_eq : w = (↑v⁻¹ : P3) * X 2 := by
          rw [← hv, mul_comm (↑v⁻¹ : P3), mul_assoc, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, mul_one]
        exact ⟨u * v⁻¹, k₁, k₂ + 1, by rw [hw_eq, Units.val_mul, pow_succ]; ring⟩
  have hβ_primes : ∀ ϖ : P3, Prime ϖ → ϖ ∣ β → Associated ϖ (X 1) ∨ Associated ϖ (X 2) := by
    intro ϖ hϖ hdvd
    have hle := ord_le_neg_one_of_coprime_dvd_den (0, 0) hα0 hβ0 hϖ hdvd (hcop ϖ hϖ hdvd)
    rw [← hq_eq] at hle
    by_cases h1 : ptOfPrime (0, 0) ϖ hϖ = ptS1
    · left
      have hinj := congrArg PrimeSpectrum.asIdeal ((chartι (0, 0)).isOpenEmbedding.injective h1)
      change Ideal.span {ϖ} = Ideal.span {X 1} at hinj
      exact Ideal.span_singleton_eq_span_singleton.mp hinj
    · by_cases h2 : ptOfPrime (0, 0) ϖ hϖ = ptS2
      · right
        have hinj := congrArg PrimeSpectrum.asIdeal ((chartι (0, 0)).isOpenEmbedding.injective h2)
        change Ideal.span {ϖ} = Ideal.span {X 2} at hinj
        exact Ideal.span_singleton_eq_span_singleton.mp hinj
      · exfalso
        have hge := hord _ (ptOfPrime_mem_chartOpen (0, 0) ϖ hϖ)
          (coheight_ptOfPrime (0, 0) ϖ hϖ) h1 h2
        omega
  obtain ⟨u, k₁, k₂, hβ_eq⟩ := hfac β hβ0 hβ_primes
  let N : ℕ := max k₁ k₂
  let p : P3 := α * ((↑u⁻¹ : P3) * X 1 ^ (N - k₁) * X 2 ^ (N - k₂))
  refine ⟨p, N, ?_⟩
  rw [hq_eq, div_eq_div_iff (chartToFF_ne_zero (0, 0) hβ0)
    (chartToFF_ne_zero (0, 0)
      (pow_ne_zero N (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))),
    ← map_mul, ← map_mul]
  congr 1
  have hk1 : N - k₁ + k₁ = N := Nat.sub_add_cancel (le_max_left k₁ k₂)
  have hk2 : N - k₂ + k₂ = N := Nat.sub_add_cancel (le_max_right k₁ k₂)
  calc α * (X 1 * X 2) ^ N
      = α * (X 1 ^ (N - k₁ + k₁) * X 2 ^ (N - k₂ + k₂)) := by rw [hk1, hk2, mul_pow]
    _ = α * ((↑u⁻¹ * (u : P3)) * (X 1 ^ (N - k₁) * X 1 ^ k₁) * (X 2 ^ (N - k₂) * X 2 ^ k₂)) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, pow_add, pow_add]
    _ = p * β := by rw [hβ_eq]; simp only [p]; ring

lemma laurentCoeff0_eq_zero_of_ord_ptS1 {q : X0.functionField} (hq : IsTorus q)
    (hord : q = 0 ∨ (1 : ℤ) ≤ X0.ord q ptS1) : laurentCoeff0 q = 0 := by
  rcases hord with rfl | hord
  · exact laurentCoeff0_zero
  obtain ⟨p, N, rfl⟩ := hq
  rw [laurentCoeff0_eq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hden : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero N (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  have hfu0 : chartToFF (0, 0) (X 1) = fu := rfl
  have hfv0 : chartToFF (0, 0) (X 2) = fv := rfl
  rw [ord_div (chartToFF_ne_zero (0, 0) hp0) hden, map_pow, map_mul, hfu0, hfv0,
    ord_pow_ff (mul_ne_zero fu_ne_zero fv_ne_zero), Scheme.ord_mul fu_ne_zero fv_ne_zero,
    ord_fu_ptS1, ord_fv_ptS1] at hord
  have hord' : ((N + 1 : ℕ) : ℤ) ≤ X0.ord (chartToFF (0, 0) p) ptS1 := by push_cast; omega
  have hdvd : (X 1 : P3) ^ (N + 1) ∣ p :=
    pow_dvd_of_ord_ge (0, 0) (prime_X 1) hp0 (N + 1) hord'
  exact coeff_eq_zero_of_pow_X_dvd hdvd (by simp [expNN])

lemma laurentCoeff0_eq_zero_of_ord_ptS2 {q : X0.functionField} (hq : IsTorus q)
    (hord : q = 0 ∨ (1 : ℤ) ≤ X0.ord q ptS2) : laurentCoeff0 q = 0 := by
  rcases hord with rfl | hord
  · exact laurentCoeff0_zero
  obtain ⟨p, N, rfl⟩ := hq
  rw [laurentCoeff0_eq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hden : chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N) ≠ 0 :=
    chartToFF_ne_zero (0, 0) (pow_ne_zero N (mul_ne_zero (prime_X 1).ne_zero (prime_X 2).ne_zero))
  have hfu0 : chartToFF (0, 0) (X 1) = fu := rfl
  have hfv0 : chartToFF (0, 0) (X 2) = fv := rfl
  rw [ord_div (chartToFF_ne_zero (0, 0) hp0) hden, map_pow, map_mul, hfu0, hfv0,
    ord_pow_ff (mul_ne_zero fu_ne_zero fv_ne_zero), Scheme.ord_mul fu_ne_zero fv_ne_zero,
    ord_fu_ptS2, ord_fv_ptS2] at hord
  have hord' : ((N + 1 : ℕ) : ℤ) ≤ X0.ord (chartToFF (0, 0) p) ptS2 := by push_cast; omega
  have hdvd : (X 2 : P3) ^ (N + 1) ∣ p :=
    pow_dvd_of_ord_ge (0, 0) (prime_X 2) hp0 (N + 1) hord'
  exact coeff_eq_zero_of_pow_X_dvd hdvd (by simp [expNN])

lemma laurentCoeff0_eq_zero_of_ord_ptS0 {q : X0.functionField} (hq : IsTorus q)
    (hord : q = 0 ∨ (1 : ℤ) ≤ X0.ord q ptS0) : laurentCoeff0 q = 0 := by
  rcases hord with rfl | hord
  · exact laurentCoeff0_zero
  obtain ⟨p, N, rfl⟩ := hq
  rw [laurentCoeff0_eq]
  by_cases hp0 : p = 0
  · subst hp0; simp
  let D : ℕ := max (2 * N) (p.support.sup fun t => t 1 + t 2)
  have h2N : 2 * N ≤ D := le_max_left _ _
  have hsup : ∀ t ∈ p.support, t 1 + t 2 ≤ D := fun t ht =>
    le_trans (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t 1 + t 2) ht) (le_max_right _ _)
  let φ : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun t =>
    Finsupp.single 0 (t 0) + Finsupp.single 1 (D - (t 1 + t 2)) + Finsupp.single 2 (t 2)
  let p' : P3 := ∑ t ∈ p.support, MvPolynomial.monomial (φ t) (p.coeff t)
  have hu := fu_ne_zero
  have hmon_00 : ∀ (t : Fin 3 →₀ ℕ) (r : ℂ),
      chartToFF (0, 0) (MvPolynomial.monomial t r) =
        chartToFF (0, 0) (MvPolynomial.C r) * ft ^ (t 0) * fu ^ (t 1) * fv ^ (t 2) := by
    intro t r
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset t (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three]
    simp only [map_mul, map_pow, ft, fu, fv]
    ring
  have hp'_ff : chartToFF (0, 1) p' * fu ^ D = chartToFF (0, 0) p := by
    conv_rhs => rw [p.as_sum]
    simp only [p', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hmon_00 t (p.coeff t)]
    have hmon_01 : chartToFF (0, 1) (MvPolynomial.monomial (φ t) (p.coeff t)) =
        chartToFF (0, 0) (MvPolynomial.C (p.coeff t)) *
          ft ^ (t 0) * (fu⁻¹) ^ (D - (t 1 + t 2)) * (fv / fu) ^ (t 2) := by
      rw [MvPolynomial.monomial_eq,
        Finsupp.prod_of_support_subset (φ t) (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [map_mul, map_pow, chartToFF_C, chartToFF_X, φ, Finsupp.add_apply,
        Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
      ring
    rw [hmon_01]
    have hD_split : D = (D - (t 1 + t 2)) + t 1 + t 2 := by have := hsup t ht; omega
    have hfu_D : fu ^ D = fu ^ (D - (t 1 + t 2)) * fu ^ (t 1) * fu ^ (t 2) := by
      conv_lhs => rw [hD_split]
      rw [pow_add, pow_add]
    rw [hfu_D, inv_pow, div_pow]
    field_simp [hu]
  have hden_ff : chartToFF (0, 1) (X 1 ^ (D - 2 * N) * X 2 ^ N) * fu ^ D =
      chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N) := by
    have h1 : chartToFF (0, 1) (X 1) = fu⁻¹ := chartToFF_X (0, 1) 1
    have h2 : chartToFF (0, 1) (X 2) = fv / fu := chartToFF_X (0, 1) 2
    have hfu0 : chartToFF (0, 0) (X 1) = fu := rfl
    have hfv0 : chartToFF (0, 0) (X 2) = fv := rfl
    rw [map_mul, map_pow, map_pow, h1, h2, map_pow, map_mul, hfu0, hfv0]
    have hD_split : D = (D - 2 * N) + N + N := by omega
    have hfu_D : fu ^ D = fu ^ (D - 2 * N) * fu ^ N * fu ^ N := by
      conv_lhs => rw [hD_split]
      rw [pow_add, pow_add]
    rw [hfu_D, inv_pow, div_pow]
    field_simp [hu]
    rw [mul_pow, mul_comm]
  have hden01_ne : chartToFF (0, 1) (X 1 ^ (D - 2 * N) * X 2 ^ N) ≠ 0 :=
    chartToFF_ne_zero (0, 1) (mul_ne_zero (pow_ne_zero _ (prime_X 1).ne_zero)
      (pow_ne_zero _ (prime_X 2).ne_zero))
  have hq_01 : chartToFF (0, 0) p / chartToFF (0, 0) ((X 1 * X 2 : P3) ^ N) =
      chartToFF (0, 1) p' / chartToFF (0, 1) (X 1 ^ (D - 2 * N) * X 2 ^ N) := by
    rw [← hp'_ff, ← hden_ff, mul_div_mul_right _ _ (pow_ne_zero D hu)]
  have hp'_ne : p' ≠ 0 := fun h0 => by
    have h1 := hp'_ff
    rw [h0, map_zero, zero_mul] at h1
    exact chartToFF_ne_zero (0, 0) hp0 h1.symm
  rw [hq_01, ord_div (chartToFF_ne_zero (0, 1) hp'_ne) hden01_ne, map_mul, map_pow, map_pow,
    Scheme.ord_mul (pow_ne_zero _ (chartToFF_ne_zero (0, 1) (prime_X 1).ne_zero))
      (pow_ne_zero _ (chartToFF_ne_zero (0, 1) (prime_X 2).ne_zero)),
    ord_pow_ff (chartToFF_ne_zero (0, 1) (prime_X 1).ne_zero),
    ord_pow_ff (chartToFF_ne_zero (0, 1) (prime_X 2).ne_zero),
    ord_01_X1_ptS0, ord_01_X2_ptS0] at hord
  have hord' : ((D - 2 * N + 1 : ℕ) : ℤ) ≤ X0.ord (chartToFF (0, 1) p') ptS0 := by
    push_cast; omega
  have hdvd : (X 1 : P3) ^ (D - 2 * N + 1) ∣ p' :=
    pow_dvd_of_ord_ge (0, 1) (prime_X 1) hp'_ne (D - 2 * N + 1) hord'
  let s' : Fin 3 →₀ ℕ := Finsupp.single 1 (D - 2 * N) + Finsupp.single 2 N
  have hcoeff0 : p'.coeff s' = 0 :=
    coeff_eq_zero_of_pow_X_dvd hdvd (by simp [s'])
  have hcoeff_eq : p'.coeff s' = p.coeff (expNN N) := by
    simp only [p', MvPolynomial.coeff_sum]
    have hstep : ∀ t ∈ p.support,
        (MvPolynomial.monomial (φ t) (p.coeff t)).coeff s' =
        (MvPolynomial.monomial t (p.coeff t)).coeff (expNN N) := by
      intro t ht
      rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : φ t = s' ↔ t = expNN N := by
        constructor
        · intro heq
          have h0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
          have h1 := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
          have h2 := congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq
          simp only [φ, s', Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h0 h1 h2
          have ht12 := hsup t ht
          ext i; fin_cases i <;> simp [expNN] <;> omega
        · intro heq; subst heq
          ext i; fin_cases i
          · simp [φ, s', expNN]
          · simp [φ, s', expNN]; omega
          · simp [φ, s', expNN]
      by_cases h : t = expNN N
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [Finset.sum_congr rfl hstep, ← MvPolynomial.coeff_sum, ← p.as_sum]
  rw [← hcoeff_eq, hcoeff0]

/-! ### Section 5b: The 6-chart affine cover `U6` and Čech `H²` nonvanishing -/

/-- Enumeration `Fin 6 ≃ Fin 2 × Fin 3` of the 6 affine charts. -/
def fin6Equiv : Fin 6 ≃ Fin 2 × Fin 3 where
  toFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (0, 2)
    | 3 => (1, 0)
    | 4 => (1, 1)
    | 5 => (1, 2)
  invFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (0, 2) => 2
    | (1, 0) => 3
    | (1, 1) => 4
    | (1, 2) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv c := by rcases c with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- The 6-element affine open cover of `X0`. -/
noncomputable def U6 : Fin 6 → X0.Opens := fun j => chartOpen (fin6Equiv j)

lemma isAffineOpen_U6 (j : Fin 6) : IsAffineOpen (U6 j) :=
  isAffineOpen_chartOpen (fin6Equiv j)

lemma iSup_U6_eq_top : (⨆ j : Fin 6, U6 j) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc⟩ := exists_chart_mem x
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨fin6Equiv.symm c, ?_⟩
  simpa [U6] using hc

lemma mem_pi_opens_iff {α : Type*} [Fintype α] (V : α → X0.Opens) (z : X0) :
    z ∈ (∏ᶜ V : X0.Opens) ↔ ∀ a, z ∈ V a := by
  constructor
  · intro hz a
    exact CategoryTheory.leOfHom (Limits.Pi.π V a) hz
  · intro hz
    let W : X0.Opens := ⟨⋂ a, (V a : Set X0), isOpen_iInter_of_finite fun a => (V a).2⟩
    have hle : W ≤ ∏ᶜ V :=
      CategoryTheory.leOfHom (Limits.Pi.lift fun a =>
        CategoryTheory.homOfLE (Set.iInter_subset (fun a => (V a : Set X0)) a))
    exact hle (Set.mem_iInter.mpr hz)

lemma nonempty_pi_U6 {α : Type*} [Fintype α] (x : α → Fin 6) :
    ((∏ᶜ (U6 ∘ x) : X0.Opens) : Set X0).Nonempty :=
  ⟨genericPt, (mem_pi_opens_iff (U6 ∘ x) genericPt).mpr fun a =>
    genericPt_mem_chartOpen (fin6Equiv (x a))⟩

/-- Orientation sign on ordered triples of fiber indices `Fin 3`. -/
def permSign : Fin 3 → Fin 3 → Fin 3 → ℤ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

lemma permSign_cocycle (b₀ b₁ b₂ b₃ : Fin 3) :
    permSign b₁ b₂ b₃ - permSign b₀ b₂ b₃ + permSign b₀ b₁ b₃ - permSign b₀ b₁ b₂ = 0 := by
  fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₃ <;> rfl

lemma permSign_ne_zero_surj {b₀ b₁ b₂ : Fin 3} (h : permSign b₀ b₁ b₂ ≠ 0) (r : Fin 3) :
    r = b₀ ∨ r = b₁ ∨ r = b₂ := by
  fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases r <;> simp [permSign] at h ⊢

/-- Any section `g ∈ O_X(⌊-D⌋)` over `U_{0,0} ∩ U_{0,1} ∩ U_{0,2}` has `IsTorus (g / (u+v))`. -/
lemma isTorus_of_mem_x0 (x₀ : Fin 3 → Fin 6) (hx0 : x₀ = ![0, 1, 2])
    (g : divisorialSections X0 hDVR_X0 (floorNeg divD) (∏ᶜ (U6 ∘ x₀))) :
    IsTorus ((g : X0.functionField) / (fu + fv)) := by
  rcases g.2 with hg0 | ⟨_, hgord⟩
  · rw [hg0, zero_div]; exact ⟨0, 0, by simp⟩
  apply isTorus_of_ord_ge_zero
  intro z hz00 hco hzS1 hzS2
  have hz01 : z ∈ chartOpen (0, 1) := by
    rw [← opensRange_chartι (0, 0)] at hz00
    obtain ⟨p, rfl⟩ := hz00
    let : p.asIdeal.IsPrime := p.isPrime
    rw [chartOpen, mem_basicOpen_chartι_iff (0, 0) (chartGen_mem (0, 1))]
    intro hmem
    have hX1 : (X 1 : P3) ∈ p.asIdeal := by
      have : chartEval (0, 0) (chartGen (0, 1)).1 = X 1 := by
        simpa [chartGen, chartIdx] using chartEval_00_gen8 2
      rwa [← this]
    have hp_ht : p.asIdeal.height = 1 := by
      rw [idealHeight_eq_coheight (CommRingCat.of P3) p,
        ← coheight_eq_of_isOpenImmersion (chartι (0, 0))]
      exact hco
    have hsp : (Ideal.span {(X 1 : P3)}).IsPrime :=
      (Ideal.span_singleton_prime (prime_X 1).ne_zero).mpr (prime_X 1)
    have hle : Ideal.span {(X 1 : P3)} ≤ p.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX1)
    have heq : Ideal.span {(X 1 : P3)} = p.asIdeal := by
      by_contra hne
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
      rw [height_span_prime (prime_X 1), hp_ht] at h2
      norm_num at h2
    exact hzS1 (by rw [ptS1, ptOfPrime]; congr 1; exact PrimeSpectrum.ext heq.symm)
  have hz02 : z ∈ chartOpen (0, 2) := by
    rw [← opensRange_chartι (0, 0)] at hz00
    obtain ⟨p, rfl⟩ := hz00
    let : p.asIdeal.IsPrime := p.isPrime
    rw [chartOpen, mem_basicOpen_chartι_iff (0, 0) (chartGen_mem (0, 2))]
    intro hmem
    have hX2 : (X 2 : P3) ∈ p.asIdeal := by
      have : chartEval (0, 0) (chartGen (0, 2)).1 = X 2 := by
        simpa [chartGen, chartIdx] using chartEval_00_gen8 5
      rwa [← this]
    have hp_ht : p.asIdeal.height = 1 := by
      rw [idealHeight_eq_coheight (CommRingCat.of P3) p,
        ← coheight_eq_of_isOpenImmersion (chartι (0, 0))]
      exact hco
    have hsp : (Ideal.span {(X 2 : P3)}).IsPrime :=
      (Ideal.span_singleton_prime (prime_X 2).ne_zero).mpr (prime_X 2)
    have hle : Ideal.span {(X 2 : P3)} ≤ p.asIdeal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX2)
    have heq : Ideal.span {(X 2 : P3)} = p.asIdeal := by
      by_contra hne
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
      rw [height_span_prime (prime_X 2), hp_ht] at h2
      norm_num at h2
    exact hzS2 (by rw [ptS2, ptOfPrime]; congr 1; exact PrimeSpectrum.ext heq.symm)
  have hz_pi : z ∈ (∏ᶜ (U6 ∘ x₀) : X0.Opens) := by
    rw [mem_pi_opens_iff]
    intro a
    subst hx0
    fin_cases a
    · exact hz00
    · exact hz01
    · exact hz02
  have hzS0 : z ≠ ptS0 := fun h => ((mem_chartOpen_ptS0 (0, 0)).mp (h ▸ hz00)) rfl
  have hzF1 : z ≠ ptF1 := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) ((mem_chartOpen_ptF1 (0, 0)).mp (h ▸ hz00))
  by_cases hg0' : (g : X0.functionField) = 0
  · rw [hg0', zero_div, Scheme.ord_zero]; simp
  rw [ord_div hg0' fu_add_fv_ne_zero, ord_fu_add_fv_everywhere z hco]
  have hge := hgord z hz_pi hco
  rw [floorNeg_divD_apply z, if_neg hzS1, if_neg hzS2, if_neg hzF1] at hge
  rw [if_neg hzF1, if_neg hzS0]
  omega

/-- The Čech `H²` of `O_X(⌊-D⌋)` on the 6-chart affine cover `U6` is nontrivial! -/
lemma cechH2_nontrivial :
    ¬ Subsingleton
      (((CategoryTheory.cechComplexFunctor U6).obj
        (divisorialPresheaf X0 hDVR_X0 (floorNeg divD))).homology 2) := by
  let P := divisorialPresheaf X0 hDVR_X0 (floorNeg divD)
  let K := (CategoryTheory.cechComplexFunctor U6).obj P
  -- Helper: `P.map` preserves the underlying function in `X0.functionField` on nonempty opens
  have hPmap_val : ∀ {U V : X0.Opens} (f : V ⟶ U)
      (hV : (V : Set X0).Nonempty) (g : divisorialSections X0 hDVR_X0 (floorNeg divD) U),
      ((show divisorialSections X0 hDVR_X0 (floorNeg divD) V from (P.map f.op) g : _) :
        X0.functionField) = (g : X0.functionField) := by
    intro U V f hV g
    dsimp only [P, divisorialPresheaf]
    rw [dif_pos hV]
    rfl
  -- Step 1: Construct the explicit 2-cocycle `σ : AddCommGrpCat.of ℤ ⟶ K.X 2`
  have hσ_mem : ∀ (x : Fin 3 → Fin 6),
      permSign (fin6Equiv (x 0)).2 (fin6Equiv (x 1)).2 (fin6Equiv (x 2)).2 • (fu + fv) ∈
        divisorialSections X0 hDVR_X0 (floorNeg divD) (∏ᶜ (U6 ∘ x)) := by
    intro x
    let sgn : ℤ := permSign (fin6Equiv (x 0)).2 (fin6Equiv (x 1)).2 (fin6Equiv (x 2)).2
    by_cases hs0 : sgn = 0
    · left; simp [sgn, hs0]
    · right
      refine ⟨nonempty_pi_U6 x, fun z hz hco => ?_⟩
      have hsurj := permSign_ne_zero_surj hs0
      have hzS0 : z ≠ ptS0 := fun h => by
        rcases hsurj 0 with h0 | h1 | h2
        · exact ((mem_chartOpen_ptS0 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 0)) h0.symm
        · exact ((mem_chartOpen_ptS0 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 1)) h1.symm
        · exact ((mem_chartOpen_ptS0 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 2)) h2.symm
      have hzS1 : z ≠ ptS1 := fun h => by
        rcases hsurj 1 with h0 | h1 | h2
        · exact ((mem_chartOpen_ptS1 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 0)) h0.symm
        · exact ((mem_chartOpen_ptS1 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 1)) h1.symm
        · exact ((mem_chartOpen_ptS1 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 2)) h2.symm
      have hzS2 : z ≠ ptS2 := fun h => by
        rcases hsurj 2 with h0 | h1 | h2
        · exact ((mem_chartOpen_ptS2 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 0)) h0.symm
        · exact ((mem_chartOpen_ptS2 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 1)) h1.symm
        · exact ((mem_chartOpen_ptS2 _).mp (h ▸ (mem_pi_opens_iff _ z).mp hz 2)) h2.symm
      have hsgn_pm : sgn = 1 ∨ sgn = -1 := by
        dsimp only [sgn] at hs0 ⊢
        generalize (fin6Equiv (x 0)).2 = b0 at hs0 ⊢
        generalize (fin6Equiv (x 1)).2 = b1 at hs0 ⊢
        generalize (fin6Equiv (x 2)).2 = b2 at hs0 ⊢
        fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> simp [permSign] at hs0 ⊢
      have hord_sgn : X0.ord (sgn • (fu + fv)) z = X0.ord (fu + fv) z := by
        rcases hsgn_pm with h1 | hm1
        · rw [h1, one_zsmul]
        · rw [hm1, neg_one_zsmul]
          have : Nonempty (⊤ : X0.Opens) := ⟨⟨z, Set.mem_univ z⟩⟩
          have hneg1 : (X0.germToFunctionField ⊤).hom (-1) = (-1 : X0.functionField) := by
            rw [map_neg, map_one]
          have hord1 : X0.ord (-1 : X0.functionField) z = 0 := by
            have := @Scheme.ord_of_isUnit X0 _ _ ⊤ ⟨⟨z, Set.mem_univ z⟩⟩ (-1) isUnit_one.neg
              z (Set.mem_univ z)
            rwa [hneg1] at this
          rw [neg_eq_neg_one_mul, Scheme.ord_mul (neg_ne_zero.mpr one_ne_zero) fu_add_fv_ne_zero,
            hord1, zero_add]
      rw [hord_sgn, ord_fu_add_fv_everywhere z hco, floorNeg_divD_apply z,
        if_neg hzS0, if_neg hzS1, if_neg hzS2]
      omega
  let F2 : (Fin 3 → Fin 6) → AddCommGrpCat := fun x => P.obj (Opposite.op (∏ᶜ (U6 ∘ x)))
  let σComp : ∀ (x : Fin 3 → Fin 6), AddCommGrpCat.of ℤ ⟶ F2 x := fun x =>
    AddCommGrpCat.ofHom
      { toFun := fun n => n • ⟨_, hσ_mem x⟩
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul _ a b }
  let σ : AddCommGrpCat.of ℤ ⟶ ∏ᶜ F2 := Limits.Pi.lift σComp
  -- Verify `σ ≫ K.d 2 3 = 0`
  have hσ_cycle : (σ : AddCommGrpCat.of ℤ ⟶ K.X 2) ≫ K.d 2 3 = 0 := by
    let F3 : (Fin 4 → Fin 6) → AddCommGrpCat := fun y => P.obj (Opposite.op (∏ᶜ (U6 ∘ y)))
    let d23 : ∏ᶜ F2 ⟶ ∏ᶜ F3 := K.d 2 3
    change σ ≫ d23 = 0
    apply Limits.Pi.hom_ext
    intro y
    rw [Limits.zero_comp, Category.assoc]
    let C := (Limits.FormalCoproduct.cosimplicialObjectFunctor
      (Limits.FormalCoproduct.mk _ U6).cech).obj P
    let δ23 (i : Fin 4) : ∏ᶜ F2 ⟶ ∏ᶜ F3 := C.δ i
    have hd_π : d23 ≫ Limits.Pi.π F3 y =
        ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
          (Limits.Pi.π F2 (y ∘ Fin.succAbove i) ≫
            P.map (Limits.Pi.lift (fun a => Limits.Pi.π (U6 ∘ y) (Fin.succAbove i a))).op) := by
      have hd23_eq : d23 = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • δ23 i :=
        CochainComplex.of_d (fun n => C.obj ⟨n⟩)
          (AlgebraicTopology.AlternatingCofaceMapComplex.objD C) 2
      rw [hd23_eq, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      congr 1
      exact Limits.Pi.lift_π _ y
    rw [hd_π, Preadditive.comp_sum]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply Subtype.ext
    let F : Fin 4 → (AddCommGrpCat.of ℤ ⟶ P.obj (Opposite.op (∏ᶜ (U6 ∘ y)))) := fun i =>
      (-1 : ℤ) ^ (i : ℕ) •
        (σ ≫ Limits.Pi.π F2 (y ∘ Fin.succAbove i) ≫
          P.map (Limits.Pi.lift (fun a => Limits.Pi.π (U6 ∘ y) (Fin.succAbove i a))).op)
    let toFF : P.obj (Opposite.op (∏ᶜ (U6 ∘ y))) →+ X0.functionField :=
      (divisorialSections X0 hDVR_X0 (floorNeg divD) (∏ᶜ (U6 ∘ y))).subtype
    change toFF ((∑ i : Fin 4, F i) n) = 0
    have hval_sum : ∀ (s : Finset (Fin 4)),
        toFF ((∑ i ∈ s, F i) n) = ∑ i ∈ s, toFF (F i n) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change toFF (F a n + (∑ i ∈ s, F i) n) = _
        rw [map_add, ih]
    rw [hval_sum Finset.univ]
    have hterm : ∀ i : Fin 4,
        toFF (F i n) =
        ((-1 : ℤ) ^ (i : ℕ) * n *
          permSign (fin6Equiv (y (Fin.succAbove i 0))).2
            (fin6Equiv (y (Fin.succAbove i 1))).2
            (fin6Equiv (y (Fin.succAbove i 2))).2) • (fu + fv) := by
      intro i
      dsimp only [F, σ]
      rw [← Category.assoc, Limits.Pi.lift_π]
      change toFF ((-1 : ℤ) ^ (i : ℕ) •
        (P.map (Limits.Pi.lift (fun a => Limits.Pi.π (U6 ∘ y) (Fin.succAbove i a))).op)
          (σComp (y ∘ Fin.succAbove i) n)) = _
      rw [map_zsmul]
      have hres : toFF ((P.map (Limits.Pi.lift
          (fun a => Limits.Pi.π (U6 ∘ y) (Fin.succAbove i a))).op)
          (σComp (y ∘ Fin.succAbove i) n)) =
          n • (permSign (fin6Equiv (y (Fin.succAbove i 0))).2
            (fin6Equiv (y (Fin.succAbove i 1))).2
            (fin6Equiv (y (Fin.succAbove i 2))).2 • (fu + fv)) := by
        dsimp only [toFF, P, divisorialPresheaf]
        rw [dif_pos (nonempty_pi_U6 y)]
        rfl
      rw [hres, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      push_cast; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show (3 : Fin 4).val = 3 from rfl,
      show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl,
      show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
    have hcoc := permSign_cocycle
      (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2
    have hsum0 :
        (1 * n * permSign (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 +
         (-1) * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 +
         (-1) ^ 2 * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 3)).2 +
         (-1) ^ 3 * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2 : ℤ) =
        0 := by
      have : (1 * n * permSign (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 +
         (-1) * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 +
         (-1) ^ 2 * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 3)).2 +
         (-1) ^ 3 * n * permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2) =
         n * (permSign (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 -
              permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 2)).2 (fin6Equiv (y 3)).2 +
              permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 3)).2 -
              permSign (fin6Equiv (y 0)).2 (fin6Equiv (y 1)).2 (fin6Equiv (y 2)).2) := by ring
      rw [this, hcoc, mul_zero]
    rw [← add_zsmul, ← add_zsmul, ← add_zsmul, hsum0, zero_zsmul]
  -- Step 2: Construct the coboundary-killing functional `ψ : ∏ᶜ F2 ⟶ AddCommGrpCat.of ℂ`
  let x₀ : Fin 3 → Fin 6 := ![0, 1, 2]
  let F1 : (Fin 2 → Fin 6) → AddCommGrpCat := fun x => P.obj (Opposite.op (∏ᶜ (U6 ∘ x)))
  let eval₀ : P.obj (Opposite.op (∏ᶜ (U6 ∘ x₀))) ⟶ AddCommGrpCat.of ℂ :=
    AddCommGrpCat.ofHom
      { toFun := fun g => laurentCoeff0 ((g : X0.functionField) / (fu + fv))
        map_zero' := by
          change laurentCoeff0 (0 / (fu + fv)) = 0
          rw [zero_div]
          exact laurentCoeff0_zero
        map_add' := fun a b => by
          change laurentCoeff0 (((a : X0.functionField) + (b : X0.functionField)) / (fu + fv)) = _
          rw [add_div]
          exact laurentCoeff0_add (isTorus_of_mem_x0 x₀ rfl a) (isTorus_of_mem_x0 x₀ rfl b) }
  let ψ : ∏ᶜ F2 ⟶ AddCommGrpCat.of ℂ := Limits.Pi.π F2 x₀ ≫ eval₀
  -- Verify `K.d 1 2 ≫ ψ = 0` (each of the 3 face terms vanishes individually!)
  have hψ_cobdry : K.d 1 2 ≫ (ψ : K.X 2 ⟶ AddCommGrpCat.of ℂ) = 0 := by
    let C := (Limits.FormalCoproduct.cosimplicialObjectFunctor
      (Limits.FormalCoproduct.mk _ U6).cech).obj P
    let δ12 (i : Fin 3) : ∏ᶜ F1 ⟶ ∏ᶜ F2 := C.δ i
    let d12 : ∏ᶜ F1 ⟶ ∏ᶜ F2 := K.d 1 2
    change d12 ≫ (Limits.Pi.π F2 x₀ ≫ eval₀) = 0
    rw [← Category.assoc]
    have hd_π : d12 ≫ Limits.Pi.π F2 x₀ =
        ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
          (Limits.Pi.π F1 (x₀ ∘ Fin.succAbove i) ≫
            P.map (Limits.Pi.lift (fun a => Limits.Pi.π (U6 ∘ x₀) (Fin.succAbove i a))).op) := by
      have hd12_eq : d12 = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • δ12 i :=
        CochainComplex.of_d (fun n => C.obj ⟨n⟩)
          (AlgebraicTopology.AlternatingCofaceMapComplex.objD C) 1
      rw [hd12_eq, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      congr 1
      exact Limits.Pi.lift_π _ x₀
    rw [hd_π, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Preadditive.zsmul_comp, Category.assoc]
    let φi : (∏ᶜ (U6 ∘ x₀) : X0.Opens) ⟶ (∏ᶜ (U6 ∘ (x₀ ∘ Fin.succAbove i)) : X0.Opens) :=
      Limits.Pi.lift (fun a => Limits.Pi.π (U6 ∘ x₀) (Fin.succAbove i a))
    suffices h0 : P.map φi.op ≫ eval₀ = 0 by
      change (-1 : ℤ) ^ (i : ℕ) •
        (Limits.Pi.π F1 (x₀ ∘ Fin.succAbove i) ≫ (P.map φi.op ≫ eval₀)) = 0
      rw [h0, Limits.comp_zero, zsmul_zero]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro (g : divisorialSections X0 hDVR_X0 (floorNeg divD) _)
    have hres_val : ((show divisorialSections X0 hDVR_X0 (floorNeg divD) (∏ᶜ (U6 ∘ x₀)) from
        (P.map φi.op) g).1 : X0.functionField) = (g : X0.functionField) :=
      hPmap_val φi (nonempty_pi_U6 x₀) g
    have htorus : IsTorus ((g : X0.functionField) / (fu + fv)) := by
      rw [← hres_val]
      exact isTorus_of_mem_x0 x₀ rfl _
    change laurentCoeff0 (((show divisorialSections X0 hDVR_X0 (floorNeg divD) (∏ᶜ (U6 ∘ x₀)) from
        (P.map φi.op) g).1) / (fu + fv)) = 0
    rw [hres_val]
    rcases g.2 with hg0 | ⟨_, hgord⟩
    · rw [hg0, zero_div]; exact laurentCoeff0_zero
    by_cases hg0' : (g : X0.functionField) = 0
    · rw [hg0', zero_div]; exact laurentCoeff0_zero
    fin_cases i
    · -- i = 0: pair (0, 1) and (0, 2) contains `ptS0`
      apply laurentCoeff0_eq_zero_of_ord_ptS0 htorus
      right
      have hmem : ptS0 ∈ (∏ᶜ (U6 ∘ (x₀ ∘ Fin.succAbove (0 : Fin 3))) : X0.Opens) := by
        rw [mem_pi_opens_iff]; intro a; fin_cases a
        · exact (mem_chartOpen_ptS0 (0, 1)).mpr (by decide)
        · exact (mem_chartOpen_ptS0 (0, 2)).mpr (by decide)
      have hge := hgord ptS0 hmem coheight_ptS0
      rw [floorNeg_divD_apply, if_neg ptS0_ne_ptS1, if_neg ptS0_ne_ptS2,
        if_neg ptS0_ne_ptS3, if_neg ptF1_ne_ptS0.symm] at hge
      rw [ord_div hg0' fu_add_fv_ne_zero, ord_fu_add_fv_everywhere ptS0 coheight_ptS0,
        if_neg ptS0_ne_ptS3, if_neg ptF1_ne_ptS0.symm, if_pos rfl]
      omega
    · -- i = 1: pair (0, 0) and (0, 2) contains `ptS1`
      apply laurentCoeff0_eq_zero_of_ord_ptS1 htorus
      right
      have hmem : ptS1 ∈ (∏ᶜ (U6 ∘ (x₀ ∘ Fin.succAbove (1 : Fin 3))) : X0.Opens) := by
        rw [mem_pi_opens_iff]; intro a; fin_cases a
        · exact (mem_chartOpen_ptS1 (0, 0)).mpr (by decide)
        · exact (mem_chartOpen_ptS1 (0, 2)).mpr (by decide)
      have hge := hgord ptS1 hmem coheight_ptS1
      rw [floorNeg_divD_apply, if_pos rfl, if_neg ptS1_ne_ptS2,
        if_neg ptS1_ne_ptS3, if_neg ptF1_ne_ptS1.symm] at hge
      rw [ord_div hg0' fu_add_fv_ne_zero, ord_fu_add_fv_everywhere ptS1 coheight_ptS1,
        if_neg ptS1_ne_ptS3, if_neg ptF1_ne_ptS1.symm, if_neg ptS0_ne_ptS1.symm]
      omega
    · -- i = 2: pair (0, 0) and (0, 1) contains `ptS2`
      apply laurentCoeff0_eq_zero_of_ord_ptS2 htorus
      right
      have hmem : ptS2 ∈ (∏ᶜ (U6 ∘ (x₀ ∘ Fin.succAbove (2 : Fin 3))) : X0.Opens) := by
        rw [mem_pi_opens_iff]; intro a; fin_cases a
        · exact (mem_chartOpen_ptS2 (0, 0)).mpr (by decide)
        · exact (mem_chartOpen_ptS2 (0, 1)).mpr (by decide)
      have hge := hgord ptS2 hmem coheight_ptS2
      rw [floorNeg_divD_apply, if_neg ptS1_ne_ptS2.symm, if_pos rfl,
        if_neg ptS2_ne_ptS3, if_neg ptF1_ne_ptS2.symm] at hge
      rw [ord_div hg0' fu_add_fv_ne_zero, ord_fu_add_fv_everywhere ptS2 coheight_ptS2,
        if_neg ptS2_ne_ptS3, if_neg ptF1_ne_ptS2.symm, if_neg ptS0_ne_ptS2.symm]
      omega
  -- Step 3: Evaluate `(σ ≫ ψ) 1 = 1 ≠ 0`
  have hσψ : (σ ≫ ψ) (1 : ℤ) = (1 : ℂ) := by
    have hcomp : σ ≫ ψ = σComp x₀ ≫ eval₀ := by
      change Limits.Pi.lift σComp ≫ Limits.Pi.π F2 x₀ ≫ eval₀ = σComp x₀ ≫ eval₀
      rw [← Category.assoc, Limits.Pi.lift_π]
    rw [hcomp]
    change laurentCoeff0 (((1 : ℤ) • (permSign 0 1 2 • (fu + fv))) / (fu + fv)) = 1
    simp only [permSign, one_zsmul, div_self fu_add_fv_ne_zero]
    exact laurentCoeff0_one
  -- Step 4: Conclude `¬ Subsingleton (K.homology 2)` via `K.homologyIsoSc'` + `descHomology`
  intro hsub
  let S := K.sc' 1 2 3
  let eH : K.homology 2 ≅ S.homology := K.homologyIsoSc' 1 2 3 (by simp) (by simp)
  have hsubS : Subsingleton S.homology :=
    ⟨fun a b => by
      have ha : eH.inv a = eH.inv b := @Subsingleton.elim _ hsub _ _
      have := congrArg eH.hom ha
      change (eH.inv ≫ eH.hom) a = (eH.inv ≫ eH.hom) b at this
      simpa using this⟩
  let σS : AddCommGrpCat.of ℤ ⟶ S.X₂ := σ
  let ψS : S.X₂ ⟶ AddCommGrpCat.of ℂ := ψ
  have hσ_S : σS ≫ S.g = 0 := hσ_cycle
  have hψ_S : S.f ≫ ψS = 0 := hψ_cobdry
  let cσ : AddCommGrpCat.of ℤ ⟶ S.cycles := S.liftCycles σS hσ_S
  have hto : S.toCycles ≫ (S.iCycles ≫ ψS) = 0 := by
    rw [← Category.assoc, S.toCycles_i, hψ_S]
  let φ : S.homology ⟶ AddCommGrpCat.of ℂ := S.descHomology (S.iCycles ≫ ψS) hto
  have hcomp : cσ ≫ S.homologyπ ≫ φ = σS ≫ ψS := by
    rw [S.π_descHomology, ← Category.assoc, S.liftCycles_i]
  have hzero : (cσ ≫ S.homologyπ) (1 : ℤ) = 0 := @Subsingleton.elim _ hsubS _ 0
  have h1 : (σS ≫ ψS) (1 : ℤ) = 0 := by
    rw [← hcomp]
    change φ ((cσ ≫ S.homologyπ) (1 : ℤ)) = 0
    rw [hzero, map_zero]
  change (σ ≫ ψ) (1 : ℤ) = 0 at h1
  rw [hσψ] at h1
  exact one_ne_zero h1

/-! ### Section 5c: Main theorem assembly -/

theorem solution :
    ∃ (n i : ℕ) (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ))
      (_ : IsIntegral X) (_ : IsLocallyNoetherian X) (_ : Scheme.IsSeparated X)
      (hDVR : ∀ z : X, Order.coheight z = 1 →
        IsDiscreteValuationRing (X.presheaf.stalk z))
      (D : X →₀ ℚ),
      1 ≤ n ∧ i ≤ n - 1 ∧
      Smooth π ∧ IsProper π ∧ IsProjectiveOverC π ∧
      topologicalKrullDim X = (n : WithBot ℕ∞) ∧
      IsQDivisor X D ∧ IsAmpleQDivisor X D ∧
      ∃ (m : ℕ) (U : Fin m → X.Opens),
        (∀ j, IsAffineOpen (U j)) ∧ (⨆ j, U j) = ⊤ ∧
        ¬ Subsingleton
          (((CategoryTheory.cechComplexFunctor U).obj
            (divisorialPresheaf X hDVR (floorNeg D))).homology i) :=
  ⟨3, 2, X0, π, instIsIntegralX0, instIsLocallyNoetherianX0, instIsSeparatedX0, hDVR_X0, divD,
    by norm_num, by norm_num, instSmooth_π, instIsProper_π, isProjectiveOverC_π,
    topologicalKrullDim_X0, isQDivisor_divD, isAmpleQDivisor_divD,
    6, U6, isAffineOpen_U6, iSup_U6_eq_top, cechH2_nontrivial⟩

end MO167929Proof

theorem OMA.solution : type_of% @OMA.S_mo_167929.main := MO167929Proof.solution
