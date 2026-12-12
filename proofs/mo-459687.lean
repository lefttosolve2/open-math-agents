import OMAStatements.S_mo_459687
import Mathlib

/-!
# Solution to mo-459687: Existence of a hyperplane

Given a projective variety `Y ⊆ ℙ^n_k` of dimension `r` and degree `d > 1` over an algebraically
closed field `k` (of arbitrary characteristic) and a nonsingular point `P ∈ Y`, let `X` be the
Zariski closure of the union of all lines `PQ` for `Q ∈ Y`, `Q ≠ P`. We prove that there exists a
hyperplane `H = V_+(L)` passing through `P` and not containing `Y` such that every irreducible
component `W` of `X ∩ H` has intersection multiplicity `i(X, H; W) = 1`.

Proof overview:
1. After a projective linear automorphism of `ℙ^n_k` sending `P` to `[0 : ... : 0 : 1]`, the
   homogeneous vanishing ideal `I(X)` equals `(I(Y) ∩ S) · k[x₀, ..., x_n]`, where
   `S = k[x₀, ..., x_{n-1}]` and `J = I(Y) ∩ S` is a homogeneous prime ideal.
2. Since `deg(Y) = d > 1`, the projected affine coordinate domain `B = (S ⧸ J)_{(x_{i₀})}`
   (for `x_{i₀} ∉ J`) has transcendence degree at least `1` over `k`; otherwise `I(Y)` contains
   all linear forms modulo `x_{i₀}` and `x_n`, forcing `deg(Y) ≤ 1`.
3. Choosing a linear combination `L₁ = ∑_{j ≠ i₀} c_j x_j` whose image `z₁ ∈ Frac(B)` lies outside
   the `p`-th power subspace `Frac(B)^p` (in prime characteristic `p`) or outside `k` (in
   characteristic `0`), and simultaneously outside all finitely many non-irrelevant minimal primes
   of `J + (x_{i₀})`, Mac Lane's separating transcendence basis criterion extends `z₁` to a
   separating transcendence basis of `Frac(B) / k`.
4. Clearing denominators of a primitive element and its separable minimal polynomial Bezout
   relation, a generic scalar `a ∈ k` makes `B ⧸ (z₁ - a)` generically reduced at every minimal
   prime of `(z₁ - a)`.
5. Setting `L = L₁ - a x_{i₀}`, the hyperplane `H = V_+(L)` passes through `P`, does not contain
   `Y`, and every irreducible component `W` of `X ∩ H` corresponds to a minimal prime of `J + (L)`
   not containing `x_{i₀}` (by Krull's principal ideal theorem), yielding homogeneous annihilation
   mod `I(X) + (L)` and hence stalk length `i(X, H; W) = 1`.
-/

namespace Mo459687Proof

open OMA.S_mo_459687 MvPolynomial

noncomputable section

universe u

/-! ### Section 1: Homogeneous ideals, projective Zariski topology, and intersection multiplicity -/

lemma isHomogeneous_eval_smul {k : Type u} [CommRing k] {σ : Type*}
    {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) (c : k) (v : σ → k) :
    eval (c • v) f = c ^ m * eval v f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm : ∑ i ∈ d.support, d i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hd)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod, Finset.prod_mul_distrib,
    mul_pow, Finset.prod_pow_eq_pow_sum, hdm]
  ring

lemma eval_mk_eq_zero_iff {k : Type u} [Field k] {n m : ℕ}
    {f : HomogRing k n} (hf : f.IsHomogeneous m) (v : Fin (n + 1) → k) (hv : v ≠ 0) :
    eval (Projectivization.mk k v hv).rep f = 0 ↔ eval v f = 0 := by
  let Q : ProjSpace k n := Projectivization.mk k v hv
  have hmk : Projectivization.mk k Q.rep Q.rep_nonzero = Projectivization.mk k v hv :=
    Projectivization.mk_rep Q
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k Q.rep v Q.rep_nonzero hv).mp hmk
  rw [show (Projectivization.mk k v hv).rep = Q.rep from rfl, ← ha, Units.smul_def,
    isHomogeneous_eval_smul hf]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero m a.ne_zero))

lemma isHomogeneous_degree {k : Type u} [CommRing k] {σ : Type*}
    {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) {d : σ →₀ ℕ}
    (hd : coeff d f ≠ 0) : d.degree = m := by
  have hw := hf hd
  change (Finsupp.weight 1) d = m at hw
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  change d.support.sum d = m
  simpa using hw

lemma homogeneousComponent_of_isHomogeneous {k : Type u} [CommRing k] {σ : Type*}
    {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) :
    homogeneousComponent m f = f := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with hd
  · rfl
  · symm; by_contra hne; exact hd (isHomogeneous_degree hf hne)

lemma isHomog_iff_components {k : Type u} [CommRing k] {σ : Type*}
    (I : Ideal (MvPolynomial σ k)) :
    (letI : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra
     I.IsHomogeneous (homogeneousSubmodule σ k)) ↔
    ∀ m : ℕ, ∀ f ∈ I, homogeneousComponent m f ∈ I := by
  letI : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra
  have hdec : ∀ (m : ℕ) (f : MvPolynomial σ k),
      ((DirectSum.decompose (homogeneousSubmodule σ k) f m : homogeneousSubmodule σ k m) :
        MvPolynomial σ k) = homogeneousComponent m f := fun m f => by
    classical
    have hsum := (sum_homogeneousComponent f).symm
    change ((DirectSum.decomposeAddEquiv (homogeneousSubmodule σ k) f m : homogeneousSubmodule σ k m) : MvPolynomial σ k) = _
    conv_lhs => rw [hsum, map_sum]
    rw [DFinsupp.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
    by_cases hm : m < f.totalDegree + 1
    · rw [Finset.sum_eq_single m]
      · exact DirectSum.decompose_of_mem_same (homogeneousSubmodule σ k)
          (show homogeneousComponent m f ∈ homogeneousSubmodule σ k m from
            homogeneousComponent_isHomogeneous m f)
      · intro j _ hjm
        exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule σ k)
          (show homogeneousComponent j f ∈ homogeneousSubmodule σ k j from
            homogeneousComponent_isHomogeneous j f) hjm
      · exact fun h => (h (Finset.mem_range.mpr hm)).elim
    · have h0 : homogeneousComponent m f = 0 := by
        ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
        · by_contra hne; have hle : x.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne); omega
        · rfl
      rw [h0]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjm : j ≠ m := by rw [Finset.mem_range] at hj; omega
      exact DirectSum.decompose_of_mem_ne (homogeneousSubmodule σ k)
        (show homogeneousComponent j f ∈ homogeneousSubmodule σ k j from
          homogeneousComponent_isHomogeneous j f) hjm
  constructor
  · exact fun h m f hf => hdec m f ▸ h m hf
  · exact fun h m f hf => (hdec m f).symm ▸ h m f hf

lemma isHomogIdeal_iff {k : Type u} [CommRing k] {n : ℕ} (I : Ideal (HomogRing k n)) :
    IsHomogIdeal I ↔ ∀ m : ℕ, ∀ f ∈ I, homogeneousComponent m f ∈ I :=
  isHomog_iff_components I

lemma sum_homogeneousComponent_eq {k : Type u} [CommRing k] {σ : Type*}
    (f : MvPolynomial σ k) :
    ∑ m ∈ Finset.range (f.totalDegree + 1), homogeneousComponent m f = f :=
  (sum_homogeneousComponent f).symm ▸ rfl

lemma isHomog_span {k : Type u} [CommRing k] {σ : Type*}
    {S : Set (MvPolynomial σ k)} (hS : ∀ f ∈ S, ∃ m, f.IsHomogeneous m) :
    letI : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra
    (Ideal.span S).IsHomogeneous (homogeneousSubmodule σ k) := by
  letI : GradedAlgebra (homogeneousSubmodule σ k) := MvPolynomial.gradedAlgebra
  exact Ideal.homogeneous_span _ S hS

lemma isHomogIdeal_homogIdeal {k : Type u} [Field k] {n : ℕ} (S : Set (ProjSpace k n)) :
    IsHomogIdeal (homogIdeal S) :=
  isHomog_span fun _ hf => hf.1

lemma isHomogIdeal_span_singleton {k : Type u} [CommRing k] {n m : ℕ}
    {f : HomogRing k n} (hf : f.IsHomogeneous m) :
    IsHomogIdeal (Ideal.span {f}) :=
  isHomog_span fun g hg => ⟨m, (Set.mem_singleton_iff.mp hg) ▸ hf⟩

lemma projZeroLocus_bot {k : Type u} [Field k] {n : ℕ} :
    projZeroLocus (⊥ : Ideal (HomogRing k n)) = Set.univ := by
  ext Q
  simp [projZeroLocus]

lemma projZeroLocus_top {k : Type u} [Field k] {n : ℕ} :
    projZeroLocus (⊤ : Ideal (HomogRing k n)) = ∅ := by
  ext Q
  simp only [projZeroLocus, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨1, trivial, 0, isHomogeneous_one _ _, by simp⟩

lemma projZeroLocus_anti {k : Type u} [Field k] {n : ℕ}
    {I J : Ideal (HomogRing k n)} (h : I ≤ J) :
    projZeroLocus J ⊆ projZeroLocus I :=
  fun _ hQ f hf m hfm => hQ f (h hf) m hfm

lemma projZeroLocus_mul {k : Type u} [Field k] {n : ℕ}
    (I J : Ideal (HomogRing k n)) :
    projZeroLocus (I * J) = projZeroLocus I ∪ projZeroLocus J := by
  ext Q
  constructor
  · intro hQ
    by_contra h
    rw [Set.mem_union, not_or] at h
    simp only [projZeroLocus, Set.mem_setOf_eq, not_forall] at h
    obtain ⟨⟨f, hf, mf, hmf, hfe⟩, ⟨g, hg, mg, hmg, hge⟩⟩ := h
    have hfg := hQ (f * g) (Ideal.mul_mem_mul hf hg) (mf + mg) (hmf.mul hmg)
    rw [map_mul] at hfg
    exact mul_ne_zero hfe hge hfg
  · rintro (hQ | hQ)
    · exact projZeroLocus_anti Ideal.mul_le_left hQ
    · exact projZeroLocus_anti Ideal.mul_le_right hQ

lemma projZeroLocus_sSup {k : Type u} [Field k] {n : ℕ}
    {ℱ : Set (Ideal (HomogRing k n))} (hℱ : ∀ I ∈ ℱ, IsHomogIdeal I) :
    projZeroLocus (sSup ℱ) = ⋂ I ∈ ℱ, projZeroLocus I := by
  ext Q
  simp only [Set.mem_iInter]
  constructor
  · exact fun hQ I hI => projZeroLocus_anti (le_sSup hI) hQ
  · intro hQ f hf m hfm

    have hsub : sSup ℱ ≤
        { carrier := {g | ∀ d : ℕ, eval Q.rep (homogeneousComponent d g) = 0}
          add_mem' := fun {a b} ha hb d => by simp [map_add, ha d, hb d]
          zero_mem' := fun d => by simp
          smul_mem' := fun r {a} ha d => by
            rw [smul_eq_mul]
            have hra : r * a =
                (∑ i ∈ Finset.range (r.totalDegree + 1), homogeneousComponent i r) *
                (∑ j ∈ Finset.range (a.totalDegree + 1), homogeneousComponent j a) := by
              rw [sum_homogeneousComponent, sum_homogeneousComponent]
            rw [hra, Finset.sum_mul]
            simp only [Finset.mul_sum, map_sum]
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            have hij : (homogeneousComponent i r * homogeneousComponent j a).IsHomogeneous (i + j) :=
              (homogeneousComponent_isHomogeneous i r).mul (homogeneousComponent_isHomogeneous j a)
            by_cases hd : i + j = d
            · subst hd
              rw [homogeneousComponent_of_isHomogeneous hij, map_mul, ha j, mul_zero]
            · have h0 : homogeneousComponent d (homogeneousComponent i r * homogeneousComponent j a) = 0 := by
                ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
                · by_contra hne
                  have h1 : x.degree = i + j := isHomogeneous_degree hij hne
                  exact hd (h1.symm.trans hwx)
                · rfl
              rw [h0, map_zero] } := by
      refine sSup_le fun I hI g hg d => ?_
      exact hQ I hI (homogeneousComponent d g) ((isHomogIdeal_iff I).mp (hℱ I hI) d g hg) d
        (homogeneousComponent_isHomogeneous d g)
    have := hsub hf m
    rwa [homogeneousComponent_of_isHomogeneous hfm] at this

lemma projZeroLocus_sup {k : Type u} [Field k] {n : ℕ}
    {I J : Ideal (HomogRing k n)} (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) :
    projZeroLocus (I ⊔ J) = projZeroLocus I ∩ projZeroLocus J := by
  have h := projZeroLocus_sSup (ℱ := {I, J}) (by
    intro K hK; rcases hK with rfl | rfl; exact hI; exact hJ)
  simpa [sSup_pair] using h

lemma projIsOpen_iff {k : Type u} [Field k] {n : ℕ} (U : Set (ProjSpace k n)) :
    @IsOpen (ProjSpace k n) (projZariskiTopology k n) U ↔
      ∃ I : Ideal (HomogRing k n), IsHomogIdeal I ∧ U = (projZeroLocus I)ᶜ := by
  letI : GradedAlgebra (homogGrading k n) := MvPolynomial.gradedAlgebra
  constructor
  · intro hU
    induction hU with
    | basic U h => exact h
    | univ => exact ⟨⊤, Ideal.IsHomogeneous.top _, by simp [projZeroLocus_top]⟩
    | inter U₁ U₂ _ _ ih₁ ih₂ =>
        obtain ⟨I₁, hI₁, rfl⟩ := ih₁
        obtain ⟨I₂, hI₂, rfl⟩ := ih₂
        exact ⟨I₁ * I₂, Ideal.IsHomogeneous.mul hI₁ hI₂,
          by rw [projZeroLocus_mul, Set.compl_union]⟩
    | sUnion 𝒰 _ ih =>
        choose f hf hfeq using ih
        refine ⟨sSup (Set.range fun U : 𝒰 => f U U.2), ?_, ?_⟩
        · exact Ideal.IsHomogeneous.sSup (by rintro I ⟨U, rfl⟩; exact hf U U.2)
        · rw [projZeroLocus_sSup (by rintro I ⟨U, rfl⟩; exact hf U U.2)]
          ext Q
          simp only [Set.mem_sUnion, Set.mem_compl_iff, Set.mem_iInter, Set.mem_range,
            forall_exists_index, Subtype.forall]
          constructor
          · intro ⟨U, hU, hQU⟩ h
            have : Q ∈ (projZeroLocus (f U hU))ᶜ := hfeq U hU ▸ hQU
            exact this (h _ U hU rfl)
          · intro h
            push_neg at h
            obtain ⟨_, U, hU, rfl, hQ⟩ := h
            exact ⟨U, hU, by rw [hfeq U hU]; exact hQ⟩
  · exact fun h => TopologicalSpace.isOpen_generateFrom_of_mem h

lemma projIsClosed_iff {k : Type u} [Field k] {n : ℕ} (S : Set (ProjSpace k n)) :
    @IsClosed (ProjSpace k n) (projZariskiTopology k n) S ↔
      ∃ I : Ideal (HomogRing k n), IsHomogIdeal I ∧ S = projZeroLocus I := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  rw [← isOpen_compl_iff, projIsOpen_iff]
  simp [compl_inj_iff]

lemma subset_projZeroLocus_homogIdeal {k : Type u} [Field k] {n : ℕ}
    (S : Set (ProjSpace k n)) : S ⊆ projZeroLocus (homogIdeal S) := by
  intro Q hQ f hf m hfm
  have hle : homogIdeal S ≤
      { carrier := {g | eval Q.rep g = 0}
        add_mem' := fun {a b} ha hb => by change eval _ _ = 0 at *; simp [map_add, ha, hb]
        zero_mem' := by change eval _ 0 = 0; simp
        smul_mem' := fun r {a} ha => by change eval _ _ = 0 at *; simp [smul_eq_mul, map_mul, ha] } :=
    Ideal.span_le.mpr fun g hg => hg.2 Q hQ
  exact hle hf

lemma le_homogIdeal_of_subset {k : Type u} [Field k] {n : ℕ}
    {I : Ideal (HomogRing k n)} (hI : IsHomogIdeal I) {S : Set (ProjSpace k n)}
    (hS : S ⊆ projZeroLocus I) : I ≤ homogIdeal S := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  refine Ideal.sum_mem _ fun m _ => Ideal.subset_span ?_
  refine ⟨⟨m, homogeneousComponent_isHomogeneous m f⟩, fun Q hQ => ?_⟩
  exact hS hQ _ ((isHomogIdeal_iff I).mp hI m f hf) m (homogeneousComponent_isHomogeneous m f)

lemma projClosure_eq_projZeroLocus_homogIdeal {k : Type u} [Field k] {n : ℕ}
    (S : Set (ProjSpace k n)) :
    projClosure S = projZeroLocus (homogIdeal S) := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  refine Set.Subset.antisymm ?_ ?_
  · exact closure_minimal (subset_projZeroLocus_homogIdeal S)
      ((projIsClosed_iff _).mpr ⟨homogIdeal S, isHomogIdeal_homogIdeal S, rfl⟩)
  · intro Q hQ
    change Q ∈ closure S
    rw [mem_closure_iff]
    intro U hU hQU
    obtain ⟨I, hI, rfl⟩ := (projIsOpen_iff U).mp hU
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : S ⊆ projZeroLocus I := fun R hR => by
      by_contra hRI
      exact Set.eq_empty_iff_forall_notMem.mp hdisj R ⟨hRI, hR⟩
    exact hQU (projZeroLocus_anti (le_homogIdeal_of_subset hI hsub) hQ)

lemma homogIdeal_projClosure {k : Type u} [Field k] {n : ℕ}
    (S : Set (ProjSpace k n)) :
    homogIdeal (projClosure S) = homogIdeal S := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  refine le_antisymm ?_ ?_
  · refine Ideal.span_le.mpr fun f ⟨hm, hf⟩ => Ideal.subset_span ⟨hm, fun Q hQ => hf Q (subset_closure hQ)⟩
  · rw [projClosure_eq_projZeroLocus_homogIdeal]
    exact le_homogIdeal_of_subset (isHomogIdeal_homogIdeal S) Set.Subset.rfl

/-- The irrelevant ideal `(x₀, ..., xₙ)` of `k[x₀, ..., xₙ]`. -/
def irrIdeal (k : Type u) [CommRing k] (n : ℕ) : Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) k))

lemma mem_radical_of_mem_homogIdeal_projZeroLocus {k : Type u} [Field k] [IsAlgClosed k]
    {n m : ℕ} (hm : 0 < m) {I : Ideal (HomogRing k n)} (hI : IsHomogIdeal I)
    {f : HomogRing k n} (hfm : f.IsHomogeneous m)
    (hf : ∀ Q ∈ projZeroLocus I, eval Q.rep f = 0) :
    f ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I, mem_vanishingIdeal_iff]
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0
    simpa [zero_pow hm.ne'] using isHomogeneous_eval_smul hfm (0 : k) 0
  · let Q : ProjSpace k n := Projectivization.mk k v hv0
    have hQI : Q ∈ projZeroLocus I := by
      intro g hg d hgd
      rw [eval_mk_eq_zero_iff hgd v hv0]
      exact MvPolynomial.mem_zeroLocus_iff.mp hv g hg
    exact (eval_mk_eq_zero_iff hfm v hv0).mp (hf Q hQI)

lemma projZeroLocus_nonempty_of_not_irrIdeal_le {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} {I : Ideal (HomogRing k n)} (h : ¬ irrIdeal k n ≤ I.radical) :
    (projZeroLocus I).Nonempty := by
  have hex : ∃ i : Fin (n + 1), (X i : HomogRing k n) ∉ I.radical := by
    by_contra hall
    push_neg at hall
    exact h (Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hall i)
  obtain ⟨i, hi⟩ := hex
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I, mem_vanishingIdeal_iff] at hi
  push_neg at hi
  obtain ⟨v, hv, hvi⟩ := hi
  have hv0 : v ≠ 0 := fun h0 => hvi (by simp [h0])
  refine ⟨Projectivization.mk k v hv0, fun g hg d hgd => ?_⟩
  rw [eval_mk_eq_zero_iff hgd v hv0]
  exact MvPolynomial.mem_zeroLocus_iff.mp hv g hg

lemma homogIdeal_projZeroLocus_of_isPrime {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} {I : Ideal (HomogRing k n)} (hI : IsHomogIdeal I) (hp : I.IsPrime)
    (hirr : ¬ irrIdeal k n ≤ I) :
    homogIdeal (projZeroLocus I) = I := by
  have hirr' : ¬ irrIdeal k n ≤ I.radical := by rwa [hp.radical]
  obtain ⟨Q₀, hQ₀⟩ := projZeroLocus_nonempty_of_not_irrIdeal_le hirr'
  refine le_antisymm ?_ (le_homogIdeal_of_subset hI Set.Subset.rfl)
  refine Ideal.span_le.mpr fun f ⟨⟨m, hfm⟩, hf⟩ => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hfc : f = C (coeff 0 f) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C, if_neg (Ne.symm hd)]
        by_contra hne
        have h0 : (Finsupp.weight 1) d = 0 := hfm hne
        rw [Finsupp.weight_apply, Finsupp.sum] at h0
        apply hd
        ext i
        by_cases hi : i ∈ d.support
        · exact by simpa using Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h0 i hi
        · exact Finsupp.notMem_support_iff.mp hi
    obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨coeff 0 f, hfc⟩
    have hc : c = 0 := by simpa using hf Q₀ hQ₀
    simp [hc]
  · have := mem_radical_of_mem_homogIdeal_projZeroLocus hm hI hfm hf
    rwa [hp.radical] at this

lemma isPreirreducible_projZeroLocus_of_isPrime {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} {I : Ideal (HomogRing k n)} (hI : IsHomogIdeal I) (hp : I.IsPrime)
    (hirr : ¬ irrIdeal k n ≤ I) :
    @IsPreirreducible (ProjSpace k n) (projZariskiTopology k n) (projZeroLocus I) := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  intro U₁ U₂ hU₁ hU₂ h1 h2
  obtain ⟨J₁, hJ₁, rfl⟩ := (projIsOpen_iff U₁).mp hU₁
  obtain ⟨J₂, hJ₂, rfl⟩ := (projIsOpen_iff U₂).mp hU₂
  obtain ⟨Q₁, hQ₁I, hQ₁J⟩ := h1
  obtain ⟨Q₂, hQ₂I, hQ₂J⟩ := h2
  have hn1 : ¬ J₁ ≤ I := fun hle => hQ₁J (projZeroLocus_anti hle hQ₁I)
  have hn2 : ¬ J₂ ≤ I := fun hle => hQ₂J (projZeroLocus_anti hle hQ₂I)
  have hnmul : ¬ J₁ * J₂ ≤ I := fun hle => (hp.mul_le.mp hle).elim hn1 hn2
  by_contra hempty
  have hsub : projZeroLocus I ⊆ projZeroLocus (J₁ * J₂) := fun Q hQ => by
    by_contra hQm
    rw [projZeroLocus_mul, Set.mem_union, not_or] at hQm
    exact hempty ⟨Q, hQ, hQm.1, hQm.2⟩
  letI : GradedAlgebra (homogGrading k n) := MvPolynomial.gradedAlgebra
  have hle := le_homogIdeal_of_subset (Ideal.IsHomogeneous.mul hJ₁ hJ₂) hsub
  rw [homogIdeal_projZeroLocus_of_isPrime hI hp hirr] at hle
  exact hnmul hle

lemma homogIdeal_isPrime_of_isProjVariety {k : Type u} [Field k] {n : ℕ}
    {W : Set (ProjSpace k n)} (hW : IsProjVariety W) :
    (homogIdeal W).IsPrime ∧ ¬ irrIdeal k n ≤ homogIdeal W ∧
      W = projZeroLocus (homogIdeal W) := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  letI : GradedAlgebra (homogGrading k n) := MvPolynomial.gradedAlgebra
  obtain ⟨hclosed, hne, hpre⟩ := hW
  have hWeq : W = projZeroLocus (homogIdeal W) := by
    rw [← projClosure_eq_projZeroLocus_homogIdeal]
    exact hclosed.closure_eq.symm
  have hne_top : homogIdeal W ≠ ⊤ := by
    intro htop
    obtain ⟨Q, hQ⟩ := hne
    rw [hWeq, htop, projZeroLocus_top] at hQ
    exact hQ
  have hprime : (homogIdeal W).IsPrime := by
    rw [Ideal.IsHomogeneous.isPrime_iff (isHomogIdeal_homogIdeal W)]
    refine ⟨hne_top, fun {f g} hf hg hfg => ?_⟩
    obtain ⟨mf, hmf⟩ := hf
    obtain ⟨mg, hmg⟩ := hg
    by_contra hnot
    push_neg at hnot
    have hex1 : (W ∩ (projZeroLocus (Ideal.span {f}))ᶜ).Nonempty := by
      by_contra he
      refine hnot.1 (Ideal.subset_span ⟨⟨mf, hmf⟩, fun Q hQ => ?_⟩)
      by_contra hne0
      exact he ⟨Q, hQ, fun hQf => hne0 (hQf f (Ideal.subset_span rfl) mf hmf)⟩
    have hex2 : (W ∩ (projZeroLocus (Ideal.span {g}))ᶜ).Nonempty := by
      by_contra he
      refine hnot.2 (Ideal.subset_span ⟨⟨mg, hmg⟩, fun Q hQ => ?_⟩)
      by_contra hne0
      exact he ⟨Q, hQ, fun hQg => hne0 (hQg g (Ideal.subset_span rfl) mg hmg)⟩
    obtain ⟨Q, hQW, hQf, hQg⟩ := hpre _ _
      ((projIsOpen_iff _).mpr ⟨_, isHomogIdeal_span_singleton hmf, rfl⟩)
      ((projIsOpen_iff _).mpr ⟨_, isHomogIdeal_span_singleton hmg, rfl⟩)
      hex1 hex2
    have h0 : eval Q.rep (f * g) = 0 :=
      (subset_projZeroLocus_homogIdeal W hQW) (f * g) hfg (mf + mg) (hmf.mul hmg)
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · refine hQf fun a ha ma hma => ?_
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [map_mul, h0]
    · refine hQg fun a ha ma hma => ?_
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [map_mul, h0]
  have hirr : ¬ irrIdeal k n ≤ homogIdeal W := by
    intro hle
    obtain ⟨Q, hQ⟩ := hne
    have hrep : Q.rep = 0 := by
      ext i
      have hXi : (X i : HomogRing k n) ∈ homogIdeal W := hle (Ideal.subset_span ⟨i, rfl⟩)
      simpa using (subset_projZeroLocus_homogIdeal W hQ) (X i) hXi 1 (isHomogeneous_X k i)
    exact Q.rep_nonzero hrep
  exact ⟨hprime, hirr, hWeq⟩

lemma mem_projIrreducibleComponents_minimalPrimes {k : Type u} [Field k] [IsAlgClosed k]
    {n : ℕ} {M : Ideal (HomogRing k n)} (hM : IsHomogIdeal M)
    {W : Set (ProjSpace k n)} (hW : W ∈ projIrreducibleComponents (projZeroLocus M)) :
    (homogIdeal W).IsPrime ∧ ¬ irrIdeal k n ≤ homogIdeal W ∧
      homogIdeal W ∈ M.minimalPrimes := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  letI : GradedAlgebra (homogGrading k n) := MvPolynomial.gradedAlgebra
  let S := projZeroLocus M
  have hSclosed : IsClosed S := (projIsClosed_iff S).mpr ⟨M, hM, rfl⟩
  obtain ⟨C, hC, rfl⟩ := hW
  have hCclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hWclosed : IsClosed ((Subtype.val : S → ProjSpace k n) '' C) :=
    hSclosed.isClosedEmbedding_subtypeVal.isClosedMap C hCclosed
  have hWirr : IsIrreducible ((Subtype.val : S → ProjSpace k n) '' C) :=
    hC.1.image Subtype.val continuous_subtype_val.continuousOn
  obtain ⟨hp, hirr, hWeq⟩ := homogIdeal_isPrime_of_isProjVariety ⟨hWclosed, hWirr⟩
  have hWsub : (Subtype.val '' C : Set (ProjSpace k n)) ⊆ S := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hMle : M ≤ homogIdeal (Subtype.val '' C) := le_homogIdeal_of_subset hM hWsub
  refine ⟨hp, hirr, ⟨hp, hMle⟩, ?_⟩
  intro 𝔓₀ ⟨hp₀, hM₀⟩ hle₀
  -- Take the homogeneous core of 𝔓₀
  let 𝔓h : Ideal (HomogRing k n) := Ideal.span {f | f ∈ 𝔓₀ ∧ ∃ m, f.IsHomogeneous m}
  have h𝔓h_hom : IsHomogIdeal 𝔓h := isHomog_span fun _ hf => hf.2
  have h𝔓h_le : 𝔓h ≤ 𝔓₀ := Ideal.span_le.mpr fun _ hf => hf.1
  have hM_𝔓h : M ≤ 𝔓h := fun f hf => by
    rw [← sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun m _ =>
      Ideal.subset_span ⟨hM₀ ((isHomogIdeal_iff M).mp hM m f hf), m, homogeneousComponent_isHomogeneous m f⟩
  have h𝔓h_prime : 𝔓h.IsPrime := by
    rw [Ideal.IsHomogeneous.isPrime_iff h𝔓h_hom]
    refine ⟨fun ht => hp₀.ne_top (top_le_iff.mp (ht ▸ h𝔓h_le)), fun {f g} hf hg hfg => ?_⟩
    rcases hp₀.mem_or_mem (h𝔓h_le hfg) with h | h
    · exact Or.inl (Ideal.subset_span ⟨h, hf⟩)
    · exact Or.inr (Ideal.subset_span ⟨h, hg⟩)
  have h𝔓h_irr : ¬ irrIdeal k n ≤ 𝔓h := fun h => hirr (h.trans (h𝔓h_le.trans hle₀))
  let W₀ := projZeroLocus 𝔓h
  have hW₀sub : W₀ ⊆ S := projZeroLocus_anti hM_𝔓h
  have hWW₀ : (Subtype.val '' C : Set (ProjSpace k n)) ⊆ W₀ := by
    rw [hWeq]
    exact projZeroLocus_anti (h𝔓h_le.trans hle₀)
  let C₀ : Set S := Subtype.val ⁻¹' W₀
  have hC₀_ne : C₀.Nonempty := by
    obtain ⟨x, hx⟩ := hC.1.1
    exact ⟨x, hWW₀ ⟨x, hx, rfl⟩⟩
  have hC₀_pre : IsPreirreducible C₀ := by
    have hpre := isPreirreducible_projZeroLocus_of_isPrime h𝔓h_hom h𝔓h_prime h𝔓h_irr
    intro V₁ V₂ hV₁ hV₂ h1 h2
    rw [isOpen_induced_iff] at hV₁ hV₂
    obtain ⟨U₁, hU₁, rfl⟩ := hV₁
    obtain ⟨U₂, hU₂, rfl⟩ := hV₂
    obtain ⟨x₁, hx₁, hx₁U⟩ := h1
    obtain ⟨x₂, hx₂, hx₂U⟩ := h2
    obtain ⟨q, hqW₀, hq₁, hq₂⟩ := hpre U₁ U₂ hU₁ hU₂ ⟨x₁.1, hx₁, hx₁U⟩ ⟨x₂.1, hx₂, hx₂U⟩
    exact ⟨⟨q, hW₀sub hqW₀⟩, hqW₀, hq₁, hq₂⟩
  have hCC₀ : C ⊆ C₀ := fun x hx => hWW₀ ⟨x, hx, rfl⟩
  have hCeq : C = C₀ := Set.Subset.antisymm hCC₀ (hC.2 ⟨hC₀_ne, hC₀_pre⟩ hCC₀)
  have hWeq₀ : (Subtype.val '' C : Set (ProjSpace k n)) = W₀ := by
    rw [hCeq]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hq; exact ⟨⟨q, hW₀sub hq⟩, hq, rfl⟩
  calc homogIdeal (Subtype.val '' C) = homogIdeal W₀ := by rw [hWeq₀]
    _ = 𝔓h := homogIdeal_projZeroLocus_of_isPrime h𝔓h_hom h𝔓h_prime h𝔓h_irr
    _ ≤ 𝔓₀ := h𝔓h_le

lemma intersectionMult_eq_one_of_annihilated {k : Type u} [Field k] {n : ℕ}
    (X : Set (ProjSpace k n)) (L : HomogRing k n)
    (𝔭 : Ideal (HomogRing k n)) [h𝔭 : 𝔭.IsPrime]
    (hle : homogIdeal X ⊔ Ideal.span {L} ≤ 𝔭)
    (hann : ∀ (m : ℕ) (f : HomogRing k n), f.IsHomogeneous m → f ∈ 𝔭 →
      ∃ (s : ℕ) (u : HomogRing k n), u.IsHomogeneous s ∧ u ∉ 𝔭 ∧
        u * f ∈ homogIdeal X ⊔ Ideal.span {L}) :
    intersectionMult X L 𝔭 = 1 := by
  letI : GradedAlgebra (homogGrading k n) := MvPolynomial.gradedAlgebra
  let J := homogIdeal X ⊔ Ideal.span {L}
  let A := ProjStalk 𝔭
  let K := stalkIdeal J 𝔭
  -- First show K ≠ ⊤ by mapping ProjStalk 𝔭 to Localization.AtPrime 𝔭 ⧸ (J · Localization)
  have hKne : K ≠ ⊤ := by
    let Q := HomogRing k n ⧸ J
    let mkQ := Ideal.Quotient.mk J
    let 𝔮 : Ideal Q := Ideal.map mkQ 𝔭
    have h𝔮_comap : 𝔮.comap mkQ = 𝔭 := by
      ext x
      simp only [𝔮, Ideal.mem_comap]
      constructor
      · intro hx
        rw [Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have hsub : x - y ∈ J := Ideal.Quotient.eq.mp hyx.symm
        simpa using 𝔭.add_mem hy (hle hsub)
      · exact fun hx => Ideal.mem_map_of_mem mkQ hx

    have h𝔮p : 𝔮.IsPrime := by
      constructor
      · intro ht
        apply h𝔭.ne_top
        rw [← h𝔮_comap, ht]
        exact rfl
      · intro a b hab
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        have : a * b ∈ 𝔭 := by
          rw [← h𝔮_comap, Ideal.mem_comap, map_mul]; exact hab
        exact (h𝔭.mem_or_mem this).imp (Ideal.mem_map_of_mem mkQ) (Ideal.mem_map_of_mem mkQ)
    letI : 𝔮.IsPrime := h𝔮p
    have hcomap_compl : 𝔭.primeCompl ≤ Submonoid.comap mkQ 𝔮.primeCompl := fun y hy h => by
      have hy' : y ∉ 𝔭 := hy
      apply hy'
      rw [← h𝔮_comap]
      exact h
    let ψ : Localization.AtPrime 𝔭 →+* Localization.AtPrime 𝔮 :=
      IsLocalization.map (Localization.AtPrime 𝔮) mkQ hcomap_compl
    let valHom : A →+* Localization.AtPrime 𝔭 :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
    let φ : A →+* Localization.AtPrime 𝔮 := ψ.comp valHom
    intro htop
    have h1 : (1 : A) ∈ K := htop ▸ trivial
    have hKle : K ≤ RingHom.ker φ := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨m, f, g, hg, hfJ, rfl⟩
      change ψ (Localization.mk f.1 ⟨g.1, hg⟩) = 0
      rw [Localization.mk_eq_mk']
      rw [IsLocalization.map_mk']
      have hf0 : mkQ f.1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfJ
      simp [hf0]
    have : φ 1 = 0 := hKle h1
    rw [map_one] at this
    exact one_ne_zero this
  -- Show A ⧸ K is a field (every nonzero element has an inverse)
  have hfield : IsField (A ⧸ K) := by
    refine ⟨⟨0, 1, fun h => hKne (Ideal.eq_top_of_isUnit_mem K
      (Ideal.Quotient.eq_zero_iff_mem.mp h.symm) isUnit_one)⟩, mul_comm, ?_⟩
    intro x hx
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨m, f, g, hg⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    by_cases hf : (f : HomogRing k n) ∈ 𝔭
    · exfalso; apply hx
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨s, u, hus, hu𝔭, huf⟩ := hann m f.1 f.2 hf
      have huf_hom : (u * f.1).IsHomogeneous (s + m) := hus.mul f.2
      have hug_hom : (u * g.1).IsHomogeneous (s + m) := hus.mul g.2
      have hug_mem : u * g.1 ∈ 𝔭.primeCompl := 𝔭.primeCompl.mul_mem hu𝔭 hg
      refine Ideal.subset_span ⟨s + m, ⟨u * f.1, huf_hom⟩, ⟨u * g.1, hug_hom⟩, hug_mem, huf, ?_⟩
      rw [HomogeneousLocalization.ext_iff_val]
      simp only [HomogeneousLocalization.val_mk]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm, mul_left_comm, mul_assoc]⟩
    · have hf' : (f : HomogRing k n) ∈ 𝔭.primeCompl := fun h => hf h
      let zinv : A := HomogeneousLocalization.mk ⟨m, g, f, hf'⟩
      refine ⟨Ideal.Quotient.mk K zinv, ?_⟩
      have hmul1 : HomogeneousLocalization.mk ⟨m, f, g, hg⟩ * zinv = (1 : A) := by
        rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
          HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
      rw [← map_mul, hmul1, map_one]
  letI : Field (A ⧸ K) := hfield.toField
  change Module.length A (A ⧸ K) = 1
  rw [Module.length_eq_one_iff]
  haveI : IsSimpleOrder (Submodule A (A ⧸ K)) := ⟨fun N => by
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    rw [eq_top_iff]
    intro w _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w * y⁻¹)
    have : r • y = w := by
      change Ideal.Quotient.mk K r * y = w
      rw [hr, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
    exact this ▸ N.smul_mem r hy⟩
  exact IsSimpleModule.mk


/-! ### Section 2: Projective linear change of coordinates -/

section CoordChange

variable {k : Type u} [Field k] {n : ℕ}

/-- Pullback algebra equivalence on `k[x₀, ..., xₙ]` induced by `e : (k^{n+1}) ≃ₗ[k] (k^{n+1})`:
`eval v (pullPoly e f) = eval (e v) f`. -/
def pullPolyHom (e : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k)) :
    HomogRing k n →ₐ[k] HomogRing k n :=
  aeval fun i => ∑ j : Fin (n + 1), C (e (Pi.single j 1) i) * X j

lemma eval_pullPolyHom (e : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k))
    (v : Fin (n + 1) → k) (f : HomogRing k n) :
    eval v (pullPolyHom e f) = eval (e v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pullPolyHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, pullPolyHom, aeval_X, map_sum, eval_C, eval_X]
      congr 1
      have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : k) := by
        ext l; simp [Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      simp [Finset.sum_apply, map_smul, smul_eq_mul, mul_comm]

lemma pullPolyHom_comp (e₁ e₂ : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k)) :
    (pullPolyHom e₁).comp (pullPolyHom e₂) = pullPolyHom (e₂.comp e₁) := by
  refine algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, pullPolyHom, aeval_X, map_sum, map_mul, AlgHom.commutes,
    LinearMap.comp_apply]
  trans ∑ j : Fin (n + 1), ∑ l : Fin (n + 1),
      C (e₂ (Pi.single j 1) i * e₁ (Pi.single l 1) j) * X l
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [aeval_C, algebraMap_eq, map_mul, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    have h1 : e₁ (Pi.single l 1) = ∑ j : Fin (n + 1), e₁ (Pi.single l 1) j • Pi.single j 1 := by
      ext m; simp [Pi.single_apply]
    have h2 : e₂ (e₁ (Pi.single l 1)) i =
        ∑ j : Fin (n + 1), e₂ (Pi.single j 1) i * e₁ (Pi.single l 1) j := by
      conv_lhs => rw [h1]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h2]

lemma pullPolyHom_id :
    pullPolyHom (LinearMap.id : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k)) = AlgHom.id k _ := by
  refine algHom_ext fun i => ?_
  simp [pullPolyHom, Pi.single_apply]

def pullPoly (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k)) :
    HomogRing k n ≃ₐ[k] HomogRing k n :=
  AlgEquiv.ofAlgHom (pullPolyHom e.toLinearMap) (pullPolyHom e.symm.toLinearMap)
    (by rw [pullPolyHom_comp]; convert pullPolyHom_id; ext v; simp)
    (by rw [pullPolyHom_comp]; convert pullPolyHom_id; ext v; simp)

lemma pullPolyHom_isHomogeneous (e : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k))
    {f : HomogRing k n} {m : ℕ} (hf : f.IsHomogeneous m) :
    (pullPolyHom e f).IsHomogeneous m := by
  have hlin : ∀ i : Fin (n + 1), (pullPolyHom e (X i)).IsHomogeneous 1 := fun i => by
    simp only [pullPolyHom, aeval_X]
    exact IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  classical
  have hfeq : f = ∑ d ∈ f.support, C (coeff d f) * ∏ i ∈ d.support, X i ^ d i := by
    conv_lhs => rw [as_sum f]
    refine Finset.sum_congr rfl fun d _ => by rw [monomial_eq, Finsupp.prod]
  rw [hfeq, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  simp only [map_mul, map_prod, map_pow]
  have hCeq : pullPolyHom e (C (coeff d f)) = C (coeff d f) := by simp [pullPolyHom]
  rw [hCeq]
  have hdm : ∑ i ∈ d.support, d i = m := isHomogeneous_degree hf (mem_support_iff.mp hd)
  have hprod : (∏ i ∈ d.support, pullPolyHom e (X i) ^ d i).IsHomogeneous
      (∑ i ∈ d.support, d i) := by
    induction d.support using Finset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin (n + 1)) k
    | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has]
        have hpa : (pullPolyHom e (X a) ^ d a).IsHomogeneous (d a) := by
          simpa using (hlin a).pow (d a)
        exact hpa.mul ih
  rw [hdm] at hprod
  have h0m : (C (coeff d f) * ∏ i ∈ d.support, pullPolyHom e (X i) ^ d i).IsHomogeneous (0 + m) :=
    (isHomogeneous_C (Fin (n + 1)) (coeff d f)).mul hprod
  simpa only [zero_add] using h0m

lemma pullPoly_isHomogeneous (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (f : HomogRing k n) (m : ℕ) :
    (pullPoly e f).IsHomogeneous m ↔ f.IsHomogeneous m :=
  ⟨fun h => by
    have h' := pullPolyHom_isHomogeneous e.symm.toLinearMap h
    have heq : pullPolyHom e.symm.toLinearMap (pullPoly e f) = f := (pullPoly e).symm_apply_apply f
    rwa [heq] at h',
   pullPolyHom_isHomogeneous e.toLinearMap⟩

lemma pullPoly_isHomogIdeal (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    {I : Ideal (HomogRing k n)} (hI : IsHomogIdeal I) :
    IsHomogIdeal (Ideal.map (pullPoly e).toRingHom I) := by
  rw [isHomogIdeal_iff]
  intro m f hf
  rw [Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective] at hf ⊢
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨homogeneousComponent m g, (isHomogIdeal_iff I).mp hI m g hg, ?_⟩
  have hcomp_ne : ∀ (d : ℕ), d ≠ m →
      homogeneousComponent m (pullPoly e (homogeneousComponent d g)) = 0 := fun d hdm => by
    ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
    · by_contra hne
      have h1 : x.degree = d := isHomogeneous_degree
          ((pullPoly_isHomogeneous e _ d).mpr (homogeneousComponent_isHomogeneous d g)) hne
      exact hdm (h1.symm.trans hwx)
    · rfl
  have hge : pullPoly e g =
      ∑ d ∈ Finset.range (g.totalDegree + 1), pullPoly e (homogeneousComponent d g) := by
    rw [← map_sum, sum_homogeneousComponent]
  symm
  change homogeneousComponent m (pullPoly e g) = pullPoly e (homogeneousComponent m g)
  rw [hge, map_sum]
  by_cases hm : m < g.totalDegree + 1
  · rw [Finset.sum_eq_single m]
    · exact homogeneousComponent_of_isHomogeneous ((pullPoly_isHomogeneous e _ m).mpr
        (homogeneousComponent_isHomogeneous m g))
    · exact fun d _ hdm => hcomp_ne d hdm
    · exact fun h => (h (Finset.mem_range.mpr hm)).elim
  · have hgm : homogeneousComponent m g = 0 := by
      ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
      · by_contra hne
        have hle : x.degree ≤ g.totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        omega
      · rfl
    rw [hgm, map_zero]
    refine Finset.sum_eq_zero fun d hd => hcomp_ne d (by rw [Finset.mem_range] at hd; omega)

def projEquiv (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k)) :
    ProjSpace k n ≃ ProjSpace k n :=
  { toFun := Projectivization.map e.toLinearMap e.injective
    invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
    left_inv := fun Q => by
      induction Q using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
    right_inv := fun Q => by
      induction Q using Projectivization.ind with | h v hv => simp [Projectivization.map_mk] }

lemma eval_projEquiv_eq_zero_iff (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (Q : ProjSpace k n) {f : HomogRing k n} {m : ℕ} (hf : f.IsHomogeneous m) :
    eval (projEquiv e Q).rep f = 0 ↔ eval Q.rep (pullPoly e f) = 0 := by
  have hQ : Q = Projectivization.mk k Q.rep Q.rep_nonzero := (Projectivization.mk_rep Q).symm
  have heQ : projEquiv e Q = Projectivization.mk k (e Q.rep)
      (fun h => Q.rep_nonzero (e.injective (by simpa using h))) := by
    conv_lhs => rw [hQ]
    rfl
  rw [heQ, eval_mk_eq_zero_iff hf]
  have h1 := eval_pullPolyHom e.toLinearMap Q.rep f
  change eval Q.rep (pullPoly e f) = eval (e Q.rep) f at h1
  rw [h1]

lemma preimage_projZeroLocus (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (I : Ideal (HomogRing k n)) :
    projEquiv e ⁻¹' projZeroLocus I = projZeroLocus (Ideal.map (pullPoly e).toRingHom I) := by
  ext Q
  constructor
  · intro hQ f hf m hfm
    rw [Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hgm := (pullPoly_isHomogeneous e g m).mp hfm
    exact (eval_projEquiv_eq_zero_iff e Q hgm).mp (hQ g hg m hgm)
  · intro hQ g hg m hgm
    exact (eval_projEquiv_eq_zero_iff e Q hgm).mpr
      (hQ (pullPoly e g) (Ideal.mem_map_of_mem _ hg) m ((pullPoly_isHomogeneous e g m).mpr hgm))

lemma homogIdeal_preimage (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (S : Set (ProjSpace k n)) :
    homogIdeal (projEquiv e ⁻¹' S) = Ideal.map (pullPoly e).toRingHom (homogIdeal S) := by
  rw [homogIdeal, homogIdeal, Ideal.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨m, hfm⟩, hf⟩
    refine ⟨(pullPoly e).symm f, ⟨⟨m, ?_⟩, fun Q hQ => ?_⟩, by simp⟩
    · exact (pullPoly_isHomogeneous e.symm f m).mpr hfm
    · have hgm : ((pullPoly e).symm f).IsHomogeneous m :=
        (pullPoly_isHomogeneous e.symm f m).mpr hfm
      have h1 := eval_projEquiv_eq_zero_iff e ((projEquiv e).symm Q) hgm
      simp only [Equiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h1
      exact h1.mpr (hf _ (by simpa using hQ))
  · rintro ⟨g, ⟨⟨m, hgm⟩, hg⟩, rfl⟩
    refine ⟨⟨m, (pullPoly_isHomogeneous e g m).mpr hgm⟩, fun Q hQ => ?_⟩
    exact (eval_projEquiv_eq_zero_iff e Q hgm).mp (hg (projEquiv e Q) hQ)

lemma projHomeomorph (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k)) :
    letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
    IsHomeomorph (projEquiv e) := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  have hcont : ∀ e' : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k), Continuous (projEquiv e') := by
    intro e'
    rw [continuous_def]
    intro U hU
    obtain ⟨I, hI, rfl⟩ := (projIsOpen_iff U).mp hU
    rw [Set.preimage_compl, preimage_projZeroLocus]
    exact (projIsOpen_iff _).mpr ⟨_, pullPoly_isHomogIdeal e' hI, rfl⟩
  exact (Homeomorph.mk (projEquiv e) (hcont e) (hcont e.symm)).isHomeomorph

lemma mem_submodule_projEquiv (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (Q : ProjSpace k n) {v : Fin (n + 1) → k} (hv : v ∈ Q.submodule) :
    e v ∈ (projEquiv e Q).submodule := by
  rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hmap : projEquiv e Q = Projectivization.mk k (e Q.rep)
      (fun h0 => Q.rep_nonzero (e.map_eq_zero_iff.mp h0)) := by
    conv_lhs => rw [← Projectivization.mk_rep Q]
    exact Projectivization.map_mk e.toLinearMap e.injective Q.rep Q.rep_nonzero
  rw [map_smul, hmap, Projectivization.submodule_mk]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

lemma preimage_joinCone (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    (Y : Set (ProjSpace k n)) (P : ProjSpace k n) :
    projEquiv e ⁻¹' joinCone Y P = joinCone (projEquiv e ⁻¹' Y) ((projEquiv e).symm P) := by
  letI : TopologicalSpace (ProjSpace k n) := projZariskiTopology k n
  let h : ProjSpace k n ≃ₜ ProjSpace k n := (projHomeomorph e).homeomorph
  have hset : h ⁻¹' (⋃ (Q : ProjSpace k n) (_ : Q ∈ Y ∧ Q ≠ P), projLine P Q) =
      ⋃ (Q : ProjSpace k n) (_ : Q ∈ projEquiv e ⁻¹' Y ∧ Q ≠ (projEquiv e).symm P),
        projLine ((projEquiv e).symm P) Q := by
    ext R
    simp only [Set.mem_preimage, Set.mem_iUnion, projLine, Set.mem_setOf_eq]
    constructor
    · rintro ⟨Q, ⟨hQY, hQP⟩, hR⟩
      refine ⟨(projEquiv e).symm Q, ⟨by simpa using hQY,
        fun heq => hQP (by simpa using congrArg (projEquiv e) heq)⟩, fun v hv => ?_⟩
      have hsup := hR (mem_submodule_projEquiv e R hv)
      rw [Submodule.mem_sup] at hsup ⊢
      obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hsup
      exact ⟨e.symm u₁, mem_submodule_projEquiv e.symm P hu₁,
        e.symm u₂, mem_submodule_projEquiv e.symm Q hu₂,
        e.injective (by simp [map_add, hu])⟩
    · rintro ⟨Q, ⟨hQY, hQP⟩, hR⟩
      refine ⟨projEquiv e Q, ⟨hQY,
        fun heq => hQP (by simpa using congrArg (projEquiv e).symm heq)⟩, fun v hv => ?_⟩
      have hev : e.symm v ∈ R.submodule := by
        have h1 := mem_submodule_projEquiv e.symm (projEquiv e R) hv
        have h2 : projEquiv e.symm (projEquiv e R) = R := (projEquiv e).symm_apply_apply R
        rwa [h2] at h1
      have hsup := hR hev
      rw [Submodule.mem_sup] at hsup ⊢
      obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hsup
      have hu₁' : e u₁ ∈ P.submodule := by
        have := mem_submodule_projEquiv e ((projEquiv e).symm P) hu₁
        rwa [Equiv.apply_symm_apply] at this
      exact ⟨e u₁, hu₁', e u₂, mem_submodule_projEquiv e Q hu₂,
        e.symm.injective (by simp [map_add, hu])⟩
  exact (h.preimage_closure _).trans (congrArg closure hset)

lemma hasProjDegree_preimage (e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k))
    {Y : Set (ProjSpace k n)} {r d : ℕ} (hdeg : HasProjDegree Y r d) :
    HasProjDegree (projEquiv e ⁻¹' Y) r d := by
  obtain ⟨P_Y, hhi, hlead, M, hM⟩ := hdeg
  refine ⟨P_Y, hhi, hlead, M, fun m hm => ?_⟩
  rw [← hM m hm]
  refine congrArg (Nat.cast : ℕ → ℚ) ?_
  let I := homogIdeal Y
  let I' := homogIdeal (projEquiv e ⁻¹' Y)
  have hI' : I' = Ideal.map (pullPoly e).toRingHom I := homogIdeal_preimage e Y
  let φ : (HomogRing k n ⧸ I) ≃ₗ[k] (HomogRing k n ⧸ I') :=
    { toFun := Ideal.Quotient.lift I ((Ideal.Quotient.mk I').comp (pullPoly e).toRingHom)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hI' ▸ Ideal.mem_map_of_mem _ ha))
      map_add' := fun x y => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact map_add _ _ _
      map_smul' := fun c x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk I' (pullPoly e (c • x)) = c • Ideal.Quotient.mk I' (pullPoly e x)
        rw [map_smul]; rfl
      invFun := Ideal.Quotient.lift I' ((Ideal.Quotient.mk I).comp (pullPoly e).symm.toRingHom)
        (fun a ha => by
          rw [hI', Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          change Ideal.Quotient.mk I ((pullPoly e).symm (pullPoly e b)) = 0
          rw [AlgEquiv.symm_apply_apply]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hb)
      left_inv := fun x => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; simp
      right_inv := fun x => by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; simp }
  have hmap : Submodule.map φ.toLinearMap (homogQuotPiece I m) = homogQuotPiece I' m := by
    ext x
    simp only [homogQuotPiece, Submodule.mem_map, mem_homogeneousSubmodule]
    constructor
    · rintro ⟨_, ⟨f, hfm, rfl⟩, rfl⟩
      exact ⟨pullPoly e f, (pullPoly_isHomogeneous e f m).mpr hfm, rfl⟩
    · rintro ⟨f, hfm, rfl⟩
      exact ⟨Ideal.Quotient.mk I ((pullPoly e).symm f),
        ⟨(pullPoly e).symm f, (pullPoly_isHomogeneous e.symm f m).mpr hfm, rfl⟩, by simp [φ]⟩
  have hfr : Module.finrank k (Submodule.map φ.toLinearMap (homogQuotPiece I m)) =
      Module.finrank k (homogQuotPiece I m) := LinearEquiv.finrank_map_eq φ (homogQuotPiece I m)
  rw [hmap] at hfr
  exact hfr

/-- Construct a linear automorphism sending `Pi.single (Fin.last n) 1` to any nonzero `v`. -/
lemma exists_linearEquiv_last (v : Fin (n + 1) → k) (hv : v ≠ 0) :
    ∃ e : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k),
      e (Pi.single (Fin.last n) 1) = v := by
  have hex : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i₀, hi₀⟩ := hex
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ (Fin.last n)
  let eσ : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k) :=
    LinearEquiv.funCongrLeft k k σ
  let w : Fin (n + 1) → k := eσ.symm v
  have hw : w (Fin.last n) ≠ 0 := by
    change v (σ.symm (Fin.last n)) ≠ 0
    simpa [σ] using hi₀
  let f : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k) :=
    { toFun := fun u j => (if j = Fin.last n then 0 else u j) + u (Fin.last n) * w j
      map_add' := fun u₁ u₂ => by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let g : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k) :=
    { toFun := fun u j =>
        if j = Fin.last n then u (Fin.last n) * (w (Fin.last n))⁻¹
        else u j - u (Fin.last n) * (w (Fin.last n))⁻¹ * w j
      map_add' := fun u₁ u₂ => by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c u => by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let ef : (Fin (n + 1) → k) ≃ₗ[k] (Fin (n + 1) → k) :=
    LinearEquiv.ofLinearMap f g
      (by
        refine LinearMap.ext fun u => funext fun j => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hj : j = Fin.last n
        · subst hj; simp [mul_assoc, inv_mul_cancel₀ hw]
        · simp only [hj, ↓reduceIte]; ring)
      (by
        refine LinearMap.ext fun u => funext fun j => ?_
        simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hj : j = Fin.last n
        · subst hj; simp [mul_assoc, mul_inv_cancel₀ hw]
        · have h1 : (if Fin.last n = Fin.last n then (0 : k) else u (Fin.last n)) = 0 := by simp
          simp only [hj, ↓reduceIte, h1, zero_add]
          rw [show u (Fin.last n) * w (Fin.last n) * (w (Fin.last n))⁻¹ = u (Fin.last n) from by
            rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]]
          ring)
  refine ⟨ef.trans eσ.symm, ?_⟩
  have h1 : ef (Pi.single (Fin.last n) 1) = w := by
    ext j
    simp only [ef, LinearEquiv.coe_ofLinearMap, f, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : j = Fin.last n
    · subst hj; simp
    · simp [hj, Pi.single_eq_of_ne hj]
  change eσ.symm (ef (Pi.single (Fin.last n) 1)) = v
  rw [h1]
  exact eσ.symm_apply_apply v

end CoordChange

/-! ### Section 3: All-characteristic Mac Lane separating transcendence basis and generic
reducedness of hyperplane slices -/

section GenericReduced

/-- Union of finitely many proper subspaces over an infinite field is not `⊤`. -/
lemma exists_not_mem_iUnion_subspaces {k : Type u} [Field k] [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Finite ι] (W : ι → Submodule k V) (hW : ∀ i, W i ≠ ⊤) :
    ∃ v : V, ∀ i, v ∉ W i := by
  classical
  cases nonempty_fintype ι
  suffices ∀ (s : Finset ι), ∃ v : V, ∀ i ∈ s, v ∉ W i by
    obtain ⟨v, hv⟩ := this Finset.univ
    exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      by_cases hV : ∃ v : V, True
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
  | @insert a s has ih =>
      obtain ⟨v, hv⟩ := ih
      by_cases hva : v ∈ W a
      · have hne : ∃ w : V, w ∉ W a := by
          by_contra hall; push_neg at hall
          exact hW a (eq_top_iff.mpr fun x _ => hall x)
        obtain ⟨w, hw⟩ := hne
        -- For each i ∈ insert a s, at most one c : k has v + c • w ∈ W i
        have hbad : {c : k | ∃ i ∈ insert a s, v + c • w ∈ W i}.Finite := by
          refine ((insert a s).finite_toSet.biUnion fun i hi => ?_).subset fun c ⟨i, hi, hc⟩ =>
            Set.mem_biUnion hi hc
          refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
          by_contra hne_c
          have hsub : (c₁ - c₂) • w ∈ W i := by
            have := (W i).sub_mem hc₁ hc₂
            rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
          have hw_in : w ∈ W i := by
            simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c)] using
              (W i).smul_mem (c₁ - c₂)⁻¹ hsub
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hw hw_in
          · have hv_in : v ∈ W i := by
              simpa using (W i).sub_mem hc₁ ((W i).smul_mem c₁ hw_in)
            exact hv i his hv_in
        obtain ⟨c, _, hc⟩ := (Set.infinite_univ.diff hbad).nonempty
        exact ⟨v + c • w, fun i hi h => hc ⟨i, hi, h⟩⟩
      · exact ⟨v, fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ hva) (hv i)⟩

/-- Over an algebraically closed field `k`, every `c : k` is a `p`-th power for `p ≥ 1`. -/
lemma exists_pow_eq_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (c : k) {p : ℕ} (hp : 0 < p) : ∃ r : k, r ^ p = c := by
  have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial k).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp c]
    exact Nat.cast_ne_zero.mpr hp.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨r, sub_eq_zero.mp (by simpa using hr)⟩

/-- In a field `K` over an algebraically closed field `k`:
`k` (when `ringChar k = 0`) or `K^p` (when `p = ringChar k` is prime), as a `k`-subspace of `K`. -/
def badSubspace (k : Type u) [Field k] [IsAlgClosed k]
    (K : Type u) [Field K] [Algebra k K] : Submodule k K :=
  if h : (ringChar k).Prime then
    { carrier := {x : K | ∃ w : K, w ^ ringChar k = x}
      zero_mem' := ⟨0, zero_pow h.pos.ne'⟩
      add_mem' := fun {a b} ⟨wa, hwa⟩ ⟨wb, hwb⟩ => by
        haveI : CharP k (ringChar k) := ringChar.charP k
        haveI : Fact (ringChar k).Prime := ⟨h⟩
        haveI : CharP K (ringChar k) := charP_of_injective_algebraMap (algebraMap k K).injective _
        exact ⟨wa + wb, by rw [add_pow_char, hwa, hwb]⟩
      smul_mem' := fun c {a} ⟨wa, hwa⟩ => by
        obtain ⟨r, hr⟩ := exists_pow_eq_of_isAlgClosed c h.pos
        refine ⟨r • wa, ?_⟩
        rw [Algebra.smul_def, mul_pow, ← map_pow, hr, hwa, ← Algebra.smul_def] }
  else
    LinearMap.range (Algebra.linearMap k K)

lemma algebraMap_mem_badSubspace {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] (c : k) :
    algebraMap k K c ∈ badSubspace k K := by
  unfold badSubspace
  split_ifs with h
  · obtain ⟨r, hr⟩ := exists_pow_eq_of_isAlgClosed c h.pos
    exact ⟨algebraMap k K r, by rw [← map_pow, hr]⟩
  · exact ⟨c, rfl⟩

lemma not_mem_range_of_not_mem_badSubspace {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] {z : K} (hz : z ∉ badSubspace k K) :
    z ∉ Set.range (algebraMap k K) := by
  rintro ⟨c, rfl⟩
  exact hz (algebraMap_mem_badSubspace c)

lemma transcendental_of_not_mem_range {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] {z : K} (hz : z ∉ Set.range (algebraMap k K)) :
    Transcendental k z := by
  intro halg
  have hint : IsIntegral k z := halg.isIntegral
  have hdeg : (minpoly k z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))
  have hmon : (minpoly k z).Monic := minpoly.monic hint
  have hp : minpoly k z = Polynomial.X + Polynomial.C ((minpoly k z).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · have hl : (minpoly k z).coeff (minpoly k z).natDegree = 1 := hmon.leadingCoeff
      rw [hdeg] at hl
      simp [hl]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X, Polynomial.coeff_C]
  have hev := minpoly.aeval k z
  rw [hp, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  exact hz ⟨-(minpoly k z).coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hev).symm⟩

/-- Frobenius subfield `K^p` when `p = ringChar k` is prime. -/
def frobSubfield (k : Type u) [Field k] [IsAlgClosed k]
    (K : Type u) [Field K] [Algebra k K] (hp : (ringChar k).Prime) :
    IntermediateField k K :=
  haveI : CharP k (ringChar k) := ringChar.charP k
  haveI : CharP K (ringChar k) := charP_of_injective_algebraMap (algebraMap k K).injective _
  haveI : Fact (ringChar k).Prime := ⟨hp⟩
  { (frobenius K (ringChar k)).fieldRange with
    algebraMap_mem' := fun c => by
      obtain ⟨r, hr⟩ := exists_pow_eq_of_isAlgClosed c hp.pos
      exact ⟨algebraMap k K r, by simp [frobenius_def, ← map_pow, hr]⟩ }

/-- Extract a transcendence basis from a finite generating set of a field extension. -/
lemma exists_transcendence_basis_subset {k : Type u} [Field k]
    {K : Type u} [Field K] [Algebra k K] {m : ℕ} (y : Fin m → K)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤) :
    ∃ s : Finset (Fin m),
      AlgebraicIndependent k (fun i : s => y i.1) ∧
      FiniteDimensional ↥(IntermediateField.adjoin k (y '' (s : Set (Fin m)))) K := by
  classical
  let P : Finset (Fin m) → Prop := fun s => AlgebraicIndependent k (fun i : s => y i.1)
  have h0 : P ∅ := algebraicIndependent_empty_type
  have hne : (Finset.univ.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), h0⟩⟩
  obtain ⟨s, hsP, hsmax⟩ := Finset.exists_max_image (Finset.univ.powerset.filter P) Finset.card hne
  rw [Finset.mem_filter] at hsP
  let F : IntermediateField k K := IntermediateField.adjoin k (y '' (s : Set (Fin m)))
  refine ⟨s, hsP.2, ?_⟩
  have halg : ∀ j : Fin m, IsAlgebraic F (y j) := by
    intro j
    by_cases hj : j ∈ s
    · exact isAlgebraic_algebraMap (⟨y j, IntermediateField.subset_adjoin k _ ⟨j, hj, rfl⟩⟩ : F)
    · have hnot : ¬ AlgebraicIndependent k (fun i : ↥(insert j s) => y i.1) := by
        intro hind
        have hmem : insert j s ∈ Finset.univ.powerset.filter P :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hind⟩
        have hle := hsmax (insert j s) hmem
        rw [Finset.card_insert_of_notMem hj] at hle
        omega
      rw [algebraicIndependent_iff] at hnot
      push_neg at hnot
      obtain ⟨Φ, hΦev, hΦ0⟩ := hnot
      let α : MvPolynomial (↥(insert j s)) k →ₐ[k] Polynomial F :=
        aeval fun i =>
          if h : i.1 = j then Polynomial.X
          else Polynomial.C ⟨y i.1, IntermediateField.subset_adjoin k _
            ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h, rfl⟩⟩
      refine ⟨α Φ, ?_, ?_⟩
      · intro hα0
        apply hΦ0
        -- Evaluate coefficients of α Φ: each coefficient is aeval (y|_s) of a polynomial over k,
        -- which is 0 hence the polynomial is 0 by hsP.2!
        let β : MvPolynomial (↥(insert j s)) k →ₐ[k] Polynomial (MvPolynomial s k) :=
          aeval fun i =>
            if h : i.1 = j then Polynomial.X
            else Polynomial.C (X ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)
        let γ : Polynomial (MvPolynomial s k) →ₐ[k] MvPolynomial (↥(insert j s)) k :=
          { toRingHom := Polynomial.eval₂RingHom
              (rename (fun i : s => (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : ↥(insert j s)))).toRingHom
              (X ⟨j, Finset.mem_insert_self j s⟩)
            commutes' := fun c => by simp [Polynomial.algebraMap_eq] }
        have hγβ : ∀ q, γ (β q) = q := fun q => by
          induction q using MvPolynomial.induction_on with
          | C c => simp [β, γ, Polynomial.algebraMap_eq]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a i ha =>
              simp only [map_mul, ha, β, aeval_X]
              by_cases h : i.1 = j
              · have hi : i = ⟨j, Finset.mem_insert_self j s⟩ := Subtype.ext h
                simp [h, γ, hi]
              · simp [h, γ]
        let evS : MvPolynomial s k →+* F :=
          (aeval (fun i : s => (⟨y i.1, IntermediateField.subset_adjoin k _
            ⟨i.1, i.2, rfl⟩⟩ : F))).toRingHom
        have hαβ : α.toRingHom = (Polynomial.mapRingHom evS).comp β.toRingHom := by
          refine MvPolynomial.ringHom_ext (fun c => by
            simp [α, β, evS, Polynomial.algebraMap_eq]) fun i => ?_
          by_cases h : i.1 = j <;> simp [α, β, evS, h]
        have hβ0 : β Φ = 0 := by
          ext n
          have hn : evS ((β Φ).coeff n) = 0 := by
            have := congrArg (fun p : Polynomial F => p.coeff n) hα0
            have h1 : α Φ = Polynomial.map evS (β Φ) := RingHom.congr_fun hαβ Φ
            rw [h1, Polynomial.coeff_map] at this
            simpa using this
          have hnK : aeval (fun i : s => y i.1) ((β Φ).coeff n) = 0 := by
            have h1 := congrArg (Subtype.val : F → K) hn
            have hcomp : F.val.toRingHom.comp evS = (aeval (fun i : s => y i.1)).toRingHom := by
              refine MvPolynomial.ringHom_ext (fun c => by simp [evS]) (fun i => by simp [evS])
            exact (RingHom.congr_fun hcomp _).symm.trans h1
          rw [(algebraicIndependent_iff.mp hsP.2) _ hnK]; rfl
        rw [← hγβ Φ, hβ0, map_zero]
      · have hcomp : (Polynomial.aeval (y j)).toRingHom.comp α.toRingHom =
            (aeval (fun i : ↥(insert j s) => y i.1)).toRingHom := by
          refine MvPolynomial.ringHom_ext (fun c => by
            simp [α, Polynomial.algebraMap_eq]) fun i => ?_
          by_cases h : i.1 = j <;> simp [α, h]
        exact (RingHom.congr_fun hcomp Φ).trans hΦev
  have htop : IntermediateField.adjoin F (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := hgen.symm ▸ trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin F (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin F _)
    exact hle hx
  haveI hfin : FiniteDimensional F ↥(IntermediateField.adjoin F (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin fun z ⟨j, hj⟩ => (hj ▸ halg j).isIntegral
  let eqv : ↥(IntermediateField.adjoin F (Set.range y)) ≃ₐ[F] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  exact Module.Finite.equiv eqv.toLinearEquiv

/-- If `K = k(y₀, ..., y_{m-1})` has at least one `y j ∉ k`, then not all `y j` lie in
`badSubspace k K`. -/
lemma exists_not_mem_badSubspace {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] {m : ℕ} (y : Fin m → K)
    (hgen : IntermediateField.adjoin k (Set.range y) = ⊤)
    (htrans : ∃ j : Fin m, y j ∉ Set.range (algebraMap k K)) :
    ∃ j : Fin m, y j ∉ badSubspace k K := by
  by_cases hp : (ringChar k).Prime
  · by_contra hall
    push_neg at hall
    let p := ringChar k
    haveI : CharP k p := ringChar.charP k
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    haveI : Fact p.Prime := ⟨hp⟩
    let Kp := frobSubfield k K hp
    have hKp_top : Kp = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      have hj := hall j
      simp only [badSubspace, dif_pos hp, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq] at hj
      obtain ⟨w, hw⟩ := hj
      exact ⟨w, hw⟩
    -- Surjectivity of Frobenius K → K
    have hfrob_surj : Function.Surjective (frobenius K p) := fun x => by
      have : x ∈ Kp := hKp_top.symm ▸ trivial
      exact this
    obtain ⟨s, hs_ind, hs_fin⟩ := exists_transcendence_basis_subset y hgen
    let F : IntermediateField k K := IntermediateField.adjoin k (y '' (s : Set (Fin m)))
    have hs_ne : s.Nonempty := by
      by_contra hse
      rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      have hFbot : F = ⊥ := by simp [F]
      obtain ⟨j₀, hj₀⟩ := htrans
      have halgF : IsAlgebraic F (y j₀) := Algebra.IsAlgebraic.isAlgebraic (y j₀)
      have halgk : IsAlgebraic k (y j₀) := by
        have : FiniteDimensional k F := by
          rw [hFbot]; infer_instance
        have : FiniteDimensional k K := Module.Finite.trans F K
        exact Algebra.IsAlgebraic.isAlgebraic (y j₀)
      exact transcendental_of_not_mem_range hj₀ halgk
    -- Image of F under frobenius is Fp ≤ F
    let φ : K ≃+* K := RingEquiv.ofBijective (frobenius K p)
      ⟨frobenius_inj K p, hfrob_surj⟩
    let Fp : Subfield K := F.toSubfield.map φ.toRingHom
    have hFp_le : Fp ≤ F.toSubfield := by
      rintro _ ⟨x, hx, rfl⟩
      exact pow_mem hx p
    letI : Algebra Fp K := Subfield.toAlgebra Fp
    letI : Algebra Fp F := (Subfield.inclusion hFp_le).toAlgebra
    haveI : IsScalarTower Fp F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    -- Ring isomorphism φ restricts to F ≃+* Fp and K ≃+* K, so finrank Fp K = finrank F K
    have hfr_eq : Module.finrank Fp K = Module.finrank F K := by
      let ψF : F →+* Fp :=
        { toFun := fun x => ⟨φ x.1, x.1, x.2, rfl⟩
          map_one' := Subtype.ext (map_one φ)
          map_mul' := fun a b => Subtype.ext (map_mul φ a.1 b.1)
          map_zero' := Subtype.ext (map_zero φ)
          map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1) }
      have hψF_bij : Function.Bijective ψF := by
        refine ⟨fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h)), ?_⟩
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hcomp : ∀ (a : F) (v : K), φ (a • v) = ψF a • φ v := fun a v =>
        map_mul φ a.1 v
      let eF : F ≃+* Fp := RingEquiv.ofBijective ψF hψF_bij
      haveI : RingHomInvPair eF.toRingHom eF.symm.toRingHom :=
        ⟨RingHom.ext eF.left_inv, RingHom.ext eF.right_inv⟩
      haveI : RingHomInvPair eF.symm.toRingHom eF.toRingHom :=
        ⟨RingHom.ext eF.right_inv, RingHom.ext eF.left_inv⟩
      let bF := Module.finBasis F K
      let bFp : Module.Basis (Fin (Module.finrank F K)) Fp K :=
        Module.Basis.mk (v := fun i => φ (bF i))
          (by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have h0 : φ (∑ i, eF.symm (g i) • bF i) = 0 := by
              rw [map_sum]
              convert hg using 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hcomp]
              change (eF (eF.symm (g i))) • φ (bF i) = g i • φ (bF i)
              rw [eF.apply_symm_apply]
            have h0' : ∑ i, eF.symm (g i) • bF i = 0 := φ.injective (h0.trans (map_zero φ).symm)
            intro i
            have hi := Fintype.linearIndependent_iff.mp bF.linearIndependent _ h0' i
            exact eF.symm.injective (hi.trans (map_zero eF.symm).symm))
          (by
            rintro v _
            let c := bF.repr (φ.symm v)
            have hc := bF.sum_repr (φ.symm v)
            have hv : ∑ i, (eF (c i)) • φ (bF i) = v := by
              have h1 := congrArg φ hc
              rw [map_sum, φ.apply_symm_apply] at h1
              convert h1 using 1
              exact Finset.sum_congr rfl fun i _ => (hcomp (c i) (bF i)).symm
            exact hv ▸ Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact (Module.finrank_eq_card_basis bFp).trans (Fintype.card_fin _)
    have hpos_FK : 0 < Module.finrank F K := Module.finrank_pos
    have : FiniteDimensional Fp K :=
      Module.finite_of_finrank_pos (hfr_eq.symm ▸ hpos_FK)
    have htower := Module.finrank_mul_finrank Fp F K
    have hfr_FpF : Module.finrank Fp F = 1 := by
      have h1 : Module.finrank Fp F * Module.finrank F K = 1 * Module.finrank F K := by
        rw [htower, hfr_eq, one_mul]
      exact mul_right_cancel₀ hpos_FK.ne' h1
    -- Yet y i₀ ∈ F \ Fp for i₀ ∈ s!
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hy_in_F : y i₀ ∈ F := IntermediateField.subset_adjoin k _ ⟨i₀, hi₀, rfl⟩
    have : FiniteDimensional Fp F := Module.finite_of_finrank_pos (by omega)
    have hy_in_Fp : (⟨y i₀, hy_in_F⟩ : F) ∈ Set.range (algebraMap Fp F) := by
      -- Since finrank Fp F = 1, span {1} = ⊤
      have h1ne : (1 : F) ≠ 0 := one_ne_zero
      have htop1 : Submodule.span Fp ({1} : Set F) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton h1ne).trans hfr_FpF.symm)
      have hmem : (⟨y i₀, hy_in_F⟩ : F) ∈ Submodule.span Fp ({1} : Set F) := htop1.symm ▸ trivial
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by rwa [Algebra.smul_def, mul_one] at hc⟩
    obtain ⟨⟨_, w, hwF, rfl⟩, hweq⟩ := hy_in_Fp
    have hwp : w ^ p = y i₀ := congrArg Subtype.val hweq
    -- Express w ∈ F = k(y i : i ∈ s) as a fraction of MvPolynomial s k
    have hw_adjoin : w ∈ IntermediateField.adjoin k (Set.range fun i : s => y i.1) := by
      have : Set.range (fun i : s => y i.1) = y '' (s : Set (Fin m)) := by
        ext z; simp
      rwa [this]
    rw [IntermediateField.mem_adjoin_iff_div] at hw_adjoin
    obtain ⟨num, hnum, den, hden, hwdiv⟩ := hw_adjoin
    have hden0 : den ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hwdiv
      rw [hwdiv, zero_pow hp.pos.ne'] at hwp
      have hev0 : aeval (fun i : s => y i.1) (X ⟨i₀, hi₀⟩ : MvPolynomial s k) = 0 := by
        rw [aeval_X]; exact hwp.symm
      have h0x := (algebraicIndependent_iff.mp hs_ind) (X ⟨i₀, hi₀⟩) hev0
      have h10 : coeff (Finsupp.single (⟨i₀, hi₀⟩ : s) 1) (X ⟨i₀, hi₀⟩ : MvPolynomial s k) = 0 := by rw [h0x, coeff_zero]
      rw [coeff_X', if_pos rfl] at h10
      exact one_ne_zero h10
    rw [Algebra.adjoin_range_eq_range_aeval] at hnum hden
    obtain ⟨P, rfl⟩ := hnum
    obtain ⟨Q, rfl⟩ := hden
    have hQ0 : Q ≠ 0 := fun h => hden0 (by simp [h])
    have heq_eval : aeval (fun i : s => y i.1) (P ^ p - X ⟨i₀, hi₀⟩ * Q ^ p) = 0 := by
      have hdiv' : aeval (fun i : s => y i.1) P = w * aeval (fun i : s => y i.1) Q :=
        (div_eq_iff hden0).mp hwdiv.symm
      simp only [map_sub, map_pow, map_mul, aeval_X, hdiv', mul_pow, hwp, sub_self]
    have hpoly0 : P ^ p - X ⟨i₀, hi₀⟩ * Q ^ p = (0 : MvPolynomial s k) :=
      (algebraicIndependent_iff.mp hs_ind) _ heq_eval
    have hPQ : P ^ p = X ⟨i₀, hi₀⟩ * Q ^ p := sub_eq_zero.mp hpoly0
    -- Apply pderiv ⟨i₀, hi₀⟩: LHS gives 0, RHS gives Q ^ p ≠ 0!
    have hder := congrArg (pderiv (⟨i₀, hi₀⟩ : s)) hPQ
    have hp0 : (p : MvPolynomial s k) = 0 := by
      have : (p : k) = 0 := CharP.cast_eq_zero k p
      simpa using congrArg (C : k →+* MvPolynomial s k) this
    have hderP : pderiv (⟨i₀, hi₀⟩ : s) (P ^ p) = 0 := by
      simpa [hp0] using Derivation.leibniz_pow (pderiv (⟨i₀, hi₀⟩ : s)) P p
    have hderQ : pderiv (⟨i₀, hi₀⟩ : s) (Q ^ p) = 0 := by
      simpa [hp0] using Derivation.leibniz_pow (pderiv (⟨i₀, hi₀⟩ : s)) Q p
    rw [hderP, Derivation.leibniz, pderiv_X_self, hderQ] at hder
    simp only [smul_eq_mul, one_mul, smul_zero, add_zero] at hder
    exact pow_ne_zero p hQ0 (by simpa using hder.symm)
  · simpa [badSubspace, dif_neg hp, LinearMap.mem_range] using htrans

/-- If all partial derivatives of `Φ ∈ MvPolynomial σ k` vanish (over algebraically closed `k`),
then either `ringChar k = 0` and `Φ` is constant, or `p = ringChar k` is prime and `Φ = Ψ ^ p`. -/
lemma eq_C_or_eq_pow_of_pderiv_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {σ : Type*} [DecidableEq σ] {Φ : MvPolynomial σ k}
    (hder : ∀ i : σ, pderiv i Φ = 0) :
    (∃ c : k, Φ = C c) ∨ ((ringChar k).Prime ∧ ∃ Ψ : MvPolynomial σ k, Ψ ^ ringChar k = Φ) := by
  by_cases hp : (ringChar k).Prime
  · right
    refine ⟨hp, ?_⟩
    let p := ringChar k
    haveI : CharP k p := ringChar.charP k
    have hdvd : ∀ d ∈ Φ.support, ∀ i : σ, p ∣ d i := by
      intro d hd i
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hpos : 0 < d i := Nat.pos_of_ne_zero hdi
        have hc0 : coeff (d - Finsupp.single i 1) (pderiv i Φ) = 0 := by simp [hder i]
        rw [coeff_pderiv] at hc0
        have heq : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
          ext j
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        rw [heq] at hc0
        have hcd : coeff d Φ ≠ 0 := mem_support_iff.mp hd
        rw [mul_eq_zero] at hc0
        have hcast1 : ((d i - 1 + 1 : ℕ) : k) = 0 := by simpa [Nat.cast_add] using hc0.resolve_left hcd
        have hcast : ((d i : ℕ) : k) = 0 := by rwa [Nat.sub_add_cancel hpos] at hcast1
        exact CharP.cast_eq_zero_iff k p (d i) |>.mp hcast
    choose r hr using fun d : σ →₀ ℕ => exists_pow_eq_of_isAlgClosed (coeff d Φ) hp.pos
    let Ψ : MvPolynomial σ k :=
      ∑ d ∈ Φ.support, monomial (d.mapRange (· / p) (Nat.zero_div p)) (r d)
    refine ⟨Ψ, ?_⟩
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP (MvPolynomial σ k) p :=
      charP_of_injective_algebraMap (C_injective σ k) p
    change frobenius (MvPolynomial σ k) p Ψ = Φ
    simp only [Ψ, map_sum]
    conv_rhs => rw [as_sum Φ]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [frobenius_def, monomial_pow, hr d]
    refine congrArg (fun e => monomial e (coeff d Φ)) ?_
    ext i
    change p * (d i / p) = d i
    exact Nat.mul_div_cancel' (hdvd d hd i)
  · left
    have h0 : ringChar k = 0 :=
      (CharP.char_is_prime_or_zero k (ringChar k)).resolve_left hp
    haveI : CharP k 0 := h0 ▸ ringChar.charP k
    haveI : CharZero k := CharP.charP_to_charZero k
    refine ⟨coeff 0 Φ, ?_⟩
    ext d
    by_cases hd : d = 0
    · subst hd; simp
    · simp only [coeff_C, if_neg (Ne.symm hd)]
      obtain ⟨i, hdi⟩ : ∃ i, d i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hd (Finsupp.ext hall)
      have hc0 : coeff (d - Finsupp.single i 1) (pderiv i Φ) = 0 := by simp [hder i]
      rw [coeff_pderiv] at hc0
      have heq : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      rw [heq] at hc0
      rw [mul_eq_zero] at hc0
      refine hc0.resolve_right ?_
      have hne : ((d i - 1 + 1 : ℕ) : k) ≠ 0 := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hdi)]
        exact Nat.cast_ne_zero.mpr hdi
      simpa [Nat.cast_add] using hne

/-- Mac Lane's separating transcendence basis theorem: if `K = k(z₁, y₀, ..., y_{m-1})` with
`k` algebraically closed and `z₁ ∉ badSubspace k K`, then `z₁` extends via a subset of `y` to a
separating transcendence basis of `K / k`. -/
lemma totalDegree_pderiv_lt {k : Type u} [CommRing k] {σ : Type*} [DecidableEq σ]
    (Φ : MvPolynomial σ k) (o : σ) (h : pderiv o Φ ≠ 0) :
    (pderiv o Φ).totalDegree < Φ.totalDegree := by
  have hpos : 0 < Φ.totalDegree := by
    by_contra h0
    have htd0 : Φ.totalDegree = 0 := by omega
    have hΦC : Φ = C (coeff 0 Φ) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C, if_neg (Ne.symm hd)]
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        rw [htd0] at hle
        apply hd; ext i
        by_cases hi : i ∈ d.support
        · exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp
            (Nat.eq_zero_of_le_zero hle) i hi
        · exact Finsupp.notMem_support_iff.mp hi
    exact h (by rw [hΦC, pderiv_C])
  rw [totalDegree]
  refine Finset.sup_lt_iff hpos |>.mpr fun d hd => ?_
  have hc : coeff d (pderiv o Φ) ≠ 0 := mem_support_iff.mp hd
  rw [coeff_pderiv] at hc
  have hcd : coeff (d + Finsupp.single o 1) Φ ≠ 0 := fun h0 => hc (by simp [h0])
  have hle : (d + Finsupp.single o 1).degree ≤ Φ.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hcd)
  have hsum : (d + Finsupp.single o 1).degree = (d.sum fun _ e => e) + 1 := by
    rw [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
    simp [Finsupp.sum]
  omega

lemma intermediateField_tower_fin_sep {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
    (K' : IntermediateField k K) [FiniteDimensional K' K] [Algebra.IsSeparable K' K]
    (F' : IntermediateField k K') [FiniteDimensional F' K'] [Algebra.IsSeparable F' K']
    (F₁ : IntermediateField k K) (hF_eq : IntermediateField.map K'.val F' = F₁) :
    FiniteDimensional F₁ K ∧ Algebra.IsSeparable F₁ K := by
  have hle : F₁ ≤ K' := by
    rw [← hF_eq]; rintro _ ⟨x, _, rfl⟩; exact x.2
  let ι : F₁ →+* K' :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra F₁ K' := ι.toAlgebra
  haveI : IsScalarTower F₁ K' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eF : F' ≃+* F₁ :=
    { toFun := fun x => ⟨x.1.1, hF_eq ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        have hy : y.1 ∈ IntermediateField.map K'.val F' := hF_eq.symm ▸ y.2
        ⟨⟨y.1, hle y.2⟩, by
          obtain ⟨z, hz, hzy⟩ := hy
          have : z = ⟨y.1, hle y.2⟩ := Subtype.ext hzy
          exact this ▸ hz⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  haveI : FiniteDimensional F₁ K' := by
    let b := Module.finBasis F' K'
    refine Module.Finite.of_basis (ι := Fin (Module.finrank F' K'))
      (Module.Basis.mk (v := fun i => b i)
        (by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have h0 : ∑ i, eF.symm (g i) • b i = 0 := hg
          intro i
          exact eF.symm.injective
            ((Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i).trans (map_zero _).symm))
        (by
          rintro v _
          have hv : ∑ i, eF (b.repr v i) • b i = v := b.sum_repr v
          exact hv ▸ Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  haveI : Algebra.IsSeparable F₁ K' := by
    refine ⟨fun x => ?_⟩
    have hsep : (minpoly F' x).Separable := Algebra.IsSeparable.isSeparable F' x
    let p₁ : Polynomial F₁ := (minpoly F' x).map eF.toRingHom
    have hp₁_sep : p₁.Separable := hsep.map
    have hp₁_ev : Polynomial.aeval x p₁ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact minpoly.aeval F' x
    exact hp₁_sep.of_dvd (minpoly.dvd F₁ x hp₁_ev)
  exact ⟨Module.Finite.trans K' K, Algebra.IsSeparable.trans F₁ K' K⟩

lemma embDomain_some_apply {α : Type*} (u : α →₀ ℕ) (l : α) :
    (u.embDomain ⟨Option.some, Option.some_injective α⟩) (some l) = u l :=
  Finsupp.embDomain_apply_self (⟨Option.some, Option.some_injective α⟩ : α ↪ Option α) u l

lemma algIndep_option_lift {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
    (K' : IntermediateField k K) {m : ℕ} (z₁' : K') (y : Fin (m + 1) → K) (j₀ : Fin (m + 1))
    (y'' : Fin m → K') (hy'' : ∀ i, (y'' i : K) = y (j₀.succAbove i))
    (s : Finset (Fin m))
    (hs : AlgebraicIndependent k (fun o : Option s => Option.elim o z₁' (fun i => y'' i.1))) :
    let s₁ : Finset (Fin (m + 1)) := s.map ⟨j₀.succAbove, Fin.succAbove_right_injective⟩
    AlgebraicIndependent k
      (fun o : Option s₁ => Option.elim o (z₁' : K) (fun i => y i.1)) := by
  intro s₁
  let es : s₁ → s := fun x =>
    ⟨Classical.choose (Finset.mem_map.mp x.2), (Classical.choose_spec (Finset.mem_map.mp x.2)).1⟩
  have hes_inj : Function.Injective es := fun x₁ x₂ h => by
    have h1 : j₀.succAbove (es x₁).1 = x₁.1 := (Classical.choose_spec (Finset.mem_map.mp x₁.2)).2
    have h2 : j₀.succAbove (es x₂).1 = x₂.1 := (Classical.choose_spec (Finset.mem_map.mp x₂.2)).2
    exact Subtype.ext (h1.symm.trans ((congrArg (fun u : s => j₀.succAbove u.1) h).trans h2))
  rw [algebraicIndependent_iff]
  intro p hp
  let p' : MvPolynomial (Option s) k := rename (Option.map es) p
  have hp' : aeval (fun o : Option s => Option.elim o z₁' (fun i => y'' i.1)) p' = 0 := by
    apply K'.val.injective
    rw [map_zero, ← hp]
    have hcomp : K'.val.comp ((aeval (fun o : Option s =>
          Option.elim o z₁' (fun i => y'' i.1))).comp (rename (Option.map es))) =
        aeval (fun o : Option s₁ => Option.elim o (z₁' : K) (fun i => y i.1)) := by
      refine algHom_ext fun o => ?_
      cases o with
      | none => simp
      | some x =>
          simp only [AlgHom.comp_apply, rename_X, aeval_X, Option.map_some, Option.elim_some]
          change (y'' (es x) : K) = y x.1
          have hxs : j₀.succAbove (es x).1 = x.1 := (Classical.choose_spec (Finset.mem_map.mp x.2)).2
          rw [hy'', hxs]
    exact AlgHom.congr_fun hcomp p
  exact rename_injective _ (Option.map_injective hes_inj)
    (((algebraicIndependent_iff.mp hs) p' hp').trans (map_zero _).symm)

lemma macLane_exists_some_pderiv_ne_zero {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] {z₁ : K} (hz₁ : z₁ ∉ badSubspace k K)
    {m : ℕ} (y : Fin (m + 1) → K)
    {d₀ : ℕ} (hd₀_pos : 0 < d₀)
    {Φ : MvPolynomial (Option (Fin (m + 1))) k}
    (hΦ0 : Φ ≠ 0) (hΦdeg : Φ.totalDegree = d₀)
    (hΦev : aeval (fun o : Option (Fin (m + 1)) => Option.elim o z₁ y) Φ = 0)
    (hmin : ∀ Ψ : MvPolynomial (Option (Fin (m + 1))) k,
      Ψ ≠ 0 → Ψ.totalDegree < d₀ →
      aeval (fun o : Option (Fin (m + 1)) => Option.elim o z₁ y) Ψ ≠ 0)
    (hall_j : ∀ j : Fin (m + 1), pderiv (some j) Φ = 0)
    (hnone : pderiv none Φ ≠ 0) : False := by
  classical
  let ev : Option (Fin (m + 1)) → K := fun o => Option.elim o z₁ y
-- pderiv none Φ ≠ 0, while pderiv (some j) Φ = 0 for all j!
  -- Convert Φ to a polynomial P in X none over MvPolynomial (Fin (m + 1)) k
  let P : Polynomial (MvPolynomial (Fin (m + 1)) k) :=
    aeval (Option.elim · Polynomial.X (fun j => Polynomial.C (X j))) Φ
  have hder_coeff : ∀ (n : ℕ) (j : Fin (m + 1)), pderiv j (P.coeff n) = 0 := by
    intro n j
    have h1 : (pderiv (some j) Φ) = 0 := hall_j j
    -- Direct check on monomials of Φ
    have hPcoeff : P.coeff n =
        ∑ d ∈ Φ.support with d none = n,
          monomial (d.comapDomain some (Option.some_injective _).injOn) (coeff d Φ) := by
      simp only [P]
      conv_lhs => rw [as_sum Φ, map_sum, Polynomial.finset_sum_coeff]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
      have hsplit : ∏ o ∈ d.support,
          (Option.elim o (Polynomial.X : Polynomial (MvPolynomial (Fin (m + 1)) k))
            (fun j => Polynomial.C (X j))) ^ d o =
          Polynomial.C (monomial (d.comapDomain some (Option.some_injective _).injOn) 1) *
            Polynomial.X ^ d none := by
        have h1s : monomial (d.comapDomain some (Option.some_injective _).injOn) (1 : k) =
            ∏ o ∈ d.support.erase none,
              Option.elim o 1 (fun j : Fin (m + 1) => X j ^ d o) := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod]
          refine Finset.prod_bij (fun j _ => some j)
            (fun j hj => Finset.mem_erase.mpr ⟨Option.some_ne_none j, by simpa using hj⟩)
            (fun _ _ _ _ h => Option.some_injective _ h)
            (fun o ho => by
              obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ho
              cases o with
              | none => exact (hne rfl).elim
              | some j => exact ⟨j, by simpa using hmem, rfl⟩)
            (fun j _ => rfl)
        rw [h1s, map_prod]
        by_cases hn : none ∈ d.support
        · rw [← Finset.mul_prod_erase d.support _ hn, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun o ho => ?_
          have hne := (Finset.mem_erase.mp ho).1
          cases o with
          | none => exact (hne rfl).elim
          | some j => simp [map_pow]
        · have hdn : d none = 0 := Finsupp.notMem_support_iff.mp hn
          rw [hdn, pow_zero, mul_one, Finset.erase_eq_of_notMem hn]
          refine Finset.prod_congr rfl fun o ho => ?_
          cases o with
          | none => exact (hn ho).elim
          | some j => simp [map_pow]
      simp only [map_pow, aeval_X]
      rw [hsplit]
      have hCeq : algebraMap k (Polynomial (MvPolynomial (Fin (m + 1)) k)) (coeff d Φ) =
          Polynomial.C (C (coeff d Φ)) := rfl
      rw [hCeq, ← mul_assoc]
      rw [← map_mul, C_mul_monomial, mul_one, Polynomial.coeff_C_mul_X_pow]
      by_cases h : d none = n
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hPcoeff, map_sum]
    ext e
    rw [coeff_sum]
    -- Equals coeff of (extend e by none ↦ n) in pderiv (some j) Φ = 0
    let d' : Option (Fin (m + 1)) →₀ ℕ :=
      Finsupp.single none n +
        (e + Finsupp.single j 1).embDomain ⟨some, Option.some_injective _⟩
    have hc0 : coeff (d' - Finsupp.single (some j) 1) (pderiv (some j) Φ) = 0 := by
      simp [h1]
    rw [coeff_pderiv] at hc0
    have hd'eq : d' - Finsupp.single (some j) 1 + Finsupp.single (some j) 1 = d' := by
      ext o; cases o with
      | none =>
          have h0 : ((e + Finsupp.single j 1).embDomain ⟨some, Option.some_injective _⟩) none = 0 :=
            Finsupp.embDomain_notin_range _ _ none (by rintro ⟨x, hx⟩; cases hx)
          simp [d', h0]
      | some l =>
          by_cases hlj : l = j
          · subst hlj
            rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            have : d' (some l) = e l + 1 := by
              change Finsupp.single none n (some l) +
                ((e + Finsupp.single l 1).embDomain ⟨some, Option.some_injective _⟩) (some l) = e l + 1
              rw [embDomain_some_apply]; simp
            omega
          · have hne : (some l : Option (Fin (m + 1))) ≠ some j := fun h => hlj (Option.some_injective _ h)
            simp [d', hne]
    rw [hd'eq] at hc0
    let embSome : Fin (m + 1) ↪ Option (Fin (m + 1)) := ⟨some, Option.some_injective _⟩
    have hemb_none : ∀ u : Fin (m + 1) →₀ ℕ,
        (u.embDomain embSome) none = 0 := fun u =>
      Finsupp.embDomain_notin_range _ _ _ (by rintro ⟨l, hl⟩; cases hl)
    have hemb_some : ∀ (u : Fin (m + 1) →₀ ℕ) (l : Fin (m + 1)),
        (u.embDomain embSome) (some l) = u l := fun u l =>
      embDomain_some_apply u l
    have hd'n : d' none = n := by change Finsupp.single none n none + ((e + Finsupp.single j 1).embDomain embSome) none = n; simp [hemb_none]
    have hd'j : d' (some j) = e j + 1 := by change Finsupp.single none n (some j) + ((e + Finsupp.single j 1).embDomain embSome) (some j) = e j + 1; rw [embDomain_some_apply]; simp
    have hd'comap : d'.comapDomain some (Option.some_injective _).injOn =
        e + Finsupp.single j 1 := by
      ext l; change Finsupp.single none n (some l) + ((e + Finsupp.single j 1).embDomain embSome) (some l) = _; rw [embDomain_some_apply]; simp
    by_cases hd's : d' ∈ Φ.support
    · rw [Finset.sum_eq_single d']
      · simp only [pderiv_monomial, coeff_monomial, hd'comap, add_tsub_cancel_right, ↓reduceIte, ← hd'j]; have hjeq : (e + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) j = d' (some j) - 1 + 1 := by rw [hd'j]; simp
        rw [hjeq, coeff_zero]; simpa [Nat.cast_add] using hc0
      · intro b hb hbd'
        simp only [Finset.mem_filter] at hb
        by_cases hbj : b (some j) = 0
        · simp [pderiv_monomial, hbj]
        · rw [pderiv_monomial, coeff_monomial, if_neg]
          intro heq
          apply hbd'
          ext o; cases o with
          | none => rw [hb.2, hd'n]
          | some l =>
              have h1 := DFunLike.congr_fun heq l
              rw [Finsupp.tsub_apply, Finsupp.comapDomain_apply, Finsupp.single_apply] at h1
              have hd'l : d' (some l) = e l + Finsupp.single j 1 l := by
                change Finsupp.single none n (some l) +
                  ((e + Finsupp.single j 1).embDomain embSome) (some l) = _
                rw [embDomain_some_apply]; simp
              rw [hd'l, Finsupp.single_apply]
              by_cases hlj : l = j
              · subst hlj; simp only [↓reduceIte] at h1 ⊢; omega
              · have hjl : j ≠ l := Ne.symm hlj
                have hsne : some j ≠ some l := fun h => hjl (Option.some.inj h)
                rw [if_neg hjl, tsub_zero] at h1; rw [if_neg hjl]; omega
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hd's, hd'n⟩)).elim
    · refine Finset.sum_eq_zero fun b hb => ?_
      simp only [Finset.mem_filter] at hb
      by_cases hbj : b (some j) = 0
      · simp [pderiv_monomial, hbj]
      · rw [pderiv_monomial, coeff_monomial]
        split_ifs with heq
        · exfalso; apply hd's
          have hbd : d' = b := by
            ext o; cases o with
            | none => rw [hd'n, hb.2]
            | some l =>
                have h1 := DFunLike.congr_fun heq l
                rw [Finsupp.tsub_apply, Finsupp.comapDomain_apply, Finsupp.single_apply] at h1
                have hd'l : d' (some l) = e l + Finsupp.single j 1 l := by
                  change Finsupp.single none n (some l) +
                    ((e + Finsupp.single j 1).embDomain embSome) (some l) = _
                  rw [embDomain_some_apply]; simp
                rw [hd'l, Finsupp.single_apply]
                by_cases hlj : l = j
                · subst hlj; simp only [↓reduceIte] at h1 ⊢; omega
                · have hjl : j ≠ l := Ne.symm hlj
                  have hsne : some j ≠ some l := fun h => hjl (Option.some.inj h)
                  rw [if_neg hjl, tsub_zero] at h1; rw [if_neg hjl]; omega
          rw [hbd]; exact hb.1
        · rfl
  -- Evaluate P.derivative at z₁: equals aeval ev (pderiv none Φ) ≠ 0!
  let q : Polynomial K := P.map (aeval (R := k) y).toRingHom
  have hq_ev : Polynomial.eval z₁ q = 0 := by
    have hcomp : (Polynomial.evalRingHom z₁).comp
        ((Polynomial.mapRingHom (aeval y).toRingHom).comp
          (aeval (R := k) (Option.elim · Polynomial.X
            (fun j => Polynomial.C (X j)) : Option (Fin (m + 1)) → Polynomial (MvPolynomial (Fin (m + 1)) k))).toRingHom) =
        (aeval ev).toRingHom := by
      refine ringHom_ext (fun c => by simp [Polynomial.eval_map]) fun o => ?_
      cases o <;> simp [ev, Polynomial.eval_map]
    exact (RingHom.congr_fun hcomp Φ).trans hΦev
  have hq_der : Polynomial.eval z₁ q.derivative ≠ 0 := by
    have hdeg_lt : (pderiv none Φ).totalDegree < d₀ := by
      have h1 := totalDegree_pderiv_lt Φ none hnone
      omega
    have hne_ev := hmin (pderiv none Φ) hnone hdeg_lt
    convert hne_ev using 1
    -- Derivative of P mapped equals pderiv none Φ evaluated
    let βP : MvPolynomial (Option (Fin (m + 1))) k →ₐ[k]
        Polynomial (MvPolynomial (Fin (m + 1)) k) :=
      aeval (fun o => Option.elim o Polynomial.X (fun j => Polynomial.C (X j)))
    have hPder : ∀ Ψ, (βP Ψ).derivative = βP (pderiv none Ψ) := fun Ψ => by
      induction Ψ using MvPolynomial.induction_on with
      | C c =>
          have hc : βP (C c) = Polynomial.C (C c) := by simp [βP, Polynomial.algebraMap_eq]
          rw [hc, Polynomial.derivative_C, pderiv_C, map_zero]
      | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, map_add, ha, hb]
      | mul_X a o ha =>
          rw [map_mul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul,
            smul_eq_mul, map_add, map_mul, map_mul, ha, mul_comm (βP (X o))]
          cases o with
          | none =>
              have ho : βP (X none) = Polynomial.X := by simp [βP]
              rw [ho, pderiv_X_self, Polynomial.derivative_X, map_one]; ring
          | some j =>
              have ho : βP (X (some j)) = Polynomial.C (X j) := by simp [βP]
              have hp : pderiv (none : Option (Fin (m + 1))) (X (some j) : MvPolynomial _ k) = 0 :=
                pderiv_X_of_ne (by simp)
              rw [ho, hp, Polynomial.derivative_C, map_zero]; ring
    change Polynomial.eval z₁ ((βP Φ).map (aeval y).toRingHom).derivative = _
    rw [Polynomial.derivative_map, hPder Φ]
    have hcomp : (Polynomial.evalRingHom z₁).comp
        ((Polynomial.mapRingHom (aeval y).toRingHom).comp
          βP.toRingHom) =
        (aeval ev).toRingHom := by
      refine ringHom_ext (fun c => by simp [βP]) fun o => ?_
      cases o <;> simp [βP, ev]
    exact RingHom.congr_fun hcomp (pderiv none Φ)
  have hq0 : q ≠ 0 := fun h => hq_der (by simp [h])
  by_cases hp : (ringChar k).Prime
  · -- Every coefficient of q lies in Kp = frobSubfield k K hp!
    let p := ringChar k
    haveI : CharP k p := ringChar.charP k
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    haveI : Fact p.Prime := ⟨hp⟩
    let Kp := frobSubfield k K hp
    have hq_mem : ∀ n : ℕ, q.coeff n ∈ Kp := by
      intro n
      simp only [q, Polynomial.coeff_map]
      rcases eq_C_or_eq_pow_of_pderiv_eq_zero (hder_coeff n) with
        ⟨c, hc⟩ | ⟨_, Ψ, hΨ⟩
      · rw [hc]; change aeval y (C c) ∈ Kp; rw [aeval_C]; exact Kp.algebraMap_mem c
      · rw [← hΨ, map_pow]; exact ⟨aeval y Ψ, rfl⟩
    -- Lift q to Polynomial Kp; z₁ is separable over Kp and z₁^p ∈ Kp, so z₁ ∈ Kp!
    let q₀ : Polynomial Kp :=
      ∑ n ∈ q.support, Polynomial.monomial n (⟨q.coeff n, hq_mem n⟩ : Kp)
    have hq₀_map : q₀.map (algebraMap Kp K) = q := by
      ext n
      simp only [q₀, Polynomial.map_sum, Polynomial.map_monomial,
        Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      by_cases hn : n ∈ q.support
      · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => (h hn).elim), if_pos rfl]; rfl
      · rw [Finset.sum_eq_zero fun b hb => if_neg (fun h : b = n => hn (h ▸ hb)),
          Polynomial.notMem_support_iff.mp hn]
    have hz₁_root : Polynomial.aeval z₁ q₀ = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map, hq₀_map]
    have hz₁_der : Polynomial.aeval z₁ q₀.derivative ≠ 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
        hq₀_map]
    have hmin_dvd : minpoly Kp z₁ ∣ q₀ := minpoly.dvd Kp z₁ hz₁_root
    obtain ⟨r, hr⟩ := hmin_dvd
    have hmin_der : Polynomial.aeval z₁ (minpoly Kp z₁).derivative ≠ 0 := by
      intro h0
      apply hz₁_der
      rw [hr, Polynomial.derivative_mul, map_add, map_mul, map_mul, h0, zero_mul,
        minpoly.aeval, zero_mul, add_zero]
    -- Also z₁ is a root of X^p - C ⟨z₁^p, _⟩ ∈ Polynomial Kp!
    let zp : Kp := ⟨z₁ ^ p, z₁, rfl⟩
    have hmin_dvd2 : minpoly Kp z₁ ∣ Polynomial.X ^ p - Polynomial.C zp := by
      refine minpoly.dvd Kp z₁ ?_
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      exact sub_self (z₁ ^ p)
    -- Over K, X^p - C (z₁^p) = (X - C z₁)^p, so minpoly = (X - C z₁)^e with e = 1!
    have hsplit : (Polynomial.X ^ p - Polynomial.C zp).map (algebraMap Kp K) =
        (Polynomial.X - Polynomial.C z₁) ^ p := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
      haveI : CharP (Polynomial K) p := Polynomial.charP
      rw [sub_pow_char, ← Polynomial.C_pow]
      rfl
    have hdvdK : (minpoly Kp z₁).map (algebraMap Kp K) ∣
        (Polynomial.X - Polynomial.C z₁) ^ p :=
      hsplit ▸ Polynomial.map_dvd (algebraMap Kp K) hmin_dvd2
    have hirr_lin : Irreducible (Polynomial.X - Polynomial.C z₁) :=
      Polynomial.irreducible_X_sub_C z₁
    have hmonic : ((minpoly Kp z₁).map (algebraMap Kp K)).Monic :=
      (minpoly.monic (of_not_not fun hni =>
        hmin_der (by rw [minpoly.eq_zero hni]; simp))).map _
    obtain ⟨e, he_le, hassoc⟩ :=
      (dvd_prime_pow hirr_lin.prime p).mp hdvdK
    have heq_pow : (minpoly Kp z₁).map (algebraMap Kp K) =
        (Polynomial.X - Polynomial.C z₁) ^ e :=
      Polynomial.eq_of_monic_of_associated hmonic ((Polynomial.monic_X_sub_C z₁).pow e) hassoc
    have he1 : e = 1 := by
      rcases e with _ | _ | e'
      · have h01 : (1 : K) = 0 := by
          have ha : Polynomial.eval z₁ ((minpoly Kp z₁).map (algebraMap Kp K)) = 0 := by
            rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval Kp z₁
          rwa [heq_pow, pow_zero, Polynomial.eval_one] at ha
        exact (one_ne_zero h01).elim
      · rfl
      · exfalso; apply hmin_der
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map,
          heq_pow, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
        simp [pow_succ]
    have hdeg1 : (minpoly Kp z₁).natDegree = 1 := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap Kp K).injective (minpoly Kp z₁),
        heq_pow, he1, pow_one, Polynomial.natDegree_X_sub_C]
    have hc0 : (minpoly Kp z₁).map (algebraMap Kp K) =
        Polynomial.X - Polynomial.C z₁ := by simpa [he1] using heq_pow
    have hz₁_Kp : z₁ ∈ Kp := by
      have := congrArg (fun f : Polynomial K => -f.coeff 0) hc0
      simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub, neg_neg] at this
      rw [← this]
      exact neg_mem ((minpoly Kp z₁).coeff 0).2
    obtain ⟨w, hw⟩ := hz₁_Kp
    apply hz₁
    simp only [badSubspace, dif_pos hp]
    exact ⟨w, hw⟩
  · -- Char 0: every coeff of q lies in k, so z₁ is algebraic over k, contradiction!
    have hq_k : ∃ q₀ : Polynomial k, q₀.map (algebraMap k K) = q := by
      refine ⟨∑ n ∈ q.support, Polynomial.monomial n
        (Classical.choose ((eq_C_or_eq_pow_of_pderiv_eq_zero (hder_coeff n)).resolve_right
          fun h => hp h.1)), ?_⟩
      ext n
      simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finset_sum_coeff,
        Polynomial.coeff_monomial, q, Polynomial.coeff_map]
      by_cases hn : n ∈ q.support
      · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => (h hn).elim),
          if_pos rfl]
        have hspec := Classical.choose_spec
          ((eq_C_or_eq_pow_of_pderiv_eq_zero (hder_coeff n)).resolve_right
            fun h => hp h.1)
        let cn : k := Classical.choose
          ((eq_C_or_eq_pow_of_pderiv_eq_zero (hder_coeff n)).resolve_right fun h => hp h.1)
        have hcn : P.coeff n = C cn := hspec
        change algebraMap k K cn = (aeval y) (P.coeff n)
        rw [hcn, aeval_C]
      · rw [Finset.sum_eq_zero fun b hb => if_neg (fun h : b = n => hn (h ▸ hb))]
        have h0 : q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simpa [q, Polynomial.coeff_map] using h0.symm
    obtain ⟨q₀, hq₀⟩ := hq_k
    have hq₀_ne : q₀ ≠ 0 := fun h => hq0 (by rw [← hq₀, h, Polynomial.map_zero])
    exact transcendental_of_not_mem_range (not_mem_range_of_not_mem_badSubspace hz₁)
      ⟨q₀, hq₀_ne, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map, hq₀]⟩

lemma totalDegree_pow_domain {k : Type u} [Field k] {m : ℕ}
    (Ψ : MvPolynomial (Option (Fin (m + 1))) k) :
    ∀ n : ℕ, (Ψ ^ n).totalDegree = n * Ψ.totalDegree := by
  classical
  intro n
  by_cases hΨ0 : Ψ = 0
  · rcases n with _ | n <;> simp [hΨ0]
  induction n with
| zero => simp
| succ n ihn =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [pow_succ', Nat.succ_mul, add_comm (n * Ψ.totalDegree)]
      -- use leading homogeneous component in domain MvPolynomial
      let a := Ψ.totalDegree
      let b := (Ψ ^ n).totalDegree
      have hlead_ne : ∀ (q : MvPolynomial (Option (Fin (m + 1))) k), q ≠ 0 →
          homogeneousComponent q.totalDegree q ≠ 0 := fun q hq h0 => by
        obtain ⟨d, hd, hdq⟩ := q.support.exists_mem_eq_sup
          (support_nonempty.mpr hq) (fun d => d.sum fun _ e => e)
        have hdeg : d.degree = q.totalDegree := by
          change d.support.sum d = q.totalDegree
          simpa [totalDegree, Finsupp.sum] using hdq.symm
        have hc : coeff d (homogeneousComponent q.totalDegree q) = coeff d q := by
          rw [coeff_homogeneousComponent, if_pos hdeg]
        rw [h0, coeff_zero] at hc
        exact mem_support_iff.mp hd hc.symm
      have hΨn0 : Ψ ^ n ≠ 0 := pow_ne_zero n hΨ0
      have hab_ne : homogeneousComponent a Ψ * homogeneousComponent b (Ψ ^ n) ≠ 0 :=
        mul_ne_zero (hlead_ne Ψ hΨ0) (hlead_ne (Ψ ^ n) hΨn0)
      have hab_hom : (homogeneousComponent a Ψ * homogeneousComponent b (Ψ ^ n)).IsHomogeneous (a + b) :=
        (homogeneousComponent_isHomogeneous a Ψ).mul (homogeneousComponent_isHomogeneous b (Ψ ^ n))
      have hdeg_of : ∀ {r : MvPolynomial (Option (Fin (m + 1))) k} {l : ℕ}
          {x : Option (Fin (m + 1)) →₀ ℕ},
          r.IsHomogeneous l → coeff x r ≠ 0 → x.degree = l :=
        fun {r l x} hr hx => by
        have hw := hr hx
        change (Finsupp.weight 1) x = l at hw
        rw [Finsupp.weight_apply, Finsupp.sum] at hw
        change x.support.sum x = l
        simpa using hw
      obtain ⟨d, hd⟩ := support_nonempty.mpr hab_ne
      have hcomp : homogeneousComponent (a + b) (Ψ * Ψ ^ n) =
          homogeneousComponent a Ψ * homogeneousComponent b (Ψ ^ n) := by
        have hprod : Ψ * Ψ ^ n =
            (∑ i ∈ Finset.range (a + 1), homogeneousComponent i Ψ) *
            (∑ j ∈ Finset.range (b + 1), homogeneousComponent j (Ψ ^ n)) := by
          rw [sum_homogeneousComponent, sum_homogeneousComponent]
        rw [hprod, Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · ext x; rw [coeff_homogeneousComponent]; split_ifs with hx
            · rfl
            · symm; by_contra hne; exact hx (hdeg_of hab_hom hne)
          · intro j hj hjb
            rw [Finset.mem_range] at hj
            have hij := (homogeneousComponent_isHomogeneous a Ψ).mul
              (homogeneousComponent_isHomogeneous j (Ψ ^ n))
            ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hx
            · by_contra hne; have := hdeg_of hij hne; omega
            · rfl
          · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self b))).elim
        · intro i hi hia
          rw [Finset.mem_range] at hi
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hij := (homogeneousComponent_isHomogeneous i Ψ).mul
            (homogeneousComponent_isHomogeneous j (Ψ ^ n))
          ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hx
          · by_contra hne; have := hdeg_of hij hne; omega
          · rfl
        · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_self a))).elim
      have hcd : coeff d (Ψ * Ψ ^ n) ≠ 0 := by
        have hc := mem_support_iff.mp hd
        rw [← hcomp, coeff_homogeneousComponent] at hc
        split_ifs at hc; exact hc; exact (hc rfl).elim
      have hge : a + b ≤ (Ψ * Ψ ^ n).totalDegree :=
        (hdeg_of hab_hom (mem_support_iff.mp hd)) ▸
          le_totalDegree (mem_support_iff.mpr hcd)
      exact le_antisymm (totalDegree_mul Ψ (Ψ ^ n)) hge |> fun heq => by
        simpa [a, b, ihn] using heq

lemma macLane_drop_one {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] (z₁ : K) {m : ℕ} (y : Fin (m + 1) → K)
    (hgen : IntermediateField.adjoin k (insert z₁ (Set.range y)) = ⊤)
    {d₀ : ℕ} {Φ : MvPolynomial (Option (Fin (m + 1))) k}
    (hΦdeg : Φ.totalDegree = d₀)
    (hΦev : aeval (fun o : Option (Fin (m + 1)) => Option.elim o z₁ y) Φ = 0)
    (hmin : ∀ Ψ : MvPolynomial (Option (Fin (m + 1))) k,
      Ψ ≠ 0 → Ψ.totalDegree < d₀ →
      aeval (fun o : Option (Fin (m + 1)) => Option.elim o z₁ y) Ψ ≠ 0)
    (j₀ : Fin (m + 1)) (hj₀ : pderiv (some j₀) Φ ≠ 0) :
    let K' : IntermediateField k K :=
      IntermediateField.adjoin k (insert z₁ (Set.range (y ∘ j₀.succAbove)))
    FiniteDimensional K' K ∧ Algebra.IsSeparable K' K := by
  classical
  intro K'
  let ev : Option (Fin (m + 1)) → K := fun o => Option.elim o z₁ y
  let y' : Fin m → K := y ∘ j₀.succAbove
  let K' : IntermediateField k K :=
    IntermediateField.adjoin k (insert z₁ (Set.range y'))
  -- Show y j₀ is separably algebraic over K'!
  let Q : Polynomial K' :=
    aeval (fun o : Option (Fin (m + 1)) =>
      match o with
      | none => Polynomial.C ⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩
      | some j =>
          if h : j = j₀ then Polynomial.X
          else Polynomial.C ⟨y j, IntermediateField.subset_adjoin k _
            (Or.inr ⟨Classical.choose (Fin.exists_succAbove_eq h),
              congrArg y (Classical.choose_spec (Fin.exists_succAbove_eq h))⟩)⟩) Φ
  have hQ_eval : Polynomial.aeval (y j₀) Q = 0 := by
    have hcomp : (Polynomial.aeval (R := K') (y j₀)).toRingHom.comp
        (aeval (R := k) (fun o : Option (Fin (m + 1)) =>
          match o with
          | none => (Polynomial.C ⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩ :
              Polynomial K')
          | some j =>
              if h : j = j₀ then Polynomial.X
              else Polynomial.C ⟨y j, IntermediateField.subset_adjoin k _
                (Or.inr ⟨Classical.choose (Fin.exists_succAbove_eq h),
                  congrArg y (Classical.choose_spec (Fin.exists_succAbove_eq h))⟩)⟩)).toRingHom =
        (aeval ev).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => by simp [Polynomial.algebraMap_eq]) fun o => ?_
      cases o with
      | none => simp [ev]
      | some j =>
          by_cases h : j = j₀
          · subst h; simp [ev]
          · simp [ev, h]
    exact (RingHom.congr_fun hcomp Φ).trans hΦev
  have hQ_der : Polynomial.aeval (y j₀) Q.derivative ≠ 0 := by
    have hdeg_lt : (pderiv (some j₀) Φ).totalDegree < d₀ := by
      have h1 := totalDegree_pderiv_lt Φ (some j₀) hj₀
      omega
    have hne_ev := hmin (pderiv (some j₀) Φ) hj₀ hdeg_lt
    convert hne_ev using 1
    let α : MvPolynomial (Option (Fin (m + 1))) k →ₐ[k] Polynomial K' :=
      aeval (fun o : Option (Fin (m + 1)) =>
        match o with
        | none => Polynomial.C ⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩
        | some j =>
            if h : j = j₀ then Polynomial.X
            else Polynomial.C ⟨y j, IntermediateField.subset_adjoin k _
              (Or.inr ⟨Classical.choose (Fin.exists_succAbove_eq h),
                congrArg y (Classical.choose_spec (Fin.exists_succAbove_eq h))⟩)⟩)
    have hQder : ∀ Ψ, (α Ψ).derivative = α (pderiv (some j₀) Ψ) := fun Ψ => by
      induction Ψ using MvPolynomial.induction_on with
      | C c =>
          have hαc : α (C c) = Polynomial.C (algebraMap k K' c) := by
            simp [α, Polynomial.algebraMap_eq]
          rw [hαc, Polynomial.derivative_C, pderiv_C, map_zero]
      | add a b ha hb => rw [map_add, Polynomial.derivative_add, map_add, map_add, ha, hb]
      | mul_X a o ha =>
          rw [map_mul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul,
            smul_eq_mul, map_add, map_mul, map_mul, ha, mul_comm (α (X o))]
          cases o with
          | none =>
              have hαo : α (X none) = Polynomial.C ⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩ := by simp [α]
              have hpo : pderiv (some j₀) (X none : MvPolynomial (Option (Fin (m + 1))) k) = 0 := pderiv_X_of_ne (by simp)
              rw [hαo, hpo, Polynomial.derivative_C, map_zero]; ring
          | some j =>
              by_cases h : j = j₀
              · subst h
                have hαo : α (X (some j)) = Polynomial.X := by simp [α]
                rw [hαo, pderiv_X_self, Polynomial.derivative_X, map_one]; ring
              · have hne : (some j : Option (Fin (m + 1))) ≠ some j₀ :=
                  fun hs => h (Option.some_injective _ hs)
                have hαo : α (X (some j)) = Polynomial.C ⟨y j, IntermediateField.subset_adjoin k _
                  (Or.inr ⟨Classical.choose (Fin.exists_succAbove_eq h),
                    congrArg y (Classical.choose_spec (Fin.exists_succAbove_eq h))⟩)⟩ := by simp [α, h]
                rw [hαo, pderiv_X_of_ne hne, Polynomial.derivative_C, map_zero]; ring
    change Polynomial.aeval (y j₀) (α Φ).derivative = _
    rw [hQder Φ]
    have hcomp : (Polynomial.aeval (y j₀)).toRingHom.comp α.toRingHom =
        (aeval ev).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => by simp [α, Polynomial.algebraMap_eq]) fun o => ?_
      cases o with
      | none => simp [α, ev]
      | some j => by_cases h : j = j₀ <;> simp [α, ev, h]
    exact RingHom.congr_fun hcomp (pderiv (some j₀) Φ)
  have hQ0 : Q ≠ 0 := fun h => hQ_der (by simp [h])
  have hy_int : IsIntegral K' (y j₀) := (IsAlgebraic.isIntegral ⟨Q, hQ0, hQ_eval⟩)
  have hy_sep : IsSeparable K' (y j₀) := by
    obtain ⟨r, hr⟩ := minpoly.dvd K' (y j₀) hQ_eval
    have hmin_der : Polynomial.aeval (y j₀) (minpoly K' (y j₀)).derivative ≠ 0 := by
      intro h0; apply hQ_der
      rw [hr, Polynomial.derivative_mul, map_add, map_mul, map_mul, h0, zero_mul,
        minpoly.aeval, zero_mul, add_zero]
    have hder_ne : (minpoly K' (y j₀)).derivative ≠ 0 := fun h0 => hmin_der (by simp [h0])
    refine (minpoly.irreducible hy_int).isCoprime_or_dvd (minpoly K' (y j₀)).derivative
      |>.resolve_right fun hdvd => ?_
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hder_ne)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hy_int).ne')
  -- K = K'(y j₀), so K / K' is finite and separable!
  have hK_adj : IntermediateField.adjoin K' ({y j₀} : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (insert z₁ (Set.range y)) := hgen.symm ▸ trivial
    refine (show IntermediateField.adjoin k (insert z₁ (Set.range y)) ≤
        (IntermediateField.adjoin K' ({y j₀} : Set K)).restrictScalars k from ?_) hx
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | ⟨j, rfl⟩)
    · rw [hw]; exact IntermediateField.algebraMap_mem _
        (⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩ : K')
    · by_cases h : j = j₀
      · subst h; exact IntermediateField.subset_adjoin K' _ rfl
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
        exact IntermediateField.algebraMap_mem _
          (⟨y (j₀.succAbove i), IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ : K')
  haveI hfdK' : FiniteDimensional K' K := by
    have : FiniteDimensional K' ↥(IntermediateField.adjoin K' ({y j₀} : Set K)) :=
      IntermediateField.adjoin.finiteDimensional hy_int
    let E := IntermediateField.adjoin K' ({y j₀} : Set K)
    let eE : E ≃ₗ[K'] K :=
      { toFun := IntermediateField.val E
        map_add' := map_add _
        map_smul' := fun c a => rfl
        invFun := fun x => ⟨x, by have : E = ⊤ := hK_adj; rw [this]; trivial⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    exact Module.Finite.equiv eE
  haveI : Algebra.IsSeparable K' K := by
    haveI hsep_adj : Algebra.IsSeparable K' ↥(IntermediateField.adjoin K' ({y j₀} : Set K)) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K' K).mpr hy_sep
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin K' ({y j₀} : Set K) := by rw [hK_adj]; trivial
    let E := IntermediateField.adjoin K' ({y j₀} : Set K)
    have hxs : IsSeparable K' (⟨x, hx⟩ : E) :=
      @Algebra.IsSeparable.isSeparable K' E _ _ _ hsep_adj ⟨x, hx⟩
    have hmin_eq : minpoly K' ((IntermediateField.val E) ⟨x, hx⟩) =
        minpoly K' (⟨x, hx⟩ : E) :=
      minpoly.algHom_eq (IntermediateField.val E) (IntermediateField.val E).injective ⟨x, hx⟩
    change (minpoly K' x).Separable
    change (minpoly K' (⟨x, hx⟩ : E)).Separable at hxs
    have hm : minpoly K' x = minpoly K' (⟨x, hx⟩ : E) := hmin_eq
    rwa [hm]
  exact ⟨hfdK', inferInstance⟩

lemma fin_sep_of_intermediateField_eq_top {k : Type u} [Field k]
    {K : Type u} [Field K] [Algebra k K] {F₀ : IntermediateField k K} (htop : F₀ = ⊤) :
    FiniteDimensional F₀ K ∧ Algebra.IsSeparable F₀ K := by
  have hmem : ∀ x : K, x ∈ F₀ := fun x => htop.symm ▸ IntermediateField.mem_top
  refine ⟨?_, ⟨fun x => isSeparable_algebraMap (⟨x, hmem x⟩ : F₀)⟩⟩
  exact Module.Finite.of_surjective (Algebra.linearMap F₀ K) (fun x => ⟨⟨x, hmem x⟩, rfl⟩)

lemma macLane_separating_zero {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] (z₁ : K) (hz₁ : z₁ ∉ badSubspace k K)
    (y : Fin 0 → K) (hgen : IntermediateField.adjoin k (insert z₁ (Set.range y)) = ⊤) :
    ∃ s : Finset (Fin 0),
      AlgebraicIndependent k (Option.elim · z₁ (fun i : s => y i.1) : Option s → K) ∧
      FiniteDimensional
        ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin 0))))) K ∧
      Algebra.IsSeparable
        ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin 0))))) K := by
  classical
  refine ⟨∅, ?_, ?_, ?_⟩
  · have htr : Transcendental k z₁ :=
      transcendental_of_not_mem_range (not_mem_range_of_not_mem_badSubspace hz₁)
    rw [algebraicIndependent_iff]
    intro p hp
    let φ : MvPolynomial (Option (∅ : Finset (Fin 0))) k →ₐ[k] Polynomial k :=
      aeval (fun o => match o with | none => Polynomial.X | some i => Fin.elim0 i.1)
    let ψ : Polynomial k →ₐ[k] MvPolynomial (Option (∅ : Finset (Fin 0))) k :=
      Polynomial.aeval (X none)
    have hψφ : ∀ q, ψ (φ q) = q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simp [φ, ψ]
      | add a b ha hb => simp [ha, hb]
      | mul_X a o ha =>
          cases o with
          | none => simp [φ, ψ, ha]
          | some i => exact Fin.elim0 i.1
    have hpe : Polynomial.aeval z₁ (φ p) = 0 := by
      have hcomp : (Polynomial.aeval z₁).comp φ =
          aeval (Option.elim · z₁ (fun i : (∅ : Finset (Fin 0)) => y i.1)) :=
        algHom_ext fun o => by cases o with | none => simp [φ] | some i => exact Fin.elim0 i.1
      rw [← AlgHom.comp_apply, hcomp, hp]
    have hφ0 : φ p = 0 := by_contra fun h0 => htr ⟨φ p, h0, hpe⟩
    rw [← hψφ p, hφ0, map_zero]
  · have hset : insert z₁ (y '' ((∅ : Finset (Fin 0)) : Set (Fin 0))) =
        insert z₁ (Set.range y) := by
      ext t; simp only [Finset.coe_empty, Set.image_empty, Set.mem_insert_iff,
        Set.mem_empty_iff_false, Set.mem_range, or_false]
      exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨i, _⟩ => Fin.elim0 i⟩
    exact (fin_sep_of_intermediateField_eq_top (by rwa [hset])).1
  · have hset : insert z₁ (y '' ((∅ : Finset (Fin 0)) : Set (Fin 0))) =
        insert z₁ (Set.range y) := by
      ext t; simp only [Finset.coe_empty, Set.image_empty, Set.mem_insert_iff,
        Set.mem_empty_iff_false, Set.mem_range, or_false]
      exact ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨i, _⟩ => Fin.elim0 i⟩
    exact (fin_sep_of_intermediateField_eq_top (by rwa [hset])).2

lemma macLane_separating_univ {k : Type u} [Field k]
    {K : Type u} [Field K] [Algebra k K] {n : ℕ} (z₁ : K) (y : Fin n → K)
    (hgen : IntermediateField.adjoin k (insert z₁ (Set.range y)) = ⊤)
    (hind : AlgebraicIndependent k (Option.elim · z₁ y : Option (Fin n) → K)) :
    ∃ s : Finset (Fin n),
      AlgebraicIndependent k (Option.elim · z₁ (fun i : s => y i.1) : Option s → K) ∧
      FiniteDimensional
        ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin n))))) K ∧
      Algebra.IsSeparable
        ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin n))))) K := by
  classical
  have hset : insert z₁ (y '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) =
      insert z₁ (Set.range y) := by simp
  have hfs := fin_sep_of_intermediateField_eq_top (F₀ := IntermediateField.adjoin k
    (insert z₁ (y '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))))) (by rwa [hset])
  refine ⟨Finset.univ, ?_, hfs.1, hfs.2⟩
  let emb : Option ↥(Finset.univ : Finset (Fin n)) → Option (Fin n) := Option.map Subtype.val
  have hcomp := hind.comp emb (Option.map_injective Subtype.val_injective)
  convert hcomp using 1; ext o; cases o <;> rfl

lemma macLane_separating_basis {k : Type u} [Field k] [IsAlgClosed k]
    {K : Type u} [Field K] [Algebra k K] (z₁ : K) (hz₁ : z₁ ∉ badSubspace k K) :
    ∀ {m : ℕ} (y : Fin m → K),
      IntermediateField.adjoin k (insert z₁ (Set.range y)) = ⊤ →
      ∃ s : Finset (Fin m),
        AlgebraicIndependent k (Option.elim · z₁ (fun i : s => y i.1) : Option s → K) ∧
        FiniteDimensional
          ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin m))))) K ∧
        Algebra.IsSeparable
          ↥(IntermediateField.adjoin k (insert z₁ (y '' (s : Set (Fin m))))) K := by
  classical
  intro m
  induction m generalizing K with
  | zero => exact fun y hgen => macLane_separating_zero z₁ hz₁ y hgen
  | succ m ih =>
      intro y hgen
      let ev : Option (Fin (m + 1)) → K := fun o => Option.elim o z₁ y
      by_cases hind : AlgebraicIndependent k ev
      · exact macLane_separating_univ z₁ y hgen hind
      · -- Pick a nonzero relation Φ of minimal totalDegree
        rw [algebraicIndependent_iff] at hind
        push_neg at hind
        have hex : ∃ d : ℕ, ∃ Φ : MvPolynomial (Option (Fin (m + 1))) k,
            Φ ≠ 0 ∧ aeval ev Φ = 0 ∧ Φ.totalDegree = d := by
          obtain ⟨Φ, hΦ, h0⟩ := hind
          exact ⟨Φ.totalDegree, Φ, h0, hΦ, rfl⟩
        let d₀ := Nat.find hex
        obtain ⟨Φ, hΦ0, hΦev, hΦdeg⟩ := Nat.find_spec hex
        have hmin : ∀ Ψ : MvPolynomial (Option (Fin (m + 1))) k,
            Ψ ≠ 0 → Ψ.totalDegree < d₀ → aeval ev Ψ ≠ 0 := by
          intro Ψ hΨ0 hlt hev
          exact Nat.find_min hex hlt ⟨Ψ, hΨ0, hev, rfl⟩
        have hd₀_pos : 0 < d₀ := by
          by_contra h0
          push_neg at h0
          have hd0 : Φ.totalDegree = 0 := by omega
          rw [totalDegree_eq_zero_iff_eq_C] at hd0
          have hc : coeff 0 Φ ≠ 0 := fun hc => hΦ0 (by rw [hd0, hc, map_zero])
          rw [hd0, aeval_C] at hΦev
          exact hc ((algebraMap k K).injective (by simpa using hΦev))
        -- Show ∃ j : Fin (m + 1), pderiv (some j) Φ ≠ 0
        have hex_j : ∃ j : Fin (m + 1), pderiv (some j) Φ ≠ 0 := by
          by_contra hall_j
          push_neg at hall_j
          by_cases hnone : pderiv none Φ = 0
          · have hall : ∀ o : Option (Fin (m + 1)), pderiv o Φ = 0 := fun o =>
              Option.casesOn o hnone hall_j
            rcases eq_C_or_eq_pow_of_pderiv_eq_zero hall with ⟨c, rfl⟩ | ⟨hp, Ψ, rfl⟩
            · simp [totalDegree_C] at hΦdeg; omega
            · have hΨ0 : Ψ ≠ 0 := fun h => hΦ0 (by rw [h, zero_pow hp.pos.ne'])
              have hΨev : aeval ev Ψ = 0 := eq_zero_of_pow_eq_zero (by rwa [← map_pow])
              have hΨdeg : Ψ.totalDegree < d₀ := by
                have hdom := totalDegree_pow_domain Ψ
                have heqd : d₀ = ringChar k * Ψ.totalDegree := hΦdeg.symm.trans (hdom _)
                have hposΨ : 0 < Ψ.totalDegree := by
                  rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | hpos
                  · rw [h0, mul_zero] at heqd; omega
                  · exact hpos
                calc Ψ.totalDegree = 1 * Ψ.totalDegree := (one_mul _).symm
                  _ < ringChar k * Ψ.totalDegree := (Nat.mul_lt_mul_right hposΨ).mpr hp.one_lt
                  _ = d₀ := heqd.symm
              exact hmin Ψ hΨ0 hΨdeg hΨev
          · exact (macLane_exists_some_pderiv_ne_zero (k := k) hz₁ y hd₀_pos hΦ0 hΦdeg hΦev hmin hall_j hnone).elim
        obtain ⟨j₀, hj₀⟩ := hex_j
        let y' : Fin m → K := y ∘ j₀.succAbove
        let K' : IntermediateField k K := IntermediateField.adjoin k (insert z₁ (Set.range y'))
        obtain ⟨hfdK', hsepK'⟩ := macLane_drop_one z₁ y hgen hΦdeg hΦev hmin j₀ hj₀
        have : FiniteDimensional K' K := hfdK'
        haveI : Algebra.IsSeparable K' K := hsepK'
        -- Apply induction hypothesis to K'!
        let z₁' : K' := ⟨z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩
        let y'' : Fin m → K' := fun i =>
          ⟨y' i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩
        have hz₁' : z₁' ∉ badSubspace k K' := by
          intro hbad
          apply hz₁
          unfold badSubspace at hbad ⊢
          split_ifs at hbad ⊢ with hp
          · obtain ⟨w, hw⟩ := hbad
            exact ⟨w.1, congrArg Subtype.val hw⟩
          · obtain ⟨c, hc⟩ := hbad
            exact ⟨c, congrArg Subtype.val hc⟩
        have hgen' : IntermediateField.adjoin k (insert z₁' (Set.range y'')) = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨x, hx⟩ _
          have hsub : K' ≤ IntermediateField.map (K'.val)
              (IntermediateField.adjoin k (insert z₁' (Set.range y''))) := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ (rfl | ⟨i, rfl⟩)
            · exact ⟨z₁', IntermediateField.subset_adjoin k _ (Or.inl rfl), rfl⟩
            · exact ⟨y'' i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩), rfl⟩
          obtain ⟨u, hu, hux⟩ := hsub hx
          have : u = ⟨x, hx⟩ := Subtype.ext hux
          exact this ▸ hu
        obtain ⟨s, hs_ind, hs_fin, hs_sep⟩ := @ih K' _ _ z₁' hz₁' y'' hgen'
        let F' := IntermediateField.adjoin k (insert z₁' (y'' '' (s : Set (Fin m))))
        let s₁ : Finset (Fin (m + 1)) := s.map ⟨j₀.succAbove, Fin.succAbove_right_injective⟩
        let F₁ := IntermediateField.adjoin k (insert z₁ (y '' (s₁ : Set (Fin (m + 1)))))
        have hF_eq : IntermediateField.map K'.val F' = F₁ := by
          refine le_antisymm ?_ ?_
          · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
            rintro _ (rfl | ⟨i, hi, rfl⟩)
            · exact IntermediateField.subset_adjoin k _ (Or.inl rfl)
            · exact IntermediateField.subset_adjoin k _
                (Or.inr ⟨j₀.succAbove i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩)
          · rw [IntermediateField.adjoin_le_iff]
            rintro _ (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨z₁', IntermediateField.subset_adjoin k _ (Or.inl rfl), rfl⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
              exact ⟨y'' i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, hi, rfl⟩), rfl⟩
        have hfin_sep : FiniteDimensional F₁ K ∧ Algebra.IsSeparable F₁ K :=
          intermediateField_tower_fin_sep K' F' F₁ hF_eq
        exact ⟨s₁, algIndep_option_lift K' z₁' y j₀ y'' (fun _ => rfl) s hs_ind,
          hfin_sep.1, hfin_sep.2⟩

/-- Seidenberg generic reducedness of `B / (z₁ - a)`: if `B = k[y₀, ..., y_{m-1}]` is a finitely
generated integral domain over an algebraically closed field `k`, and `z₁ ∈ B` maps outside
`badSubspace k (FractionRing B)`, then there exists `a : k` such that `z₁ - a ≠ 0` and for every
minimal prime `𝔮` of `Ideal.span {z₁ - a}` in `B` and every `x ∈ 𝔮`, there exists `u ∈ B \ 𝔮`
with `u * x ∈ Ideal.span {z₁ - a}`. -/
lemma exists_poly_lt_of_monic_root {A K : Type u} [CommRing A] [Nontrivial A] [CommRing K]
    (φ : A →+* K) (θ : K) (P : Polynomial A) (hPm : P.Monic) {d : ℕ} (hPd : P.natDegree = d)
    (hP0 : Polynomial.eval₂ φ θ P = 0) (Q : Polynomial A) :
    ∃ R : Polynomial A, (∀ l ≥ d, R.coeff l = 0) ∧
      Polynomial.eval₂ φ θ Q = Polynomial.eval₂ φ θ R := by
  refine ⟨Q %ₘ P, fun l hl => ?_, ?_⟩
  · by_cases hR0 : Q %ₘ P = 0
    · simp [hR0]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hlt := Polynomial.degree_modByMonic_lt Q hPm
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd,
        Polynomial.degree_eq_natDegree hR0] at hlt
      exact lt_of_lt_of_le (Nat.cast_lt.mp hlt) hl
  · conv_lhs => rw [(Polynomial.modByMonic_add_div Q P).symm]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, zero_mul, add_zero]

lemma isCoprime_map_of_bezout {A E : Type u} [CommRing A] [Field E]
    (φ : A →+* E) (P U₁ U₂ : Polynomial A) (hΔ : A)
    (hbez : U₁ * P + U₂ * P.derivative = Polynomial.C hΔ) (hu : IsUnit (φ hΔ)) :
    IsCoprime (P.map φ) (P.map φ).derivative := by
  obtain ⟨u, hu_eq⟩ := hu
  have h1 := congrArg (Polynomial.map φ) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map] at h1
  refine ⟨Polynomial.C (↑u⁻¹ : E) * U₁.map φ, Polynomial.C (↑u⁻¹ : E) * U₂.map φ, ?_⟩
  have h2 : Polynomial.C (↑u⁻¹ : E) * U₁.map φ * P.map φ +
      Polynomial.C (↑u⁻¹ : E) * U₂.map φ * (P.map φ).derivative =
      Polynomial.C (↑u⁻¹ : E) * (U₁.map φ * P.map φ + U₂.map φ * (P.map φ).derivative) := by ring
  rw [h2, h1, ← Polynomial.C_mul, ← hu_eq, Units.inv_mul, Polynomial.C_1]

lemma isReduced_quotient_of_separable {E : Type u} [Field E]
    (Pa : Polynomial E) (hsep : IsCoprime Pa Pa.derivative) :
    IsReduced (Polynomial E ⧸ Ideal.span ({Pa} : Set (Polynomial E))) := by
  have hsqf : Squarefree Pa := by
    intro r ⟨w, hw⟩
    have hd1 : r ∣ Pa := ⟨r * w, by rw [hw, mul_assoc]⟩
    have hd2 : r ∣ Pa.derivative := by
      have hpa : Pa = r * (r * w) := by rw [hw, mul_assoc]
      rw [hpa, Polynomial.derivative_mul, Polynomial.derivative_mul]
      exact ⟨r.derivative * w + (r.derivative * w + r * w.derivative), by ring⟩
    obtain ⟨a, b, hab⟩ := hsep
    obtain ⟨u₁, hu₁⟩ := hd1
    obtain ⟨u₂, hu₂⟩ := hd2
    exact IsUnit.of_mul_eq_one (a * u₁ + b * u₂) (by calc r * (a * u₁ + b * u₂) = a * (r * u₁) + b * (r * u₂) := by ring
      _ = a * Pa + b * Pa.derivative := by rw [← hu₁, ← hu₂]
      _ = 1 := hab)
  refine ⟨fun x ⟨n, hxn⟩ => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hxn
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hsqf.isRadical n f hxn

lemma finite_scalars_mem_primes {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
    (S : Set (Ideal B)) (hS : S.Finite) (hproper : ∀ 𝔯 ∈ S, 𝔯 ≠ ⊤) (z₁ : B) :
    {a : k | ∃ 𝔯 ∈ S, z₁ - algebraMap k B a ∈ 𝔯}.Finite := by
  refine (hS.biUnion fun 𝔯 h𝔯 => ?_).subset fun a ⟨𝔯, h𝔯, ha⟩ => Set.mem_biUnion h𝔯 ha
  refine Set.Subsingleton.finite fun a₁ ha₁ a₂ ha₂ => ?_
  by_contra hne
  have hsub : algebraMap k B (a₂ - a₁) ∈ 𝔯 := by
    have h1 := 𝔯.sub_mem ha₁ ha₂
    have heq : z₁ - algebraMap k B a₁ - (z₁ - algebraMap k B a₂) = algebraMap k B (a₂ - a₁) := by
      rw [map_sub]; ring
    rwa [heq] at h1
  exact (hproper 𝔯 h𝔯) (Ideal.eq_top_of_isUnit_mem 𝔯 hsub
    ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map (algebraMap k B)))

lemma option_spec_eq_eval {k : Type u} [Field k] {ι : Type*} (a : k)
    (p : MvPolynomial (Option ι) k) :
    aeval (fun o : Option ι => Option.elim o (C a) X) p =
      Polynomial.eval (C a)
        (aeval (fun o : Option ι => Option.elim o Polynomial.X (fun i => Polynomial.C (X i))) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have h1 : aeval (fun o : Option ι =>
          Option.elim o Polynomial.X (fun i => Polynomial.C (X i))) (C c) = Polynomial.C (C c) := by
        rw [aeval_C]; rfl
      rw [h1, Polynomial.eval_C, aeval_C, algebraMap_eq]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X p₁ o h₁ =>
      rw [map_mul, map_mul, Polynomial.eval_mul, h₁]; congr 1
      cases o <;> simp

lemma exists_mul_mem_of_reduced_hom {B Ra : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [CommRing Ra] [IsReduced Ra] (evalRa : B →+* Ra) (z g : B) (hg0 : g ≠ 0)
    (hz_ker : evalRa z = 0)
    (hker : ∀ b : B, evalRa b = 0 → ∃ M : ℕ, g ^ M * b ∈ Ideal.span ({z} : Set B))
    (hg_avoid : ∀ 𝔯 ∈ (Ideal.span ({g} : Set B)).minimalPrimes, z ∉ 𝔯)
    (𝔮 : Ideal B) (h𝔮 : 𝔮 ∈ (Ideal.span ({z} : Set B)).minimalPrimes)
    (x : B) (hx : x ∈ 𝔮) :
    ∃ u : B, u ∉ 𝔮 ∧ u * x ∈ Ideal.span ({z} : Set B) := by
  haveI : 𝔮.IsPrime := h𝔮.1.1
  have hg_not : g ∉ 𝔮 := by
    intro hg_in
    have hht : 𝔮.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ 𝔮 h𝔮
    obtain ⟨𝔯, h𝔯_min, h𝔯_le⟩ :=
      Ideal.exists_minimalPrimes_le (I := Ideal.span ({g} : Set B)) (J := 𝔮)
        (Ideal.span_singleton_le_iff_mem _ |>.mpr hg_in)
    exact hg_avoid 𝔯 h𝔯_min (by
      have hzq : z ∈ 𝔮 := h𝔮.1.2 (Ideal.subset_span rfl)
      have hbot_lt : (⊥ : Ideal B) < 𝔯 := lt_of_le_of_ne bot_le fun h0 =>
        hg0 (Ideal.mem_bot.mp (h0 ▸ h𝔯_min.1.2 (Ideal.subset_span rfl)))
      by_contra hzn
      have h𝔯_lt : 𝔯 < 𝔮 := lt_of_le_of_ne h𝔯_le fun heq => hzn (heq ▸ hzq)
      haveI : 𝔮.IsPrime := h𝔮.1.1
      let ch : LTSeries (PrimeSpectrum B) :=
        { length := 2
          toFun := fun i =>
            if i.1 = 0 then ⟨⊥, Ideal.bot_prime⟩
            else if i.1 = 1 then ⟨𝔯, h𝔯_min.1.1⟩
            else ⟨𝔮, h𝔮.1.1⟩
          step := fun i => by
            match i with
            | ⟨0, _⟩ => exact hbot_lt
            | ⟨1, _⟩ => exact h𝔯_lt
            | ⟨n + 2, hi⟩ => exact absurd hi (by omega) }
      have h2le : (2 : ℕ∞) ≤ Order.height (⟨𝔮, h𝔮.1.1⟩ : PrimeSpectrum B) :=
        Order.length_le_height (show ch.last ≤ ⟨𝔮, h𝔮.1.1⟩ from le_rfl)
      have h2ht : (2 : ℕ∞) ≤ 𝔮.height := by
        unfold Ideal.height
        refine le_iInf fun q => le_iInf fun hq => h2le.trans ?_
        exact Order.height_mono (show (⟨𝔮, h𝔮.1.1⟩ : PrimeSpectrum B) ≤ ⟨q, hq.1.1⟩ from hq.1.2)
      have h21 : (2 : ℕ∞) ≤ 1 := h2ht.trans hht
      norm_num at h21)
  -- Localize Ra away from evalRa '' 𝔮.primeCompl: image of x is nilpotent, hence 0 since Ra reduced!
  let S_mult : Submonoid B := 𝔮.primeCompl
  have hnil : ∃ v ∈ S_mult, evalRa (v * x) = 0 := by
    by_contra hall
    let T : Submonoid Ra := S_mult.map evalRa
    have h0_not : (0 : Ra) ∉ T := by
      rintro ⟨v, hv, hv0⟩
      obtain ⟨M, hM⟩ := hker v hv0
      exact h𝔮.1.1.mul_notMem (fun h => hg_not (h𝔮.1.1.mem_of_pow_mem M h)) hv (h𝔮.1.2 hM)
    let Tx : Submonoid Ra := Submonoid.closure (insert (evalRa x) (T : Set Ra))
    have h0_not_Tx : (0 : Ra) ∉ Tx := by
      intro h0
      have hmem : ∀ r ∈ Tx, ∃ (n : ℕ) (v : B), v ∈ S_mult ∧ r = evalRa x ^ n * evalRa v := by
        intro r hr
        refine Submonoid.closure_induction
          (fun y hy => ?_)
          ⟨0, 1, S_mult.one_mem, by simp⟩
          (fun _ _ _ _ ⟨n₁, v₁, hv₁, h₁⟩ ⟨n₂, v₂, hv₂, h₂⟩ =>
            ⟨n₁ + n₂, v₁ * v₂, S_mult.mul_mem hv₁ hv₂, by rw [h₁, h₂, pow_add, map_mul]; ring⟩) hr
        rcases Set.mem_insert_iff.mp hy with rfl | ⟨v, hv, rfl⟩
        · exact ⟨1, 1, S_mult.one_mem, by simp⟩
        · exact ⟨0, v, hv, by simp⟩
      obtain ⟨n, v, hv, h0eq⟩ := hmem 0 h0
      have hpow0 : evalRa (v * x) ^ max n 1 = 0 := by
        rw [map_mul, mul_pow]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [pow_zero, one_mul] at h0eq
          change evalRa v ^ 1 * evalRa x ^ 1 = 0
          rw [pow_one, pow_one, ← h0eq, zero_mul]
        · rw [max_eq_left hn, show evalRa v ^ n * evalRa x ^ n =
            evalRa v ^ (n - 1) * (evalRa x ^ n * evalRa v) from by
              cases n with | zero => omega | succ k => simp [pow_succ]; ring,
            ← h0eq, mul_zero]
      exact hall ⟨v, hv, IsReduced.eq_zero _ ⟨max n 1, hpow0⟩⟩
    -- Pick a prime ideal P of Ra disjoint from Tx, pull back to prime 𝔮₀ ⊆ 𝔮 with x ∉ 𝔮₀ and z ∈ 𝔮₀!
    haveI : Nontrivial (Localization Tx) :=
      ⟨⟨Localization.mk 0 1, Localization.mk 1 1, fun h01 => h0_not_Tx (by
        obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp h01)
        have hc0 : (c : Ra) = 0 := by simpa using hc.symm
        exact hc0 ▸ c.2)⟩⟩
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Localization Tx)
    haveI : 𝔪.IsPrime := h𝔪.isPrime
    let P : Ideal Ra := 𝔪.comap (algebraMap Ra (Localization Tx))
    have hP_prime : P.IsPrime := h𝔪.isPrime.comap _
    have hP_disj : ∀ t ∈ Tx, t ∉ P := fun t ht htp =>
      h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 htp (IsLocalization.map_units (Localization Tx) ⟨t, ht⟩))
    let 𝔮₀ : Ideal B := P.comap evalRa
    have h𝔮₀_prime : 𝔮₀.IsPrime := hP_prime.comap evalRa
    have hz_in : Ideal.span ({z} : Set B) ≤ 𝔮₀ :=
      Ideal.span_singleton_le_iff_mem _ |>.mpr (by
        change evalRa z ∈ P; rw [show evalRa z = 0 from hz_ker]; exact P.zero_mem)
    have h𝔮₀_le : 𝔮₀ ≤ 𝔮 := fun b hb => by
      by_contra hbn
      exact hP_disj _ (Submonoid.subset_closure (Or.inr ⟨b, hbn, rfl⟩)) hb
    have hx_in : x ∈ 𝔮₀ := (h𝔮.2 ⟨h𝔮₀_prime, hz_in⟩ h𝔮₀_le) hx
    exact hP_disj _ (Submonoid.subset_closure (Or.inl rfl)) hx_in
  obtain ⟨v, hv, hvx0⟩ := hnil
  obtain ⟨M, hM⟩ := hker (v * x) hvx0
  exact ⟨g ^ M * v, h𝔮.1.1.mul_notMem (fun h => hg_not (h𝔮.1.1.mem_of_pow_mem M h)) hv, by rwa [mul_assoc]⟩

lemma clear_poly_fraction {A₀ F : Type u} [CommRing A₀] [IsDomain A₀]
    [Field F] (embF : A₀ →+* F)
    (hF_frac : ∀ x : F, ∃ p r : A₀, r ≠ 0 ∧ x * embF r = embF p) (q : Polynomial F) :
    ∃ (c : A₀) (Q : Polynomial A₀), c ≠ 0 ∧
      Polynomial.C (embF c) * q = Q.map embF := by
  classical
  have hd : ∀ i : ℕ, ∃ (p r : A₀), r ≠ 0 ∧ embF r * q.coeff i = embF p := fun i => by
    obtain ⟨p, r, hr, hpr⟩ := hF_frac (q.coeff i)
    exact ⟨p, r, hr, by rw [mul_comm]; exact hpr⟩
  choose pq qq hqq0 hpqq using hd
  let c : A₀ := ∏ j ∈ q.support, qq j
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hqq0 j
  let Q : Polynomial A₀ := ∑ i ∈ q.support,
    Polynomial.monomial i (pq i * ∏ j ∈ q.support.erase i, qq j)
  refine ⟨c, Q, hc0, ?_⟩
  ext i
  simp only [Polynomial.coeff_C_mul, Q, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ∈ q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h => (h hi).elim), if_pos rfl]
    change embF (∏ j ∈ q.support, qq j) * q.coeff i =
      embF (pq i * ∏ j ∈ q.support.erase i, qq j)
    rw [← Finset.mul_prod_erase q.support qq hi, map_mul, mul_assoc,
      mul_comm _ (q.coeff i), ← mul_assoc, hpqq i, ← map_mul]
  · rw [Finset.sum_eq_zero fun b hb => if_neg (fun h : b = i => hi (h ▸ hb)),
      Polynomial.notMem_support_iff.mp hi, mul_zero]

lemma exists_bezout_over_domain {A₀ F : Type u} [CommRing A₀] [IsDomain A₀]
    [Field F] (embF : A₀ →+* F) (hembF_inj : Function.Injective embF)
    (hF_frac : ∀ x : F, ∃ p r : A₀, r ≠ 0 ∧ x * embF r = embF p) (P : Polynomial A₀)
    (hcop : IsCoprime (P.map embF) (P.map embF).derivative) :
    ∃ (hΔ : A₀) (V₁ V₂ : Polynomial A₀), hΔ ≠ 0 ∧
      V₁ * P + V₂ * P.derivative = Polynomial.C hΔ := by
  classical
  obtain ⟨u₁, u₂, hu⟩ := hcop
  obtain ⟨c₁, U₁, hc₁0, hU₁⟩ := clear_poly_fraction embF hF_frac u₁
  obtain ⟨c₂, U₂, hc₂0, hU₂⟩ := clear_poly_fraction embF hF_frac u₂
  refine ⟨c₁ * c₂, Polynomial.C c₂ * U₁, Polynomial.C c₁ * U₂, mul_ne_zero hc₁0 hc₂0, ?_⟩
  apply Polynomial.map_injective embF hembF_inj
  have h1 : Polynomial.C (embF c₂) * U₁.map embF = Polynomial.C (embF (c₁ * c₂)) * u₁ := by
    rw [← hU₁, map_mul, Polynomial.C_mul]; ring
  have h2 : Polynomial.C (embF c₁) * U₂.map embF = Polynomial.C (embF (c₁ * c₂)) * u₂ := by
    rw [← hU₂, map_mul, Polynomial.C_mul]; ring
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, h1, h2,
    ← Polynomial.derivative_map]
  calc Polynomial.C (embF (c₁ * c₂)) * u₁ * P.map embF +
        Polynomial.C (embF (c₁ * c₂)) * u₂ * (P.map embF).derivative
      = Polynomial.C (embF (c₁ * c₂)) *
          (u₁ * P.map embF + u₂ * (P.map embF).derivative) := by ring
    _ = Polynomial.C (embF (c₁ * c₂)) := by rw [hu, mul_one]

lemma finite_option_spec_zero {k : Type u} [Field k] {ι : Type*}
    {h : MvPolynomial (Option ι) k} (hh0 : h ≠ 0) :
    {a : k | aeval (Option.elim · (C a) X : Option ι → MvPolynomial ι k) h = 0}.Finite := by
  classical
  let toPoly : MvPolynomial (Option ι) k →ₐ[k] Polynomial (MvPolynomial ι k) :=
    aeval (Option.elim · Polynomial.X (fun i => Polynomial.C (X i)))
  let fromPoly : Polynomial (MvPolynomial ι k) →+* MvPolynomial (Option ι) k :=
    Polynomial.eval₂RingHom (rename (R := k) (some : ι → Option ι)).toRingHom (X none)
  have hinv : ∀ p, fromPoly (toPoly p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
        have h1 : toPoly (C c) = Polynomial.C (C c) := by
          change aeval _ (C c) = _; rw [aeval_C]; rfl
        rw [h1]; change Polynomial.eval₂ _ _ (Polynomial.C (C c)) = C c
        rw [Polynomial.eval₂_C]; exact rename_C _ c
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X p₁ o h₁ =>
        rw [map_mul, map_mul, h₁]; congr 1
        cases o with
        | none =>
            have h1 : toPoly (X none) = Polynomial.X := by change aeval _ (X none) = _; simp
            rw [h1]; exact Polynomial.eval₂_X _ _
        | some i =>
            have h1 : toPoly (X (some i)) = Polynomial.C (X i) := by
              change aeval _ (X (some i)) = _; simp
            rw [h1]; exact (Polynomial.eval₂_C _ _).trans (rename_X _ i)
  have htp0 : toPoly h ≠ 0 := fun h0 => hh0 (by rw [← hinv h, h0, map_zero])
  have hsub : {a : k | aeval (Option.elim · (C a) X : Option ι → MvPolynomial ι k) h = 0} ⊆
      (fun p : MvPolynomial ι k => coeff 0 p) '' ((toPoly h).roots.toFinset : Set _) := by
    intro a ha
    change aeval _ h = 0 at ha
    rw [option_spec_eq_eval a h] at ha
    refine ⟨C a, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots htp0).mpr ha), by simp⟩
  exact ((Finset.finite_toSet _).image _).subset hsub

lemma exists_scaled_monic_minpoly {A₀ F K : Type u} [CommRing A₀] [IsDomain A₀]
    [Field F] [Field K] [Algebra F K] (embF : A₀ →+* F)
    (hembF_inj : Function.Injective embF)
    (hF_frac : ∀ x : F, ∃ p q : A₀, q ≠ 0 ∧ x * embF q = embF p)
    (θ₀ : K) (hθ₀_int : IsIntegral F θ₀) (hθ₀_sep : Algebra.IsSeparable F K)
    (hK_gen : IntermediateField.adjoin F ({θ₀} : Set K) = ⊤) :
    ∃ (θ : K) (P : Polynomial A₀),
      IntermediateField.adjoin F ({θ} : Set K) = ⊤ ∧
      P.Monic ∧
      P.natDegree = (minpoly F θ₀).natDegree ∧
      P.map embF = minpoly F θ ∧
      IsCoprime (P.map embF) (P.map embF).derivative := by
  classical
  let M₀ : Polynomial F := minpoly F θ₀
  have hM₀_monic : M₀.Monic := minpoly.monic hθ₀_int
  have hM₀_pos : 0 < M₀.natDegree := minpoly.natDegree_pos hθ₀_int
  have hcoeff : ∀ i : ℕ, ∃ p q : A₀, q ≠ 0 ∧ M₀.coeff i * embF q = embF p :=
    fun i => hF_frac (M₀.coeff i)
  choose pM qM hqM0 hpqM using hcoeff
  let d := M₀.natDegree
  let D : A₀ := ∏ i ∈ Finset.range d, qM i
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hqM0 i
  have hDF0 : embF D ≠ 0 := fun h0 => hD0 (hembF_inj (h0.trans (map_zero embF).symm))
  let θ : K := algebraMap F K (embF D) * θ₀
  have hK_θ : IntermediateField.adjoin F ({θ} : Set K) = ⊤ := by
    rw [eq_top_iff, ← hK_gen, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hθ_mem : θ ∈ IntermediateField.adjoin F ({θ} : Set K) :=
      IntermediateField.mem_adjoin_simple_self F θ
    have hinv_mem : algebraMap F K (embF D)⁻¹ ∈ IntermediateField.adjoin F ({θ} : Set K) :=
      IntermediateField.algebraMap_mem _ _
    have heq : algebraMap F K (embF D)⁻¹ * θ = θ₀ := by
      simp only [θ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hDF0, map_one, one_mul]
    exact heq ▸ mul_mem hinv_mem hθ_mem
  let cP : Fin d → A₀ := fun i =>
    pM i.1 * (∏ j ∈ (Finset.range d).erase i.1, qM j) * D ^ (d - 1 - i.1)
  have hcP_F : ∀ i : Fin d, embF (cP i) = M₀.coeff i.1 * embF D ^ (d - i.1) := fun i => by
    have hi : i.1 ∈ Finset.range d := Finset.mem_range.mpr i.2
    have hD_split : D = qM i.1 * ∏ j ∈ (Finset.range d).erase i.1, qM j :=
      (Finset.mul_prod_erase (Finset.range d) qM hi).symm
    have h1 : d - 1 - i.1 + 1 = d - i.1 := by have := i.2; omega
    calc embF (cP i)
        = embF (pM i.1) * embF (∏ j ∈ (Finset.range d).erase i.1, qM j) *
            embF D ^ (d - 1 - i.1) := by simp only [cP, map_mul, map_pow]
      _ = M₀.coeff i.1 * (embF (qM i.1) * embF (∏ j ∈ (Finset.range d).erase i.1, qM j)) *
            embF D ^ (d - 1 - i.1) := by rw [← hpqM i.1]; ring
      _ = M₀.coeff i.1 * embF D * embF D ^ (d - 1 - i.1) := by
            rw [← map_mul, ← hD_split]
      _ = M₀.coeff i.1 * embF D ^ (d - i.1) := by
            rw [mul_assoc, ← pow_succ', h1]
  let P : Polynomial A₀ :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (cP i) * Polynomial.X ^ i.1
  have hsum_deg : (∑ i : Fin d, Polynomial.C (cP i) * Polynomial.X ^ i.1).degree <
      (Polynomial.X ^ d : Polynomial A₀).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    have hbot : (⊥ : WithBot ℕ) < (d : WithBot ℕ) := WithBot.bot_lt_coe d
    exact (Finset.sup_lt_iff hbot).mpr fun i _ =>
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (cP i)) (WithBot.coe_lt_coe.mpr i.2)
  have hP_monic : P.Monic := Polynomial.Monic.add_of_left (Polynomial.monic_X_pow d) hsum_deg
  have hP_deg : P.natDegree = d :=
    (Polynomial.natDegree_add_eq_left_of_degree_lt hsum_deg).trans (Polynomial.natDegree_X_pow d)
  have hP_root : Polynomial.aeval θ (P.map embF) = 0 := by
    simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_add, map_pow,
      Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C, hcP_F]
    have hterm : ∀ i : Fin d,
        algebraMap F K (M₀.coeff i.1 * embF D ^ (d - i.1)) * θ ^ i.1 =
          algebraMap F K (embF D) ^ d * (algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1) := fun i => by
      have hexp : d - i.1 + i.1 = d := Nat.sub_add_cancel (le_of_lt i.2)
      simp only [θ, map_mul, map_pow, mul_pow]
      calc algebraMap F K (M₀.coeff i.1) * algebraMap F K (embF D) ^ (d - i.1) *
              (algebraMap F K (embF D) ^ i.1 * θ₀ ^ i.1)
          = (algebraMap F K (embF D) ^ (d - i.1) * algebraMap F K (embF D) ^ i.1) *
              (algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1) := by ring
        _ = _ := by rw [← pow_add, hexp]
    have hsum_eq : (∑ i : Fin d,
          algebraMap F K (M₀.coeff i.1 * embF D ^ (d - i.1)) * θ ^ i.1) =
        algebraMap F K (embF D) ^ d *
          ∑ i : Fin d, algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
    have hterm' : ∀ i : Fin d,
        algebraMap F K (M₀.coeff i.1) * algebraMap F K (embF D) ^ (d - i.1) * θ ^ i.1 =
          algebraMap F K (embF D) ^ d * (algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1) := fun i => by
      simpa [map_mul, map_pow] using hterm i
    simp only [hterm', ← Finset.mul_sum]
    have hlead : θ ^ d = algebraMap F K (embF D) ^ d * θ₀ ^ d := by simp only [θ, mul_pow]
    rw [hlead, ← mul_add]
    have hM0 : θ₀ ^ d + ∑ i : Fin d, algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1 =
        Polynomial.aeval θ₀ M₀ := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      have h1 : θ₀ ^ d = M₀.coeff d • θ₀ ^ d := by
        change θ₀ ^ d = M₀.coeff M₀.natDegree • θ₀ ^ d
        rw [← Polynomial.leadingCoeff, hM₀_monic.leadingCoeff, one_smul]
      have h2 : (∑ i : Fin d, algebraMap F K (M₀.coeff i.1) * θ₀ ^ i.1) =
          ∑ x ∈ Finset.range d, M₀.coeff x • θ₀ ^ x := by
        have hfr := Fin.sum_univ_eq_sum_range (fun x => algebraMap F K (M₀.coeff x) * θ₀ ^ x) d
        exact hfr.trans (Finset.sum_congr rfl fun x _ => (Algebra.smul_def (M₀.coeff x) (θ₀ ^ x)).symm)
      rw [← h1, ← h2]
    rw [hM0, minpoly.aeval, mul_zero]
  have hθ_int : IsIntegral F θ := ⟨P.map embF, hP_monic.map embF, hP_root⟩
  have hP_map : P.map embF = minpoly F θ := by
    have hdvd : minpoly F θ ∣ P.map embF := minpoly.dvd F θ hP_root
    have hdeg1 : (P.map embF).natDegree = d := (hP_monic.natDegree_map embF).trans hP_deg
    have hdeg2 : (minpoly F θ).natDegree = d := by
      have hf1 := IntermediateField.adjoin.finrank hθ₀_int
      have hf2 := IntermediateField.adjoin.finrank hθ_int
      rw [hK_gen] at hf1; rw [hK_θ] at hf2
      exact hf2.symm.trans hf1
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ_int)
      (hP_monic.map embF) hdvd (by omega)
  have hsep : IsCoprime (P.map embF) (P.map embF).derivative := by
    rw [hP_map]
    exact Algebra.IsSeparable.isSeparable F θ
  exact ⟨θ, P, hK_θ, hP_monic, hP_deg, hP_map, hsep⟩

lemma option_sub_C_dvd_of_spec_eq_zero {k : Type u} [Field k] {ι : Type*}
    (a : k) (p : MvPolynomial (Option ι) k)
    (hp : aeval (Option.elim · (C a) X : Option ι → MvPolynomial ι k) p = 0) :
    (X none - C a : MvPolynomial (Option ι) k) ∣ p := by
  let A' := MvPolynomial ι k
  let toPoly : MvPolynomial (Option ι) k →ₐ[k] Polynomial A' :=
    aeval (Option.elim · Polynomial.X (fun i => Polynomial.C (X i)))
  let fromPoly : Polynomial A' →+* MvPolynomial (Option ι) k :=
    Polynomial.eval₂RingHom (rename (R := k) (some : ι → Option ι)).toRingHom (X none)
  have hinv : ∀ r, fromPoly (toPoly r) = r := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
        have h1 : toPoly (C c) = Polynomial.C (C c) := by
          change aeval _ (C c) = _; rw [aeval_C]; rfl
        rw [h1]; change Polynomial.eval₂ _ _ (Polynomial.C (C c)) = C c
        rw [Polynomial.eval₂_C]; exact rename_C _ c
    | add r₁ r₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X r₁ o h₁ =>
        rw [map_mul, map_mul, h₁]; congr 1
        cases o with
        | none =>
            have h1 : toPoly (X none) = Polynomial.X := by change aeval _ (X none) = _; simp
            rw [h1]; exact Polynomial.eval₂_X _ _
        | some i =>
            have h1 : toPoly (X (some i)) = Polynomial.C (X i) := by
              change aeval _ (X (some i)) = _; simp
            rw [h1]; exact (Polynomial.eval₂_C _ _).trans (rename_X _ i)
  have hroot : Polynomial.IsRoot (toPoly p) (C a) := (option_spec_eq_eval a p).symm.trans hp
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨fromPoly q, ?_⟩
  have h1 := congrArg fromPoly hq
  rw [hinv p, map_mul, map_sub] at h1
  have hx : fromPoly Polynomial.X = X none := Polynomial.eval₂_X _ _
  have hc : fromPoly (Polynomial.C (C a)) = C a :=
    (Polynomial.eval₂_C _ _).trans (rename_C _ a)
  rwa [hx, hc] at h1

lemma poly_eq_zero_of_eval₂_minpoly {A₀ F K : Type u} [CommRing A₀] [Field F] [Field K]
    [Algebra F K] (embF : A₀ →+* F) (hembF_inj : Function.Injective embF)
    (embK : A₀ →+* K) (hcomp : (algebraMap F K).comp embF = embK)
    (θ : K) {d : ℕ} (hd : d = (minpoly F θ).natDegree)
    (hθ_int : IsIntegral F θ)
    (R : Polynomial A₀) (hdeg : ∀ l ≥ d, R.coeff l = 0)
    (hev : Polynomial.eval₂ embK θ R = 0) : R = 0 := by
  apply Polynomial.map_injective embF hembF_inj
  rw [Polynomial.map_zero]
  by_contra h0
  have hroot : Polynomial.aeval θ (R.map embF) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact hev
  have hdvd : minpoly F θ ∣ R.map embF := minpoly.dvd F θ hroot
  have hle : (minpoly F θ).natDegree ≤ (R.map embF).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd h0
  have hlt : (R.map embF).natDegree < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have := minpoly.natDegree_pos hθ_int; omega
    · have hle1 : (R.map embF).natDegree ≤ d - 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun l hl => by
          rw [Polynomial.coeff_map, hdeg l (by omega), map_zero]
      omega
  omega

lemma quot_mk_map_eq_eval₂ {A₀ : Type*} {E' : Type*} [CommRing A₀] [CommRing E']
    (f : A₀ →+* E') (I : Ideal (Polynomial E')) (Q : Polynomial A₀) :
    Ideal.Quotient.mk I (Q.map f) =
      Polynomial.eval₂ ((algebraMap E' (Polynomial E' ⧸ I)).comp f)
        (Ideal.Quotient.mk I Polynomial.X) Q := by
  rw [← Polynomial.eval₂_map]
  have h1 : algebraMap E' (Polynomial E' ⧸ I) = (Ideal.Quotient.mk I).comp Polynomial.C := rfl
  rw [h1, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]

lemma mem_span_sub_of_evalPolyRa_zero {k B : Type u} [Field k]
    [CommRing B] [IsDomain B] [Algebra k B]
    (z₁ : B) (a : k) {ι : Type*}
    (embB : MvPolynomial (Option ι) k →ₐ[k] B)
    (hembB_none : embB (X none) = z₁)
    (θ : FractionRing B) (P : Polynomial (MvPolynomial (Option ι) k))
    (hP_monic : P.Monic)
    (huniq : ∀ R : Polynomial (MvPolynomial (Option ι) k),
      (∀ l ≥ P.natDegree, R.coeff l = 0) →
      Polynomial.eval₂ ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ R = 0 →
      R = 0)
    (uθ vθ : B) (hvθ0 : vθ ≠ 0)
    (hθ_div : (IsScalarTower.toAlgHom k B (FractionRing B)) uθ /
      (IsScalarTower.toAlgHom k B (FractionRing B)) vθ = θ)
    (h : MvPolynomial (Option ι) k)
    (spec : MvPolynomial (Option ι) k →ₐ[k] MvPolynomial ι k)
    (hdvd_spec : ∀ p : MvPolynomial (Option ι) k, spec p = 0 → ∃ q, p = (X none - C a) * q)
    (b : B) (N : ℕ) (Q : Polynomial (MvPolynomial (Option ι) k))
    (hdeg : ∀ l ≥ P.natDegree, Q.coeff l = 0)
    (hbQ : (IsScalarTower.toAlgHom k B (FractionRing B)) (embB h) ^ N *
        (IsScalarTower.toAlgHom k B (FractionRing B)) b =
      Polynomial.eval₂ ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ Q)
    (hQ0 : Polynomial.eval₂
      ((algebraMap (FractionRing (MvPolynomial ι k))
          (Polynomial (FractionRing (MvPolynomial ι k)) ⧸
            Ideal.span ({P.map ((algebraMap (MvPolynomial ι k)
              (FractionRing (MvPolynomial ι k))).comp spec.toRingHom)} : Set _))).comp
        ((algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))).comp spec.toRingHom))
      (Ideal.Quotient.mk _ Polynomial.X) Q = 0) :
    (vθ * embB h) ^ (max N P.natDegree) * b ∈ Ideal.span ({z₁ - algebraMap k B a} : Set B) := by
  classical
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hιB_inj : Function.Injective ιB := IsFractionRing.injective B K
  let A₀ := MvPolynomial (Option ι) k
  let A' := MvPolynomial ι k
  let E' := FractionRing A'
  let specE : A₀ →+* E' := (algebraMap A' E').comp spec.toRingHom
  let Pa : Polynomial E' := P.map specE
  have hPa_monic : Pa.Monic := hP_monic.map specE
  let Ra := Polynomial E' ⧸ Ideal.span ({Pa} : Set (Polynomial E'))
  let tbar : Ra := Ideal.Quotient.mk (Ideal.span {Pa}) Polynomial.X
  let evalPolyRa (Q' : Polynomial A₀) : Ra :=
    Polynomial.eval₂ ((algebraMap E' Ra).comp specE) tbar Q'
  let d := P.natDegree
  let g : B := vθ * embB h
  have hspec_coeff : ∀ l : ℕ, spec (Q.coeff l) = 0 := by
    have hmap0 : Ideal.Quotient.mk (Ideal.span {Pa}) (Q.map specE) = 0 :=
      (quot_mk_map_eq_eval₂ specE (Ideal.span {Pa}) Q).trans hQ0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmap0
    have hQmap : Q.map specE = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hmap0 hne
      rw [hP_monic.natDegree_map] at hle
      have hlt : (Q.map specE).natDegree < d := by
        refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
        by_contra hge
        have hQn : Q.coeff Q.natDegree = 0 := hdeg Q.natDegree (Nat.le_of_not_lt hge)
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => hne (by simp [h0])) hQn
      omega
    intro l
    have hl : specE (Q.coeff l) = 0 := by simpa [Polynomial.coeff_map] using congrArg (·.coeff l) hQmap
    exact IsFractionRing.injective A' E' (by simpa [specE] using hl)
  have hza : embB (X none - C a) = z₁ - algebraMap k B a := by
    rw [map_sub, hembB_none, ← algebraMap_eq, AlgHom.commutes]
  have hdvd_c : ∀ l : ℕ, ∃ r : A₀, Q.coeff l = (X none - C a) * r :=
    fun l => hdvd_spec (Q.coeff l) (hspec_coeff l)
  choose rQ hrQ using hdvd_c
  have hv_pow : ιB vθ ^ d * Polynomial.eval₂ (ιB.comp embB).toRingHom θ Q =
      ιB (embB (X none - C a) * ∑ l ∈ Finset.range d,
        embB (rQ l) * uθ ^ l * vθ ^ (d - l)) := by
    have hsum : Polynomial.eval₂ (ιB.comp embB).toRingHom θ Q =
        ∑ l ∈ Finset.range d, ιB (embB (Q.coeff l)) * θ ^ l := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_subset (fun l hl => Finset.mem_range.mpr ?_)
        (fun l _ hl => by simp [Polynomial.notMem_support_iff.mp hl])
      by_contra hge
      exact (Polynomial.mem_support_iff.mp hl) (hdeg l (Nat.le_of_not_lt hge))
    rw [hsum, Finset.mul_sum, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hld : l < d := Finset.mem_range.mp hl
    have hv0K : ιB vθ ≠ 0 := fun h0 => hvθ0 (hιB_inj (h0.trans (map_zero ιB).symm))
    have hvd : ιB vθ ^ d = ιB vθ ^ (d - l) * ιB vθ ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hld.le]
    have hcl : ιB vθ ^ d * (ιB (embB (Q.coeff l)) * θ ^ l) =
        ιB vθ ^ (d - l) * ιB (embB (Q.coeff l)) * (θ ^ l * ιB vθ ^ l) := by
      rw [hvd]; ring
    have hθv : θ ^ l * ιB vθ ^ l = ιB uθ ^ l := by
      rw [← hθ_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero l hv0K)]
    rw [hcl, hθv, hrQ l]; simp only [map_mul, map_pow]; ring
  have hlhs : ιB (vθ ^ d * embB h ^ N * b) =
      ιB (vθ) ^ d * Polynomial.eval₂ (ιB.comp embB).toRingHom θ Q := by
    rw [← hbQ]; simp only [map_mul, map_pow]; ring
  have hB_eq : vθ ^ d * embB h ^ N * b =
      (z₁ - algebraMap k B a) * ∑ l ∈ Finset.range d, embB (rQ l) * uθ ^ l * vθ ^ (d - l) :=
    hιB_inj (by rw [hlhs, hv_pow, hza])
  let M := max N d
  have hgv : g ^ M * b =
      (vθ ^ (M - d) * embB h ^ (M - N)) * (vθ ^ d * embB h ^ N * b) := by
    have h1 : M - d + d = M := Nat.sub_add_cancel (le_max_right N d)
    have h2 : M - N + N = M := Nat.sub_add_cancel (le_max_left N d)
    simp only [g, mul_pow]
    calc vθ ^ M * embB h ^ M * b
        = (vθ ^ (M - d) * vθ ^ d) * (embB h ^ (M - N) * embB h ^ N) * b := by
            rw [← pow_add, h1, ← pow_add, h2]
      _ = _ := by ring
  rw [hgv, hB_eq, Ideal.mem_span_singleton]
  exact ⟨(vθ ^ (M - d) * embB h ^ (M - N)) *
    ∑ l ∈ Finset.range d, embB (rQ l) * uθ ^ l * vθ ^ (d - l), by ring⟩

lemma modByMonic_coeff_and_eval₂ {A₀ : Type*} {K : Type*} [CommRing A₀] [Nontrivial A₀] [CommRing K]
    (f : A₀ →+* K) (θ : K) {P : Polynomial A₀} (hP : P.Monic)
    (hP0 : Polynomial.eval₂ f θ P = 0) (Q₀ : Polynomial A₀) :
    (∀ l ≥ P.natDegree, (Q₀ %ₘ P).coeff l = 0) ∧
      Polynomial.eval₂ f θ (Q₀ %ₘ P) = Polynomial.eval₂ f θ Q₀ := by
  refine ⟨fun l hl => ?_, ?_⟩
  · by_cases h0 : Q₀ %ₘ P = 0
    · simp [h0]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hlt : (Q₀ %ₘ P).degree < P.degree := Polynomial.degree_modByMonic_lt Q₀ hP
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hP.ne_zero] at hlt
      exact lt_of_lt_of_le (Nat.cast_lt.mp hlt) hl
  · have hdiv := congrArg (Polynomial.eval₂ f θ) (Polynomial.modByMonic_add_div Q₀ P)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, zero_mul, add_zero] at hdiv
    exact hdiv

lemma exists_reduced_eval_hom {k : Type u} [Field k]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    {m : ℕ} (y : Fin m → B) (hBgen : Algebra.adjoin k (Set.range y) = ⊤)
    (z₁ : B) (a : k) {ι : Type*}
    (embB : MvPolynomial (Option ι) k →ₐ[k] B)
    (hembB_none : embB (X none) = z₁)
    (spec : MvPolynomial (Option ι) k →ₐ[k] MvPolynomial ι k)
    (hspec_none : spec (X none) = C a)
    (hdvd_spec : ∀ p : MvPolynomial (Option ι) k, spec p = 0 → ∃ q, p = (X none - C a) * q)
    (θ : FractionRing B) (P : Polynomial (MvPolynomial (Option ι) k))
    (hP_monic : P.Monic) (hd_pos : 0 < P.natDegree)
    (hP_eval : Polynomial.eval₂
      ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ P = 0)
    (huniq : ∀ R : Polynomial (MvPolynomial (Option ι) k),
      (∀ l ≥ P.natDegree, R.coeff l = 0) →
      Polynomial.eval₂
        ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ R = 0 →
      R = 0)
    (uθ vθ : B) (hvθ0 : vθ ≠ 0)
    (hθ_div : (IsScalarTower.toAlgHom k B (FractionRing B)) uθ /
      (IsScalarTower.toAlgHom k B (FractionRing B)) vθ = θ)
    (h : MvPolynomial (Option ι) k) (ha_h : spec h ≠ 0)
    (cv : MvPolynomial (Option ι) k) (hcv_dvd : cv ∣ h)
    (Qv : Polynomial (MvPolynomial (Option ι) k))
    (hQv : (IsScalarTower.toAlgHom k B (FractionRing B)) (embB cv) *
        ((IsScalarTower.toAlgHom k B (FractionRing B)) vθ)⁻¹ =
      Polynomial.eval₂
        ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ Qv)
    (cy : Fin m → MvPolynomial (Option ι) k) (hcy_dvd : ∀ j : Fin m, cy j ∣ h)
    (Qy : Fin m → Polynomial (MvPolynomial (Option ι) k))
    (hQy : ∀ j : Fin m,
      (IsScalarTower.toAlgHom k B (FractionRing B)) (embB (cy j)) *
        (IsScalarTower.toAlgHom k B (FractionRing B)) (y j) =
      Polynomial.eval₂
        ((IsScalarTower.toAlgHom k B (FractionRing B)).comp embB).toRingHom θ (Qy j))
    (specE : MvPolynomial (Option ι) k →+* FractionRing (MvPolynomial ι k))
    (hspecE_eq : specE = (algebraMap (MvPolynomial ι k)
      (FractionRing (MvPolynomial ι k))).comp spec.toRingHom) :
    ∃ evalRa : B →+* (Polynomial (FractionRing (MvPolynomial ι k)) ⧸
        Ideal.span ({P.map specE} : Set _)),
      evalRa (z₁ - algebraMap k B a) = 0 ∧
      (∀ b : B, evalRa b = 0 →
        ∃ N : ℕ, (vθ * embB h) ^ N * b ∈ Ideal.span ({z₁ - algebraMap k B a} : Set B)) := by
  classical
  let A₀ := MvPolynomial (Option ι) k
  let A' := MvPolynomial ι k
  let E' := FractionRing A'
  let Pa : Polynomial E' := P.map specE
  let Ra := Polynomial E' ⧸ Ideal.span ({Pa} : Set (Polynomial E'))
  let g : B := vθ * embB h
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hιB_inj : Function.Injective ιB := IsFractionRing.injective B K
  let d := P.natDegree
  have hspecE_dvd : ∀ c : A₀, c ∣ h → IsUnit (specE c) := fun c ⟨r, hr⟩ => by
    have hne : spec c ≠ 0 := fun h0 => ha_h (show spec h = 0 by rw [hr, map_mul, h0, zero_mul])
    exact isUnit_iff_ne_zero.mpr fun h0 =>
      hne ((IsFractionRing.injective A' E') (by rw [hspecE_eq] at h0; simpa using h0))
  have hspecE_h : IsUnit (specE h) := hspecE_dvd h (dvd_refl h)
  have hPa_monic : Pa.Monic := hP_monic.map specE
  -- Evaluate in Ra: define evalRa : B →+* Ra
  let embK : A₀ →+* K := (ιB.comp embB).toRingHom
  have hembK : ∀ p : A₀, embK p = ιB (embB p) := fun _ => rfl
  let mkRa : Polynomial E' →+* Ra := Ideal.Quotient.mk (Ideal.span {Pa})
  let toRa : A₀ →+* Ra := (mkRa.comp Polynomial.C).comp specE
  let tbar : Ra := mkRa Polynomial.X
  let evalPolyRa (Q : Polynomial A₀) : Ra := Polynomial.eval₂ toRa tbar Q
  have hevalRa_P : evalPolyRa P = 0 :=
    (quot_mk_map_eq_eval₂ specE (Ideal.span {Pa}) P).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  have hevalRa_C_mul : ∀ (c : A₀) (Q : Polynomial A₀),
      evalPolyRa (Polynomial.C c * Q) = mkRa (Polynomial.C (specE c)) * evalPolyRa Q :=
    fun c Q => by
      have h1 : Polynomial.eval₂ toRa tbar (Polynomial.C c * Q) = Polynomial.eval₂ toRa tbar (Polynomial.C c) * Polynomial.eval₂ toRa tbar Q := Polynomial.eval₂_mul toRa tbar
      have h2 : Polynomial.eval₂ toRa tbar (Polynomial.C c) = toRa c := Polynomial.eval₂_C toRa tbar
      exact h1.trans (congrArg (· * evalPolyRa Q) h2)
  have hevalRa_mod : ∀ Q₀ : Polynomial A₀, evalPolyRa (Q₀ %ₘ P) = evalPolyRa Q₀ :=
    fun Q₀ => (modByMonic_coeff_and_eval₂ toRa tbar hP_monic hevalRa_P Q₀).2
  let uh : Raˣ := (hspecE_h.map (mkRa.comp Polynomial.C)).unit
  have huh : (uh : Ra) = mkRa (Polynomial.C (specE h)) := IsUnit.unit_spec _
  have huh_pow : ∀ N : ℕ, (↑(uh ^ N) : Ra) = mkRa (Polynomial.C (specE (h ^ N))) := fun N => by
    rw [Units.val_pow_eq_pow_val, huh, ← map_pow, ← map_pow, ← map_pow]
  have hevalRa_eq : ∀ (N₁ N₂ : ℕ) (Q₁ Q₂ : Polynomial A₀),
      (∀ l ≥ d, Q₁.coeff l = 0) → (∀ l ≥ d, Q₂.coeff l = 0) →
      Polynomial.eval₂ embK θ (Polynomial.C (h ^ N₂) * Q₁) =
        Polynomial.eval₂ embK θ (Polynomial.C (h ^ N₁) * Q₂) →
      (↑(uh ^ N₁)⁻¹ : Ra) * evalPolyRa Q₁ = (↑(uh ^ N₂)⁻¹ : Ra) * evalPolyRa Q₂ := by
    intro N₁ N₂ Q₁ Q₂ h1 h2 heq
    have hdiff : Polynomial.C (h ^ N₂) * Q₁ - Polynomial.C (h ^ N₁) * Q₂ = 0 :=
      huniq _ (fun l hl => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          h1 l hl, h2 l hl, mul_zero, mul_zero, sub_zero])
        (by rw [Polynomial.eval₂_sub, heq, sub_self])
    have hq := congrArg evalPolyRa (sub_eq_zero.mp hdiff)
    rw [hevalRa_C_mul, hevalRa_C_mul, ← huh_pow, ← huh_pow] at hq
    calc (↑(uh ^ N₁)⁻¹ : Ra) * evalPolyRa Q₁
        = (↑(uh ^ N₁)⁻¹ : Ra) * (↑(uh ^ N₂)⁻¹ : Ra) * ((↑(uh ^ N₂) : Ra) * evalPolyRa Q₁) := by
            rw [mul_assoc (↑(uh ^ N₁)⁻¹ : Ra), ← mul_assoc (↑(uh ^ N₂)⁻¹ : Ra),
              Units.inv_mul, one_mul]
      _ = (↑(uh ^ N₁)⁻¹ : Ra) * (↑(uh ^ N₂)⁻¹ : Ra) * ((↑(uh ^ N₁) : Ra) * evalPolyRa Q₂) := by
            rw [hq]
      _ = (↑(uh ^ N₂)⁻¹ : Ra) * evalPolyRa Q₂ := by
            rw [mul_comm (↑(uh ^ N₁)⁻¹ : Ra), mul_assoc (↑(uh ^ N₂)⁻¹ : Ra),
              ← mul_assoc (↑(uh ^ N₁)⁻¹ : Ra), Units.inv_mul, one_mul]
  have hred : ∀ Q₀ : Polynomial A₀,
      (∀ l ≥ d, (Q₀ %ₘ P).coeff l = 0) ∧
        Polynomial.eval₂ embK θ (Q₀ %ₘ P) = Polynomial.eval₂ embK θ Q₀ :=
    modByMonic_coeff_and_eval₂ embK θ hP_monic hP_eval
  have expr_B : ∀ b : B, ∃ (N : ℕ) (Q : Polynomial A₀),
      (∀ l ≥ d, Q.coeff l = 0) ∧ ιB (embB h) ^ N * ιB b = Polynomial.eval₂ embK θ Q := by
    have hset : ∀ b ∈ Algebra.adjoin k (Set.range y), ∃ (N : ℕ) (Q : Polynomial A₀),
        (∀ l ≥ d, Q.coeff l = 0) ∧ ιB (embB h) ^ N * ιB b = Polynomial.eval₂ embK θ Q := by
      intro b hb
      refine Algebra.adjoin_induction
        (fun x hx => by
          rcases hx with ⟨j, rfl⟩
          obtain ⟨w, hw⟩ := hcy_dvd j
          refine ⟨1, (Polynomial.C w * Qy j) %ₘ P, (hred _).1, ?_⟩
          have h1 : ιB (embB h) ^ 1 * ιB (y j) = ιB (embB w) * (ιB (embB (cy j)) * ιB (y j)) := by
            rw [pow_one, hw, map_mul, map_mul]; ring
          rw [(hred _).2, Polynomial.eval₂_mul, Polynomial.eval₂_C, hembK, h1, hQy j])
        (fun c => by
          refine ⟨0, Polynomial.C (C c) %ₘ P, (hred _).1, ?_⟩
          rw [(hred _).2, pow_zero, one_mul, Polynomial.eval₂_C, hembK]
          exact congrArg ιB (embB.commutes c).symm)
        (fun b₁ b₂ _ _ ⟨N₁, Q₁, _, h₁⟩ ⟨N₂, Q₂, _, h₂⟩ => by
          refine ⟨N₁ + N₂, (Polynomial.C (h ^ N₂) * Q₁ + Polynomial.C (h ^ N₁) * Q₂) %ₘ P,
            (hred _).1, ?_⟩
          rw [(hred _).2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Polynomial.eval₂_C, hembK, hembK, map_pow, map_pow, map_pow,
            map_pow, ← h₁, ← h₂, map_add, mul_add, pow_add]; ring)
        (fun b₁ b₂ _ _ ⟨N₁, Q₁, _, h₁⟩ ⟨N₂, Q₂, _, h₂⟩ => by
          refine ⟨N₁ + N₂, (Q₁ * Q₂) %ₘ P, (hred _).1, ?_⟩
          rw [(hred _).2, Polynomial.eval₂_mul, ← h₁, ← h₂, map_mul, pow_add]; ring)
        hb
    exact fun b => hset b (hBgen.symm ▸ Algebra.mem_top)
  let φFun (b : B) : Ra :=
    let N := (expr_B b).choose
    let Q := (expr_B b).choose_spec.choose
    (↑(uh ^ N)⁻¹ : Ra) * evalPolyRa Q
  have hφ_spec : ∀ (b : B) (N : ℕ) (Q : Polynomial A₀),
      (∀ l ≥ d, Q.coeff l = 0) → ιB (embB h) ^ N * ιB b = Polynomial.eval₂ embK θ Q →
      φFun b = (↑(uh ^ N)⁻¹ : Ra) * evalPolyRa Q := fun b N Q hdeg hbQ => by
    have hs := (expr_B b).choose_spec.choose_spec
    refine hevalRa_eq _ N _ Q hs.1 hdeg ?_
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      hembK, hembK, map_pow, map_pow, map_pow, map_pow, ← hs.2, ← hbQ]; ring
  have hC_deg : ∀ c : A₀, ∀ l ≥ d, (Polynomial.C c).coeff l = 0 := fun c l hl => by
    rw [Polynomial.coeff_C, if_neg (by omega)]
  have hφ_C : ∀ c : A₀, φFun (embB c) = mkRa (Polynomial.C (specE c)) := fun c => by
    rw [hφ_spec (embB c) 0 (Polynomial.C c) (hC_deg c)
      (by rw [pow_zero, one_mul, Polynomial.eval₂_C, hembK])]
    change (↑(uh ^ 0)⁻¹ : Ra) * Polynomial.eval₂ toRa tbar (Polynomial.C c) = _
    rw [pow_zero, inv_one, Units.val_one, one_mul, Polynomial.eval₂_C]; rfl
  let φ : B →+* Ra :=
    { toFun := φFun
      map_zero' := by simpa using hφ_C 0
      map_one' := by simpa using hφ_C 1
      map_add' := fun b₁ b₂ => by
        obtain ⟨N₁, Q₁, hd₁, h₁⟩ := expr_B b₁
        obtain ⟨N₂, Q₂, hd₂, h₂⟩ := expr_B b₂
        let S : Polynomial A₀ := Polynomial.C (h ^ N₂) * Q₁ + Polynomial.C (h ^ N₁) * Q₂
        have hS : ∀ l ≥ d, S.coeff l = 0 := fun l hl => by
          simp only [S, Polynomial.coeff_add, Polynomial.coeff_C_mul, hd₁ l hl, hd₂ l hl,
            mul_zero, add_zero]
        rw [hφ_spec b₁ N₁ Q₁ hd₁ h₁, hφ_spec b₂ N₂ Q₂ hd₂ h₂,
          hφ_spec (b₁ + b₂) (N₁ + N₂) S hS (by
            rw [show S = Polynomial.C (h ^ N₂) * Q₁ + Polynomial.C (h ^ N₁) * Q₂ from rfl,
              Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
              Polynomial.eval₂_C, Polynomial.eval₂_C, hembK, hembK, map_pow, map_pow, map_pow,
              map_pow, ← h₁, ← h₂, map_add, mul_add, pow_add]; ring)]
        have hevS : evalPolyRa S =
            (↑(uh ^ N₂) : Ra) * evalPolyRa Q₁ + (↑(uh ^ N₁) : Ra) * evalPolyRa Q₂ := by
          change Polynomial.eval₂ toRa tbar S = _
          rw [Polynomial.eval₂_add]; exact congrArg₂ (· + ·) ((hevalRa_C_mul _ _).trans (by rw [← huh_pow])) ((hevalRa_C_mul _ _).trans (by rw [← huh_pow]))
        have hinv : (↑(uh ^ (N₁ + N₂))⁻¹ : Ra) = (↑(uh ^ N₁)⁻¹ : Ra) * (↑(uh ^ N₂)⁻¹ : Ra) := by
          rw [pow_add, mul_inv_rev, Units.val_mul]; ring
        rw [hevS, hinv, mul_add,
          mul_assoc (↑(uh ^ N₁)⁻¹ : Ra) (↑(uh ^ N₂)⁻¹ : Ra),
          ← mul_assoc (↑(uh ^ N₂)⁻¹ : Ra), Units.inv_mul, one_mul,
          mul_comm (↑(uh ^ N₁)⁻¹ : Ra) (↑(uh ^ N₂)⁻¹ : Ra),
          mul_assoc (↑(uh ^ N₂)⁻¹ : Ra) (↑(uh ^ N₁)⁻¹ : Ra),
          ← mul_assoc (↑(uh ^ N₁)⁻¹ : Ra), Units.inv_mul, one_mul]
      map_mul' := fun b₁ b₂ => by
        obtain ⟨N₁, Q₁, hd₁, h₁⟩ := expr_B b₁
        obtain ⟨N₂, Q₂, hd₂, h₂⟩ := expr_B b₂
        rw [hφ_spec b₁ N₁ Q₁ hd₁ h₁, hφ_spec b₂ N₂ Q₂ hd₂ h₂,
          hφ_spec (b₁ * b₂) (N₁ + N₂) ((Q₁ * Q₂) %ₘ P) (hred _).1 (by
            rw [(hred _).2, Polynomial.eval₂_mul, ← h₁, ← h₂, map_mul, pow_add]; ring),
          hevalRa_mod]
        have hevM : evalPolyRa (Q₁ * Q₂) = evalPolyRa Q₁ * evalPolyRa Q₂ :=
          Polynomial.eval₂_mul toRa tbar
        have hinv : (↑(uh ^ (N₁ + N₂))⁻¹ : Ra) = (↑(uh ^ N₁)⁻¹ : Ra) * (↑(uh ^ N₂)⁻¹ : Ra) := by
          rw [pow_add, mul_inv_rev, Units.val_mul]; ring
        rw [hevM, hinv]; ring }
  have hza_emb : embB (X none - C a) = z₁ - algebraMap k B a := by
    rw [map_sub, hembB_none, ← algebraMap_eq, AlgHom.commutes]
  have hφ_za : φ (z₁ - algebraMap k B a) = 0 := by
    change φFun (z₁ - algebraMap k B a) = 0
    rw [← hza_emb, hφ_C]
    have h0 : specE (X none - C a) = 0 := by
      have hca : spec (C a) = C a := by rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
      have hs : spec (X none - C a) = 0 := by rw [map_sub, hspec_none, hca, sub_self]
      rw [hspecE_eq, RingHom.comp_apply, show spec.toRingHom _ = spec _ from rfl, hs, map_zero]
    rw [h0, map_zero, map_zero]
  refine ⟨φ, hφ_za, fun b hb => ?_⟩
  let N := (expr_B b).choose
  let Q := (expr_B b).choose_spec.choose
  have hs := (expr_B b).choose_spec.choose_spec
  have hQ0 : evalPolyRa Q = 0 := by
    have h1 : (↑(uh ^ N)⁻¹ : Ra) * evalPolyRa Q = 0 := hb
    have h2 := congrArg ((↑(uh ^ N) : Ra) * ·) h1
    rw [← mul_assoc, Units.mul_inv, one_mul] at h2; exact h2.trans (by ring)
  exact ⟨max N d, mem_span_sub_of_evalPolyRa_zero z₁ a embB hembB_none θ P hP_monic huniq
    uθ vθ hvθ0 hθ_div h spec hdvd_spec b N Q hs.1 hs.2 (by subst hspecE_eq; exact hQ0)⟩

lemma adjoin_option_frac {k B : Type u} [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] {m : ℕ} (z₁ : B) (y : Fin m → B) (s : Finset (Fin m))
    (hs_ind : AlgebraicIndependent k
      (Option.elim · (algebraMap B (FractionRing B) z₁)
        (fun i : s => algebraMap B (FractionRing B) (y i.1)) : Option s → FractionRing B))
    (embB : MvPolynomial (Option s) k →ₐ[k] B)
    (hembB : embB = aeval (fun o : Option s => Option.elim o z₁ (fun i => y i.1)))
    (F : IntermediateField k (FractionRing B))
    (hF : F = IntermediateField.adjoin k
      (insert (algebraMap B (FractionRing B) z₁)
        ((fun j => algebraMap B (FractionRing B) (y j)) '' (s : Set (Fin m)))))
    (embF : MvPolynomial (Option s) k →ₐ[k] F)
    (hembF_val : ∀ p, (embF p : FractionRing B) = algebraMap B (FractionRing B) (embB p)) :
    Function.Injective embB ∧ Function.Injective embF ∧
      (∀ x : F, ∃ p q : MvPolynomial (Option s) k, q ≠ 0 ∧ x * embF q = embF p) := by
  classical
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  let v : Option s → K := fun o => Option.elim o (algebraMap B K z₁) (fun i : s => algebraMap B K (y i.1))
  have hembK : (ιB.comp embB) = aeval v := by
    subst hembB; refine algHom_ext fun o => ?_; cases o <;> simp [v, ιB]
  have hembB_inj : Function.Injective embB := fun a b hab => by
    rw [← sub_eq_zero]
    refine (algebraicIndependent_iff.mp hs_ind) (a - b) ?_
    change aeval v (a - b) = 0
    rw [← hembK, AlgHom.comp_apply, map_sub, hab, sub_self, map_zero]
  have hembF_inj : Function.Injective embF := fun a b hab =>
    hembB_inj (IsFractionRing.injective B K (by
      have h1 := hembF_val a; have h2 := hembF_val b
      rw [hab] at h1; exact h1.symm.trans h2))
  refine ⟨hembB_inj, hembF_inj, fun x => ?_⟩
  have hrange : Set.range v =
      insert (algebraMap B K z₁) ((fun j => algebraMap B K (y j)) '' (s : Set (Fin m))) := by
    ext t; constructor
    · rintro ⟨o, rfl⟩; cases o with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i.1, i.2, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨j, hj⟩, rfl⟩
  have hx : (x : K) ∈ IntermediateField.adjoin k (Set.range v) := by
    rw [hrange, ← hF]; exact x.2
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨num, hnum, den, hden, hdiv⟩ := hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hnum hden
  obtain ⟨p, hp⟩ := hnum
  obtain ⟨q, hq⟩ := hden
  have hp' : aeval v p = num := hp
  have hq' : aeval v q = den := hq
  by_cases hq0 : q = 0
  · subst hq0; rw [map_zero] at hq'
    have hx0 : x = 0 := Subtype.ext (by change (x : K) = 0; rw [hdiv, ← hq', div_zero])
    exact ⟨0, 1, one_ne_zero, by simp [hx0]⟩
  · have hden0 : den ≠ 0 := fun h0 => hq0 ((algebraicIndependent_iff.mp hs_ind) q (hq'.trans h0))
    refine ⟨p, q, hq0, Subtype.ext ?_⟩
    change (x : K) * (embF q : K) = (embF p : K)
    have hv : ∀ r, (embF r : K) = aeval v r := fun r =>
      (hembF_val r).trans (AlgHom.congr_fun hembK r)
    rw [hv, hv, hp', hq', hdiv, div_mul_cancel₀ _ hden0]

lemma exists_poly_clear_over_primitive {A₀ F K : Type u} [CommRing A₀] [IsDomain A₀]
    [Field F] [Field K] [Algebra F K]
    (embF : A₀ →+* F) (embK : A₀ →+* K)
    (hfn : (algebraMap F K).comp embF = embK)
    (hF_frac : ∀ x : F, ∃ p r : A₀, r ≠ 0 ∧ x * embF r = embF p)
    (θ : K) (hK_θ : IntermediateField.adjoin F ({θ} : Set K) = ⊤)
    (hθ_int : IsIntegral F θ) (x : K) :
    ∃ (c : A₀) (Q : Polynomial A₀), c ≠ 0 ∧
      embK c * x = Polynomial.eval₂ embK θ Q := by
  have hx : x ∈ Algebra.adjoin F ({θ} : Set K) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ_int.isAlgebraic]
    change x ∈ IntermediateField.adjoin F ({θ} : Set K)
    rw [hK_θ]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨c, Q, hc0, hQ⟩ := clear_poly_fraction embF hF_frac q
  refine ⟨c, Q, hc0, ?_⟩
  have h1 := congrArg (Polynomial.aeval θ) hQ
  rw [map_mul, Polynomial.aeval_C, ← RingHom.comp_apply (algebraMap F K) embF, hfn,
    Polynomial.aeval_def θ (Q.map embF), Polynomial.eval₂_map, hfn] at h1
  exact h1

lemma intermediateField_adjoin_top_of_algebra_adjoin_top {k B : Type u} [Field k]
    [CommRing B] [IsDomain B] [Algebra k B] {m : ℕ} (y : Fin m → B)
    (hBgen : Algebra.adjoin k (Set.range y) = ⊤) (z₁ : B) :
    IntermediateField.adjoin k
      (insert (algebraMap B (FractionRing B) z₁)
        (Set.range fun j => algebraMap B (FractionRing B) (y j))) = ⊤ := by
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  let L : IntermediateField k K :=
    IntermediateField.adjoin k (insert (algebraMap B K z₁) (Set.range fun j => algebraMap B K (y j)))
  have hB_mem : ∀ b : B, algebraMap B K b ∈ L := fun b => by
    have hb : b ∈ Algebra.adjoin k (Set.range y) := hBgen.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction
      (by rintro _ ⟨j, rfl⟩; exact IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩))
      (fun c => by
        rw [← IsScalarTower.algebraMap_apply k B K]
        exact L.algebraMap_mem c)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact L.add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact L.mul_mem h1 h2) hb
  rw [eq_top_iff]; intro x _
  obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  exact L.div_mem (hB_mem num) (hB_mem den)

lemma exists_scalar_generic_reduced {k : Type u} [Field k] [IsAlgClosed k]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra k B] [IsNoetherianRing B]
    {m : ℕ} (y : Fin m → B) (hBgen : Algebra.adjoin k (Set.range y) = ⊤)
    (z₁ : B) (hz₁ : algebraMap B (FractionRing B) z₁ ∉ badSubspace k (FractionRing B)) :
    ∃ a : k, z₁ - algebraMap k B a ≠ 0 ∧
      ∀ 𝔮 ∈ (Ideal.span ({z₁ - algebraMap k B a} : Set B)).minimalPrimes,
        ∀ x ∈ 𝔮, ∃ u : B, u ∉ 𝔮 ∧ u * x ∈ Ideal.span ({z₁ - algebraMap k B a} : Set B) := by
  classical
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hιB_inj : Function.Injective ιB := IsFractionRing.injective B K
  have hKgen : IntermediateField.adjoin k (insert (ιB z₁) (Set.range (ιB ∘ y))) = ⊤ :=
    intermediateField_adjoin_top_of_algebra_adjoin_top y hBgen z₁
  obtain ⟨s, hs_ind, hs_fin, hs_sep⟩ := macLane_separating_basis (ιB z₁) hz₁ (ιB ∘ y) hKgen
  -- Embed A₀ = MvPolynomial (Option s) k into B via none ↦ z₁, some i ↦ y i
  let A₀ := MvPolynomial (Option s) k
  let embB : A₀ →ₐ[k] B := aeval (fun o : Option s => Option.elim o z₁ (fun i => y i.1))
  have hembK : ιB.comp embB =
      aeval (fun o : Option s => Option.elim o (ιB z₁) (fun i => ιB (y i.1))) := by
    refine algHom_ext fun o => by cases o <;> simp [embB]
  have hembB_inj : Function.Injective embB := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact (algebraicIndependent_iff.mp hs_ind) p (by have h0 := AlgHom.congr_fun hembK p; rw [AlgHom.comp_apply, hp, map_zero] at h0; exact h0.symm)
  have hembK_inj : Function.Injective (ιB.comp embB) := hιB_inj.comp hembB_inj
  -- Identify F = IntermediateField.adjoin k (insert (ιB z₁) ((ιB ∘ y) '' s)) as fraction field of A₀
  let F := IntermediateField.adjoin k (insert (ιB z₁) ((ιB ∘ y) '' (s : Set (Fin m))))
  let embF : A₀ →ₐ[k] F :=
    aeval (fun o : Option s =>
      match o with
      | none => ⟨ιB z₁, IntermediateField.subset_adjoin k _ (Or.inl rfl)⟩
      | some i => ⟨ιB (y i.1), IntermediateField.subset_adjoin k _ (Or.inr ⟨i.1, i.2, rfl⟩)⟩)
  have hembF_val : ∀ p : A₀, (embF p : K) = ιB (embB p) := fun p => by
    have hcomp : F.val.comp embF = ιB.comp embB := by
      refine algHom_ext fun o => by cases o <;> simp [embF, embB]
    exact AlgHom.congr_fun hcomp p
  obtain ⟨hembB_inj, hembF_inj, hF_frac⟩ :=
    adjoin_option_frac z₁ y s hs_ind embB rfl F rfl embF hembF_val
  -- Primitive element θ₀ of K / F, scaled so θ ∈ B[v⁻¹] has monic minimal polynomial over A₀
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element F K
  obtain ⟨θ, P, hK_θ, hP_monic, hP_deg, hP_map, hP_sep⟩ :=
    exists_scaled_monic_minpoly embF.toRingHom hembF_inj hF_frac θ₀
      (Algebra.IsIntegral.isIntegral (R := F) θ₀) inferInstance hθ₀
  let d := P.natDegree
  have hd_pos : 0 < d := by change 0 < P.natDegree; rw [hP_deg]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) θ₀)
  -- Separability of minpoly F θ gives U₁ * P + U₂ * P.derivative = C hΔ with hΔ ∈ A₀ \ {0}
  have hP_sep : (P.map embF.toRingHom).Separable := by
    rw [hP_map]; exact Algebra.IsSeparable.isSeparable F θ
  obtain ⟨hΔ, V₁, V₂, hhΔ0, hbez⟩ := exists_bezout_over_domain embF.toRingHom hembF_inj hF_frac P hP_sep
  -- Write θ = ιB uθ / ιB vθ with vθ ∈ B \ {0}
  obtain ⟨uθ, vθ, hvθ_mem, hθ_div⟩ := IsFractionRing.div_surjective (A := B) θ
  have hvθ0 : vθ ≠ 0 := nonZeroDivisors.ne_zero hvθ_mem
  -- Express any x ∈ K as (eval θ Q) / embB c for Q ∈ Polynomial A₀, c ∈ A₀ \ {0}
  have expr_K : ∀ x : K, ∃ (c : A₀) (Q : Polynomial A₀), c ≠ 0 ∧
      ιB (embB c) * x = Polynomial.eval₂ (ιB.comp embB).toRingHom θ Q :=
    exists_poly_clear_over_primitive embF.toRingHom (ιB.comp embB).toRingHom
      (RingHom.ext hembF_val) hF_frac θ hK_θ
      ⟨P.map embF.toRingHom, hP_monic.map _, by rw [hP_map]; exact minpoly.aeval F θ⟩
  choose cy Qy hcy0 hQy using fun j : Fin m => expr_K (ιB (y j))
  obtain ⟨cv, Qv, hcv0, hQv⟩ := expr_K ((ιB vθ)⁻¹)
  let h : A₀ := hΔ * cv * ∏ j : Fin m, cy j
  have hh0 : h ≠ 0 := mul_ne_zero (mul_ne_zero hhΔ0 hcv0)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hcy0 j)
  let g : B := vθ * embB h
  have hg0 : g ≠ 0 := mul_ne_zero hvθ0 (fun h0 => hh0 (hembB_inj (h0.trans (map_zero embB).symm)))
  -- Specialization spec_a : A₀ →ₐ[k] MvPolynomial s k sending X none ↦ C a, X (some i) ↦ X i
  let A' := MvPolynomial s k
  let spec (a : k) : A₀ →ₐ[k] A' := aeval (Option.elim · (C a) X)
  -- Convert A₀ ≃ₐ[k] Polynomial A' so spec a p = (toPoly p).eval (C a)
  have hbad1 : {a : k | spec a h = 0}.Finite := finite_option_spec_zero hh0
  have hmin_fin : (Ideal.span ({g} : Set B)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing B _
  have hbad2 : {a : k | ∃ 𝔯 ∈ (Ideal.span ({g} : Set B)).minimalPrimes,
      z₁ - algebraMap k B a ∈ 𝔯}.Finite :=
    finite_scalars_mem_primes _ hmin_fin (fun _ h𝔯 => h𝔯.1.1.ne_top) z₁
  obtain ⟨a, ha⟩ := (hbad1.union hbad2).exists_notMem
  rw [Set.mem_union, not_or] at ha
  obtain ⟨ha_h, ha_min⟩ := ha
  have hz₁a_ne : z₁ - algebraMap k B a ≠ 0 := by
    intro h0
    apply not_mem_range_of_not_mem_badSubspace hz₁
    exact ⟨a, by rw [← map_eq_zero_iff ιB hιB_inj, map_sub, AlgHom.commutes] at h0; exact (sub_eq_zero.mp h0).symm⟩
  refine ⟨a, hz₁a_ne, ?_⟩
  -- Build the reduced quotient ring E'[T] ⧸ (P_a(T)) where E' = FractionRing A'
  let E' := FractionRing A'
  let specE : A₀ →+* E' := (algebraMap A' E').comp (spec a).toRingHom
  have hΔ_unit : IsUnit (specE hΔ) := by
    refine isUnit_iff_ne_zero.mpr fun h0 => ha_h ?_
    have hc0 : spec a hΔ = 0 := (IsFractionRing.injective A' E') (by rwa [map_zero])
    show spec a (hΔ * cv * ∏ j : Fin m, cy j) = 0
    rw [map_mul, map_mul, hc0, zero_mul, zero_mul]
  haveI hRa_red : IsReduced (Polynomial E' ⧸ Ideal.span ({P.map specE} : Set (Polynomial E'))) :=
    isReduced_quotient_of_separable (P.map specE)
      (isCoprime_map_of_bezout specE P V₁ V₂ hΔ hbez hΔ_unit)
  have huniq : ∀ R : Polynomial A₀, (∀ l ≥ d, R.coeff l = 0) →
      Polynomial.eval₂ (ιB.comp embB).toRingHom θ R = 0 → R = 0 := fun R hdeg hev =>
    poly_eq_zero_of_eval₂_minpoly embF.toRingHom hembF_inj (ιB.comp embB).toRingHom
      (RingHom.ext hembF_val) θ (by rw [← hP_map, hP_monic.natDegree_map])
      ⟨P.map embF.toRingHom, hP_monic.map _, by rw [hP_map]; exact minpoly.aeval F θ⟩ R hdeg hev
  have hdvd_spec : ∀ p : A₀, spec a p = 0 → ∃ q : A₀, p = (X none - C a) * q :=
    fun p hp => let ⟨q, hq⟩ := option_sub_C_dvd_of_spec_eq_zero a p hp; ⟨q, hq⟩
  have hP_eval : Polynomial.eval₂ (ιB.comp embB).toRingHom θ P = 0 := by
    rw [← (show (algebraMap F K).comp embF.toRingHom = (ιB.comp embB).toRingHom from
      RingHom.ext hembF_val), ← Polynomial.eval₂_map, hP_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hcv_dvd : cv ∣ h := ⟨hΔ * ∏ j : Fin m, cy j, by dsimp only [h]; ring⟩
  have hcy_dvd : ∀ j : Fin m, cy j ∣ h := fun j =>
    ⟨hΔ * cv * ∏ i ∈ Finset.univ.erase j, cy i, by
      have hp := (Finset.mul_prod_erase Finset.univ cy (Finset.mem_univ j)).symm
      dsimp only [h]; rw [hp]; ring⟩
  obtain ⟨evalRa, hevalRa_za, hevalRa_ker⟩ :=
    exists_reduced_eval_hom y hBgen z₁ a embB (aeval_X _ none) (spec a) (aeval_X _ none)
      hdvd_spec θ P hP_monic hd_pos hP_eval huniq
      uθ vθ hvθ0 hθ_div h ha_h cv hcv_dvd Qv hQv cy hcy_dvd Qy hQy specE rfl
  exact @exists_mul_mem_of_reduced_hom B
    (Polynomial E' ⧸ Ideal.span ({P.map specE} : Set (Polynomial E'))) _ _ _ _ hRa_red
    evalRa (z₁ - algebraMap k B a) (vθ * embB h) hg0
    hevalRa_za hevalRa_ker (fun 𝔯 h𝔯 hz => ha_min ⟨𝔯, h𝔯, hz⟩)

end GenericReduced

section ConeAndMain

lemma isHomogeneous_rename {k : Type u} [CommRing k] {σ τ : Type*}
    (g : σ → τ) {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) :
    (rename g f).IsHomogeneous m := by
  classical
  rw [as_sum f, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [rename_monomial]
  have hem : e.degree = m := isHomogeneous_degree hf (mem_support_iff.mp he)
  intro d hd
  rw [coeff_monomial] at hd
  split_ifs at hd with hde
  · subst hde
    change (Finsupp.weight 1) (e.mapDomain g) = m
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => by simp)]
    change (e.sum fun _ c => c • (1 : ℕ)) = m
    simp only [smul_eq_mul, mul_one]; exact hem
  · exact (hd rfl).elim

lemma isHomogeneous_zero_exists_C {k : Type u} [CommRing k] {σ : Type*}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous 0) : ∃ c : k, f = C c := by
  classical
  refine ⟨coeff 0 f, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have h0 : d.degree = 0 := isHomogeneous_degree hf hne
    apply hd; ext i
    by_cases hi : i ∈ d.support
    · exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h0 i hi
    · exact Finsupp.notMem_support_iff.mp hi

lemma isHomogeneous_C_mul {k : Type u} [CommRing k] {σ : Type*} (c : k)
    {f : MvPolynomial σ k} {m : ℕ} (hf : f.IsHomogeneous m) :
    (C c * f).IsHomogeneous m := by
  have h := (isHomogeneous_C σ c).mul hf
  rwa [zero_add] at h

lemma isHomogeneous_pow_one {k : Type u} [CommRing k] {σ : Type*}
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous 1) (m : ℕ) :
    (f ^ m).IsHomogeneous m := by
  have h := hf.pow m
  rwa [one_mul] at h

lemma monomial_add_one {k : Type u} [CommRing k] {σ : Type*} (d₁ d₂ : σ →₀ ℕ) :
    (monomial (d₁ + d₂) 1 : MvPolynomial σ k) = monomial d₁ 1 * monomial d₂ 1 := by
  rw [monomial_mul, one_mul]

lemma homogeneousComponent_rename {k : Type u} [CommRing k] {σ τ : Type*}
    (g : σ → τ) (m : ℕ) (f : MvPolynomial σ k) :
    homogeneousComponent m (rename g f) = rename g (homogeneousComponent m f) := by
  have hsum := (sum_homogeneousComponent f).symm
  have hne0 : ∀ l : ℕ, l ≠ m → homogeneousComponent m (rename g (homogeneousComponent l f)) = 0 :=
    fun l hlm => by
      ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
      · by_contra hne
        have := isHomogeneous_degree (isHomogeneous_rename g
          (homogeneousComponent_isHomogeneous l f)) hne
        omega
      · rfl
  conv_lhs => rw [hsum, map_sum, map_sum]
  by_cases hm : m < f.totalDegree + 1
  · rw [Finset.sum_eq_single m]
    · exact homogeneousComponent_of_isHomogeneous (isHomogeneous_rename g
        (homogeneousComponent_isHomogeneous m f))
    · exact fun l _ hlm => hne0 l hlm
    · exact fun h => (h (Finset.mem_range.mpr hm)).elim
  · have h0 : homogeneousComponent m f = 0 := by
      ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
      · by_contra hne
        have : x.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne); omega
      · rfl
    rw [h0, map_zero]
    exact Finset.sum_eq_zero fun l hl => hne0 l (by rw [Finset.mem_range] at hl; omega)

lemma quotient_map_isPrime_and_comap {R : Type u} [CommRing R]
    (J P : Ideal R) (hP : P.IsPrime) (hJP : J ≤ P) :
    (Ideal.map (Ideal.Quotient.mk J) P).IsPrime ∧
      (Ideal.map (Ideal.Quotient.mk J) P).comap (Ideal.Quotient.mk J) = P := by
  have hco : (Ideal.map (Ideal.Quotient.mk J) P).comap (Ideal.Quotient.mk J) = P := by
    ext f; simp only [Ideal.mem_comap]
    refine ⟨fun hf => ?_, Ideal.mem_map_of_mem (Ideal.Quotient.mk J)⟩
    rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective] at hf
    obtain ⟨g, hg, hgf⟩ := hf
    simpa using P.add_mem hg (hJP (Ideal.Quotient.eq.mp hgf.symm))
  refine ⟨⟨fun ht => hP.ne_top (by rw [← hco, ht]; rfl), fun {x y} hxy => ?_⟩, hco⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact (hP.mem_or_mem (by rw [← hco, Ideal.mem_comap, map_mul]; exact hxy)).imp
    (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)

lemma not_height_le_one_of_lt_lt {R : Type u} [CommRing R]
    {p₀ p₁ p₂ : Ideal R} (h0 : p₀.IsPrime) (h1 : p₁.IsPrime) (h2 : p₂.IsPrime)
    (hlt01 : p₀ < p₁) (hlt12 : p₁ < p₂) (hht : p₂.height ≤ 1) : False := by
  let x₀ : PrimeSpectrum R := ⟨p₀, h0⟩
  let x₁ : PrimeSpectrum R := ⟨p₁, h1⟩
  let x₂ : PrimeSpectrum R := ⟨p₂, h2⟩
  let ch : LTSeries (PrimeSpectrum R) :=
    { length := 2
      toFun := fun i => if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else x₂
      step := fun i => by
        rcases i with ⟨_ | i, hi⟩
        · exact hlt01
        · have hi0 : i = 0 := by omega
          subst hi0; exact hlt12 }
  have hlast : ch.last ≤ x₂ := le_rfl
  have h2le : (2 : ℕ∞) ≤ Order.height x₂ :=
    Order.length_le_height hlast
  have h2ht : (2 : ℕ∞) ≤ p₂.height := by
    unfold Ideal.height
    refine le_iInf fun q => le_iInf fun hq => h2le.trans
      (Order.height_mono (show x₂ ≤ ⟨q, hq.1.1⟩ from hq.1.2))
  have h21 : (2 : ℕ∞) ≤ 1 := h2ht.trans hht
  norm_num at h21

lemma eval_poly_eq_zero_of_infinite {k : Type u} [Field k] [Infinite k]
    {p : Polynomial k} (h : ∀ t : k, p.eval t = 0) : p = 0 := by
  classical
  by_contra hp
  have hfin : {t : k | p.eval t = 0}.Finite :=
    (p.roots.toFinset.finite_toSet).subset fun t ht =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr ht)
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ.diff hfin).nonempty
  exact ht (h t)

lemma poly_rat_eq_of_eventually {P Q : Polynomial ℚ} {M : ℕ}
    (h : ∀ m : ℕ, M ≤ m → P.eval (m : ℚ) = Q.eval (m : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hset : (Set.Ici M).Infinite := Set.Ici_infinite M
  have hinj : Set.InjOn (fun m : ℕ => (m : ℚ)) (Set.Ici M) :=
    fun _ _ _ _ heq => Nat.cast_injective heq
  have hsub_roots : (fun m : ℕ => (m : ℚ)) '' Set.Ici M ⊆
      ((P - Q).roots.toFinset : Set ℚ) := by
    rintro _ ⟨m, hm, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
      Polynomial.IsRoot, Polynomial.eval_sub, h m hm, sub_self]
  exact (hset.image hinj) ((Finset.finite_toSet _).subset hsub_roots)

/-- No variety of degree `d > 1` has homogeneous quotient pieces spanned by `1` element, or
isomorphic to binary forms of degree `m`. -/
lemma not_deg_gt_one_of_finrank_eq_one {k : Type u} [Field k] {n r d : ℕ}
    (hd : 1 < d) {Y : Set (ProjSpace k n)} (hdeg : HasProjDegree Y r d)
    (hfr : ∀ m : ℕ, Module.finrank k (homogQuotPiece (homogIdeal Y) m) = 1) : False := by
  obtain ⟨P_Y, _, hlead, M, hM⟩ := hdeg
  have hP : P_Y = 1 := poly_rat_eq_of_eventually (M := M) fun m hm => by
    rw [← hM m hm, hfr m]; simp
  subst hP
  rcases r with _ | r'
  · have h1 : (1 : ℚ) = (d : ℚ) := by simpa using hlead
    have h1' : 1 = d := by exact_mod_cast h1
    omega
  · have h0 : (0 : ℚ) = (d : ℚ) := by simpa [Polynomial.coeff_one] using hlead
    have h0' : 0 = d := by exact_mod_cast h0
    omega

lemma not_deg_gt_one_of_finrank_eq_succ {k : Type u} [Field k] {n r d : ℕ}
    (hd : 1 < d) {Y : Set (ProjSpace k n)} (hdeg : HasProjDegree Y r d)
    (hfr : ∀ m : ℕ, Module.finrank k (homogQuotPiece (homogIdeal Y) m) = m + 1) : False := by
  obtain ⟨P_Y, _, hlead, M, hM⟩ := hdeg
  have hP : P_Y = Polynomial.X + 1 := poly_rat_eq_of_eventually (M := M) fun m hm => by
    rw [← hM m hm, hfr m]; simp
  subst hP
  rcases r with _ | _ | r'
  · have h1 : (1 : ℚ) = (d : ℚ) := by simpa using hlead
    have h1' : 1 = d := by exact_mod_cast h1
    omega
  · have h1 : (1 : ℚ) = (d : ℚ) := by
      simpa [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one] using hlead
    have h1' : 1 = d := by exact_mod_cast h1
    omega
  · have hc : (Polynomial.X + 1 : Polynomial ℚ).coeff (r' + 2) = 0 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]; simp
    rw [hc, zero_mul] at hlead
    have h0' : 0 = d := by exact_mod_cast hlead
    omega

/-- If `I` is a proper homogeneous prime ideal of `HomogRing k n` such that every coordinate
`X i` lies in the `k`-span of two elements `u, v` modulo `I` (with `u, v` homogeneous of degree
`1`), then `Y` cannot have `HasProjDegree Y r d` with `d > 1`. -/
lemma binary_homog_eq_of_aeval {k : Type u} [CommRing k] {δ : ℕ}
    {h : MvPolynomial (Fin 2) k} (hh : h.IsHomogeneous δ)
    (hev : aeval ![Polynomial.X, (1 : Polynomial k)] h = 0) : h = 0 := by
  classical
  ext e
  rw [coeff_zero]
  by_cases he : e 0 + e 1 = δ
  · have hc : (aeval ![Polynomial.X, (1 : Polynomial k)] h).coeff (e 0) = coeff e h := by
      conv_lhs => rw [h.as_sum]
      simp only [map_sum, Polynomial.finset_sum_coeff]
      have hterm : ∀ d : Fin 2 →₀ ℕ, aeval ![Polynomial.X, (1 : Polynomial k)]
          (monomial d (coeff d h)) = Polynomial.monomial (d 0) (coeff d h) := fun d => by
        rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod, map_prod]
        let φ₀ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 1]
        change Polynomial.C (coeff d h) * ∏ x ∈ d.support, φ₀ (X x ^ d x) = _
        simp only [map_pow]
        have hp : (∏ x ∈ d.support, φ₀ (X x) ^ d x) = ∏ x : Fin 2, φ₀ (X x) ^ d x :=
          Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by
            simp [Finsupp.notMem_support_iff.mp hx]
        rw [hp, Fin.prod_univ_two]; simp [φ₀, Polynomial.C_mul_X_pow_eq_monomial]
      simp only [hterm, Polynomial.coeff_monomial]
      by_cases hes : e ∈ h.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro d hd hde
          rw [if_neg]; intro hd0; apply hde
          have hdd : d.degree = δ := isHomogeneous_degree hh (mem_support_iff.mp hd)
          change (d.sum fun _ c => c) = δ at hdd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdd
          ext j; fin_cases j <;> simp <;> omega
        · exact fun hn => (hn hes).elim
      · rw [Finset.sum_eq_zero fun d hd => if_neg fun hd0 => hes ?_,
          notMem_support_iff.mp hes]
        have hdd : d.degree = δ := isHomogeneous_degree hh (mem_support_iff.mp hd)
        change (d.sum fun _ c => c) = δ at hdd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdd
        have hde : d = e := by ext j; fin_cases j <;> simp <;> omega
        exact hde ▸ hd
    rw [← hc, hev, Polynomial.coeff_zero]
  · by_contra hc
    have hed : e.degree = δ := isHomogeneous_degree hh hc
    change (e.sum fun _ c => c) = δ at hed
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hed
    exact he hed

lemma binary_homog_exists_linear_mem {k : Type u} [Field k] [IsAlgClosed k]
    {K : Ideal (MvPolynomial (Fin 2) k)} (hKp : K.IsPrime)
    {g : MvPolynomial (Fin 2) k} {δ : ℕ} (hgm : g.IsHomogeneous δ) (hg0 : g ≠ 0) (hgK : g ∈ K) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ C a * X 0 + C b * X 1 ∈ K := by
  classical
  let φ : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 1]
  let p : Polynomial k := φ g
  have hp0 : p ≠ 0 := fun h0 => hg0 (binary_homog_eq_of_aeval hgm h0)
  have hdeg_le : p.natDegree ≤ δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    change (φ g).coeff N = 0
    rw [g.as_sum, map_sum, Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdd : d.degree = δ := isHomogeneous_degree hgm (mem_support_iff.mp hd)
    change (d.sum fun _ c => c) = δ at hdd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdd
    have hterm : φ (monomial d (coeff d g)) = Polynomial.monomial (d 0) (coeff d g) := by
      rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Finsupp.prod, map_prod]
      simp only [map_pow]
      have hp1 : (∏ x ∈ d.support, φ (X x) ^ d x) = ∏ x : Fin 2, φ (X x) ^ d x :=
        Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by
          simp [Finsupp.notMem_support_iff.mp hx]
      rw [hp1, Fin.prod_univ_two]; simp [φ, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hterm, Polynomial.coeff_monomial, if_neg (by omega)]
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod_hom : ∀ s : Multiset k,
      ((s.map fun r : k => (X 0 - C r * X 1 : MvPolynomial (Fin 2) k)).prod).IsHomogeneous s.card := by
    intro s; refine Multiset.induction_on s (by simpa using isHomogeneous_one (Fin 2) k) ?_
    intro r t ih
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    have hlin : (X 0 - C r * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 1 := by
      simpa [sub_eq_add_neg, neg_mul] using
        (isHomogeneous_X k (0 : Fin 2)).add ((isHomogeneous_C (Fin 2) (-r)).mul (isHomogeneous_X k 1))
    exact hlin.mul ih
  let q : MvPolynomial (Fin 2) k :=
    C p.leadingCoeff * X 1 ^ (δ - p.natDegree) *
      (p.roots.map fun r : k => X 0 - C r * X 1).prod
  have hq_hom : q.IsHomogeneous δ := by
    have h1 : (C p.leadingCoeff * X 1 ^ (δ - p.natDegree) :
        MvPolynomial (Fin 2) k).IsHomogeneous (δ - p.natDegree) := by
      simpa using (isHomogeneous_C (Fin 2) p.leadingCoeff).mul
        ((isHomogeneous_X k (1 : Fin 2)).pow (δ - p.natDegree))
    have h2 : ((p.roots.map fun r : k => (X 0 - C r * X 1 :
        MvPolynomial (Fin 2) k)).prod).IsHomogeneous p.natDegree := hcard ▸ hprod_hom p.roots
    simpa [show δ - p.natDegree + p.natDegree = δ by omega] using h1.mul h2
  have hφq : φ q = p := by
    have hpr : ∀ s : Multiset k,
        φ ((s.map fun r : k => (X 0 - C r * X 1 : MvPolynomial (Fin 2) k)).prod) =
          (s.map fun r : k => Polynomial.X - Polynomial.C r).prod := fun s => by
      refine Multiset.induction_on s (by simp) fun r t ih => ?_
      simp [φ, ih, Polynomial.algebraMap_eq]
    simp only [q, map_mul, map_pow, hpr]
    have h1 : φ (C p.leadingCoeff) = Polynomial.C p.leadingCoeff := by
      simp [φ, Polynomial.algebraMap_eq]
    have h2 : φ (X 1) = 1 := by simp [φ]
    rw [h1, h2, one_pow, mul_one]
    exact (IsAlgClosed.splits p).eq_prod_roots.symm
  have hgq : g = q := sub_eq_zero.mp (binary_homog_eq_of_aeval (hgm.sub hq_hom)
    (by rw [map_sub, hφq]; exact sub_self p))
  rw [hgq] at hgK
  rcases hKp.mul_mem_iff_mem_or_mem.mp hgK with hcx | hroots
  · rcases hKp.mul_mem_iff_mem_or_mem.mp hcx with hc | hx1
    · exfalso; exact hKp.ne_top (Ideal.eq_top_of_isUnit_mem K hc
        ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)).map C))
    · exact ⟨0, 1, Or.inr one_ne_zero, by simpa using hKp.mem_of_pow_mem _ hx1⟩
  · have hmem : ∀ s : Multiset k,
        (s.map fun r : k => (X 0 - C r * X 1 : MvPolynomial (Fin 2) k)).prod ∈ K →
        ∃ r ∈ s, X 0 - C r * X 1 ∈ K := fun s => by
      refine Multiset.induction_on s
        (fun h => (hKp.ne_top (Ideal.eq_top_of_isUnit_mem K (by simpa using h) isUnit_one)).elim) ?_
      intro r t ih h
      rw [Multiset.map_cons, Multiset.prod_cons] at h
      rcases hKp.mul_mem_iff_mem_or_mem.mp h with hr | ht
      · exact ⟨r, Multiset.mem_cons_self r t, hr⟩
      · obtain ⟨r', hr', hK'⟩ := ih ht
        exact ⟨r', Multiset.mem_cons_of_mem hr', hK'⟩
    obtain ⟨r, _, hrK⟩ := hmem p.roots hroots
    exact ⟨1, -r, Or.inl one_ne_zero, by simpa [sub_eq_add_neg, neg_mul] using hrK⟩

lemma not_deg_gt_one_of_two_generators {k : Type u} [Field k] [IsAlgClosed k]
    {n r d : ℕ} (hd : 1 < d) {Y : Set (ProjSpace k n)}
    (hI_hom : IsHomogIdeal (homogIdeal Y)) (hI_prime : (homogIdeal Y).IsPrime)
    (hdeg : HasProjDegree Y r d)
    (u v : HomogRing k n) (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1)
    (hspan : ∀ i : Fin (n + 1), ∃ a b : k, X i - (C a * u + C b * v) ∈ homogIdeal Y) :
    False := by
  classical
  let I := homogIdeal Y
  let mkI := Ideal.Quotient.mkₐ k I
  -- Map binary forms k[T₀, T₁] → HomogRing k n sending T₀ ↦ u, T₁ ↦ v
  let ψ : MvPolynomial (Fin 2) k →ₐ[k] HomogRing k n := aeval ![u, v]
  have hψ_hom : ∀ (f : MvPolynomial (Fin 2) k) (m : ℕ),
      f.IsHomogeneous m → (ψ f).IsHomogeneous m := by
    intro f m hfm
    have hfeq : f = ∑ e ∈ f.support, C (coeff e f) * ∏ j ∈ e.support, X j ^ e j := by
      conv_lhs => rw [as_sum f]
      exact Finset.sum_congr rfl fun e _ => by rw [monomial_eq, Finsupp.prod]
    rw [hfeq, map_sum]
    refine IsHomogeneous.sum _ _ _ fun e he => ?_
    simp only [map_mul, map_prod, map_pow]
    have hψC : ψ (C (coeff e f)) = C (coeff e f) := by simp [ψ]
    rw [hψC]
    have hem : ∑ j ∈ e.support, e j = m := isHomogeneous_degree hfm (mem_support_iff.mp he)
    have hlin : ∀ j : Fin 2, (ψ (X j)).IsHomogeneous 1 := fun j => by
      fin_cases j <;> simpa [ψ]
    have hprod : (∏ j ∈ e.support, ψ (X j) ^ e j).IsHomogeneous (∑ j ∈ e.support, e j) := by
      induction e.support using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin (n + 1)) k
      | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.sum_insert hjs]
          exact ((by simpa using (hlin j).pow (e j) : (ψ (X j) ^ e j).IsHomogeneous (e j))).mul ih
    rw [hem] at hprod
    simpa using (isHomogeneous_C (Fin (n + 1)) (coeff e f)).mul hprod
  -- Every degree-m homogeneous element of HomogRing k n is congruent mod I to ∑_{l=0}^m c_l u^l v^{m-l}
  have hsurj_m : ∀ (m : ℕ) (f : HomogRing k n), f.IsHomogeneous m →
      ∃ g : MvPolynomial (Fin 2) k, g.IsHomogeneous m ∧ mkI (ψ g) = mkI f := by
    have hmon : ∀ (e : Fin (n + 1) →₀ ℕ),
        ∃ g : MvPolynomial (Fin 2) k, g.IsHomogeneous (∑ i ∈ e.support, e i) ∧
          mkI (ψ g) = mkI (monomial e 1) := by
      intro e
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
      induction e.support using Finset.induction_on with
      | empty => exact ⟨1, isHomogeneous_one _ _, by simp⟩
      | @insert i s his ih =>
          obtain ⟨gs, hgs, hgs_eq⟩ := ih
          obtain ⟨a, b, hab⟩ := hspan i
          have hψab : ψ (C a * X 0 + C b * X 1) = C a * u + C b * v := by
            simp [ψ]
          have hxi : mkI (X i) = mkI (ψ (C a * X 0 + C b * X 1)) := by
            rw [hψab]
            exact Ideal.Quotient.eq.mpr hab
          have hlin : (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 1 := by
            have h0 : (C a * X 0 : MvPolynomial (Fin 2) k).IsHomogeneous (0 + 1) :=
              (isHomogeneous_C _ a).mul (isHomogeneous_X _ 0)
            have h1 : (C b * X 1 : MvPolynomial (Fin 2) k).IsHomogeneous (0 + 1) :=
              (isHomogeneous_C _ b).mul (isHomogeneous_X _ 1)
            rw [zero_add] at h0 h1
            exact h0.add h1
          refine ⟨(C a * X 0 + C b * X 1) ^ e i * gs, ?_, ?_⟩
          · rw [Finset.sum_insert his]
            exact (isHomogeneous_pow_one hlin (e i)).mul hgs
          · rw [Finset.prod_insert his, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hxi, hgs_eq]
    intro m f hfm
    have hfeq : f = ∑ e ∈ f.support, C (coeff e f) * monomial e 1 := by
      conv_lhs => rw [as_sum f]
      exact Finset.sum_congr rfl fun e _ => by rw [C_mul_monomial, mul_one]
    choose gm hgm hgm_eq using hmon
    refine ⟨∑ e ∈ f.support, C (coeff e f) * gm e, ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun e he => ?_
      have hem : ∑ i ∈ e.support, e i = m := by
        exact isHomogeneous_degree hfm (mem_support_iff.mp he)
      exact isHomogeneous_C_mul (coeff e f) (hem ▸ hgm e)
    · conv_rhs => rw [hfeq]
      simp only [map_sum, map_mul, hgm_eq]; refine Finset.sum_congr rfl fun e _ => by congr 1; simp [ψ]
  -- Homogeneous prime ideal K = ker (mkI ∘ ψ) in k[T₀, T₁]
  let K : Ideal (MvPolynomial (Fin 2) k) := RingHom.ker (mkI.comp ψ).toRingHom
  have hK_prime : K.IsPrime :=
    RingHom.ker_isPrime (mkI.comp ψ).toRingHom
  by_cases hK_bot : K = ⊥
  · -- finrank (homogQuotPiece I m) = m + 1 for all m!
    refine not_deg_gt_one_of_finrank_eq_succ hd hdeg fun m => ?_
    let b : Fin (m + 1) → homogQuotPiece I m := fun l =>
      ⟨mkI (u ^ l.1 * v ^ (m - l.1)), u ^ l.1 * v ^ (m - l.1), by
        have h1 : (u ^ l.1).IsHomogeneous l.1 := by simpa using hu.pow l.1
        have h2 : (v ^ (m - l.1)).IsHomogeneous (m - l.1) := by simpa using hv.pow (m - l.1)
        have h3 := h1.mul h2
        rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp l.2)] at h3, rfl⟩
    have hli : LinearIndependent k b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg Subtype.val hc
      let g : MvPolynomial (Fin 2) k :=
        ∑ l : Fin (m + 1), C (c l) * (X 0 ^ l.1 * X 1 ^ (m - l.1))
      have hgK : g ∈ K := by
        change mkI (ψ g) = 0
        have h0v : ((∑ l : Fin (m + 1), c l • b l : homogQuotPiece I m) : HomogRing k n ⧸ I) = 0 := by rw [h0]; rfl
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, b] at h0v
        rw [← h0v]
        rw [show g = ∑ l : Fin (m + 1), C (c l) * (X 0 ^ l.1 * X 1 ^ (m - l.1)) from rfl,
          map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : mkI (C (c l)) = algebraMap k (HomogRing k n ⧸ I) (c l) := rfl
        have h2 : ψ (X 0 ^ l.1 * X 1 ^ (m - l.1)) = u ^ l.1 * v ^ (m - l.1) := by
          simp [ψ, map_mul, map_pow]
        rw [map_mul, map_mul, show ψ (C (c l)) = C (c l) by simp [ψ, algebraMap_eq],
          h1, h2, ← Algebra.smul_def]
      rw [hK_bot, Ideal.mem_bot] at hgK
      intro l
      let el : Fin 2 →₀ ℕ := Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)
      have hcl : coeff el g = 0 := by simp [hgK]
      simp only [g, coeff_sum, coeff_C_mul] at hcl
      have hmon : ∀ l' : Fin (m + 1),
          (X 0 ^ l'.1 * X 1 ^ (m - l'.1) : MvPolynomial (Fin 2) k) =
            monomial (Finsupp.single 0 l'.1 + Finsupp.single 1 (m - l'.1)) 1 := by
        intro l'
        rw [monomial_add_one, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
      simp only [hmon, coeff_monomial] at hcl
      rw [Finset.sum_eq_single l] at hcl
      · simpa [el] using hcl
      · intro l' _ hl'
        have hne : Finsupp.single 0 l'.1 + Finsupp.single 1 (m - l'.1) ≠ el := fun heq =>
          hl' (Fin.ext (by have := DFunLike.congr_fun heq 0; simpa [el] using this))
        rw [if_neg hne, mul_zero]
      · exact fun h => (h (Finset.mem_univ l)).elim
    have hsp : Submodule.span k (Set.range b) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨f, hfm, hfz⟩ : ∃ f ∈ homogGrading k n m, mkI f = z.1 := z.2
      have hzeq : z = ⟨mkI f, f, hfm, rfl⟩ := Subtype.ext hfz.symm
      rw [hzeq]
      obtain ⟨g, hgm, hgeq⟩ := hsurj_m m f hfm
      have hge : g = ∑ l : Fin (m + 1),
          C (coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g) *
            (X 0 ^ l.1 * X 1 ^ (m - l.1)) := by
        ext e
        simp only [coeff_sum, coeff_C_mul]
        have hmon : ∀ l' : Fin (m + 1),
            (X 0 ^ l'.1 * X 1 ^ (m - l'.1) : MvPolynomial (Fin 2) k) =
              monomial (Finsupp.single 0 l'.1 + Finsupp.single 1 (m - l'.1)) 1 := fun l' => by
          rw [monomial_add_one, ← X_pow_eq_monomial, ← X_pow_eq_monomial]
        simp only [hmon, coeff_monomial, mul_ite, mul_one, mul_zero]
        by_cases he : e 0 + e 1 = m
        · have hl : e 0 < m + 1 := by omega
          have hee : Finsupp.single 0 (e 0) + Finsupp.single 1 (m - e 0) = e := by
            ext j; fin_cases j <;> simp <;> omega
          rw [Finset.sum_eq_single ⟨e 0, hl⟩]
          · dsimp only; rw [hee, if_pos rfl]
          · intro l' _ hl'
            rw [if_neg]; intro h2
            exact hl' (Fin.ext (by have := DFunLike.congr_fun (h2.trans hee.symm) 0; simpa using this))
          · simp
        · rw [Finset.sum_eq_zero fun l' _ => if_neg fun h2 => he (by
            have h0 := DFunLike.congr_fun h2 0; have h1 := DFunLike.congr_fun h2 1
            simp at h0 h1; have := l'.2; omega)]
          by_contra hne0
          have h1 : e.degree = m := isHomogeneous_degree hgm hne0
          change (e.sum fun _ c => c) = _ at *; rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
          exact he h1
      have hfelem : mkI f = ((∑ l : Fin (m + 1),
            coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g • b l : homogQuotPiece I m) :
            HomogRing k n ⧸ I) := by
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, b, Algebra.smul_def]
        rw [← hgeq]
        conv_lhs => rw [hge]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : ψ (C (coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g)) =
            C (coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g) := by
          simp [ψ, algebraMap_eq]
        have h2 : ψ (X 0 ^ l.1 * X 1 ^ (m - l.1)) = u ^ l.1 * v ^ (m - l.1) := by
          simp [ψ, map_mul, map_pow]
        rw [map_mul, map_mul, h1, h2, show mkI (C _) = algebraMap k (HomogRing k n ⧸ I) _ from rfl, ← Algebra.smul_def]
      have hsub_eq : (⟨mkI f, ⟨f, hfm, rfl⟩⟩ : homogQuotPiece I m) =
          ∑ l : Fin (m + 1), coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g • b l :=
        Subtype.ext hfelem
      have hmem_s : (∑ l : Fin (m + 1),
          coeff (Finsupp.single 0 l.1 + Finsupp.single 1 (m - l.1)) g • b l) ∈
          Submodule.span k (Set.range b) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      convert hmem_s using 1
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), Fintype.card_fin]
  · -- K ≠ ⊥: contains a nonzero homogeneous binary form, which splits into linear factors over k!
    have hK_hom : ∀ m : ℕ, ∀ g ∈ K, homogeneousComponent m g ∈ K := by
      intro m g hg
      change Ideal.Quotient.mk I (ψ (homogeneousComponent m g)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hgI : ψ g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hg
      have hcomp : homogeneousComponent m (ψ g) = ψ (homogeneousComponent m g) := by
        have hsum := (sum_homogeneousComponent g).symm
        have hne0 : ∀ l : ℕ, l ≠ m → homogeneousComponent m (ψ (homogeneousComponent l g)) = 0 :=
          fun l hlm => by
            ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
            · by_contra hne
              have := isHomogeneous_degree (hψ_hom _ l (homogeneousComponent_isHomogeneous l g)) hne
              omega
            · rfl
        conv_lhs => rw [hsum, map_sum, map_sum]
        by_cases hm : m < g.totalDegree + 1
        · rw [Finset.sum_eq_single m]
          · exact homogeneousComponent_of_isHomogeneous (hψ_hom _ m (homogeneousComponent_isHomogeneous m g))
          · exact fun l _ hlm => hne0 l hlm
          · exact fun h => (h (Finset.mem_range.mpr hm)).elim
        · have h0 : homogeneousComponent m g = 0 := by
            ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
            · by_contra hne; have : x.degree ≤ g.totalDegree := le_totalDegree (mem_support_iff.mpr hne); omega
            · rfl
          rw [h0, map_zero]
          exact Finset.sum_eq_zero fun l hl => hne0 l (by rw [Finset.mem_range] at hl; omega)
      exact hcomp ▸ (isHomogIdeal_iff I).mp hI_hom m (ψ g) hgI
    obtain ⟨g₀, hg₀K, hg₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_bot
    obtain ⟨δ, hgδ0⟩ : ∃ δ : ℕ, homogeneousComponent δ g₀ ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hg₀0; rw [← sum_homogeneousComponent g₀]
      exact Finset.sum_eq_zero fun l _ => hall l
    let g := homogeneousComponent δ g₀
    have hgK : g ∈ K := hK_hom δ g₀ hg₀K
    have hgm : g.IsHomogeneous δ := homogeneousComponent_isHomogeneous δ g₀
    have hδ_pos : 0 < δ := by
      rcases Nat.eq_zero_or_pos δ with rfl | hpos
      · obtain ⟨c, hcg⟩ := isHomogeneous_zero_exists_C hgm
        have hc0 : c ≠ 0 := fun h => hgδ0 (by simp [g, hcg, h])
        have : C c ∈ K := hcg ▸ hgK
        exact (hK_prime.ne_top (Ideal.eq_top_of_isUnit_mem K this
          ((isUnit_iff_ne_zero.mpr hc0).map C))).elim
      · exact hpos
    -- Factor binary homogeneous form g of degree δ ≥ 1 into linear factors over IsAlgClosed k
    have hex_lin : ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ C a * X 0 + C b * X 1 ∈ K :=
      binary_homog_exists_linear_mem hK_prime hgm hgδ0 hgK
    obtain ⟨a, b, hab, habK⟩ := hex_lin
    -- Now one single linear element w spans all of HomogRing k n mod I, so finrank = 1!
    obtain ⟨w, hw1, hspan1⟩ : ∃ w : HomogRing k n, w.IsHomogeneous 1 ∧
        ∀ m : ℕ, ∀ f : HomogRing k n, f.IsHomogeneous m → ∃ c : k, mkI f = c • mkI (w ^ m) := by
      have hrel : mkI (C a * u + C b * v) = 0 := by
        simpa [ψ, map_add, map_mul, AlgHom.commutes] using (show mkI (ψ _) = 0 from habK)
      obtain ⟨w, hw1, huw, hvw⟩ : ∃ w : HomogRing k n, w.IsHomogeneous 1 ∧
          (∃ α : k, mkI u = α • mkI w) ∧ (∃ β : k, mkI v = β • mkI w) := by
        rcases hab with ha | hb
        · refine ⟨v, hv, ⟨-a⁻¹ * b, ?_⟩, ⟨1, (one_smul k _).symm⟩⟩
          have h1 : a • mkI u + b • mkI v = 0 := by rw [Algebra.smul_def a (mkI u), Algebra.smul_def b (mkI v)]; exact hrel
          have h2 : a • mkI u = -(b • mkI v) := eq_neg_of_add_eq_zero_left h1
          have h3 := congrArg (a⁻¹ • ·) h2
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_neg, smul_smul, ← neg_smul] at h3; have h4 : mkI u = (-a⁻¹ * b) • mkI v := by convert h3 using 2; ring
          exact h4
        · refine ⟨u, hu, ⟨1, (one_smul k _).symm⟩, ⟨-b⁻¹ * a, ?_⟩⟩
          have h1 : a • mkI u + b • mkI v = 0 := by rw [Algebra.smul_def a (mkI u), Algebra.smul_def b (mkI v)]; exact hrel
          have h2 : b • mkI v = -(a • mkI u) := eq_neg_of_add_eq_zero_right h1
          have h3 := congrArg (b⁻¹ • ·) h2
          rw [smul_smul, inv_mul_cancel₀ hb, one_smul, smul_neg, smul_smul, ← neg_smul] at h3; have h4 : mkI v = (-b⁻¹ * a) • mkI u := by convert h3 using 2; ring
          exact h4
      obtain ⟨α, hα⟩ := huw
      obtain ⟨β, hβ⟩ := hvw
      refine ⟨w, hw1, fun m f hfm => ?_⟩
      obtain ⟨g', hg'm, hg'eq⟩ := hsurj_m m f hfm
      have hge : mkI (ψ g') = eval ![α, β] g' • mkI (w ^ m) := by
        have hgsum : g' = ∑ e ∈ g'.support, C (coeff e g') * ∏ j ∈ e.support, X j ^ e j := by
          conv_lhs => rw [as_sum g']
          exact Finset.sum_congr rfl fun e _ => by rw [monomial_eq, Finsupp.prod]
        conv_lhs => rw [hgsum]
        conv_rhs => rw [hgsum]
        simp only [map_sum, map_mul, AlgHom.commutes, map_prod, map_pow, Finset.sum_smul]
        refine Finset.sum_congr rfl fun e he => ?_
        have hem : ∑ j ∈ e.support, e j = m := by
          exact isHomogeneous_degree hg'm (mem_support_iff.mp he)
        have hpe : ∏ j ∈ e.support, mkI (ψ (X j)) ^ e j =
            (∏ j ∈ e.support, (![α, β] j) ^ e j) • mkI (w ^ m) := by
          rw [← hem]
          have : ∀ s : Finset (Fin 2),
              ∏ j ∈ s, mkI (ψ (X j)) ^ e j =
                (∏ j ∈ s, (![α, β] j) ^ e j) • mkI (w ^ ∑ j ∈ s, e j) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hjs ih =>
                rw [Finset.prod_insert hjs, Finset.prod_insert hjs, Finset.sum_insert hjs,
                  ih, pow_add, map_mul]
                have hj : mkI (ψ (X j)) = (![α, β] j) • mkI w := by
                  fin_cases j <;> simp [ψ, hα, hβ]
                rw [hj, smul_pow, map_pow, map_pow, smul_mul_smul_comm]
          exact this e.support
        have hcoeff : mkI (ψ (C (coeff e g'))) = coeff e g' • (1 : HomogRing k n ⧸ I) := by
          have : ψ (C (coeff e g')) = C (coeff e g') := by simp [ψ, algebraMap_eq]
          rw [this, Algebra.smul_def (coeff e g') (1 : HomogRing k n ⧸ I), mul_one]; rfl
        rw [hpe, hcoeff, smul_mul_smul_comm, one_mul, eval_C, map_pow]; simp only [eval_X]
      exact ⟨eval ![α, β] g', hg'eq.symm.trans hge⟩
    -- Check mkI (w ^ m) ≠ 0 (if mkI w = 0 then irrIdeal ≤ I; impossible for variety Y!)
    by_cases hmw0 : mkI w = 0
    · -- Then for m ≥ 1, homogQuotPiece I m = ⊥ (finrank = 0), so P_Y = 0, d = 0!
      obtain ⟨P_Y, _, hlead, M, hM⟩ := hdeg
      have hP0 : P_Y = 0 := poly_rat_eq_of_eventually (M := max M 1) fun m hm => by
        rw [← hM m (le_trans (le_max_left _ _) hm), Polynomial.eval_zero]
        have hbot : homogQuotPiece I m = ⊥ := by
          rw [eq_bot_iff]
          intro z hz
          obtain ⟨f, hfm, rfl⟩ : ∃ f ∈ homogGrading k n m, mkI f = z := hz
          obtain ⟨c, hc⟩ := hspan1 m f hfm
          have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
          have hwpow : mkI (w ^ m) = 0 := by
            rcases m with _ | m'; · omega
            · rw [pow_succ', map_mul, hmw0, zero_mul]
          rw [Submodule.mem_bot]; rw [hc, hwpow, smul_zero]
        rw [hbot, finrank_bot, Nat.cast_zero]
      subst hP0; have h0 : (0 : ℚ) = d := by simpa using hlead
      have : 0 = d := by exact_mod_cast h0
      omega
    · refine not_deg_gt_one_of_finrank_eq_one hd hdeg fun m => ?_
      have hwm0 : (⟨mkI (w ^ m), w ^ m, by simpa using hw1.pow m, rfl⟩ :
          homogQuotPiece I m) ≠ 0 := by
        intro h0
        have : w ^ m ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)
        rcases m with _ | m'
        · exact hI_prime.ne_top (Ideal.eq_top_of_isUnit_mem I (by simpa using this) isUnit_one)
        · exact hmw0 (Ideal.Quotient.eq_zero_iff_mem.mpr (hI_prime.mem_of_pow_mem _ this))
      have hsp : Submodule.span k
          ({(⟨mkI (w ^ m), w ^ m, by simpa using hw1.pow m, rfl⟩ : homogQuotPiece I m)} : Set _) =
          ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨f, hfm, hfz⟩ : ∃ f ∈ homogGrading k n m, mkI f = z.1 := z.2
        obtain ⟨c, hc⟩ := hspan1 m f hfm
        rw [Submodule.mem_span_singleton]
        exact ⟨c, Subtype.ext (by change c • mkI (w ^ m) = z.1; rw [← hfz, hc])⟩
      rw [← finrank_top, ← hsp, finrank_span_singleton hwm0]

/-- Extension of ideals under `ι = rename Fin.castSucc : k[x₀..x_{n'}] → k[x₀..x_{n'+1}]`:
represented cleanly via `finSuccEquiv` (splitting off the last variable `X (Fin.last _)`). -/
def lastPolyEquiv (k : Type u) [CommRing k] (n' : ℕ) :
    HomogRing k (n' + 1) ≃ₐ[k] Polynomial (MvPolynomial (Fin (n' + 1)) k) :=
  let fwd : HomogRing k (n' + 1) →ₐ[k] Polynomial (MvPolynomial (Fin (n' + 1)) k) :=
    aeval (Fin.lastCases Polynomial.X (fun i => Polynomial.C (X i)))
  let bwd : Polynomial (MvPolynomial (Fin (n' + 1)) k) →ₐ[k] HomogRing k (n' + 1) :=
    { toRingHom := Polynomial.eval₂RingHom (rename (R := k) Fin.castSucc).toRingHom
        (X (Fin.last (n' + 1)))
      commutes' := fun c => by
        simp [algebraMap_eq] }
  have hfr : ∀ f : MvPolynomial (Fin (n' + 1)) k,
      fwd (rename Fin.castSucc f) = Polynomial.C f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => change aeval _ (rename Fin.castSucc (C c)) = _; rw [rename_C, aeval_C]; rfl
    | add a b ha hb =>
        calc fwd (rename Fin.castSucc (a + b))
            = fwd (rename Fin.castSucc a) + fwd (rename Fin.castSucc b) := by rw [map_add, map_add]
          _ = Polynomial.C (a + b) := by rw [ha, hb, Polynomial.C_add]
    | mul_X a i ha =>
        calc fwd (rename Fin.castSucc (a * X i))
            = fwd (rename Fin.castSucc a) * fwd (X (Fin.castSucc i)) := by
                rw [map_mul, map_mul, rename_X]
          _ = Polynomial.C (a * X i) := by
                have hx : fwd (X (Fin.castSucc i)) = Polynomial.C (X i) := by simp [fwd]
                rw [ha, hx, Polynomial.C_mul]
  have hfb_C : ∀ f : MvPolynomial (Fin (n' + 1)) k,
      fwd (bwd (Polynomial.C f)) = Polynomial.C f := fun f => by
    have hb : bwd (Polynomial.C f) = rename Fin.castSucc f := Polynomial.eval₂_C _ _
    rw [hb]; exact hfr f
  have hfb : fwd.comp bwd = AlgHom.id k _ := by
    refine AlgHom.ext fun p => ?_
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial l f =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, hfb_C]
        have hx : fwd (bwd Polynomial.X) = Polynomial.X := by
          have hb : bwd Polynomial.X = X (Fin.last (n' + 1)) := Polynomial.eval₂_X _ _
          rw [hb]; simp [fwd]
        rw [hx, Polynomial.C_mul_X_pow_eq_monomial]
  have hbf : bwd.comp fwd = AlgHom.id k _ :=
    algHom_ext fun i => Fin.lastCases
      (by simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, aeval_X, Fin.lastCases_last]; exact Polynomial.eval₂_X _ _)
      (fun j => by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, aeval_X, Fin.lastCases_castSucc]
        exact (Polynomial.eval₂_C _ _).trans (rename_X Fin.castSucc j)) i
  AlgEquiv.ofAlgHom fwd bwd hfb hbf

lemma lastPolyEquiv_rename {k : Type u} [CommRing k] {n' : ℕ}
    (f : MvPolynomial (Fin (n' + 1)) k) :
    lastPolyEquiv k n' (rename Fin.castSucc f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
      change aeval _ (rename Fin.castSucc (C c)) = Polynomial.C (C c)
      change aeval _ (rename Fin.castSucc (C c)) = _; rw [rename_C, aeval_C]; rfl
  | add a b ha hb => simp only [map_add, Polynomial.C_add] at ha hb ⊢; rw [ha, hb]
  | mul_X a i ha =>
      rw [map_mul, map_mul, ha, rename_X]
      have hx : lastPolyEquiv k n' (X (Fin.castSucc i)) = Polynomial.C (X i) := by
        change aeval _ (X (Fin.castSucc i)) = Polynomial.C (X i)
        simp
      rw [hx, Polynomial.C_mul]

lemma lastPolyEquiv_last {k : Type u} [CommRing k] {n' : ℕ} :
    lastPolyEquiv k n' (X (Fin.last (n' + 1))) = Polynomial.X := by
  change aeval _ (X (Fin.last (n' + 1))) = Polynomial.X
  simp

lemma mem_map_rename_castSucc_iff {k : Type u} [CommRing k] {n' : ℕ}
    (M : Ideal (MvPolynomial (Fin (n' + 1)) k)) (F : HomogRing k (n' + 1)) :
    F ∈ Ideal.map (rename (R := k) Fin.castSucc).toRingHom M ↔
      ∀ l : ℕ, (lastPolyEquiv k n' F).coeff l ∈ M := by
  constructor
  · intro hF
    refine Submodule.span_induction
      (fun G hG l => ?_)
      (fun l => by simp)
      (fun G₁ G₂ _ _ h₁ h₂ l => by rw [map_add, Polynomial.coeff_add]; exact M.add_mem (h₁ l) (h₂ l))
      (fun R G _ hG l => ?_) hF
    · obtain ⟨f, hf, rfl⟩ := hG
      change (lastPolyEquiv k n' (rename Fin.castSucc f)).coeff l ∈ M
      rw [lastPolyEquiv_rename, Polynomial.coeff_C]
      split_ifs
      · exact hf
      · exact M.zero_mem
    · rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
      exact M.sum_mem fun p _ => M.mul_mem_left _ (hG p.2)
  · intro hF
    have hsum : lastPolyEquiv k n' F =
        ∑ l ∈ (lastPolyEquiv k n' F).support,
          Polynomial.C ((lastPolyEquiv k n' F).coeff l) * Polynomial.X ^ l := by
      conv_lhs => rw [(lastPolyEquiv k n' F).as_sum_support_C_mul_X_pow]
    have hFeq : F = ∑ l ∈ (lastPolyEquiv k n' F).support,
        rename Fin.castSucc ((lastPolyEquiv k n' F).coeff l) * X (Fin.last (n' + 1)) ^ l := by
      apply (lastPolyEquiv k n').injective
      conv_lhs => rw [hsum]
      simp [map_sum, map_mul, map_pow, lastPolyEquiv_rename, lastPolyEquiv_last]
    rw [hFeq]
    exact Ideal.sum_mem _ fun l _ =>
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hF l))

lemma lastPolyEquiv_coeff_isHomogeneous {k : Type u} [CommRing k] {n' m l : ℕ}
    {F : HomogRing k (n' + 1)} (hF : F.IsHomogeneous m) :
    ((lastPolyEquiv k n' F).coeff l).IsHomogeneous (m - l) := by
  intro e he
  have hFeq : F = ∑ j ∈ (lastPolyEquiv k n' F).support,
      rename Fin.castSucc ((lastPolyEquiv k n' F).coeff j) * X (Fin.last (n' + 1)) ^ j := by
    apply (lastPolyEquiv k n').injective
    conv_lhs => rw [(lastPolyEquiv k n' F).as_sum_support_C_mul_X_pow]
    simp [map_sum, map_mul, map_pow, lastPolyEquiv_rename, lastPolyEquiv_last]
  let d : Fin (n' + 2) →₀ ℕ :=
    e.embDomain ⟨Fin.castSucc, Fin.castSucc_injective _⟩ + Finsupp.single (Fin.last (n' + 1)) l
  have hcd : coeff d F = coeff e ((lastPolyEquiv k n' F).coeff l) := by
    conv_lhs => rw [hFeq]
    rw [coeff_sum]
    have hcoeff_j : ∀ j : ℕ,
        coeff d (rename Fin.castSucc ((lastPolyEquiv k n' F).coeff j) *
          X (Fin.last (n' + 1)) ^ j) =
        if j = l then coeff e ((lastPolyEquiv k n' F).coeff l) else 0 := fun j => by
      classical
      rw [X_pow_eq_monomial, coeff_mul_monomial']
      by_cases hle : Finsupp.single (Fin.last (n' + 1)) j ≤ d
      · rw [if_pos hle]
        have hdl : d (Fin.last (n' + 1)) = l := by
          have h0 : (e.embDomain ⟨Fin.castSucc, Fin.castSucc_injective _⟩) (Fin.last (n' + 1)) = 0 :=
            Finsupp.embDomain_notin_range _ _ _ (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
          simp [d, h0]
        have hjl_le : j ≤ l := by simpa [hdl] using hle (Fin.last (n' + 1))
        by_cases hjl : j = l
        · subst hjl; rw [if_pos rfl]
          have hsub : d - Finsupp.single (Fin.last (n' + 1)) j = e.mapDomain Fin.castSucc := by
            simpa [d] using Finsupp.embDomain_eq_mapDomain (f := ⟨Fin.castSucc, Fin.castSucc_injective _⟩) e
          rw [hsub, coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective _), mul_one]
        · rw [if_neg hjl]
          have hpos : (d - Finsupp.single (Fin.last (n' + 1)) j) (Fin.last (n' + 1)) ≠ 0 := by
            rw [Finsupp.tsub_apply, hdl, Finsupp.single_eq_same]; omega
          rw [mul_one]
          by_contra hne
          have hsum_r : rename Fin.castSucc ((lastPolyEquiv k n' F).coeff j) =
              ∑ u ∈ ((lastPolyEquiv k n' F).coeff j).support,
                rename Fin.castSucc (monomial u (coeff u ((lastPolyEquiv k n' F).coeff j))) := by
            conv_lhs => rw [as_sum ((lastPolyEquiv k n' F).coeff j), map_sum]
          rw [hsum_r, coeff_sum] at hne
          obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [rename_monomial, coeff_monomial] at hu
          split_ifs at hu with hequ
          · apply hpos
            have hemb_u : u.embDomain ⟨Fin.castSucc, Fin.castSucc_injective _⟩ =
                d - Finsupp.single (Fin.last (n' + 1)) j :=
              (Finsupp.embDomain_eq_mapDomain ⟨Fin.castSucc, Fin.castSucc_injective _⟩ u).trans hequ
            rw [← hemb_u]
            exact Finsupp.embDomain_notin_range _ _ _ (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
          · exact hu rfl
      · rw [if_neg hle, if_neg]
        rintro rfl; apply hle; intro i; simp [d]
    simp only [hcoeff_j]
    by_cases hl : l ∈ (lastPolyEquiv k n' F).support
    · rw [Finset.sum_eq_single l (fun j _ hj => if_neg hj) (fun h => (h hl).elim), if_pos rfl]
    · rw [Finset.sum_eq_zero fun j hj => if_neg fun h : j = l => hl (h ▸ hj)]
      exact (he (by simp [Polynomial.notMem_support_iff.mp hl])).elim
  have hwt : d.degree = m := isHomogeneous_degree hF (hcd.symm ▸ he)
  have hd_wt : d.degree = e.degree + l := by
    simp only [d, Finsupp.degree_eq_weight_one, map_add]
    congr 1
    · simp [Finsupp.weight_apply, Finsupp.sum_embDomain]
    · rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]; exact mul_one l
  change (Finsupp.weight 1) e = m - l
  have he_wt : (Finsupp.weight 1) e = e.degree := by
    rw [Finsupp.weight_apply, Finsupp.degree]
    exact congrArg (e.sum ·) (funext fun _ => funext fun c => mul_one c)
  rw [he_wt]
  omega

lemma isPrime_map_rename_castSucc {k : Type u} [CommRing k] {n' : ℕ}
    {J : Ideal (MvPolynomial (Fin (n' + 1)) k)} (hJ : J.IsPrime) :
    (Ideal.map (rename (R := k) Fin.castSucc).toRingHom J).IsPrime := by
  let Q := MvPolynomial (Fin (n' + 1)) k ⧸ J
  haveI : IsDomain Q := Ideal.Quotient.isDomain J
  let φ : HomogRing k (n' + 1) →+* Polynomial Q :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk J)).comp (lastPolyEquiv k n').toRingHom
  have hker : RingHom.ker φ = Ideal.map (rename (R := k) Fin.castSucc).toRingHom J := by
    ext F
    rw [RingHom.mem_ker, mem_map_rename_castSucc_iff, Polynomial.ext_iff]
    refine ⟨fun h l => Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [φ, Polynomial.coeff_map] using h l), fun h l => by simpa [φ, Polynomial.coeff_map] using Ideal.Quotient.eq_zero_iff_mem.mpr (h l)⟩
  rw [← hker]
  exact RingHom.ker_isPrime φ

lemma isHomogIdeal_map_rename_castSucc {k : Type u} [CommRing k] {n' : ℕ}
    {J : Ideal (MvPolynomial (Fin (n' + 1)) k)}
    (hJ : ∀ m : ℕ, ∀ f ∈ J, homogeneousComponent m f ∈ J) :
    IsHomogIdeal (Ideal.map (rename (R := k) Fin.castSucc).toRingHom J) := by
  -- map J = span of homogeneous elements of J renamed!
  have heq : Ideal.map (rename (R := k) Fin.castSucc).toRingHom J =
      Ideal.span {F | ∃ (m : ℕ) (f : MvPolynomial (Fin (n' + 1)) k),
        f ∈ J ∧ f.IsHomogeneous m ∧ F = rename Fin.castSucc f} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      have hsum : rename (R := k) Fin.castSucc f =
          ∑ m ∈ Finset.range (f.totalDegree + 1),
            rename (R := k) Fin.castSucc (homogeneousComponent m f) := by
        conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
      have hmem : rename (R := k) Fin.castSucc f ∈ Ideal.span {F | ∃ (m : ℕ) (f : MvPolynomial (Fin (n' + 1)) k), f ∈ J ∧ f.IsHomogeneous m ∧ F = rename Fin.castSucc f} := by
        rw [hsum]
        exact Ideal.sum_mem _ fun m _ => Ideal.subset_span
          ⟨m, homogeneousComponent m f, hJ m f hf, homogeneousComponent_isHomogeneous m f, rfl⟩
      exact hmem
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨m, f, hf, _, rfl⟩; exact Ideal.mem_map_of_mem (rename (R := k) Fin.castSucc).toRingHom hf
  rw [heq]
  exact isHomog_span fun _ ⟨d, f, _, hfd, hFe⟩ => ⟨d, hFe ▸ isHomogeneous_rename _ hfd⟩

/-- Proof for the normalized basepoint `P₀ = [0 : ... : 0 : 1]`. -/
lemma dehom_monomial_eq {k : Type u} [CommRing k] {n' : ℕ} (i₀ : Fin (n' + 1))
    (d : Fin (n' + 1) →₀ ℕ) (a : k) :
    let dehom : MvPolynomial (Fin (n' + 1)) k →ₐ[k] MvPolynomial (Fin n') k :=
      aeval fun i => if h : i = i₀ then 1 else X (Classical.choose (Fin.exists_succAbove_eq h))
    dehom (monomial d a) =
      monomial (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn) a := by
  classical
  intro dehom
  have hsucc : ∀ j : Fin n', dehom (X (i₀.succAbove j)) = X j := fun j => by
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    change aeval _ (X (i₀.succAbove j)) = X j
    rw [aeval_X, dif_neg hne]
    exact congrArg X (Fin.succAbove_right_injective
      (Classical.choose_spec (Fin.exists_succAbove_eq hne)))
  have hi₀ : dehom (X i₀) = 1 := by change aeval _ (X i₀) = 1; simp
  rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod,
    monomial_eq, Finsupp.prod]
  refine congrArg (C a * ·) ?_
  have h1 : (∏ x ∈ d.support, dehom (X x) ^ d x) = ∏ x : Fin (n' + 1), dehom (X x) ^ d x :=
    Finset.prod_subset (Finset.subset_univ _) fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
  have h2 : (∏ j ∈ (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn).support,
      (X j : MvPolynomial (Fin n') k) ^ d (i₀.succAbove j)) =
      ∏ j : Fin n', (X j : MvPolynomial (Fin n') k) ^ d (i₀.succAbove j) :=
    Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
      have : d (i₀.succAbove j) = 0 := by simpa using Finsupp.notMem_support_iff.mp hj
      simp [this]
  simp only [Finsupp.comapDomain_apply, map_pow]
  rw [h1, h2, Fin.prod_univ_succAbove _ i₀, hi₀, one_pow, one_mul]
  exact Finset.prod_congr rfl fun j _ => by rw [hsucc]

lemma joinCone_homogIdeal_at_last {k : Type u} [Field k] [IsAlgClosed k] {n' : ℕ}
    (Y : Set (ProjSpace k (n' + 1)))
    (P₀ : ProjSpace k (n' + 1))
    (hP₀ : P₀ = Projectivization.mk k (Pi.single (Fin.last (n' + 1)) (1 : k))
      (by intro h; have := congrFun h (Fin.last (n' + 1)); simp at this))
    (hY_closed : projZeroLocus (homogIdeal Y) = Y)
    (Q₀ : ProjSpace k (n' + 1)) (hQ₀Y : Q₀ ∈ Y) (hQ₀P : Q₀ ≠ P₀)
    (hP₀_cast : ∀ j : Fin (n' + 1), P₀.rep (Fin.castSucc j) = 0)
    (hIC_hom : IsHomogIdeal (Ideal.map (rename (R := k) Fin.castSucc).toRingHom
      (Ideal.comap (rename (R := k) Fin.castSucc).toRingHom (homogIdeal Y))))
    (hIC_prime : (Ideal.map (rename (R := k) Fin.castSucc).toRingHom
      (Ideal.comap (rename (R := k) Fin.castSucc).toRingHom (homogIdeal Y))).IsPrime) :
    homogIdeal (joinCone Y P₀) =
      Ideal.map (rename (R := k) Fin.castSucc).toRingHom
        (Ideal.comap (rename (R := k) Fin.castSucc).toRingHom (homogIdeal Y)) := by
  classical
  let S := MvPolynomial (Fin (n' + 1)) k
  let ι : S →ₐ[k] HomogRing k (n' + 1) := rename Fin.castSucc
  let IY : Ideal (HomogRing k (n' + 1)) := homogIdeal Y
  let J : Ideal S := Ideal.comap ι.toRingHom IY
  let IC : Ideal (HomogRing k (n' + 1)) := Ideal.map ι.toRingHom J
  have hIC_rad : IC.radical = IC := hIC_prime.isRadical.radical
  rw [joinCone, homogIdeal_projClosure]
  refine le_antisymm ?_ ?_
  · refine Ideal.span_le.mpr fun F ⟨⟨m, hFm⟩, hF⟩ => ?_
    change _ ∈ Ideal.map (rename (R := k) Fin.castSucc).toRingHom _
    rw [mem_map_rename_castSucc_iff]
    intro l
    let fl : S := (lastPolyEquiv k n' F).coeff l
    have hfl_hom : fl.IsHomogeneous (m - l) := lastPolyEquiv_coeff_isHomogeneous hFm
    change ι fl ∈ homogIdeal Y
    refine Ideal.subset_span ⟨⟨m - l, (isHomogeneous_rename Fin.castSucc hfl_hom)⟩, fun Q hQY => ?_⟩
    by_cases hQP : Q = P₀
    · rw [hQP]
      by_cases hml : 0 < m - l
      · have hev : eval P₀.rep (ι fl) = eval (P₀.rep ∘ Fin.castSucc) fl := eval_rename _ _ _
        have h0c : P₀.rep ∘ Fin.castSucc = 0 := funext hP₀_cast
        rw [hev, h0c]
        simpa [zero_pow hml.ne'] using isHomogeneous_eval_smul hfl_hom (0 : k) 0
      · have hml0 : m - l = 0 := by omega
        rw [hml0] at hfl_hom
        obtain ⟨c, hflc⟩ := isHomogeneous_zero_exists_C hfl_hom
        -- Show c = 0 using Q₀ ∈ Y \ {P₀}!
        suffices ∀ Q' ∈ Y, Q' ≠ P₀ → eval (Q'.rep ∘ Fin.castSucc) fl = 0 by
          have := this Q₀ hQ₀Y hQ₀P
          rw [hflc] at this
          have hc0 : c = 0 := by simpa [ι, rename_C] using this
          simp [hflc, hc0]
        intro Q' hQ'Y hQ'P
        have hQ'c : (Q'.rep ∘ Fin.castSucc : Fin (n' + 1) → k) ≠ 0 := by
          intro h0; apply hQ'P
          have hlast : Q'.rep (Fin.last (n' + 1)) ≠ 0 := fun hlast => Q'.rep_nonzero (by
            ext i; exact Fin.lastCases hlast (fun j => congrFun h0 j) i)
          rw [← Projectivization.mk_rep Q', hP₀, Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 _ hlast, by
            ext i; exact Fin.lastCases (by simp [Units.smul_def, hlast])
              (fun j => by rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero]; exact (congrFun h0 j).symm) i⟩
        let p : Polynomial k := (lastPolyEquiv k n' F).map (eval (Q'.rep ∘ Fin.castSucc))
        have hp0 : p = 0 := eval_poly_eq_zero_of_infinite fun t => by
          let vt : Fin (n' + 2) → k :=
            Q'.rep + (t - Q'.rep (Fin.last (n' + 1))) • Pi.single (Fin.last (n' + 1)) 1
          have hvt0 : vt ≠ 0 := fun h0 => hQ'c (funext fun j => by
            have := congrFun h0 (Fin.castSucc j)
            simpa [vt, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)] using this)
          let Rt : ProjSpace k (n' + 1) := Projectivization.mk k vt hvt0
          have hRt_line : Rt ∈ projLine P₀ Q' := by
            intro w hw
            rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
            obtain ⟨s, rfl⟩ := hw
            obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ vt _ hvt0).mp (Projectivization.mk_rep (Projectivization.mk k vt hvt0))
            rw [← ha, Units.smul_def, smul_smul]
            refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
            · exact Submodule.mem_sup_right ((by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))
            · refine Submodule.mem_sup_left (Submodule.smul_mem _ _ ?_)
              rw [hP₀]; exact (by rw [Projectivization.submodule_mk]; exact Submodule.subset_span rfl) -- ..
          have h0F : eval vt F = 0 :=
            (eval_mk_eq_zero_iff hFm vt hvt0).mp
              (hF Rt (Set.mem_iUnion.mpr ⟨Q', Set.mem_iUnion.mpr ⟨⟨hQ'Y, hQ'P⟩, hRt_line⟩⟩))
          have hcomp : (Polynomial.evalRingHom t).comp
              ((Polynomial.mapRingHom (eval (Q'.rep ∘ Fin.castSucc))).comp
                (lastPolyEquiv k n').toRingHom) = eval vt := by
            refine MvPolynomial.ringHom_ext (fun a => by
              change Polynomial.eval _ ((lastPolyEquiv k n' (C a)).map _) = eval vt (C a)
              have hca : lastPolyEquiv k n' (C a) = Polynomial.C (C a) := by
                change aeval _ (C a) = _; rw [aeval_C]; rfl
              rw [hca]; simp) fun i => ?_
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [lastPolyEquiv_last, vt, Polynomial.eval_map]
            · have := lastPolyEquiv_rename (k := k) (n' := n') (X j)
              simp only [rename_X] at this
              simp [this, vt, Polynomial.eval_map, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
          exact (RingHom.congr_fun hcomp F).trans h0F
        simpa [p, fl] using congrArg (fun q : Polynomial k => q.coeff l) hp0
    · -- Q ∈ Y, Q ≠ P₀: same polynomial-in-t argument!
      rw [eval_rename]
      have hQc : (Q.rep ∘ Fin.castSucc : Fin (n' + 1) → k) ≠ 0 := by
        intro h0; apply hQP
        have hlast : Q.rep (Fin.last (n' + 1)) ≠ 0 := fun hlast => Q.rep_nonzero (by
          ext i; exact Fin.lastCases hlast (fun j => congrFun h0 j) i)
        rw [← Projectivization.mk_rep Q, hP₀, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 _ hlast, by
          ext i; exact Fin.lastCases (by simp)
            (fun j => by rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, Pi.single_eq_of_ne (Fin.castSucc_ne_last j), mul_zero]; exact (congrFun h0 j).symm) i⟩
      let p : Polynomial k := (lastPolyEquiv k n' F).map (eval (Q.rep ∘ Fin.castSucc))
      have hp0 : p = 0 := eval_poly_eq_zero_of_infinite fun t => by
        let vt : Fin (n' + 2) → k :=
          Q.rep + (t - Q.rep (Fin.last (n' + 1))) • Pi.single (Fin.last (n' + 1)) 1
        have hvt0 : vt ≠ 0 := fun h0 => hQc (funext fun j => by
          have := congrFun h0 (Fin.castSucc j)
          simpa [vt, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)] using this)
        let Rt : ProjSpace k (n' + 1) := Projectivization.mk k vt hvt0
        have hRt_line : Rt ∈ projLine P₀ Q := by
          intro w hw
          rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
          obtain ⟨s, rfl⟩ := hw
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ vt _ hvt0).mp (Projectivization.mk_rep (Projectivization.mk k vt hvt0))
          rw [← ha, Units.smul_def, smul_smul]
          refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
          · exact Submodule.mem_sup_right ((by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))
          · refine Submodule.mem_sup_left (Submodule.smul_mem _ _ ?_)
            rw [hP₀]; exact (by rw [Projectivization.submodule_mk]; exact Submodule.subset_span rfl) -- ..
        have h0F : eval vt F = 0 :=
          (eval_mk_eq_zero_iff hFm vt hvt0).mp
            (hF Rt (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨⟨hQY, hQP⟩, hRt_line⟩⟩))
        have hcomp : (Polynomial.evalRingHom t).comp
            ((Polynomial.mapRingHom (eval (Q.rep ∘ Fin.castSucc))).comp
              (lastPolyEquiv k n').toRingHom) = eval vt := by
          refine MvPolynomial.ringHom_ext (fun a => by
              change Polynomial.eval _ ((lastPolyEquiv k n' (C a)).map _) = eval vt (C a)
              have hca : lastPolyEquiv k n' (C a) = Polynomial.C (C a) := by
                change aeval _ (C a) = _; rw [aeval_C]; rfl
              rw [hca]; simp) fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [lastPolyEquiv_last, vt, Polynomial.eval_map]
          · have := lastPolyEquiv_rename (k := k) (n' := n') (X j)
            simp only [rename_X] at this
            simp [this, vt, Polynomial.eval_map, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
        exact (RingHom.congr_fun hcomp F).trans h0F
      simpa [p, fl] using congrArg (fun q : Polynomial k => q.coeff l) hp0
  · refine le_homogIdeal_of_subset hIC_hom ?_
    intro R hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨Q, ⟨hQY, hQP⟩, hRline⟩ := hR
    have hmem : R.rep ∈ P₀.submodule ⊔ Q.submodule := hRline ((by rw [Projectivization.submodule_eq]; exact Submodule.subset_span rfl))
    rw [Submodule.mem_sup] at hmem
    obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hmem
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hu₁ hu₂
    obtain ⟨c₁, rfl⟩ := hu₁
    obtain ⟨c₂, rfl⟩ := hu₂
    have hcast : R.rep ∘ Fin.castSucc = c₂ • (Q.rep ∘ Fin.castSucc) := by
      ext j
      have := congrFun hu.symm (Fin.castSucc j)
      simp [hP₀_cast j] at this
      exact this
    -- Check every homogeneous F ∈ IC vanishes at R.rep
    intro F hF m hFm
    rw [mem_map_rename_castSucc_iff] at hF
    have hFeq : F = ∑ l ∈ (lastPolyEquiv k n' F).support,
        ι ((lastPolyEquiv k n' F).coeff l) * X (Fin.last (n' + 1)) ^ l := by
      apply (lastPolyEquiv k n').injective
      rw [map_sum]
      conv_lhs => rw [(lastPolyEquiv k n' F).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_pow, lastPolyEquiv_rename, lastPolyEquiv_last]
    rw [hFeq, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_mul, eval_rename, hcast,
      isHomogeneous_eval_smul (lastPolyEquiv_coeff_isHomogeneous hFm)]
    have hQ0 : eval (Q.rep ∘ Fin.castSucc) ((lastPolyEquiv k n' F).coeff l) = 0 := by
      rw [← eval_rename]
      exact (subset_projZeroLocus_homogIdeal Y hQY) _ (hF l) (m - l)
        (isHomogeneous_rename Fin.castSucc (lastPolyEquiv_coeff_isHomogeneous hFm))
    simp [hQ0]

lemma dehom_totalDegree_le {k : Type u} [CommRing k] {n' : ℕ} (i₀ : Fin (n' + 1))
    (f : MvPolynomial (Fin (n' + 1)) k) :
    (aeval (fun i => if h : i = i₀ then (1 : MvPolynomial (Fin n') k)
      else X (Classical.choose (Fin.exists_succAbove_eq h))) f).totalDegree ≤ f.totalDegree := by
  classical
  let dehom : MvPolynomial (Fin (n' + 1)) k →ₐ[k] MvPolynomial (Fin n') k :=
    aeval fun i => if h : i = i₀ then 1 else X (Classical.choose (Fin.exists_succAbove_eq h))
  rw [totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hce : coeff e (dehom f) ≠ 0 := mem_support_iff.mp he
  conv_lhs at hce => rw [as_sum f, map_sum]
  rw [coeff_sum] at hce
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hce
  rw [dehom_monomial_eq i₀ d (coeff d f), coeff_monomial] at hne
  split_ifs at hne with hed
  · subst hed
    have hle1 : ((d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn).sum
        fun _ c => c) ≤ (d.sum fun _ c => c) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_succAbove _ i₀]
      simp only [Finsupp.comapDomain_apply]
      exact Nat.le_add_left _ _
    exact hle1.trans (le_totalDegree hd)
  · exact (hne rfl).elim

lemma dehom_quotient_minPrime {k : Type u} [Field k] {n' : ℕ}
    (J 𝔭 : Ideal (MvPolynomial (Fin (n' + 1)) k))
    (hJ_hom : ∀ (m : ℕ) (f : MvPolynomial (Fin (n' + 1)) k),
      f ∈ J → homogeneousComponent m f ∈ J)
    (LS : MvPolynomial (Fin (n' + 1)) k) (hLS_hom : LS.IsHomogeneous 1)
    (h𝔭_min : 𝔭 ∈ (J ⊔ Ideal.span ({LS} : Set (MvPolynomial (Fin (n' + 1)) k))).minimalPrimes)
    (dehom : MvPolynomial (Fin (n' + 1)) k →ₐ[k] MvPolynomial (Fin n') k)
    (hom : ℕ → MvPolynomial (Fin n') k → MvPolynomial (Fin (n' + 1)) k)
    (hhom_isHom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k),
      p.totalDegree ≤ D → (hom D p).IsHomogeneous D)
    (hdehom_hom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k),
      p.totalDegree ≤ D → dehom (hom D p) = p)
    (hhom_mem_𝔭_iff : ∀ {m : ℕ} {f : MvPolynomial (Fin (n' + 1)) k},
      f.IsHomogeneous m → (f ∈ 𝔭 ↔ dehom f ∈ Ideal.map dehom.toRingHom 𝔭))
    (h𝔭_aff_prime : (Ideal.map dehom.toRingHom 𝔭).IsPrime)
    (za : MvPolynomial (Fin n') k ⧸ Ideal.map dehom.toRingHom J)
    (hdehom_LS : Ideal.Quotient.mk (Ideal.map dehom.toRingHom J) (dehom LS) = za) :
    Ideal.map (Ideal.Quotient.mk (Ideal.map dehom.toRingHom J)) (Ideal.map dehom.toRingHom 𝔭) ∈
      (Ideal.span ({za} : Set _)).minimalPrimes := by
  classical
  let Jaff := Ideal.map dehom.toRingHom J
  let 𝔭_aff := Ideal.map dehom.toRingHom 𝔭
  let mkB := Ideal.Quotient.mk Jaff
  let 𝔮 := Ideal.map mkB 𝔭_aff
  have hJaff_le : Jaff ≤ 𝔭_aff := Ideal.map_mono (le_sup_left.trans h𝔭_min.1.2)
  obtain ⟨h𝔮_prime, h𝔮_comap⟩ := quotient_map_isPrime_and_comap Jaff 𝔭_aff h𝔭_aff_prime hJaff_le
  have hza_in_q : za ∈ 𝔮 := by
    rw [← hdehom_LS]
    exact Ideal.mem_map_of_mem mkB (Ideal.mem_map_of_mem dehom.toRingHom
      (h𝔭_min.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))
  refine ⟨⟨h𝔮_prime, (Ideal.span_singleton_le_iff_mem 𝔮).mpr hza_in_q⟩, ?_⟩
  intro 𝔮₀ ⟨h𝔮₀p, hza₀⟩ h𝔮₀le
  let 𝔮₀' := 𝔮₀.comap mkB
  have h𝔮₀'p : 𝔮₀'.IsPrime := h𝔮₀p.comap _
  let 𝔭₀ : Ideal (MvPolynomial (Fin (n' + 1)) k) :=
    Ideal.span {f | (∃ m, f.IsHomogeneous m) ∧ dehom f ∈ 𝔮₀'}
  letI : GradedAlgebra (homogeneousSubmodule (Fin (n' + 1)) k) := MvPolynomial.gradedAlgebra
  have h𝔭₀_hom : 𝔭₀.IsHomogeneous (homogeneousSubmodule (Fin (n' + 1)) k) :=
    isHomog_span fun _ hf => hf.1
  have h𝔭₀_mem : ∀ {m : ℕ} {f : MvPolynomial (Fin (n' + 1)) k},
      f.IsHomogeneous m → (f ∈ 𝔭₀ ↔ dehom f ∈ 𝔮₀') := fun hfm => by
    have hle0 : 𝔭₀ ≤ 𝔮₀'.comap dehom.toRingHom := Ideal.span_le.mpr fun _ hg => hg.2
    exact ⟨fun hf => hle0 hf, fun hf => Ideal.subset_span ⟨⟨_, hfm⟩, hf⟩⟩
  have h𝔭₀_prime : 𝔭₀.IsPrime := by
    rw [Ideal.IsHomogeneous.isPrime_iff h𝔭₀_hom]
    refine ⟨fun ht => h𝔮₀'p.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮₀'
      (by simpa using (h𝔭₀_mem (isHomogeneous_one _ _)).mp (ht ▸ trivial)) isUnit_one),
      fun {f g} ⟨_, hmf⟩ ⟨_, hmg⟩ hfg => ?_⟩
    have := (h𝔭₀_mem (hmf.mul hmg)).mp hfg
    rw [map_mul] at this
    exact (h𝔮₀'p.mem_or_mem this).imp (h𝔭₀_mem hmf).mpr (h𝔭₀_mem hmg).mpr
  have hMS_𝔭₀ : J ⊔ Ideal.span ({LS} : Set _) ≤ 𝔭₀ := sup_le
    (fun f hf => by
      rw [← sum_homogeneousComponent f]
      refine Ideal.sum_mem _ fun m _ =>
        (h𝔭₀_mem (homogeneousComponent_isHomogeneous m f)).mpr ?_
      change mkB (dehom (homogeneousComponent m f)) ∈ 𝔮₀
      have hz0 : mkB (dehom (homogeneousComponent m f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem dehom.toRingHom (hJ_hom m f hf))
      rw [hz0]; exact 𝔮₀.zero_mem)
    ((Ideal.span_singleton_le_iff_mem _).mpr ((h𝔭₀_mem hLS_hom).mpr (by
      change mkB (dehom LS) ∈ 𝔮₀
      rw [hdehom_LS]; exact hza₀ (Ideal.subset_span rfl))))
  have h𝔭₀_le_𝔭 : 𝔭₀ ≤ 𝔭 := Ideal.span_le.mpr fun f ⟨⟨_, hfm⟩, hf⟩ =>
    (hhom_mem_𝔭_iff hfm).mpr (by change dehom f ∈ 𝔭_aff; rw [← h𝔮_comap]; exact h𝔮₀le hf)
  have h𝔭_le_𝔭₀ : 𝔭 ≤ 𝔭₀ := h𝔭_min.2 ⟨h𝔭₀_prime, hMS_𝔭₀⟩ h𝔭₀_le_𝔭
  refine Ideal.map_le_iff_le_comap.mpr fun p hp => ?_
  have := (h𝔭₀_mem (hhom_isHom _ _ le_rfl)).mp
    (h𝔭_le_𝔭₀ ((hhom_mem_𝔭_iff (hhom_isHom _ _ le_rfl)).mpr (by rwa [hdehom_hom _ _ le_rfl])))
  rwa [hdehom_hom _ _ le_rfl] at this

lemma homog_ann_of_dehom {k : Type u} [Field k] {n' : ℕ}
    (J 𝔭 : Ideal (MvPolynomial (Fin (n' + 1)) k)) (h𝔭_prime : 𝔭.IsPrime)
    (i₀ : Fin (n' + 1)) (hL₀_not_𝔭 : (X i₀ : MvPolynomial (Fin (n' + 1)) k) ∉ 𝔭)
    (LS : MvPolynomial (Fin (n' + 1)) k) (hLS_hom : LS.IsHomogeneous 1)
    (dehom : MvPolynomial (Fin (n' + 1)) k →ₐ[k] MvPolynomial (Fin n') k)
    (hdehom_deg : ∀ {m : ℕ} {f : MvPolynomial (Fin (n' + 1)) k},
      f.IsHomogeneous m → (dehom f).totalDegree ≤ m)
    (hom : ℕ → MvPolynomial (Fin n') k → MvPolynomial (Fin (n' + 1)) k)
    (hhom_isHom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k),
      p.totalDegree ≤ D → (hom D p).IsHomogeneous D)
    (hdehom_hom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k), dehom (hom D p) = p)
    (hhom_dehom : ∀ {m : ℕ} {f : MvPolynomial (Fin (n' + 1)) k},
      f.IsHomogeneous m → hom m (dehom f) = f)
    (hhom_add_same : ∀ (D : ℕ) (p q : MvPolynomial (Fin n') k),
      hom D (p + q) = hom D p + hom D q)
    (hhom_add_deg : ∀ (D E : ℕ) (p : MvPolynomial (Fin n') k),
      p.totalDegree ≤ D → hom (D + E) p = (X i₀) ^ E * hom D p)
    (hhom_mul : ∀ (D₁ D₂ : ℕ) (p₁ p₂ : MvPolynomial (Fin n') k),
      p₁.totalDegree ≤ D₁ → p₂.totalDegree ≤ D₂ →
      hom (D₁ + D₂) (p₁ * p₂) = hom D₁ p₁ * hom D₂ p₂)
    (hmem_Jaff_iff : ∀ p : MvPolynomial (Fin n') k,
      p ∈ Ideal.map dehom.toRingHom J ↔ ∀ D ≥ p.totalDegree, hom D p ∈ J)
    (za : MvPolynomial (Fin n') k ⧸ Ideal.map dehom.toRingHom J)
    (hdehom_LS : Ideal.Quotient.mk (Ideal.map dehom.toRingHom J) (dehom LS) = za)
    (hann_q : ∀ x ∈ Ideal.map (Ideal.Quotient.mk (Ideal.map dehom.toRingHom J))
        (Ideal.map dehom.toRingHom 𝔭),
      ∃ u ∉ Ideal.map (Ideal.Quotient.mk (Ideal.map dehom.toRingHom J))
        (Ideal.map dehom.toRingHom 𝔭),
        u * x ∈ Ideal.span ({za} : Set _))
    (m : ℕ) (f : MvPolynomial (Fin (n' + 1)) k) (hfm : f.IsHomogeneous m) (hf𝔭 : f ∈ 𝔭) :
    ∃ (s : ℕ) (u : MvPolynomial (Fin (n' + 1)) k),
      u.IsHomogeneous s ∧ u ∉ 𝔭 ∧ u * f ∈ J ⊔ Ideal.span ({LS} : Set _) := by
  classical
  let Jaff := Ideal.map dehom.toRingHom J
  let 𝔭_aff := Ideal.map dehom.toRingHom 𝔭
  let mkB := Ideal.Quotient.mk Jaff
  let 𝔮 := Ideal.map mkB 𝔭_aff
  have hx : mkB (dehom f) ∈ 𝔮 :=
    Ideal.mem_map_of_mem mkB (Ideal.mem_map_of_mem dehom.toRingHom hf𝔭)
  obtain ⟨ub, hub_not, hub_mem⟩ := hann_q (mkB (dehom f)) hx
  obtain ⟨up, rfl⟩ := Ideal.Quotient.mk_surjective ub
  rw [Ideal.mem_span_singleton] at hub_mem
  obtain ⟨wb, hwb⟩ := hub_mem
  obtain ⟨wp, rfl⟩ := Ideal.Quotient.mk_surjective wb
  have hdiff_Jaff : up * dehom f - dehom LS * wp ∈ Jaff := by
    have h1 : mkB up * mkB (dehom f) - za * mkB wp = 0 := sub_eq_zero.mpr hwb
    rw [← hdehom_LS] at h1
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [map_sub, map_mul, map_mul]; exact h1
  let D := max (up.totalDegree + m) (1 + wp.totalDegree)
  rw [hmem_Jaff_iff] at hdiff_Jaff
  have hdm : (dehom f).totalDegree ≤ m := hdehom_deg hfm
  have hdLS : (dehom LS).totalDegree ≤ 1 := hdehom_deg hLS_hom
  have hdeg_diff : (up * dehom f - dehom LS * wp).totalDegree ≤ D :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans ((add_le_add_right hdm _).trans (le_max_left _ _)))
      ((totalDegree_mul _ _).trans ((add_le_add_left hdLS _).trans (le_max_right _ _))))
  have hhom_J : hom D (up * dehom f - dehom LS * wp) ∈ J := hdiff_Jaff D hdeg_diff
  have hneg : hom D (-(dehom LS * wp)) = -hom D (dehom LS * wp) :=
    eq_neg_of_add_eq_zero_left (by
      rw [← hhom_add_same, neg_add_cancel]
      have h0 := hhom_add_same D 0 0; rw [add_zero] at h0
      exact add_left_cancel (h0.symm.trans (add_zero (hom D 0)).symm))
  have hsub_hom : hom D (up * dehom f - dehom LS * wp) =
      (X i₀) ^ (D - (up.totalDegree + m)) * hom up.totalDegree up * f -
        LS * ((X i₀) ^ (D - (1 + wp.totalDegree)) * hom wp.totalDegree wp) := by
    rw [sub_eq_add_neg, hhom_add_same, hneg, ← sub_eq_add_neg]
    congr 1
    · have he1 : D = (up.totalDegree + m) + (D - (up.totalDegree + m)) := by omega
      conv_lhs => rw [he1]
      rw [hhom_add_deg _ _ _ ((totalDegree_mul _ _).trans (add_le_add_right hdm _)),
        hhom_mul _ _ _ _ le_rfl hdm, hhom_dehom hfm, mul_assoc]
    · have he2 : D = (1 + wp.totalDegree) + (D - (1 + wp.totalDegree)) := by omega
      conv_lhs => rw [he2]
      rw [hhom_add_deg _ _ _ ((totalDegree_mul _ _).trans (add_le_add_left hdLS _)),
        hhom_mul _ _ _ _ hdLS le_rfl, hhom_dehom hLS_hom]; ring
  rw [hsub_hom] at hhom_J
  let u := (X i₀ : MvPolynomial (Fin (n' + 1)) k) ^ (D - (up.totalDegree + m)) *
    hom up.totalDegree up
  have hu_hom : u.IsHomogeneous (D - (up.totalDegree + m) + up.totalDegree) :=
    ((by simpa using (isHomogeneous_X k i₀).pow _ :
      ((X i₀ : MvPolynomial (Fin (n' + 1)) k) ^ (D - (up.totalDegree + m))).IsHomogeneous _)).mul
      (hhom_isHom _ _ le_rfl)
  have hu_not : u ∉ 𝔭 :=
    h𝔭_prime.mul_notMem (fun h => hL₀_not_𝔭 (h𝔭_prime.mem_of_pow_mem _ h)) fun hup =>
      hub_not (Ideal.mem_map_of_mem mkB
        (by simpa [hdehom_hom] using Ideal.mem_map_of_mem dehom.toRingHom hup))
  have huf : u * f ∈ J ⊔ Ideal.span ({LS} : Set _) := by
    have := Ideal.add_mem (J ⊔ Ideal.span ({LS} : Set _)) (Ideal.mem_sup_left hhom_J)
      (Ideal.mem_sup_right (Ideal.mul_mem_right
        ((X i₀) ^ (D - (1 + wp.totalDegree)) * hom wp.totalDegree wp) _ (Ideal.subset_span rfl)))
    simpa [u] using this
  exact ⟨_, u, hu_hom, hu_not, huf⟩

lemma lift_homog_ann_to_cone {k : Type u} [Field k] {n' : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin (n' + 1)) k)) (h𝔭_prime : 𝔭.IsPrime)
    (MS : Ideal (MvPolynomial (Fin (n' + 1)) k))
    (hann_S : ∀ (m : ℕ) (f : MvPolynomial (Fin (n' + 1)) k), f.IsHomogeneous m → f ∈ 𝔭 →
      ∃ (s : ℕ) (u : MvPolynomial (Fin (n' + 1)) k), u.IsHomogeneous s ∧ u ∉ 𝔭 ∧ u * f ∈ MS)
    (m : ℕ) (F : HomogRing k (n' + 1)) (hFm : F.IsHomogeneous m)
    (hF_coeffs : ∀ l : ℕ, (lastPolyEquiv k n' F).coeff l ∈ 𝔭) :
    ∃ (s : ℕ) (u : HomogRing k (n' + 1)),
      u.IsHomogeneous s ∧
      u ∉ Ideal.map (rename (Fin.castSucc : Fin (n' + 1) → Fin (n' + 2))).toRingHom 𝔭 ∧
      u * F ∈ Ideal.map (rename (Fin.castSucc : Fin (n' + 1) → Fin (n' + 2))).toRingHom MS := by
  classical
  let supp := (lastPolyEquiv k n' F).support
  choose sl ul hul_hom hul_not hul_MS using fun l : ℕ =>
    hann_S (m - l) ((lastPolyEquiv k n' F).coeff l)
      (lastPolyEquiv_coeff_isHomogeneous hFm) (hF_coeffs l)
  let uS : MvPolynomial (Fin (n' + 1)) k := ∏ l ∈ supp, ul l
  have huS_hom : uS.IsHomogeneous (∑ l ∈ supp, sl l) := by
    dsimp [uS]
    induction supp using Finset.induction_on with
    | empty => simpa using isHomogeneous_one _ k
    | @insert l s hls ih =>
        rw [Finset.prod_insert hls, Finset.sum_insert hls]; exact (hul_hom l).mul ih
  have hprod_mem : ∀ T : Finset ℕ, ∏ j ∈ T, ul j ∈ 𝔭 → ∃ j ∈ T, ul j ∈ 𝔭 := fun T => by
    induction T using Finset.induction_on with
    | empty => intro h1; exact (h𝔭_prime.one_notMem h1).elim
    | @insert a T haT ih =>
        rw [Finset.prod_insert haT]
        exact fun h => (h𝔭_prime.mem_or_mem h).elim
          (fun ha => ⟨a, Finset.mem_insert_self a T, ha⟩)
          (fun hT => let ⟨j, hj, hju⟩ := ih hT; ⟨j, Finset.mem_insert_of_mem hj, hju⟩)
  refine ⟨∑ l ∈ supp, sl l, rename Fin.castSucc uS, isHomogeneous_rename Fin.castSucc huS_hom,
    fun hin => by
      have h0 : uS ∈ 𝔭 := by
        simpa [lastPolyEquiv_rename] using (mem_map_rename_castSucc_iff 𝔭 _).mp hin 0
      obtain ⟨l, _, hl⟩ := hprod_mem supp h0
      exact hul_not l hl, ?_⟩
  rw [mem_map_rename_castSucc_iff]
  intro l
  rw [map_mul, lastPolyEquiv_rename, Polynomial.coeff_C_mul]
  by_cases hl : l ∈ supp
  · dsimp only [uS]
    rw [← Finset.mul_prod_erase supp ul hl, mul_comm (ul l), mul_assoc]
    exact MS.mul_mem_left _ (hul_MS l)
  · rw [Polynomial.notMem_support_iff.mp hl, mul_zero]; exact MS.zero_mem

lemma main_at_last {k : Type u} [Field k] [IsAlgClosed k] {n' r d : ℕ}
    (hd : 1 < d) (Y : Set (ProjSpace k (n' + 1)))
    (hY : IsProjVariety Y) (hdeg : HasProjDegree Y r d)
    (P₀ : ProjSpace k (n' + 1))
    (hP₀ : P₀ = Projectivization.mk k (Pi.single (Fin.last (n' + 1)) 1)
      (Pi.single_ne_zero_iff.mpr one_ne_zero))
    (hP₀Y : P₀ ∈ Y) :
    ∃ L : HomogRing k (n' + 1),
      IsHyperplaneForm L ∧
      P₀ ∈ projHyperplane L ∧
      ¬ (Y ⊆ projHyperplane L) ∧
      ∀ W ∈ projIrreducibleComponents (joinCone Y P₀ ∩ projHyperplane L),
        HasUnitIntersectionMult (joinCone Y P₀) L W := by
  classical
  haveI : Infinite k := IsAlgClosed.instInfinite
  let S := MvPolynomial (Fin (n' + 1)) k
  let ι : S →ₐ[k] HomogRing k (n' + 1) := rename Fin.castSucc
  obtain ⟨hIY_prime, hIY_irr, hY_eq⟩ := homogIdeal_isPrime_of_isProjVariety hY
  have hIY_hom : IsHomogIdeal (homogIdeal Y) := isHomogIdeal_homogIdeal Y
  have hP₀_cast : ∀ i : Fin (n' + 1), P₀.rep (Fin.castSucc i) = 0 := by
    intro i
    have hmk : Projectivization.mk k P₀.rep P₀.rep_nonzero =
        Projectivization.mk k (Pi.single (Fin.last (n' + 1)) (1 : k))
          (Pi.single_ne_zero_iff.mpr one_ne_zero) := (Projectivization.mk_rep P₀).trans hP₀
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).mp hmk
    have hci := congrFun hc (Fin.castSucc i)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i), mul_zero] at hci
    exact hci.symm
  -- Step 1: Y \ {P₀} is nonempty (since d > 1)!
  have hY_diff_ne : ∃ Q₀ ∈ Y, Q₀ ≠ P₀ := by
    by_contra hall; push_neg at hall
    have hall_x : ∀ i : Fin (n' + 1), (X (Fin.castSucc i) : HomogRing k (n' + 1)) ∈ homogIdeal Y :=
      fun i => Ideal.subset_span ⟨⟨1, isHomogeneous_X _ _⟩, fun Q hQ => by
        rw [hall Q hQ]; simpa using hP₀_cast i⟩
    refine not_deg_gt_one_of_two_generators hd hIY_hom hIY_prime hdeg
      (X (Fin.last (n' + 1))) (X (Fin.last (n' + 1)))
      (isHomogeneous_X _ _) (isHomogeneous_X _ _) fun i => ?_
    refine Fin.lastCases ⟨1, 0, by simp⟩ (fun j => ⟨0, 0, by simpa using hall_x j⟩) i
  obtain ⟨Q₀, hQ₀Y, hQ₀P⟩ := hY_diff_ne
  -- Step 2: Projected ideal J = I(Y) ∩ S and cone ideal I_C = J · R = I(joinCone Y P₀)!
  let J : Ideal S := (homogIdeal Y).comap ι.toRingHom
  have hJ_prime : J.IsPrime := hIY_prime.comap ι.toRingHom
  have hJ_hom : ∀ m : ℕ, ∀ f ∈ J, homogeneousComponent m f ∈ J := by
    intro m f hf
    change ι (homogeneousComponent m f) ∈ homogIdeal Y
    have hcomp : homogeneousComponent m (ι f) = ι (homogeneousComponent m f) := by
      have hsum := (sum_homogeneousComponent f).symm
      have hne0 : ∀ l : ℕ, l ≠ m → homogeneousComponent m (ι (homogeneousComponent l f)) = 0 :=
        fun l hlm => by
          ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
          · by_contra hne
            have := isHomogeneous_degree (isHomogeneous_rename Fin.castSucc
              (homogeneousComponent_isHomogeneous l f)) hne
            omega
          · rfl
      conv_lhs => rw [hsum, map_sum, map_sum]
      by_cases hm : m < f.totalDegree + 1
      · rw [Finset.sum_eq_single m]
        · exact homogeneousComponent_of_isHomogeneous (isHomogeneous_rename Fin.castSucc
            (homogeneousComponent_isHomogeneous m f))
        · exact fun l _ hlm => hne0 l hlm
        · exact fun h => (h (Finset.mem_range.mpr hm)).elim
      · have h0 : homogeneousComponent m f = 0 := by
          ext x; rw [coeff_homogeneousComponent, coeff_zero]; split_ifs with hwx
          · by_contra hne; have : x.degree ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hne); omega
          · rfl
        rw [h0, map_zero]
        exact Finset.sum_eq_zero fun l hl => hne0 l (by rw [Finset.mem_range] at hl; omega)
    exact hcomp ▸ (isHomogIdeal_iff _).mp hIY_hom m (ι f) hf
  have hQ₀_cast_ne : (fun i : Fin (n' + 1) => Q₀.rep (Fin.castSucc i)) ≠ 0 := by
    intro h0
    apply hQ₀P
    have hlast : Q₀.rep (Fin.last (n' + 1)) ≠ 0 := by
      intro hl
      apply Q₀.rep_nonzero
      ext i; refine Fin.lastCases hl (fun j => congrFun h0 j) i
    have hprop : Q₀.rep = Q₀.rep (Fin.last (n' + 1)) • Pi.single (Fin.last (n' + 1)) (1 : k) := by
      ext i; refine Fin.lastCases (by simp)
        (fun j => by simp [congrFun h0 j, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]) i
    rw [← Projectivization.mk_rep Q₀, hP₀, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 _ hlast, hprop.symm⟩
  have hJ_irr : ¬ irrIdeal k n' ≤ J := by
    intro hle
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hQ₀_cast_ne
    have hXi : (X (Fin.castSucc i) : HomogRing k (n' + 1)) ∈ homogIdeal Y := by
      have h1 : ι (X i) ∈ homogIdeal Y := hle (Ideal.subset_span ⟨i, rfl⟩); rwa [show ι (X i) = X (Fin.castSucc i) from rename_X _ _] at h1
    exact hi (by simpa using (subset_projZeroLocus_homogIdeal Y hQ₀Y) _ hXi 1 (isHomogeneous_X _ _))
  let IC : Ideal (HomogRing k (n' + 1)) := Ideal.map ι.toRingHom J
  have hIC_prime : IC.IsPrime := isPrime_map_rename_castSucc hJ_prime
  have hIC_hom : IsHomogIdeal IC := isHomogIdeal_map_rename_castSucc hJ_hom
  have hIC_eq : homogIdeal (joinCone Y P₀) = IC :=
    joinCone_homogIdeal_at_last Y P₀ hP₀ (by rw [← projClosure_eq_projZeroLocus_homogIdeal]; exact letI := projZariskiTopology k (n' + 1); hY.1.closure_eq) Q₀ hQ₀Y hQ₀P hP₀_cast hIC_hom hIC_prime
  have hX_eq : joinCone Y P₀ = projZeroLocus IC := by
    rw [joinCone, projClosure_eq_projZeroLocus_homogIdeal, ← homogIdeal_projClosure, ← joinCone,
      hIC_eq]
  -- Step 3: Pick i₀ : Fin (n' + 1) with L₀ = X i₀ ∉ J, and dehomogenize S ⧸ J at X i₀ = 1!
  have hex_i₀ : ∃ i₀ : Fin (n' + 1), (X i₀ : S) ∉ J := by
    by_contra hall; push_neg at hall
    exact hJ_irr (Ideal.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hall i)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let L₀ : S := X i₀
  let dehom : S →ₐ[k] MvPolynomial (Fin n') k :=
    aeval fun i =>
      if h : i = i₀ then 1
      else X (Classical.choose (Fin.exists_succAbove_eq h))
  have hdehom_L₀ : dehom L₀ = 1 := by change aeval _ (X i₀) = 1; simp
  have hdehom_succ : ∀ j : Fin n', dehom (X (i₀.succAbove j)) = X j := fun j => by
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    change aeval _ (X (i₀.succAbove j)) = X j
    rw [aeval_X, dif_neg hne]
    exact congrArg X (Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne)))
  -- Homogenization of p ∈ MvPolynomial (Fin n') k of totalDegree ≤ D
  let hom (D : ℕ) (p : MvPolynomial (Fin n') k) : S :=
    ∑ e ∈ p.support,
      monomial (e.embDomain ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ +
        Finsupp.single i₀ (D - (e.sum fun _ c => c))) (coeff e p)
  have hhom_isHom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k), p.totalDegree ≤ D →
      (hom D p).IsHomogeneous D := by
    intro D p hpD d hd
    simp only [hom] at hd
    rw [coeff_sum] at hd
    obtain ⟨e, hep, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq
      have hle : (e.sum fun _ c => c) ≤ D := (le_totalDegree hep).trans hpD
      change (Finsupp.weight 1) _ = D
      rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_embDomain,
        Finsupp.sum_single_index (by simp)]
      simp only [Pi.one_apply, smul_eq_mul, mul_one]
      omega
    · exact (hne rfl).elim
  have hdehom_hom : ∀ (D : ℕ) (p : MvPolynomial (Fin n') k), dehom (hom D p) = p := by
    intro D p
    simp only [hom, map_sum]
    conv_rhs => rw [as_sum p]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_one (coeff e p), ← monomial_mul, map_mul]
    have h1 : dehom (monomial (Finsupp.single i₀ (D - (e.sum fun _ c => c))) 1) = 1 := by
      rw [← X_pow_eq_monomial, map_pow, show dehom (X i₀) = 1 from hdehom_L₀, one_pow]
    rw [h1, mul_one, monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod_embDomain]
    change C (coeff e p) * dehom (∏ a ∈ e.support, X (i₀.succAbove a) ^ e a) = _
    rw [map_prod]
    rw [mul_one (coeff e p)]
    have hrhs : monomial e (coeff e p) = C (coeff e p) * e.prod (fun j c => X j ^ c) := monomial_eq
    conv_rhs => rw [hrhs]
    simp only [Finsupp.prod]
    exact congrArg (C (coeff e p) * ·) (Finset.prod_congr rfl fun j _ => by rw [map_pow, hdehom_succ])
  have hhom_dehom : ∀ {m : ℕ} {f : S}, f.IsHomogeneous m → hom m (dehom f) = f := by
    intro m f hfm
    have hfeq : f = ∑ d ∈ f.support, monomial d (coeff d f) := (as_sum f)
    -- Show every homogeneous f of degree m satisfies L₀^0 * f = hom m (dehom f)
    have hterm : ∀ d ∈ f.support, dehom (monomial d (coeff d f)) =
        monomial (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn) (coeff d f) :=
      fun d _ => dehom_monomial_eq i₀ d (coeff d f)
    have hre : ∀ d ∈ f.support,
        (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn).embDomain
          ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ +
        Finsupp.single i₀ (m - ((d.comapDomain i₀.succAbove
          Fin.succAbove_right_injective.injOn).sum fun _ c => c)) = d := by
      intro d hd
      have hdm : (d.sum fun _ c => c) = m := by
        have h1 : d.degree = m := isHomogeneous_degree hfm (mem_support_iff.mp hd)
        rw [Finsupp.sum]; exact h1
      have hsum_split : ((d.comapDomain i₀.succAbove
          Fin.succAbove_right_injective.injOn).sum fun _ c => c) + d i₀ = m := by
        rw [← hdm, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
          Fin.sum_univ_succAbove _ i₀, add_comm]
        simp
      ext i
      by_cases hi : i = i₀
      · subst hi
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.embDomain_notin_range _ _ _ (by simp [Fin.succAbove_ne])]
        omega
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succAbove_ne i₀ j), add_zero]
        exact (Finsupp.embDomain_apply_self
          (⟨i₀.succAbove, Fin.succAbove_right_injective⟩ : Fin n' ↪ Fin (n' + 1))
          (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn) j).trans
          (Finsupp.comapDomain_apply _ _ _ _)
    have hhom_add : ∀ p q : MvPolynomial (Fin n') k, hom m (p + q) = hom m p + hom m q := by
      intro p q
      simp only [hom]
      have hsubp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
      have hsubq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
      have hsubpq : (p + q).support ⊆ p.support ∪ q.support := support_add
      rw [Finset.sum_subset hsubpq (fun e _ he => by simp [notMem_support_iff.mp he]),
        Finset.sum_subset hsubp (fun e _ he => by simp [notMem_support_iff.mp he]),
        Finset.sum_subset hsubq (fun e _ he => by simp [notMem_support_iff.mp he]),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [coeff_add, map_add]
    have hdehom_sum : dehom f = ∑ d ∈ f.support,
        monomial (d.comapDomain i₀.succAbove Fin.succAbove_right_injective.injOn) (coeff d f) := by
      conv_lhs => rw [hfeq, map_sum]
      exact Finset.sum_congr rfl hterm
    rw [hdehom_sum]
    conv_rhs => rw [hfeq]
    have hhom_finset : ∀ (T : Finset (Fin (n' + 1) →₀ ℕ))
        (g : (Fin (n' + 1) →₀ ℕ) → MvPolynomial (Fin n') k),
        hom m (∑ d ∈ T, g d) = ∑ d ∈ T, hom m (g d) := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp [hom]
      | @insert a T haT ih => rw [Finset.sum_insert haT, hhom_add, ih, Finset.sum_insert haT]
    rw [hhom_finset]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hc : coeff d f ≠ 0 := mem_support_iff.mp hd
    change (∑ e ∈ (monomial _ (coeff d f)).support, _) = monomial d (coeff d f)
    rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl, hre d hd]
  have hhom_add_deg : ∀ (D₁ D₂ : ℕ) (p : MvPolynomial (Fin n') k),
      p.totalDegree ≤ D₁ → hom (D₁ + D₂) p = L₀ ^ D₂ * hom D₁ p := by
    intro D₁ D₂ p hp
    change (∑ e ∈ p.support, _) = L₀ ^ D₂ * ∑ e ∈ p.support, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hle : (e.sum fun _ c => c) ≤ D₁ := (le_totalDegree he).trans hp
    have hexp : D₁ + D₂ - (e.sum fun _ c => c) = D₂ + (D₁ - (e.sum fun _ c => c)) := by omega
    have hL : L₀ ^ D₂ = monomial (Finsupp.single i₀ D₂) (1 : k) := by
      rw [show L₀ = X i₀ from rfl, X_pow_eq_monomial]
    rw [hL, monomial_mul, one_mul, hexp, Finsupp.single_add]
    exact congrArg (monomial · (coeff e p)) (by abel)
  have hhom_mul : ∀ (D₁ D₂ : ℕ) (p₁ p₂ : MvPolynomial (Fin n') k),
      p₁.totalDegree ≤ D₁ → p₂.totalDegree ≤ D₂ →
      hom (D₁ + D₂) (p₁ * p₂) = hom D₁ p₁ * hom D₂ p₂ := by
    intro D₁ D₂ p₁ p₂ h₁ h₂
    have hprod_hom : (hom D₁ p₁ * hom D₂ p₂).IsHomogeneous (D₁ + D₂) :=
      (hhom_isHom D₁ p₁ h₁).mul (hhom_isHom D₂ p₂ h₂)
    rw [← hhom_dehom hprod_hom, map_mul, hdehom_hom, hdehom_hom]
  have hhom_add_same : ∀ (D : ℕ) (p₁ p₂ : MvPolynomial (Fin n') k),
      hom D (p₁ + p₂) = hom D p₁ + hom D p₂ := by
    intro D p₁ p₂
    simp only [hom]
    rw [Finset.sum_subset support_add (fun e _ he => by simp [notMem_support_iff.mp he]),
      Finset.sum_subset (@Finset.subset_union_left _ _ p₁.support p₂.support) (fun e _ he => by simp [notMem_support_iff.mp he]),
      Finset.sum_subset (@Finset.subset_union_right _ _ p₁.support p₂.support) (fun e _ he => by simp [notMem_support_iff.mp he]),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [coeff_add, map_add]
  -- Dehomogenized ideal Jaff = map dehom J is prime in MvPolynomial (Fin n') k!
  have hdehom_surj : Function.Surjective dehom := fun p => ⟨hom p.totalDegree p, hdehom_hom _ p⟩
  let Jaff : Ideal (MvPolynomial (Fin n') k) := Ideal.map dehom.toRingHom J
  have hmem_Jaff_iff : ∀ p : MvPolynomial (Fin n') k,
      p ∈ Jaff ↔ ∀ D ≥ p.totalDegree, hom D p ∈ J := by
    intro p
    constructor
    · intro hp
      rw [Ideal.mem_map_iff_of_surjective dehom.toRingHom hdehom_surj] at hp
      obtain ⟨f, hfJ, rfl⟩ := hp
      have hhom_f : hom f.totalDegree (dehom f) ∈ J := by
        have hsum : dehom f = ∑ m ∈ Finset.range (f.totalDegree + 1),
            dehom (homogeneousComponent m f) := by
          conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
        rw [hsum]
        have hfs : ∀ (T : Finset ℕ) (g : ℕ → MvPolynomial (Fin n') k),
            hom f.totalDegree (∑ m ∈ T, g m) = ∑ m ∈ T, hom f.totalDegree (g m) := by
          intro T g; induction T using Finset.induction_on with
          | empty => simp [hom]
          | @insert a T haT ih =>
              rw [Finset.sum_insert haT, hhom_add_same, ih, Finset.sum_insert haT]
        rw [hfs]
        refine J.sum_mem fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hdeg_m : (dehom (homogeneousComponent m f)).totalDegree ≤ m :=
          (dehom_totalDegree_le i₀ (homogeneousComponent m f)).trans (Finset.sup_le fun d hd =>
            le_of_eq (isHomogeneous_degree (homogeneousComponent_isHomogeneous m f) (mem_support_iff.mp hd)))
        have hexp : f.totalDegree = m + (f.totalDegree - m) := by omega
        rw [hexp, hhom_add_deg m (f.totalDegree - m) _ hdeg_m,
          hhom_dehom (homogeneousComponent_isHomogeneous m f)]
        exact J.mul_mem_left _ (hJ_hom m f hfJ)
      intro D hD
      by_cases hle : f.totalDegree ≤ D
      · have hexp : D = f.totalDegree + (D - f.totalDegree) := by omega
        have hdt : (dehom f).totalDegree ≤ f.totalDegree := dehom_totalDegree_le i₀ f
        have hD_eq : hom D (dehom.toRingHom f) =
            hom (f.totalDegree + (D - f.totalDegree)) (dehom f) := congrArg (hom · (dehom f)) hexp
        rw [hD_eq, hhom_add_deg f.totalDegree (D - f.totalDegree) (dehom f) hdt]
        exact J.mul_mem_left _ hhom_f
      · have hexp : f.totalDegree = D + (f.totalDegree - D) := by omega
        have hmul_in : L₀ ^ (f.totalDegree - D) * hom D (dehom f) ∈ J := by
          have heq : hom f.totalDegree (dehom f) =
              L₀ ^ (f.totalDegree - D) * hom D (dehom f) :=
            (congrArg (hom · (dehom f)) hexp).trans
              (hhom_add_deg D (f.totalDegree - D) (dehom f) hD)
          exact heq ▸ hhom_f
        rcases hJ_prime.mul_mem_iff_mem_or_mem.mp hmul_in with hLpow | hhomD
        · exact (hi₀ (hJ_prime.mem_of_pow_mem _ hLpow)).elim
        · exact hhomD
    · intro hp
      exact (hdehom_hom p.totalDegree p) ▸ Ideal.mem_map_of_mem dehom.toRingHom (hp p.totalDegree le_rfl)
  have hhom_mem_J_iff : ∀ {m : ℕ} {f : S}, f.IsHomogeneous m → (f ∈ J ↔ dehom f ∈ Jaff) := by
    intro m f hfm
    constructor
    · exact fun hf => Ideal.mem_map_of_mem _ hf
    · intro hf
      rw [hmem_Jaff_iff] at hf
      have h1 := hf (max m (dehom f).totalDegree) (le_max_right _ _)
      have h2 : hom (m + (max m (dehom f).totalDegree)) (dehom f) ∈ J := by
        have := hhom_add_deg (max m (dehom f).totalDegree) m (dehom f) (le_max_right _ _)
        rw [add_comm] at this; rw [this]; exact J.mul_mem_left _ h1
      -- Direct: f = hom m (dehom f), and (dehom f).totalDegree ≤ m!
      have hdm : (dehom f).totalDegree ≤ m :=
        (dehom_totalDegree_le i₀ f).trans (Finset.sup_le fun d hd =>
          le_of_eq (isHomogeneous_degree hfm (mem_support_iff.mp hd)))
      have := hf m hdm
      rwa [hhom_dehom hfm] at this
  have hJaff_prime : Jaff.IsPrime := by
    refine ⟨fun ht => hi₀ ?_, fun {p₁ p₂} h12 => ?_⟩
    · have h1 : (1 : MvPolynomial (Fin n') k) ∈ Jaff := ht ▸ trivial
      rw [← hdehom_L₀] at h1
      exact (hhom_mem_J_iff (isHomogeneous_X k i₀)).mpr h1
    · rw [hmem_Jaff_iff] at h12
      have hmul := h12 (p₁.totalDegree + p₂.totalDegree) (totalDegree_mul p₁ p₂)
      rw [hhom_mul _ _ _ _ le_rfl le_rfl] at hmul
      exact (hJ_prime.mem_or_mem hmul).imp
        (fun h => by have := Ideal.mem_map_of_mem dehom.toRingHom h; change dehom _ ∈ _ at this; rwa [hdehom_hom] at this)
        (fun h => by have := Ideal.mem_map_of_mem dehom.toRingHom h; change dehom _ ∈ _ at this; rwa [hdehom_hom] at this)
  -- Step 4: Let B = MvPolynomial (Fin n') k ⧸ Jaff; show ∃ j : Fin n', y j ∉ k!
  letI : Jaff.IsPrime := hJaff_prime
  let B := MvPolynomial (Fin n') k ⧸ Jaff
  haveI : IsDomain B := Ideal.Quotient.isDomain Jaff
  let mkB : MvPolynomial (Fin n') k →ₐ[k] B := Ideal.Quotient.mkₐ k Jaff
  let y : Fin n' → B := fun j => mkB (X j)
  have hBgen : Algebra.adjoin k (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ q : MvPolynomial (Fin n') k, mkB q ∈ Algebra.adjoin k (Set.range y) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => simpa using Algebra.algebraMap_mem _ c
      | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X p₁ j h₁ => rw [map_mul]; exact mul_mem h₁ (Algebra.subset_adjoin ⟨j, rfl⟩)
    exact hmem p
  have hy_not_k : ∃ j : Fin n', y j ∉ Set.range (algebraMap k B) := by
    by_contra hall; push_neg at hall
    choose c hc using hall
    have hlin_J : ∀ j : Fin n', X (i₀.succAbove j) - C (c j) * L₀ ∈ J := fun j => by
      have hhom1 : (X (i₀.succAbove j) - C (c j) * L₀).IsHomogeneous 1 := by
        rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
        exact (isHomogeneous_X _ _).add ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
      rw [hhom_mem_J_iff hhom1, map_sub, map_mul, show dehom (C (c j)) = C (c j) by change aeval _ (C (c j)) = _; rw [aeval_C, algebraMap_eq], hdehom_succ, hdehom_L₀, mul_one]
      exact Ideal.Quotient.eq.mp (hc j).symm
    refine not_deg_gt_one_of_two_generators hd hIY_hom hIY_prime hdeg
      (X (Fin.castSucc i₀)) (X (Fin.last (n' + 1)))
      (isHomogeneous_X _ _) (isHomogeneous_X _ _) fun i => ?_
    refine Fin.lastCases ⟨0, 1, by simp⟩ (fun l => ?_) i
    by_cases hli : l = i₀
    · subst hli; exact ⟨1, 0, by simp⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli
      refine ⟨c j, 0, ?_⟩
      have hj := (show ι (X (i₀.succAbove j) - C (c j) * L₀) ∈ homogIdeal Y from hlin_J j)
      have hjeq : ι (X (i₀.succAbove j) - C (c j) * L₀) = X (Fin.castSucc (i₀.succAbove j)) - (C (c j) * X (Fin.castSucc i₀) + C 0 * X (Fin.last (n' + 1))) := by
        change rename Fin.castSucc (X (i₀.succAbove j) - C (c j) * X i₀) = _
        rw [map_sub, map_mul, rename_X, rename_C, rename_X, map_zero, zero_mul, add_zero]
      rwa [← hjeq]
  -- Step 5: Pick L₁ = ∑ c_j X (i₀.succAbove j) outside badSubspace and outside all non-irrelevant
  -- minimal primes of J ⊔ Ideal.span {L₀}!
  let K := FractionRing B
  let ιB : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hKgen : IntermediateField.adjoin k (Set.range (ιB ∘ y)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hmem : ∀ b : B, ιB b ∈ IntermediateField.adjoin k (Set.range (ιB ∘ y)) := fun b =>
      Algebra.adjoin_induction
        (fun _ ⟨j, hj⟩ => by subst hj; exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
        (fun c => by simpa using IntermediateField.algebraMap_mem _ c)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact mul_mem ha hb)
        (show b ∈ Algebra.adjoin k (Set.range y) from hBgen.symm ▸ trivial)
    exact div_mem (hmem num) (hmem den)
  have hyK_not_k : ∃ j : Fin n', (ιB ∘ y) j ∉ Set.range (algebraMap k K) := by
    obtain ⟨j, hj⟩ := hy_not_k
    refine ⟨j, ?_⟩
    rintro ⟨c, hc⟩
    exact hj ⟨c, IsFractionRing.injective B K (by change algebraMap B K (algebraMap k B c) = algebraMap B K (y j); exact hc)⟩
  obtain ⟨j_good, hj_good⟩ := exists_not_mem_badSubspace (ιB ∘ y) hKgen hyK_not_k
  let badPrimes : Set (Ideal S) :=
    {𝔭 ∈ (J ⊔ Ideal.span ({L₀} : Set S)).minimalPrimes | ¬ irrIdeal k n' ≤ 𝔭}
  have hbadP_fin : badPrimes.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing S _).subset fun _ h => h.1
  letI : Finite badPrimes := hbadP_fin.to_subtype
  let linMap : (Fin n' → k) →ₗ[k] S :=
    { toFun := fun c => ∑ j : Fin n', C (c j) * X (i₀.succAbove j)
      map_add' := fun c₁ c₂ => by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc, ← Finset.mul_sum]; rw [Algebra.smul_def, algebraMap_eq] }
  let linK : (Fin n' → k) →ₗ[k] K :=
    { toFun := fun c => ∑ j : Fin n', c j • ιB (y j)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  let Wfam : Option badPrimes → Submodule k (Fin n' → k)
    | none => Submodule.comap linK (badSubspace k K)
    | some 𝔭 => Submodule.comap linMap (𝔭.1.restrictScalars k)
  have hWfam_ne : ∀ o : Option badPrimes, Wfam o ≠ ⊤ := by
    rintro (none | ⟨𝔭, h𝔭_min, h𝔭_irr⟩)
    · intro ht
      have hmem : Pi.single j_good (1 : k) ∈ Wfam none := ht.symm ▸ trivial
      apply hj_good
      simpa [Wfam, linK, Pi.single_apply] using hmem
    · intro ht
      apply h𝔭_irr
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi; exact h𝔭_min.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hmem : Pi.single j (1 : k) ∈ Wfam (some ⟨𝔭, h𝔭_min, h𝔭_irr⟩) := ht.symm ▸ trivial
        simpa [Wfam, linMap, Pi.single_apply] using hmem
  obtain ⟨c, hc⟩ := exists_not_mem_iUnion_subspaces Wfam hWfam_ne
  let L₁ : S := linMap c
  have hL₁_hom : L₁.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  let z₁ : B := mkB (dehom L₁)
  have hz₁_eq : ιB z₁ = linK c := by
    change ιB (mkB (dehom (∑ j : Fin n', C (c j) * X (i₀.succAbove j)))) =
        ∑ j : Fin n', c j • ιB (y j)
    simp only [map_sum, map_mul, show ∀ a : k, dehom (C a) = C a from fun a => by
      change aeval _ (C a) = _; rw [aeval_C, algebraMap_eq], hdehom_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, ← AlgHom.commutes ιB (c j)]; rfl
  have hz₁_good : algebraMap B K z₁ ∉ badSubspace k K := by
    change ιB z₁ ∉ badSubspace k K
    rw [hz₁_eq]; exact hc none
  -- Step 6: Pick scalar a : k by Seidenberg generic reducedness of B / (z₁ - a)!
  obtain ⟨a, hza_ne, hza_red⟩ := exists_scalar_generic_reduced y hBgen z₁ hz₁_good
  let LS : S := L₁ - C a * L₀
  have hLS_hom : LS.IsHomogeneous 1 := by
    rw [show LS = L₁ + C (-a) * L₀ by simp [LS, sub_eq_add_neg, neg_mul]]
    exact hL₁_hom.add (isHomogeneous_C_mul _ (isHomogeneous_X _ _))
  have hdehom_LS : mkB (dehom LS) = z₁ - algebraMap k B a := by
    change mkB (dehom (L₁ - C a * L₀)) = z₁ - algebraMap k B a; rw [map_sub, map_mul, aeval_C, hdehom_L₀, mul_one, map_sub]; simp [z₁]
  have hLS_not_J : LS ∉ J := by
    rw [hhom_mem_J_iff hLS_hom]
    intro hin
    exact hza_ne (hdehom_LS ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hin)
  let L : HomogRing k (n' + 1) := ι LS
  have hL_hom : L.IsHomogeneous 1 := isHomogeneous_rename Fin.castSucc hLS_hom
  have hL_ne : L ≠ 0 := fun h0 => hLS_not_J (by
    have : LS = 0 := rename_injective _ (Fin.castSucc_injective _) (by simpa [L, ι] using h0)
    simp [this])
  refine ⟨L, ⟨hL_ne, hL_hom⟩, ?_, ?_, ?_⟩
  · -- P₀ ∈ projHyperplane L
    intro F hF m hFm
    obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [map_mul, show eval P₀.rep L = 0 from by
      rw [eval_rename, show P₀.rep ∘ Fin.castSucc = 0 from funext hP₀_cast]
      simpa using isHomogeneous_eval_smul hLS_hom (0 : k) 0, mul_zero]
  · -- ¬ (Y ⊆ projHyperplane L)
    intro hsub
    have hL_IY : L ∈ homogIdeal Y :=
      Ideal.subset_span ⟨⟨1, hL_hom⟩, fun Q hQY =>
        hsub hQY L (Ideal.subset_span rfl) 1 hL_hom⟩
    exact hLS_not_J hL_IY
  · -- Every irreducible component W of joinCone Y P₀ ∩ projHyperplane L has multiplicity 1!
    intro W hW
    have hXH : joinCone Y P₀ ∩ projHyperplane L = projZeroLocus (IC ⊔ Ideal.span {L}) := by
      rw [hX_eq, projHyperplane, projZeroLocus_sup hIC_hom (isHomogIdeal_span_singleton hL_hom)]
    rw [hXH] at hW
    letI : GradedAlgebra (homogGrading k (n' + 1)) := MvPolynomial.gradedAlgebra
    have hM_hom : IsHomogIdeal (IC ⊔ Ideal.span {L}) :=
      Ideal.IsHomogeneous.sup hIC_hom (isHomogIdeal_span_singleton hL_hom)
    obtain ⟨h𝔓_prime, h𝔓_irr, h𝔓_min⟩ :=
      mem_projIrreducibleComponents_minimalPrimes hM_hom hW
    let 𝔓 := homogIdeal W
    refine ⟨h𝔓_prime, ?_⟩
    letI : 𝔓.IsPrime := h𝔓_prime
    -- Show IC ⊔ Ideal.span {L} = Ideal.map ι (J ⊔ Ideal.span {LS})
    let MS : Ideal S := J ⊔ Ideal.span {LS}
    have hM_map : IC ⊔ Ideal.span {L} = Ideal.map ι.toRingHom MS := by
      simp [MS, Ideal.map_sup, IC, Ideal.map_span, L]
    -- 𝔭 = 𝔓.comap ι is a minimal prime of MS, and 𝔓 = Ideal.map ι 𝔭!
    let 𝔭 : Ideal S := 𝔓.comap ι.toRingHom
    have h𝔭_prime : 𝔭.IsPrime := h𝔓_prime.comap ι.toRingHom
    have hMS_le_𝔭 : MS ≤ 𝔭 := by
      rw [← Ideal.map_le_iff_le_comap, ← hM_map]; exact h𝔓_min.1.2
    have hmap_𝔭_le : Ideal.map ι.toRingHom 𝔭 ≤ 𝔓 := Ideal.map_comap_le
    have h𝔓_eq : 𝔓 = Ideal.map ι.toRingHom 𝔭 :=
      le_antisymm (h𝔓_min.2 ⟨isPrime_map_rename_castSucc h𝔭_prime,
        hM_map ▸ Ideal.map_mono hMS_le_𝔭⟩ hmap_𝔭_le) hmap_𝔭_le
    have h𝔭_min : 𝔭 ∈ MS.minimalPrimes := by
      refine ⟨⟨h𝔭_prime, hMS_le_𝔭⟩, fun 𝔭₀ ⟨hp₀, hMS₀⟩ hle₀ => ?_⟩
      have h1 : IC ⊔ Ideal.span {L} ≤ Ideal.map ι.toRingHom 𝔭₀ :=
        hM_map ▸ Ideal.map_mono hMS₀
      have h2 : 𝔓 = Ideal.map ι.toRingHom 𝔭 := h𝔓_eq
      have h𝔓_le : 𝔓 ≤ Ideal.map ι.toRingHom 𝔭₀ :=
        h𝔓_min.2 ⟨isPrime_map_rename_castSucc hp₀, h1⟩ ((Ideal.map_mono hle₀).trans h2.symm.le)
      intro f hf
      have hF : ι f ∈ Ideal.map ι.toRingHom 𝔭₀ := h𝔓_le hf
      rw [mem_map_rename_castSucc_iff] at hF
      have hF0 := hF 0; rwa [show ι f = rename Fin.castSucc f from rfl, lastPolyEquiv_rename, Polynomial.coeff_C_zero] at hF0
    -- Show ¬ (irrIdeal k n' ≤ 𝔭) and L₀ ∉ 𝔭 using Krull's principal ideal theorem in S ⧸ J!
    have hht_𝔭 : (Ideal.map (Ideal.Quotient.mk J) 𝔭).height ≤ 1 := by
      let QJ := S ⧸ J
      let mkJ := Ideal.Quotient.mk J
      let Pbar : Ideal QJ := Ideal.map mkJ 𝔭
      have hcomap_P : Pbar.comap mkJ = 𝔭 := by
        ext f; simp only [Pbar, Ideal.mem_comap]
        refine ⟨fun hf => ?_, Ideal.mem_map_of_mem mkJ⟩
        rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective] at hf
        obtain ⟨g, hg, hgf⟩ := hf
        simpa using 𝔭.add_mem hg ((le_sup_left.trans hMS_le_𝔭) (Ideal.Quotient.eq.mp hgf.symm))
      have hPbar_prime : Pbar.IsPrime := by
        refine ⟨fun ht => h𝔭_prime.ne_top (by rw [← hcomap_P, ht]; rfl), fun {x y} hxy => ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        have : x * y ∈ 𝔭 := by rw [← hcomap_P, Ideal.mem_comap, map_mul]; exact hxy
        exact (h𝔭_prime.mem_or_mem this).imp (Ideal.mem_map_of_mem mkJ) (Ideal.mem_map_of_mem mkJ)
      have hPbar_min : Pbar ∈ (Ideal.span ({mkJ LS} : Set QJ)).minimalPrimes := by
        refine ⟨⟨hPbar_prime, Ideal.span_singleton_le_iff_mem _ |>.mpr
          (Ideal.mem_map_of_mem mkJ (hMS_le_𝔭 (Ideal.mem_sup_right (Ideal.subset_span rfl))))⟩, ?_⟩
        intro Q₀ ⟨hQ₀p, hLS₀⟩ hQ₀le
        have hQ₀_min := h𝔭_min.2 ⟨hQ₀p.comap mkJ, sup_le
          (fun f hf => show mkJ f ∈ Q₀ by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]; exact Q₀.zero_mem)
          (Ideal.span_singleton_le_iff_mem _ |>.mpr (hLS₀ (Ideal.subset_span rfl)))⟩
          (fun f hf => hcomap_P ▸ hQ₀le hf)
        intro z hz
        rw [Ideal.mem_map_iff_of_surjective mkJ Ideal.Quotient.mk_surjective] at hz
        obtain ⟨f, hf, rfl⟩ := hz
        exact hQ₀_min hf
      exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Pbar hPbar_min
    -- Show ¬ (irrIdeal k n' ≤ 𝔭): build strict chain J < 𝔭_mid < irrIdeal k n'!
    have h𝔭_not_irr : ¬ irrIdeal k n' ≤ 𝔭 := by
      intro hirr_le
      -- Pick any maximal ideal 𝔪 of B (B is nontrivial domain!)
      obtain ⟨𝔪, h𝔪_max⟩ := Ideal.exists_maximal B
      haveI : 𝔪.IsPrime := h𝔪_max.isPrime
      -- Homogenize 𝔪.comap mkB to a homogeneous prime 𝔭_mid of S!
      let 𝔪₀ : Ideal (MvPolynomial (Fin n') k) := 𝔪.comap mkB.toRingHom
      have h𝔪₀_prime : 𝔪₀.IsPrime := h𝔪_max.isPrime.comap _
      let 𝔭_mid : Ideal S :=
        Ideal.span {f : S | (∃ m, f.IsHomogeneous m) ∧ dehom f ∈ 𝔪₀}
      letI : GradedAlgebra (homogeneousSubmodule (Fin (n' + 1)) k) := MvPolynomial.gradedAlgebra
      have hmid_hom : 𝔭_mid.IsHomogeneous (homogeneousSubmodule (Fin (n' + 1)) k) :=
        isHomog_span fun _ hf => hf.1
      have hmid_mem : ∀ {m : ℕ} {f : S}, f.IsHomogeneous m → (f ∈ 𝔭_mid ↔ dehom f ∈ 𝔪₀) := by
        intro m f hfm
        refine ⟨fun hf => ?_, fun hf => Ideal.subset_span ⟨⟨m, hfm⟩, hf⟩⟩
        have hle_mid : 𝔭_mid ≤ 𝔪₀.comap dehom.toRingHom := Ideal.span_le.mpr fun _ hg => hg.2
        exact hle_mid hf
      have hmid_prime : 𝔭_mid.IsPrime := by
        rw [Ideal.IsHomogeneous.isPrime_iff hmid_hom]
        refine ⟨fun ht => h𝔪₀_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪₀
          (by simpa using (hmid_mem (isHomogeneous_one _ _)).mp (ht ▸ trivial)) isUnit_one),
          fun {f g} ⟨mf, hmf⟩ ⟨mg, hmg⟩ hfg => ?_⟩
        have := (hmid_mem (hmf.mul hmg)).mp hfg
        rw [map_mul] at this
        exact (h𝔪₀_prime.mem_or_mem this).imp (hmid_mem hmf).mpr (hmid_mem hmg).mpr
      have hJ_lt_mid : J < 𝔭_mid := by
        have hle : J ≤ 𝔭_mid := fun f hf => by
          rw [← sum_homogeneousComponent f]
          refine Ideal.sum_mem _ fun m _ =>
            (hmid_mem (homogeneousComponent_isHomogeneous m f)).mpr ?_
          change mkB (dehom (homogeneousComponent m f)) ∈ 𝔪
          have hj : dehom (homogeneousComponent m f) ∈ Jaff :=
            Ideal.mem_map_of_mem _ (hJ_hom m f hf)
          rw [show mkB (dehom (homogeneousComponent m f)) = 0 from
            Ideal.Quotient.eq_zero_iff_mem.mpr hj]
          exact 𝔪.zero_mem
        refine lt_of_le_of_ne hle fun heq => ?_
        -- B ⧸ 𝔪 is a f.g. k-algebra field, hence algebraic over k, so z₁ mod 𝔪 = b ∈ k!
        have hzl_ne : (MvPolynomial.zeroLocus k 𝔪₀).Nonempty := by
          by_contra he
          rw [Set.not_nonempty_iff_eq_empty] at he
          have h1 : (1 : MvPolynomial (Fin n') k) ∈ 𝔪₀.radical := by
            rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) 𝔪₀, mem_vanishingIdeal_iff, he]
            intro v hv; exact hv.elim
          obtain ⟨t, ht⟩ := h1
          rw [one_pow] at ht
          exact h𝔪₀_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪₀ ht isUnit_one)
        obtain ⟨v₀, hv₀⟩ := hzl_ne
        have h𝔪₀_max : 𝔪₀.IsMaximal :=
          Ideal.comap_isMaximal_of_surjective mkB.toRingHom Ideal.Quotient.mk_surjective
        have hker_ne : RingHom.ker (eval v₀) ≠ ⊤ := fun ht =>
          (one_ne_zero (α := k)) (by have h1 : (1 : MvPolynomial (Fin n') k) ∈ RingHom.ker (eval v₀) := ht.symm ▸ trivial; change eval v₀ 1 = 0 at h1; rwa [map_one] at h1)
        have h𝔪₀_eq : 𝔪₀ = RingHom.ker (eval v₀) :=
          h𝔪₀_max.eq_of_le hker_ne fun p hp => MvPolynomial.mem_zeroLocus_iff.mp hv₀ p hp
        let b : k := eval v₀ (dehom L₁)
        have hzb_mem : z₁ - algebraMap k B b ∈ 𝔪 := by
          have hin : dehom L₁ - C b ∈ 𝔪₀ := by
            rw [h𝔪₀_eq, RingHom.mem_ker, map_sub, eval_C, sub_self]
          change mkB (dehom L₁) - algebraMap k B b ∈ 𝔪
          have : mkB (dehom L₁ - C b) = mkB (dehom L₁) - algebraMap k B b := by
            rw [map_sub]; rfl
          exact this ▸ hin
        have hlin_mid : L₁ - C b * L₀ ∈ 𝔭_mid := by
          have hh1 : MvPolynomial.IsHomogeneous (L₁ - C b * L₀) 1 := by
            rw [show L₁ - C b * L₀ = L₁ + C (-b) * L₀ by simp [sub_eq_add_neg, neg_mul]]
            exact hL₁_hom.add (isHomogeneous_C_mul _ (isHomogeneous_X _ _))
          rw [hmid_mem hh1]
          change mkB (dehom (L₁ - C b * L₀)) ∈ 𝔪
          have hcb : dehom (C b) = C b := by
            change aeval _ (C b) = C b; rw [aeval_C, algebraMap_eq]
          have hdeq : mkB (dehom (L₁ - C b * L₀)) = z₁ - algebraMap k B b := by
            rw [map_sub, map_mul, hcb, hdehom_L₀, mul_one, map_sub]; rfl
          rwa [hdeq]
        have hlin_J : L₁ - C b * L₀ ∈ J := heq.symm ▸ hlin_mid
        have hcb : dehom (C b) = C b := by
          change aeval _ (C b) = C b; rw [aeval_C, algebraMap_eq]
        have hmem_Jaff : dehom L₁ - C b ∈ Jaff := by
          have hd : dehom (L₁ - C b * L₀) = dehom L₁ - C b := by
            rw [map_sub, map_mul, hcb, hdehom_L₀, mul_one]
          exact hd ▸ Ideal.mem_map_of_mem dehom.toRingHom hlin_J
        have hzb0 : z₁ = algebraMap k B b := sub_eq_zero.mp (by
          have h1 : mkB (dehom L₁ - C b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem_Jaff
          rwa [map_sub] at h1)
        exact not_mem_range_of_not_mem_badSubspace hz₁_good ⟨b, by
          change algebraMap k K b = algebraMap B K z₁
          rw [hzb0, IsScalarTower.algebraMap_apply k B K]⟩
      have hmid_lt_𝔭 : 𝔭_mid < 𝔭 := by
        have hle : 𝔭_mid ≤ irrIdeal k n' := by
          refine Ideal.span_le.mpr fun f ⟨⟨m, hfm⟩, hf⟩ => ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · 
            obtain ⟨c0, rfl⟩ := isHomogeneous_zero_exists_C hfm
            have hc0 : c0 = 0 := by
              by_contra hne
              have hCm : (C c0 : MvPolynomial (Fin n') k) ∈ 𝔪₀ := by
                have h1 : dehom (C c0) = C c0 := by
                  change aeval _ (C c0) = C c0; rw [aeval_C, algebraMap_eq]
                rwa [h1] at hf
              exact h𝔪₀_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪₀ hCm ((isUnit_iff_ne_zero.mpr hne).map C))
            simp [hc0]
          · have hfeq : f = ∑ d ∈ f.support, monomial d (coeff d f) := as_sum f
            rw [hfeq]
            refine Ideal.sum_mem _ fun d hd => ?_
            have hdeg : d.degree = m := isHomogeneous_degree hfm (mem_support_iff.mp hd)
            have hex : ∃ i : Fin (n' + 1), 0 < d i := by
              by_contra hall
              have h0 : d.degree = 0 := by
                change (d.sum fun _ c => c) = 0
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                exact Finset.sum_eq_zero fun i _ => by
                  have : ¬ 0 < d i := fun hi => hall ⟨i, hi⟩; omega
              omega
            obtain ⟨i, hi⟩ := hex
            have hsplit : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
              ext a; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hai : a = i
              · subst hai; simp; omega
              · have hia : i ≠ a := Ne.symm hai; simp [hai, hia]
            have hmon_eq : monomial d (coeff d f) =
                monomial (d - Finsupp.single i 1) (coeff d f) * X i := by
              have hX1 : (X i : S) = monomial (Finsupp.single i 1) 1 := by rw [← pow_one (X i), X_pow_eq_monomial]
              rw [hX1, monomial_mul, mul_one, ← hsplit]
            rw [hmon_eq]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        refine lt_of_le_of_ne (hle.trans hirr_le) fun heq => ?_
        have hL₀_in : L₀ ∈ 𝔭_mid := heq.symm ▸ hirr_le (Ideal.subset_span ⟨i₀, rfl⟩)
        have h1 : (1 : MvPolynomial (Fin n') k) ∈ 𝔪₀ := by
          rw [← hdehom_L₀]; exact (hmid_mem (isHomogeneous_X k i₀)).mp hL₀_in
        exact h𝔪₀_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪₀ h1 isUnit_one)
      -- Push strict chain J < 𝔭_mid < 𝔭 to S ⧸ J: gives height ≥ 2, contradicting hht_𝔭 ≤ 1!
      let mkJ := Ideal.Quotient.mk J
      have hmap_prime : ∀ {P : Ideal S}, P.IsPrime → J ≤ P →
          (Ideal.map mkJ P).IsPrime ∧ (Ideal.map mkJ P).comap mkJ = P := by
        intro P hPp hJP
        have hco : (Ideal.map mkJ P).comap mkJ = P := by
          ext f; refine ⟨fun hf => ?_, Ideal.mem_map_of_mem mkJ⟩
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective mkJ Ideal.Quotient.mk_surjective] at hf
          obtain ⟨g, hg, hgf⟩ := hf
          simpa using P.add_mem hg (hJP (Ideal.Quotient.eq.mp hgf.symm))
        refine ⟨⟨fun ht => hPp.ne_top (by rw [← hco, ht]; rfl), fun {x y} hxy => ?_⟩, hco⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact (hPp.mem_or_mem (by rw [← hco, Ideal.mem_comap, map_mul]; exact hxy)).imp
          (Ideal.mem_map_of_mem mkJ) (Ideal.mem_map_of_mem mkJ)
      have hJ_prime_inst : J.IsPrime := hJ_prime
      letI : J.IsPrime := hJ_prime_inst
      haveI : IsDomain (S ⧸ J) := Ideal.Quotient.isDomain J
      obtain ⟨hpm_p, hpm_co⟩ := hmap_prime hmid_prime hJ_lt_mid.le
      obtain ⟨hp_p, hp_co⟩ := hmap_prime h𝔭_prime (le_sup_left.trans hMS_le_𝔭)
      have hlt1 : (⊥ : Ideal (S ⧸ J)) < Ideal.map mkJ 𝔭_mid := by
        refine bot_lt_iff_ne_bot.mpr fun hb => hJ_lt_mid.ne (le_antisymm hJ_lt_mid.le fun f hf => ?_)
        have : mkJ f = 0 := Ideal.mem_bot.mp (hb ▸ Ideal.mem_map_of_mem mkJ hf)
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have hlt2 : Ideal.map mkJ 𝔭_mid < Ideal.map mkJ 𝔭 :=
        lt_of_le_of_ne (Ideal.map_mono hmid_lt_𝔭.le) fun heq =>
          hmid_lt_𝔭.ne (by rw [← hpm_co, ← hp_co, heq])
      letI : J.IsPrime := hJ_prime; haveI : IsDomain (S ⧸ J) := Ideal.Quotient.isDomain J; exact not_height_le_one_of_lt_lt Ideal.isPrime_bot hpm_p hp_p hlt1 hlt2 hht_𝔭
    have hL₀_not_𝔭 : L₀ ∉ 𝔭 := by
      intro hL₀_in
      obtain ⟨𝔭₁, h𝔭₁_min, h𝔭₁_le⟩ :=
        Ideal.exists_minimalPrimes_le (I := J ⊔ Ideal.span ({L₀} : Set S)) (J := 𝔭)
          (letI := h𝔭_prime; sup_le (le_sup_left.trans hMS_le_𝔭)
            (Ideal.span_singleton_le_iff_mem _ |>.mpr hL₀_in))
      have h𝔭₁_eq : 𝔭₁ = 𝔭 := by
        by_contra hne
        have hlt : 𝔭₁ < 𝔭 := lt_of_le_of_ne h𝔭₁_le hne
        have hJ_lt : J < 𝔭₁ := lt_of_le_of_ne (le_sup_left.trans h𝔭₁_min.1.2)
          fun heq => hi₀ (heq.symm ▸ h𝔭₁_min.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
        let mkJ := Ideal.Quotient.mk J
        letI : J.IsPrime := hJ_prime
        haveI : IsDomain (S ⧸ J) := Ideal.Quotient.isDomain J
        obtain ⟨hp1, hco1⟩ := quotient_map_isPrime_and_comap J 𝔭₁ h𝔭₁_min.1.1 hJ_lt.le
        obtain ⟨hp2, hco2⟩ := quotient_map_isPrime_and_comap J 𝔭 h𝔭_prime (le_sup_left.trans hMS_le_𝔭)
        obtain ⟨hp0, hco0⟩ := quotient_map_isPrime_and_comap J J hJ_prime le_rfl
        have hlt1 : (⊥ : Ideal (S ⧸ J)) < Ideal.map mkJ 𝔭₁ :=
          bot_lt_iff_ne_bot.mpr fun hb => hJ_lt.ne (le_antisymm hJ_lt.le fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (hb ▸ Ideal.mem_map_of_mem mkJ hf)))
        have hlt2 : Ideal.map mkJ 𝔭₁ < Ideal.map mkJ 𝔭 :=
          lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne (by rw [← hco1, ← hco2, heq])
        exact not_height_le_one_of_lt_lt Ideal.isPrime_bot hp1 hp2 hlt1 hlt2 hht_𝔭
      have hL₁_in : L₁ ∈ 𝔭₁ := by
        rw [h𝔭₁_eq]
        have hLS_in : LS ∈ 𝔭 := hMS_le_𝔭 (Ideal.mem_sup_right (Ideal.subset_span rfl))
        have heq : L₁ = LS + C a * L₀ := by change L₁ = L₁ - C a * L₀ + C a * L₀; ring
        rw [heq]; exact 𝔭.add_mem hLS_in (𝔭.mul_mem_left _ hL₀_in)
      have h𝔭₁_not_irr : ¬ irrIdeal k n' ≤ 𝔭₁ := fun hle => h𝔭_not_irr (h𝔭₁_eq ▸ hle)
      exact hc (some ⟨𝔭₁, h𝔭₁_min, h𝔭₁_not_irr⟩) hL₁_in
    -- Dehomogenize 𝔭 to a minimal prime 𝔮 of Ideal.span {z₁ - a} in B!
    have h𝔭_hom : ∀ m : ℕ, ∀ f ∈ 𝔭, homogeneousComponent m f ∈ 𝔭 := by
      intro m f hf
      change ι (homogeneousComponent m f) ∈ 𝔓
      have hcomp : homogeneousComponent m (ι f) = ι (homogeneousComponent m f) :=
        homogeneousComponent_rename Fin.castSucc m f
      have hW_hom := (isHomog_iff_components _).mp (isHomogIdeal_homogIdeal W)
      exact hcomp ▸ hW_hom m (ι f) hf
    let 𝔭_aff : Ideal (MvPolynomial (Fin n') k) := Ideal.map dehom.toRingHom 𝔭
    have hhom_mem_𝔭_iff : ∀ {m : ℕ} {f : S}, f.IsHomogeneous m → (f ∈ 𝔭 ↔ dehom f ∈ 𝔭_aff) := by
      intro m f hfm
      refine ⟨Ideal.mem_map_of_mem _, fun hf => ?_⟩
      rw [Ideal.mem_map_iff_of_surjective dehom.toRingHom hdehom_surj] at hf
      obtain ⟨g, hg𝔭, hgf⟩ := hf
      have hsum : dehom g = ∑ l ∈ Finset.range (g.totalDegree + 1),
          dehom (homogeneousComponent l g) := by
        conv_lhs => rw [← sum_homogeneousComponent g, map_sum]
      let D := max m g.totalDegree
      have hhom_g : hom D (dehom g) ∈ 𝔭 := by
        rw [hsum]
        have hfs : ∀ (T : Finset ℕ) (fn : ℕ → MvPolynomial (Fin n') k),
            hom D (∑ l ∈ T, fn l) = ∑ l ∈ T, hom D (fn l) := by
          intro T fn; induction T using Finset.induction_on with
          | empty => simp [hom]
          | @insert x T hxT ih => rw [Finset.sum_insert hxT, hhom_add_same, ih, Finset.sum_insert hxT]
        rw [hfs]
        refine 𝔭.sum_mem fun l hl => ?_
        rw [Finset.mem_range] at hl
        have hdl : (dehom (homogeneousComponent l g)).totalDegree ≤ l :=
          (dehom_totalDegree_le i₀ (homogeneousComponent l g)).trans (Finset.sup_le fun d hd =>
            le_of_eq (isHomogeneous_degree (homogeneousComponent_isHomogeneous l g) (mem_support_iff.mp hd)))
        have hexp : D = l + (D - l) := by omega
        rw [hexp, hhom_add_deg l (D - l) _ hdl,
          hhom_dehom (homogeneousComponent_isHomogeneous l g)]
        exact 𝔭.mul_mem_left _ (h𝔭_hom l g hg𝔭)
      have hgf' : dehom g = dehom f := hgf
      rw [hgf'] at hhom_g
      have hdm : (dehom f).totalDegree ≤ m :=
        (dehom_totalDegree_le i₀ f).trans (Finset.sup_le fun d hd =>
          le_of_eq (isHomogeneous_degree hfm (mem_support_iff.mp hd)))
      have hexp : D = m + (D - m) := by omega
      rw [hexp, hhom_add_deg m (D - m) _ hdm, hhom_dehom hfm] at hhom_g
      exact (h𝔭_prime.mem_or_mem hhom_g).resolve_left ((fun h => hL₀_not_𝔭 (h𝔭_prime.mem_of_pow_mem _ h)))
    have h𝔭_aff_prime : 𝔭_aff.IsPrime := by
      refine ⟨fun ht => hL₀_not_𝔭 ((hhom_mem_𝔭_iff (isHomogeneous_X k i₀)).mpr
        (by rw [hdehom_L₀, ht]; trivial)), fun {p₁ p₂} h12 => ?_⟩
      have hmul : hom (p₁.totalDegree + p₂.totalDegree) (p₁ * p₂) ∈ 𝔭 :=
        (hhom_mem_𝔭_iff (hhom_isHom _ _ (totalDegree_mul p₁ p₂))).mpr (by rwa [hdehom_hom])
      rw [hhom_mul _ _ _ _ le_rfl le_rfl] at hmul
      exact (h𝔭_prime.mem_or_mem hmul).imp
        (fun h => by have := Ideal.mem_map_of_mem dehom.toRingHom h; change dehom _ ∈ _ at this; rwa [hdehom_hom] at this)
        (fun h => by have := Ideal.mem_map_of_mem dehom.toRingHom h; change dehom _ ∈ _ at this; rwa [hdehom_hom] at this)
    have hJaff_le : Jaff ≤ 𝔭_aff := Ideal.map_mono (le_sup_left.trans hMS_le_𝔭)
    let 𝔮 : Ideal B := Ideal.map mkB 𝔭_aff
    have h𝔮_min : 𝔮 ∈ (Ideal.span ({z₁ - algebraMap k B a} : Set B)).minimalPrimes :=
      dehom_quotient_minPrime J 𝔭 hJ_hom LS hLS_hom h𝔭_min dehom hom
        hhom_isHom (fun D p _ => hdehom_hom D p) (@hhom_mem_𝔭_iff) h𝔭_aff_prime
        (z₁ - algebraMap k B a) hdehom_LS
    -- Homogeneous annihilation in S: ∀ m, ∀ f ∈ 𝔭 homog deg m, ∃ s u homog deg s, u ∉ 𝔭 ∧ u * f ∈ MS!
    have hann_S : ∀ (m : ℕ) (f : S), f.IsHomogeneous m → f ∈ 𝔭 →
        ∃ (s : ℕ) (u : S), u.IsHomogeneous s ∧ u ∉ 𝔭 ∧ u * f ∈ MS :=
      homog_ann_of_dehom J 𝔭 h𝔭_prime i₀ hL₀_not_𝔭 LS hLS_hom dehom
        (fun hfm => (dehom_totalDegree_le i₀ _).trans (Finset.sup_le fun d hd =>
          le_of_eq (isHomogeneous_degree hfm (mem_support_iff.mp hd))))
        hom hhom_isHom hdehom_hom (@hhom_dehom) hhom_add_same hhom_add_deg hhom_mul hmem_Jaff_iff
        (z₁ - algebraMap k B a) hdehom_LS (hza_red 𝔮 h𝔮_min)
    -- Lift homogeneous annihilation from (S, 𝔭, MS) to (HomogRing k (n'+1), 𝔓, IC ⊔ (L))!
    refine intersectionMult_eq_one_of_annihilated (joinCone Y P₀) L 𝔓
      (hIC_eq.symm ▸ h𝔓_min.1.2) fun m F hFm hF𝔓 => ?_
    rw [hIC_eq, hM_map]
    obtain ⟨s, u, hus, hun, huf⟩ := lift_homog_ann_to_cone 𝔭 h𝔭_prime MS hann_S m F hFm
      ((mem_map_rename_castSucc_iff 𝔭 F).mp (h𝔓_eq ▸ hF𝔓))
    exact ⟨s, u, hus, fun hu => hun (h𝔓_eq ▸ hu), huf⟩

theorem main_proof :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (n r d : ℕ),
      1 < d →
      ∀ (Y : Set (ProjSpace k n)),
        IsProjVariety Y →
        HasProjDim Y r →
        HasProjDegree Y r d →
        ∀ (P : ProjSpace k n),
          IsNonsingularPoint Y P →
          ∃ L : HomogRing k n,
            IsHyperplaneForm L ∧
            P ∈ projHyperplane L ∧
            ¬ (Y ⊆ projHyperplane L) ∧
            ∀ W ∈ projIrreducibleComponents (joinCone Y P ∩ projHyperplane L),
              HasUnitIntersectionMult (joinCone Y P) L W := by
  intro k _ _ n r d hd Y hY _ hdeg P hP
  -- Exclude n = 0 (since ℙ^0 is a single point of degree 1 < d)
  rcases n with _ | n'
  · exfalso
    obtain ⟨hIY_prime, _, _⟩ := homogIdeal_isPrime_of_isProjVariety hY
    refine not_deg_gt_one_of_two_generators hd (isHomogIdeal_homogIdeal Y) hIY_prime hdeg
      (X 0) (X 0) (isHomogeneous_X _ _) (isHomogeneous_X _ _) fun i => ?_
    fin_cases i; exact ⟨1, 0, by simp⟩
  · -- Apply linear change of coordinates sending [0 : ... : 0 : 1] ↦ P!
    obtain ⟨e, he⟩ := exists_linearEquiv_last P.rep P.rep_nonzero
    let P₀ : ProjSpace k (n' + 1) :=
      Projectivization.mk k (Pi.single (Fin.last (n' + 1)) 1)
        (Pi.single_ne_zero_iff.mpr one_ne_zero)
    have heP₀ : projEquiv e P₀ = P := by
      change Projectivization.map e.toLinearMap e.injective P₀ = P
      rw [Projectivization.map_mk]
      have hmk : Projectivization.mk k (e (Pi.single (Fin.last (n' + 1)) 1))
          (fun h0 => (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : k) ≠ 0))
            (e.injective (h0.trans (map_zero e.toLinearMap).symm))) =
          Projectivization.mk k P.rep P.rep_nonzero := by
        simp_rw [he]
      exact hmk.trans (Projectivization.mk_rep P)
    have hesymmP : (projEquiv e).symm P = P₀ := (Equiv.symm_apply_eq _).mpr heP₀.symm
    let Y' : Set (ProjSpace k (n' + 1)) := projEquiv e ⁻¹' Y
    have hY' : IsProjVariety Y' := by
      letI : TopologicalSpace (ProjSpace k (n' + 1)) := projZariskiTopology k (n' + 1)
      let h : ProjSpace k (n' + 1) ≃ₜ ProjSpace k (n' + 1) := (projHomeomorph e).homeomorph
      exact ⟨hY.1.preimage h.continuous, by
        have : Y' = h.symm '' Y := by ext q; simp only [Y', Set.mem_preimage, Set.mem_image]; exact ⟨fun hq => ⟨projEquiv e q, hq, h.left_inv q⟩, fun ⟨r, hr, hrq⟩ => hrq ▸ by simpa [show projEquiv e (h.symm r) = r from h.right_inv r] using hr⟩
        rw [this]; exact hY.2.image h.symm h.symm.continuous.continuousOn⟩
    have hdeg' : HasProjDegree Y' r d := hasProjDegree_preimage e hdeg
    have hP₀Y' : P₀ ∈ Y' := by change projEquiv e P₀ ∈ Y; rw [heP₀]; exact hP.1
    obtain ⟨L', ⟨hL'0, hL'1⟩, hP₀L', hY'L', hcomp'⟩ :=
      main_at_last hd Y' hY' hdeg' P₀ rfl hP₀Y'
    let L : HomogRing k (n' + 1) := (pullPoly e).symm L'
    have hL1 : L.IsHomogeneous 1 := (pullPoly_isHomogeneous e.symm L' 1).mpr hL'1
    have hL0 : L ≠ 0 := fun h0 => hL'0 (by
      have := congrArg (pullPoly e) h0; simpa [L] using this)
    have hpreH : projEquiv e ⁻¹' projHyperplane L = projHyperplane L' := by
      rw [projHyperplane, projHyperplane, preimage_projZeroLocus, Ideal.map_span]
      simp [L]
    refine ⟨L, ⟨hL0, hL1⟩, ?_, ?_, ?_⟩
    · have : P₀ ∈ projEquiv e ⁻¹' projHyperplane L := hpreH.symm ▸ hP₀L'
      simpa [heP₀] using this
    · intro hsub
      exact hY'L' fun Q hQ => hpreH ▸ hsub hQ
    · intro W hW
      -- Transport W along (projEquiv e).symm to an irreducible component W' of joinCone Y' P₀ ∩ H'!
      let W' : Set (ProjSpace k (n' + 1)) := projEquiv e ⁻¹' W
      have hpre_XH : projEquiv e ⁻¹' (joinCone Y P ∩ projHyperplane L) =
          joinCone Y' P₀ ∩ projHyperplane L' := by
        rw [Set.preimage_inter, preimage_joinCone, hesymmP, hpreH]
      have hW' : W' ∈ projIrreducibleComponents (joinCone Y' P₀ ∩ projHyperplane L') := by
        letI : TopologicalSpace (ProjSpace k (n' + 1)) := projZariskiTopology k (n' + 1)
        let h : ProjSpace k (n' + 1) ≃ₜ ProjSpace k (n' + 1) := (projHomeomorph e).homeomorph
        let S₁ := joinCone Y P ∩ projHyperplane L
        let S₂ := joinCone Y' P₀ ∩ projHyperplane L'
        let hS : S₂ ≃ₜ S₁ :=
          { toFun := fun x => ⟨h x.1, by have hx : x.1 ∈ h ⁻¹' S₁ := hpre_XH.symm ▸ x.2; exact hx⟩
            invFun := fun y => ⟨h.symm y.1, by
              have hy : h.symm y.1 ∈ projEquiv e ⁻¹' S₁ := by
                change h (h.symm y.1) ∈ S₁; rw [h.apply_symm_apply]; exact y.2
              rwa [hpre_XH] at hy⟩
            left_inv := fun x => Subtype.ext (h.left_inv x.1)
            right_inv := fun y => Subtype.ext (h.right_inv y.1)
            continuous_toFun := Continuous.subtype_mk (h.continuous.comp continuous_subtype_val)
              (fun x => by have hx : x.1 ∈ h ⁻¹' S₁ := hpre_XH.symm ▸ x.2; exact hx)
            continuous_invFun := Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val)
              (fun y => by
                have hy : h.symm y.1 ∈ projEquiv e ⁻¹' S₁ := by
                  change h (h.symm y.1) ∈ S₁; rw [h.apply_symm_apply]; exact y.2
                rwa [hpre_XH] at hy) }
        obtain ⟨C, hC, rfl⟩ := hW
        refine ⟨hS.symm '' C, ?_, ?_⟩
        · refine ⟨hC.1.image hS.symm hS.symm.continuous.continuousOn, fun D hD hCD => ?_⟩
          have hCeq : hS '' D ⊆ C := hC.2 (hD.image hS hS.continuous.continuousOn)
            (fun y hy => ⟨hS.symm y, hCD ⟨y, hy, rfl⟩, hS.apply_symm_apply y⟩)
          rintro x hx
          exact ⟨hS x, hCeq ⟨x, hx, rfl⟩, hS.symm_apply_apply x⟩
        · ext q; exact ⟨fun hqim => by
            change q ∈ Subtype.val '' (hS.symm '' C) at hqim
            rcases hqim with ⟨⟨q', hq2⟩, ⟨⟨r, hrS⟩, hrC, hyeq⟩, rfl⟩
            change projEquiv e q' ∈ Subtype.val '' C
            refine ⟨⟨r, hrS⟩, hrC, ?_⟩
            have hsr : h.symm r = q' := congrArg Subtype.val hyeq
            have happ : h (h.symm r) = r := h.apply_symm_apply r
            rw [hsr] at happ
            exact happ.symm, fun hqW' => by
            change projEquiv e q ∈ Subtype.val '' C at hqW'
            rcases hqW' with ⟨⟨r, hrS⟩, hrC, hrq⟩
            have hq1 : projEquiv e q ∈ S₁ := hrq ▸ hrS
            have hq2 : q ∈ S₂ := by
              change q ∈ joinCone Y' P₀ ∩ projHyperplane L'
              rw [← hpre_XH]; exact hq1
            change q ∈ Subtype.val '' (hS.symm '' C)
            refine ⟨⟨q, hq2⟩, ⟨⟨r, hrS⟩, hrC, Subtype.ext ?_⟩, rfl⟩
            show h.symm r = q
            have hrq' : h q = r := hrq.symm
            rw [← hrq']; exact h.symm_apply_apply q⟩
      obtain ⟨hW'p, hmult'⟩ := hcomp' W' hW'
      -- Transport intersectionMult = 1 from (joinCone Y' P₀, L', W') back to (joinCone Y P, L, W)!
      have h𝔭' : homogIdeal W' = Ideal.map (pullPoly e).toRingHom (homogIdeal W) :=
        homogIdeal_preimage e W
      have hWp : (homogIdeal W).IsPrime := by
        have hco : (homogIdeal W').comap (pullPoly e).toRingHom = homogIdeal W := by
          rw [h𝔭']; ext f; simp only [Ideal.mem_comap,
            Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective]
          exact ⟨fun ⟨g, hg, hgf⟩ => by have : g = f := (pullPoly e).injective hgf; exact this ▸ hg, fun hf => ⟨f, hf, rfl⟩⟩
        rw [← hco]; exact hW'p.comap _
      refine ⟨hWp, ?_⟩
      letI : (homogIdeal W).IsPrime := hWp
      letI : (homogIdeal W').IsPrime := hW'p
      letI : GradedAlgebra (homogGrading k (n' + 1)) := MvPolynomial.gradedAlgebra
      -- Ring isomorphism α : ProjStalk (homogIdeal W) ≃+* ProjStalk (homogIdeal W') via pullPoly e!
      have hmem_p' : ∀ f, pullPoly e f ∈ homogIdeal W' ↔ f ∈ homogIdeal W := fun f => by
        rw [h𝔭', Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective]
        exact ⟨fun ⟨g, hg, hgf⟩ => by have : g = f := (pullPoly e).injective hgf; exact this ▸ hg, fun hf => ⟨f, hf, rfl⟩⟩
      let J₁ := homogIdeal (joinCone Y P) ⊔ Ideal.span {L}
      let J₂ := homogIdeal (joinCone Y' P₀) ⊔ Ideal.span {L'}
      have hJ₂ : J₂ = Ideal.map (pullPoly e).toRingHom J₁ := by
        have hX' : joinCone Y' P₀ = projEquiv e ⁻¹' joinCone Y P := by
          rw [preimage_joinCone, hesymmP]
        simp [J₁, J₂, hX', homogIdeal_preimage, Ideal.map_sup, Ideal.map_span, L]
      have hmem_J₂ : ∀ f, pullPoly e f ∈ J₂ ↔ f ∈ J₁ := fun f => by
        rw [hJ₂, Ideal.mem_map_iff_of_surjective (pullPoly e).toRingHom (pullPoly e).surjective]
        exact ⟨fun ⟨g, hg, hgf⟩ => by have : g = f := (pullPoly e).injective hgf; exact this ▸ hg, fun hf => ⟨f, hf, rfl⟩⟩
      -- Direct ring equiv on ProjStalk using Quotient.lift on NumDenSameDeg!
      let αFun : ProjStalk (homogIdeal W) → ProjStalk (homogIdeal W') :=
        Quotient.lift
          (fun x : HomogeneousLocalization.NumDenSameDeg (homogGrading k (n' + 1))
              (homogIdeal W).primeCompl =>
            HomogeneousLocalization.mk
              ⟨x.deg, ⟨pullPoly e x.num.1, (pullPoly_isHomogeneous e _ _).mpr x.num.2⟩,
                ⟨pullPoly e x.den.1, (pullPoly_isHomogeneous e _ _).mpr x.den.2⟩,
                fun h => x.den_mem ((hmem_p' _).mp h)⟩)
          (fun a b hab => by
            rw [HomogeneousLocalization.ext_iff_val]
            simp only [HomogeneousLocalization.val_mk]
            have h1 : HomogeneousLocalization.mk a = HomogeneousLocalization.mk b :=
              Quotient.sound hab
            rw [HomogeneousLocalization.ext_iff_val] at h1
            simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
              Localization.r_iff_exists] at h1 ⊢
            obtain ⟨⟨c, hc⟩, hceq⟩ := h1
            refine ⟨⟨pullPoly e c, fun h => hc ((hmem_p' _).mp h)⟩, ?_⟩
            simpa [map_mul] using congrArg (pullPoly e) hceq)
      let βFun : ProjStalk (homogIdeal W') → ProjStalk (homogIdeal W) :=
        Quotient.lift
          (fun x : HomogeneousLocalization.NumDenSameDeg (homogGrading k (n' + 1))
              (homogIdeal W').primeCompl =>
            HomogeneousLocalization.mk
              ⟨x.deg, ⟨(pullPoly e).symm x.num.1,
                  (pullPoly_isHomogeneous e.symm _ _).mpr x.num.2⟩,
                ⟨(pullPoly e).symm x.den.1,
                  (pullPoly_isHomogeneous e.symm _ _).mpr x.den.2⟩,
                fun h => x.den_mem (by
                  have := (hmem_p' ((pullPoly e).symm x.den.1)).mpr h; simpa using this)⟩)
          (fun a b hab => by
            rw [HomogeneousLocalization.ext_iff_val]
            simp only [HomogeneousLocalization.val_mk]
            have h1 : HomogeneousLocalization.mk a = HomogeneousLocalization.mk b :=
              Quotient.sound hab
            rw [HomogeneousLocalization.ext_iff_val] at h1
            simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
              Localization.r_iff_exists] at h1 ⊢
            obtain ⟨⟨c, hc⟩, hceq⟩ := h1
            refine ⟨⟨(pullPoly e).symm c, fun h => hc (by
              have := (hmem_p' ((pullPoly e).symm c)).mpr h; simpa using this)⟩, ?_⟩
            simpa [map_mul] using congrArg (pullPoly e).symm hceq)
      let α : ProjStalk (homogIdeal W) ≃+* ProjStalk (homogIdeal W') :=
        { toFun := αFun
          invFun := βFun
          left_inv := fun z => by
            obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective z
            rw [HomogeneousLocalization.ext_iff_val]
            change Localization.mk ((pullPoly e).symm (pullPoly e x.num.1))
              ⟨(pullPoly e).symm (pullPoly e x.den.1), _⟩ = Localization.mk x.num.1 ⟨x.den.1, x.den_mem⟩
            simp
          right_inv := fun z => by
            obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective z
            rw [HomogeneousLocalization.ext_iff_val]
            change Localization.mk (pullPoly e ((pullPoly e).symm x.num.1))
              ⟨pullPoly e ((pullPoly e).symm x.den.1), _⟩ = Localization.mk x.num.1 ⟨x.den.1, x.den_mem⟩
            simp
          map_mul' := fun z₁ z₂ => by
            obtain ⟨x₁, rfl⟩ := HomogeneousLocalization.mk_surjective z₁
            obtain ⟨x₂, rfl⟩ := HomogeneousLocalization.mk_surjective z₂
            rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul]
            change Localization.mk (pullPoly e (x₁.num.1 * x₂.num.1))
              ⟨pullPoly e (x₁.den.1 * x₂.den.1), _⟩ =
              Localization.mk (pullPoly e x₁.num.1) ⟨pullPoly e x₁.den.1, _⟩ *
              Localization.mk (pullPoly e x₂.num.1) ⟨pullPoly e x₂.den.1, _⟩
            rw [Localization.mk_mul]; simp [map_mul]
          map_add' := fun z₁ z₂ => by
            obtain ⟨x₁, rfl⟩ := HomogeneousLocalization.mk_surjective z₁
            obtain ⟨x₂, rfl⟩ := HomogeneousLocalization.mk_surjective z₂
            rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_add]
            change Localization.mk (pullPoly e (x₁.den.1 * x₂.num.1 + x₂.den.1 * x₁.num.1))
              ⟨pullPoly e (x₁.den.1 * x₂.den.1), _⟩ =
              Localization.mk (pullPoly e x₁.num.1) ⟨pullPoly e x₁.den.1, _⟩ +
              Localization.mk (pullPoly e x₂.num.1) ⟨pullPoly e x₂.den.1, _⟩
            rw [Localization.add_mk]; simp [map_add, map_mul] }
      have hK_map : Ideal.map α.toRingHom (stalkIdeal J₁ (homogIdeal W)) =
          stalkIdeal J₂ (homogIdeal W') := by
        simp only [stalkIdeal, Ideal.map_span]
        congr 1; ext z; constructor
        · rintro ⟨_, ⟨m, f, g, hg, hfJ, rfl⟩, rfl⟩
          exact ⟨m, ⟨pullPoly e f.1, (pullPoly_isHomogeneous e _ _).mpr f.2⟩,
            ⟨pullPoly e g.1, (pullPoly_isHomogeneous e _ _).mpr g.2⟩,
            fun h => hg ((hmem_p' _).mp h), (hmem_J₂ f.1).mpr hfJ, rfl⟩
        · rintro ⟨m, f, g, hg, hfJ, rfl⟩
          refine ⟨HomogeneousLocalization.mk
            ⟨m, ⟨(pullPoly e).symm f.1, (pullPoly_isHomogeneous e.symm _ _).mpr f.2⟩,
              ⟨(pullPoly e).symm g.1, (pullPoly_isHomogeneous e.symm _ _).mpr g.2⟩,
              fun h => hg (by simpa using (hmem_p' ((pullPoly e).symm g.1)).mpr h)⟩,
            ⟨m, _, _, _, (hmem_J₂ _).mp (by simpa using hfJ), rfl⟩, ?_⟩
          exact α.apply_symm_apply (HomogeneousLocalization.mk ⟨m, f, g, hg⟩)
      -- Since intersectionMult = 1 iff quotient is a simple module (iff quotient is a field),
      -- transport directly along the ring isomorphism α!
      let qEquiv : (ProjStalk (homogIdeal W) ⧸ stalkIdeal J₁ (homogIdeal W)) ≃+*
          (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W')) :=
        Ideal.quotientEquiv _ _ α hK_map.symm
      change Module.length (ProjStalk (homogIdeal W))
        (ProjStalk (homogIdeal W) ⧸ stalkIdeal J₁ (homogIdeal W)) = 1
      change Module.length (ProjStalk (homogIdeal W'))
        (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W')) = 1 at hmult'
      rw [Module.length_eq_one_iff] at hmult' ⊢
      haveI : IsSimpleModule (ProjStalk (homogIdeal W'))
          (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W')) := hmult'
      have hnt2 : Nontrivial (Submodule (ProjStalk (homogIdeal W'))
          (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W'))) := inferInstance
      haveI : Nontrivial (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W')) := by
        obtain ⟨M₁, M₂, hne⟩ := hnt2
        by_contra hns; rw [not_nontrivial_iff_subsingleton] at hns
        exact hne (Submodule.ext fun x => by simp [Subsingleton.elim x 0])
      haveI : Nontrivial (ProjStalk (homogIdeal W) ⧸ stalkIdeal J₁ (homogIdeal W)) :=
        qEquiv.toEquiv.nontrivial
      haveI : IsSimpleOrder (Submodule (ProjStalk (homogIdeal W))
          (ProjStalk (homogIdeal W) ⧸ stalkIdeal J₁ (homogIdeal W))) := ⟨fun N => by
      let N' : Submodule (ProjStalk (homogIdeal W'))
          (ProjStalk (homogIdeal W') ⧸ stalkIdeal J₂ (homogIdeal W')) :=
        { carrier := qEquiv '' (N : Set _)
          zero_mem' := ⟨0, N.zero_mem, map_zero qEquiv⟩
          add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, N.add_mem ha hb, map_add qEquiv a b⟩
          smul_mem' := by
            rintro r _ ⟨a, ha, rfl⟩
            refine ⟨α.symm r • a, N.smul_mem _ ha, ?_⟩
            change qEquiv (Ideal.Quotient.mk _ (α.symm r) * a) = Ideal.Quotient.mk _ r * qEquiv a
            rw [map_mul]; congr 1
            change Ideal.Quotient.mk _ (α (α.symm r)) = Ideal.Quotient.mk _ r
            rw [α.apply_symm_apply] }
      rcases eq_bot_or_eq_top N' with hbot | htop
      · left; rw [eq_bot_iff]; intro x hx
        have : qEquiv x = 0 := Submodule.eq_bot_iff _ |>.mp hbot _ ⟨x, hx, rfl⟩
        exact (map_eq_zero_iff qEquiv qEquiv.injective).mp this
      · right; rw [eq_top_iff]; intro x _
        have hmem : qEquiv x ∈ N' := htop.symm ▸ trivial
        obtain ⟨y, hy, hyx⟩ := hmem
        exact qEquiv.injective hyx ▸ hy⟩
      exact IsSimpleModule.mk

end ConeAndMain

end

end Mo459687Proof

theorem OMA.solution : type_of% @OMA.S_mo_459687.main := Mo459687Proof.main_proof
