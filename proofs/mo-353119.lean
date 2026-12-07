import OMAStatements.S_mo_353119
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Fin
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Mo353119Sec1

open scoped BigOperators
open MvPolynomial

open OMA.S_mo_353119

lemma monomial_eq_C_mul_prod {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) :
    monomial s a = C a * ∏ i : σ, X i ^ s i := by
  classical
  rw [monomial_eq, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

lemma degree_eq_sum {σ : Type} [Fintype σ] (s : σ →₀ ℕ) :
    s.degree = ∑ i : σ, s i := by
  classical
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

lemma degree_add_eq {σ : Type} [Fintype σ] (s t : σ →₀ ℕ) :
    (s + t).degree = s.degree + t.degree := by
  simp [degree_eq_sum, Finset.sum_add_distrib]

lemma degree_eq_zero_iff {σ : Type} [Fintype σ] (s : σ →₀ ℕ) :
    s.degree = 0 ↔ s = 0 := by
  rw [degree_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  exact ⟨fun h => Finsupp.ext fun i => h i (Finset.mem_univ i), fun h i _ => by simp [h]⟩

lemma sum_eq_of_isHomogeneous {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) {s : σ →₀ ℕ} (hs : coeff s f ≠ 0) :
    ∑ i : σ, s i = d := by
  classical
  have h := hf hs
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  have h1 : ∑ i ∈ s.support, s i • (1 : σ → ℕ) i = ∑ i ∈ s.support, s i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [← h, h1]
  exact (Finset.sum_subset (Finset.subset_univ s.support)
    fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm

lemma isHomogeneous_monomial_of_sum {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) {d : ℕ} (hd : ∑ i : σ, s i = d) :
    (monomial s a).IsHomogeneous d := by
  classical
  intro t ht
  rw [coeff_monomial] at ht
  split_ifs at ht with hst
  · subst hst
    rw [Finsupp.weight_apply, Finsupp.sum, ← hd]
    have h1 : ∑ i ∈ s.support, s i • (1 : σ → ℕ) i = ∑ i ∈ s.support, s i :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ s.support)
      fun i _ hi => Finsupp.notMem_support_iff.mp hi
  · exact absurd rfl ht

lemma homComp_eq_self {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    homogeneousComponent d f = f := by
  ext s; rw [coeff_homogeneousComponent]
  by_cases hs : coeff s f = 0
  · simp [hs]
  · rw [if_pos ((degree_eq_sum s).trans (sum_eq_of_isHomogeneous hf hs))]

lemma homComp_eq_zero_of_ne {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d e : ℕ} (hf : f.IsHomogeneous d) (hde : d ≠ e) :
    homogeneousComponent e f = 0 := by
  ext s; rw [coeff_homogeneousComponent, coeff_zero]
  by_cases hs : coeff s f = 0
  · simp [hs]
  · rw [if_neg (fun h => hde ((sum_eq_of_isHomogeneous hf hs).symm.trans
      ((degree_eq_sum s).symm.trans h)))]

lemma mapDomain_succAbove_self {n : ℕ} (k : Fin (n + 1)) (t : Fin n →₀ ℕ) :
    (t.mapDomain k.succAbove) k = 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun j _ =>
    Finsupp.single_eq_of_ne (Ne.symm (Fin.succAbove_ne k j))

/-- A `ℂ`-algebra `A` has a rank-two diagonalizable derivation pair if there exist derivations
`E, D` each spanning `A` by eigenvectors and two nonzero `E`-weight-`1` elements with distinct
`D`-eigenvalues. -/
def HasRankTwoDerivation (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∃ (E D : Derivation ℂ A A),
    (∀ a : A, a ∈ Submodule.span ℂ {v : A | ∃ μ : ℂ, E v = μ • v}) ∧
    (∀ a : A, a ∈ Submodule.span ℂ {v : A | ∃ μ : ℂ, D v = μ • v}) ∧
    ∃ (x y : A) (μ ν : ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ E x = x ∧ E y = y ∧ D x = μ • x ∧ D y = ν • y ∧ μ ≠ ν

noncomputable def conjDerivation {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (D : Derivation ℂ B B) : Derivation ℂ A A where
  toLinearMap := e.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e.symm (D (e (x * y))) = x * e.symm (D (e y)) + y * e.symm (D (e x))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.symm_apply_apply, e.symm_apply_apply]

lemma conjDerivation_apply {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (D : Derivation ℂ B B) (a : A) :
    conjDerivation e D a = e.symm (D (e a)) := rfl

lemma hasRankTwoDerivation_of_algEquiv {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) (h : HasRankTwoDerivation B) :
    HasRankTwoDerivation A := by
  rcases h with ⟨E, D, hE, hD, x, y, μ, ν, hx, hy, hEx, hEy, hDx, hDy, hμν⟩
  have hsp : ∀ F : Derivation ℂ B B,
      (∀ b : B, b ∈ Submodule.span ℂ {v : B | ∃ c : ℂ, F v = c • v}) →
      ∀ a : A, a ∈ Submodule.span ℂ {v : A | ∃ c : ℂ, conjDerivation e F v = c • v} := by
    intro F hF a
    rw [← e.symm_apply_apply a]
    refine Submodule.span_induction
      (p := fun b _ => e.symm b ∈ Submodule.span ℂ {v : A | ∃ c : ℂ, conjDerivation e F v = c • v})
      ?_ (by simp) (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu => by rw [map_smul]; exact Submodule.smul_mem _ c hu) (hF (e a))
    rintro b ⟨c, hc⟩
    exact Submodule.subset_span ⟨c, by simp [conjDerivation_apply, hc]⟩
  refine ⟨conjDerivation e E, conjDerivation e D, hsp E hE, hsp D hD,
    e.symm x, e.symm y, μ, ν, ?_, ?_, ?_, ?_, ?_, ?_, hμν⟩
  · intro h0; exact hx (by simpa using congrArg e h0)
  · intro h0; exact hy (by simpa using congrArg e h0)
  · simp [conjDerivation_apply, hEx]
  · simp [conjDerivation_apply, hEy]
  · simp [conjDerivation_apply, hDx]
  · simp [conjDerivation_apply, hDy]

/-- Diagonal derivation on `BaseRing n` scaling `X i` by `c i`. -/
noncomputable def diagDeriv {n : ℕ} (c : Fin n → ℂ) : Derivation ℂ (BaseRing n) (BaseRing n) :=
  mkDerivation ℂ (fun i => C (c i) * X i)

lemma diagDeriv_monomial {n : ℕ} (c : Fin n → ℂ) (s : Fin n →₀ ℕ) (a : ℂ) :
    diagDeriv c (monomial s a) = (∑ i : Fin n, (s i : ℂ) * c i) • monomial s a := by
  classical
  rw [monomial_eq_C_mul_prod, show C a * ∏ i : Fin n, (X i : BaseRing n) ^ s i = a • ∏ i : Fin n,
    X i ^ s i by rw [Algebra.smul_def, algebraMap_eq], Derivation.map_smul, smul_comm]
  congr 1
  have hprod : ∀ S : Finset (Fin n),
      diagDeriv c (∏ i ∈ S, X i ^ s i) =
        (∑ i ∈ S, (s i : ℂ) * c i) • (∏ i ∈ S, X i ^ s i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, Derivation.leibniz, ih]
      have hxj : diagDeriv c (X j ^ s j) = ((s j : ℂ) * c j) • (X j ^ s j) := by
        cases s j with
        | zero => simp
        | succ k =>
          rw [Derivation.leibniz_pow, diagDeriv, mkDerivation_X, pow_succ, nsmul_eq_mul]
          simp only [Nat.cast_succ, Nat.add_sub_cancel, smul_eq_mul, Algebra.smul_def,
            algebraMap_eq, map_add, map_mul, map_natCast, map_one]
          ring
      rw [hxj, add_smul]
      simp only [smul_eq_mul, Algebra.smul_def, algebraMap_eq]
      ring
  exact hprod Finset.univ

/-- Descend a derivation preserving an ideal `J` to the quotient `BaseRing n ⧸ J`. -/
noncomputable def quotientDeriv {n : ℕ} (D : Derivation ℂ (BaseRing n) (BaseRing n))
    (J : Ideal (BaseRing n)) (hJ : ∀ f ∈ J, D f ∈ J) :
    Derivation ℂ (BaseRing n ⧸ J) (BaseRing n ⧸ J) := by
  let Jsub : Submodule ℂ (BaseRing n) := J.restrictScalars ℂ
  refine
    { toLinearMap := Submodule.mapQ Jsub Jsub D.toLinearMap (fun f hf => hJ f hf)
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · change Ideal.Quotient.mk J (D 1) = 0
    simp
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (D (a * b)) =
      Ideal.Quotient.mk J a * Ideal.Quotient.mk J (D b) +
        Ideal.Quotient.mk J b * Ideal.Quotient.mk J (D a)
    simp [Derivation.leibniz, smul_eq_mul, map_add, map_mul]

lemma quotientDeriv_mk {n : ℕ} (D : Derivation ℂ (BaseRing n) (BaseRing n))
    (J : Ideal (BaseRing n)) (hJ : ∀ f ∈ J, D f ∈ J) (f : BaseRing n) :
    quotientDeriv D J hJ (Ideal.Quotient.mk J f) = Ideal.Quotient.mk J (D f) := rfl

lemma hasRankTwo_of_diag_invariant {n : ℕ} (J : Ideal (BaseRing n)) (c : Fin n → ℂ)
    (hE : ∀ f ∈ J, diagDeriv (fun _ => 1) f ∈ J)
    (hD : ∀ f ∈ J, diagDeriv c f ∈ J)
    (i j : Fin n) (hi : X i ∉ J) (hj : X j ∉ J) (hij : c i ≠ c j) :
    HasRankTwoDerivation (BaseRing n ⧸ J) := by
  have hspan : ∀ (c' : Fin n → ℂ) (h' : ∀ f ∈ J, diagDeriv c' f ∈ J)
      (a : BaseRing n ⧸ J),
      a ∈ Submodule.span ℂ
        {v : BaseRing n ⧸ J | ∃ μ : ℂ, quotientDeriv (diagDeriv c') J h' v = μ • v} := by
    intro c' h' a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [f.as_sum, map_sum]
    refine sum_mem fun s _ => ?_
    rw [show monomial s (coeff s f) = coeff s f • monomial s (1 : ℂ) by
      rw [smul_monomial, smul_eq_mul, mul_one],
      show Ideal.Quotient.mk J (coeff s f • monomial s (1 : ℂ)) =
        coeff s f • Ideal.Quotient.mk J (monomial s 1) from
        map_smul (Ideal.Quotient.mkₐ ℂ J) _ _]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨∑ k : Fin n, (s k : ℂ) * c' k, ?_⟩
    rw [quotientDeriv_mk, diagDeriv_monomial]
    exact map_smul (Ideal.Quotient.mkₐ ℂ J) _ _
  have hmk_X : ∀ (c' : Fin n → ℂ) (h' : ∀ f ∈ J, diagDeriv c' f ∈ J) (k : Fin n),
      quotientDeriv (diagDeriv c') J h' (Ideal.Quotient.mk J (X k)) =
        c' k • Ideal.Quotient.mk J (X k) := by
    intro c' h' k
    rw [quotientDeriv_mk, diagDeriv, mkDerivation_X,
      show C (c' k) * (X k : BaseRing n) = c' k • X k by rw [Algebra.smul_def, algebraMap_eq]]
    exact map_smul (Ideal.Quotient.mkₐ ℂ J) _ _
  refine ⟨quotientDeriv _ J hE, quotientDeriv _ J hD, hspan _ hE, hspan _ hD,
    Ideal.Quotient.mk J (X i), Ideal.Quotient.mk J (X j), c i, c j,
    ?_, ?_, ?_, ?_, hmk_X c hD i, hmk_X c hD j, hij⟩
  · rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  · rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  · simpa using hmk_X (fun _ => 1) hE i
  · simpa using hmk_X (fun _ => 1) hE j

lemma diagDeriv_mem_span {n : ℕ} (c : Fin n → ℂ) (S : Set (BaseRing n))
    (hS : ∀ g ∈ S, ∃ μ : ℂ, diagDeriv c g = μ • g) :
    ∀ f ∈ Ideal.span S, diagDeriv c f ∈ Ideal.span S := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hS g hg with ⟨μ, hμ⟩
    rw [hμ, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r u hu_mem hu =>
    have hmul : diagDeriv c (r * u) = r * diagDeriv c u + u * diagDeriv c r := by
      simp [smul_eq_mul]
    change diagDeriv c (r * u) ∈ Ideal.span S
    rw [hmul, mul_comm u]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ r hu) (Ideal.mul_mem_left _ (diagDeriv c r) hu_mem)

/-! ### Weight-vector initial ideals -/

lemma maxWeight_mem {n : ℕ} (w : Fin n → ℤ) {f : BaseRing n} (hf : f ≠ 0) :
    ∃ s ∈ f.support, monomialWeight w s = maxWeight w f := by
  have hne : (f.support.image (monomialWeight w)).Nonempty :=
    (support_nonempty.mpr hf).image _
  rcases Finset.max_of_nonempty hne with ⟨a, ha⟩
  rcases Finset.mem_image.mp (Finset.mem_of_max ha) with ⟨s, hs, rfl⟩
  exact ⟨s, hs, by simp [maxWeight, ha]⟩

lemma le_maxWeight {n : ℕ} (w : Fin n → ℤ) {f : BaseRing n} {s : Fin n →₀ ℕ}
    (hs : s ∈ f.support) : monomialWeight w s ≤ maxWeight w f := by
  have hne : (f.support.image (monomialWeight w)).Nonempty := ⟨_, Finset.mem_image_of_mem _ hs⟩
  rcases Finset.max_of_nonempty hne with ⟨a, ha⟩
  have hle : (monomialWeight w s : WithBot ℤ) ≤ a :=
    ha ▸ Finset.le_max (Finset.mem_image_of_mem (monomialWeight w) hs)
  simp only [maxWeight, ha, WithBot.unbotD_coe]
  exact WithBot.coe_le_coe.mp hle

lemma coeff_weightInitialForm {n : ℕ} (w : Fin n → ℤ) (f : BaseRing n) (s : Fin n →₀ ℕ) :
    coeff s (weightInitialForm w f) =
      if monomialWeight w s = maxWeight w f then coeff s f else 0 := by
  classical
  simp only [weightInitialForm, coeff_sum, coeff_monomial]
  by_cases hw : monomialWeight w s = maxWeight w f
  · rw [if_pos hw]
    by_cases hs : s ∈ f.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hb; exact if_neg hb
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs, hw⟩) hnot
    · rw [Finset.sum_eq_zero, notMem_support_iff.mp hs]
      intro b hb; exact if_neg (fun h : b = s => hs (h ▸ (Finset.mem_filter.mp hb).1))
  · rw [if_neg hw, Finset.sum_eq_zero]
    intro b hb; exact if_neg (fun h : b = s => hw (h ▸ (Finset.mem_filter.mp hb).2))

noncomputable def wComp {n : ℕ} (w : Fin n → ℤ) (M : ℤ) (f : BaseRing n) : BaseRing n :=
  ∑ s ∈ f.support.filter (fun s => monomialWeight w s = M), monomial s (coeff s f)

lemma coeff_wComp {n : ℕ} (w : Fin n → ℤ) (M : ℤ) (f : BaseRing n) (s : Fin n →₀ ℕ) :
    coeff s (wComp w M f) = if monomialWeight w s = M then coeff s f else 0 := by
  classical
  simp only [wComp, coeff_sum, coeff_monomial]
  by_cases hw : monomialWeight w s = M
  · rw [if_pos hw]
    by_cases hs : s ∈ f.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hb; exact if_neg hb
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs, hw⟩) hnot
    · rw [Finset.sum_eq_zero, notMem_support_iff.mp hs]
      intro b hb; exact if_neg (fun h : b = s => hs (h ▸ (Finset.mem_filter.mp hb).1))
  · rw [if_neg hw, Finset.sum_eq_zero]
    intro b hb; exact if_neg (fun h : b = s => hw (h ▸ (Finset.mem_filter.mp hb).2))

lemma wComp_add {n : ℕ} (w : Fin n → ℤ) (M : ℤ) (f g : BaseRing n) :
    wComp w M (f + g) = wComp w M f + wComp w M g := by
  ext s; simp only [coeff_wComp, coeff_add]; split_ifs <;> ring

lemma homogeneousComponent_weightInitialIdeal {n : ℕ} (w : Fin n → ℤ) (J₁ : Ideal (BaseRing n))
    (hJ₁ : IsHomogeneousIdeal J₁) {g : BaseRing n} (hg : g ∈ weightInitialIdeal w J₁) (d : ℕ) :
    homogeneousComponent d g ∈ weightInitialIdeal w J₁ := by
  refine Submodule.span_induction
    (p := fun g _ => ∀ d, homogeneousComponent d g ∈ weightInitialIdeal w J₁) ?_
    (fun _ => by simp)
    (fun u v _ _ hu hv d => by rw [map_add]; exact add_mem (hu d) (hv d))
    (fun r u _ hu d => by
      rw [smul_eq_mul, r.as_sum, Finset.sum_mul, map_sum]
      refine sum_mem fun s _ => ?_
      by_cases hsd : s.degree ≤ d
      · have hmul : homogeneousComponent d (monomial s (coeff s r) * u) =
            monomial s (coeff s r) * homogeneousComponent (d - s.degree) u := by
          ext t
          simp only [coeff_homogeneousComponent, coeff_monomial_mul']
          by_cases hst : s ≤ t
          · simp only [if_pos hst]
            have hdeg : (t - s).degree + s.degree = t.degree := by
              rw [← degree_add_eq, tsub_add_cancel_of_le hst]
            by_cases htd : t.degree = d
            · rw [if_pos htd, if_pos (by omega)]
            · rw [if_neg htd, if_neg (by omega), mul_zero]
          · simp only [if_neg hst, ite_self]
        rw [hmul]; exact Ideal.mul_mem_left _ _ (hu _)
      · have hmul : homogeneousComponent d (monomial s (coeff s r) * u) = 0 := by
          ext t
          simp only [coeff_homogeneousComponent, coeff_monomial_mul', coeff_zero]
          split_ifs with htd hst
          · exfalso; apply hsd
            rw [← htd, degree_eq_sum, degree_eq_sum]
            exact Finset.sum_le_sum fun i _ => hst i
          · rfl
          · rfl
        rw [hmul]; exact Submodule.zero_mem _)
    hg d
  rintro _ ⟨f, hf, _, rfl⟩ d
  set h := homogeneousComponent d (weightInitialForm w f)
  by_cases hh : h = 0
  · rw [hh]; exact Submodule.zero_mem _
  · set fd := homogeneousComponent d f
    have hfd_mem : fd ∈ J₁ := hJ₁ f hf d
    rcases support_nonempty.mpr hh with ⟨s0, hs0⟩
    have hcs0 := mem_support_iff.mp hs0
    simp only [h, coeff_homogeneousComponent, coeff_weightInitialForm] at hcs0
    split_ifs at hcs0 with hs0d hs0w
    · have hfd_s0 : coeff s0 fd ≠ 0 := by
        rw [coeff_homogeneousComponent, if_pos hs0d]; exact hcs0
      have hfd_ne : fd ≠ 0 := fun h0 => hfd_s0 (by simp [h0])
      have hmax : maxWeight w fd = maxWeight w f := by
        apply le_antisymm
        · rcases maxWeight_mem w hfd_ne with ⟨s, hs, hsw⟩
          rw [← hsw]; refine le_maxWeight w (mem_support_iff.mpr ?_)
          have := mem_support_iff.mp hs
          rw [coeff_homogeneousComponent] at this
          split_ifs at this with h1
          · exact this
          · exact absurd rfl this
        · rw [← hs0w]; exact le_maxWeight w (mem_support_iff.mpr hfd_s0)
      have heq : h = weightInitialForm w fd := by
        ext s
        simp only [h, fd, coeff_homogeneousComponent, coeff_weightInitialForm, hmax]
        split_ifs <;> rfl
      rw [heq]; exact Ideal.subset_span ⟨fd, hfd_mem, hfd_ne, rfl⟩
    · exact absurd rfl hcs0
    · exact absurd rfl hcs0

/-- If `X k ∈ weightInitialIdeal w J₁` and `J₁` is homogeneous, then `J₁` contains a linear form
`X k - ∑_{j : w j < w k} C (a j) * X j`. -/
lemma exists_elim_linear_of_X_mem {n : ℕ} (w : Fin n → ℤ) (J₁ : Ideal (BaseRing n))
    (hJ₁ : IsHomogeneousIdeal J₁) (k : Fin n) (hk : X k ∈ weightInitialIdeal w J₁) :
    ∃ a : Fin n → ℂ, (∀ j, w k ≤ w j → a j = 0) ∧
      X k - ∑ j : Fin n, C (a j) * X j ∈ J₁ := by
  classical
  by_cases h1J : (1 : BaseRing n) ∈ J₁
  · exact ⟨0, fun _ _ => rfl, by simpa using J₁.mul_mem_left (X k) h1J⟩
  have hcoeff0_J₁ : ∀ f ∈ J₁, coeff 0 f = 0 := by
    intro f hf
    by_contra hc
    have h0 := hJ₁ f hf 0
    have heq : homogeneousComponent 0 f = C (coeff 0 f) := by
      ext s; simp only [coeff_homogeneousComponent, coeff_C, degree_eq_zero_iff]
      by_cases hs : s = 0
      · subst hs; simp
      · simp [hs, Ne.symm hs]
    rw [heq] at h0
    apply h1J
    have := J₁.mul_mem_left (C (coeff 0 f)⁻¹) h0
    rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at this
  have hcoeff0_init : ∀ u ∈ weightInitialIdeal w J₁, coeff 0 u = 0 := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => coeff 0 u = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by rw [smul_eq_mul, coeff_mul]; simp [ha]) hu
    rintro _ ⟨f, hf, _, rfl⟩
    simp [coeff_weightInitialForm, hcoeff0_J₁ f hf]
  let S : Set (BaseRing n) := {g | ∃ f ∈ J₁, f.IsHomogeneous 1 ∧ maxWeight w f = w k ∧
    g = weightInitialForm w f}
  have hmem_span : ∀ g ∈ weightInitialIdeal w J₁,
      wComp w (w k) (homogeneousComponent 1 g) ∈ Submodule.span ℂ S := by
    intro g hg
    refine Submodule.span_induction
      (p := fun g _ => wComp w (w k) (homogeneousComponent 1 g) ∈ Submodule.span ℂ S) ?_
      (by
        have : wComp w (w k) (0 : BaseRing n) = 0 := by ext s; simp [coeff_wComp]
        simp [this])
      (fun u v _ _ hu hv => by rw [map_add, wComp_add]; exact add_mem hu hv)
      (fun r u hu_orig hu => by
        have h1 : homogeneousComponent 1 (r • u) =
            C (coeff 0 r) * homogeneousComponent 1 u := by
          ext s
          simp only [smul_eq_mul, coeff_homogeneousComponent, coeff_C_mul]
          by_cases hsd : s.degree = 1
          · rw [if_pos hsd, if_pos hsd, coeff_mul]
            have hs0 : s ≠ 0 := fun h => by simp [h] at hsd
            have hsub : ∀ p ∈ Finset.antidiagonal s, p = (0, s) ∨ p = (s, 0) := by
              intro p hp
              rw [Finset.mem_antidiagonal] at hp
              have hd : p.1.degree + p.2.degree = 1 := by
                rw [← degree_add_eq, hp, hsd]
              rcases Nat.eq_zero_or_pos p.1.degree with h0 | _
              · have hp1 := (degree_eq_zero_iff p.1).mp h0
                exact Or.inl (Prod.ext hp1 (by simpa [hp1] using hp))
              · have hp2 := (degree_eq_zero_iff p.2).mp (by omega)
                exact Or.inr (Prod.ext (by simpa [hp2] using hp) hp2)
            rw [← Finset.sum_subset (s₁ := {(0, s), (s, 0)})
              (fun p hp => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with rfl | rfl <;> simp)
              (fun p hp hnp => absurd (by simp [hsub p hp]) hnp)]
            rw [Finset.sum_pair (fun h => hs0 (Prod.mk.inj h).1.symm),
              hcoeff0_init u hu_orig, mul_zero, add_zero]
          · simp [if_neg hsd]
        rw [h1]
        have hcw : wComp w (w k) (C (coeff 0 r) * homogeneousComponent 1 u) =
            coeff 0 r • wComp w (w k) (homogeneousComponent 1 u) := by
          ext s; simp only [coeff_wComp, coeff_C_mul, coeff_smul, smul_eq_mul]
          split_ifs <;> ring
        rw [hcw]
        exact Submodule.smul_mem _ _ hu)
      hg
    rintro _ ⟨f, hf, _, rfl⟩
    set h := homogeneousComponent 1 (weightInitialForm w f)
    by_cases hh : h = 0
    · have : wComp w (w k) (0 : BaseRing n) = 0 := by ext s; simp [coeff_wComp]
      simp [hh, this]
    · set f1 := homogeneousComponent 1 f
      have hf1 : f1 ∈ J₁ := hJ₁ f hf 1
      have hf1_hom : f1.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 f
      rcases support_nonempty.mpr hh with ⟨s0, hs0⟩
      have hcs0 := mem_support_iff.mp hs0
      simp only [h, coeff_homogeneousComponent, coeff_weightInitialForm] at hcs0
      split_ifs at hcs0 with hs0d hs0w
      · have hf1_s0 : coeff s0 f1 ≠ 0 := by
          rw [coeff_homogeneousComponent, if_pos hs0d]; exact hcs0
        have hf1_ne : f1 ≠ 0 := fun h0 => hf1_s0 (by simp [h0])
        have hmax : maxWeight w f1 = maxWeight w f := by
          apply le_antisymm
          · rcases maxWeight_mem w hf1_ne with ⟨s, hs, hsw⟩
            rw [← hsw]; refine le_maxWeight w (mem_support_iff.mpr ?_)
            have := mem_support_iff.mp hs
            rw [coeff_homogeneousComponent] at this
            split_ifs at this
            · exact this
            · exact absurd rfl this
          · rw [← hs0w]; exact le_maxWeight w (mem_support_iff.mpr hf1_s0)
        have heq : h = weightInitialForm w f1 := by
          ext s; simp only [h, f1, coeff_homogeneousComponent, coeff_weightInitialForm, hmax]
          split_ifs <;> rfl
        rw [heq]
        by_cases hwk : maxWeight w f1 = w k
        · have hw2 : wComp w (w k) (weightInitialForm w f1) = weightInitialForm w f1 := by
            ext s; simp only [coeff_wComp, coeff_weightInitialForm, hwk]; split_ifs <;> rfl
          rw [hw2]; exact Submodule.subset_span ⟨f1, hf1, hf1_hom, hwk, rfl⟩
        · have hw2 : wComp w (w k) (weightInitialForm w f1) = 0 := by
            ext s; simp only [coeff_wComp, coeff_weightInitialForm, coeff_zero]
            split_ifs with h1 h2
            · exact absurd (h2.symm.trans h1) hwk
            · rfl
            · rfl
          rw [hw2]; exact Submodule.zero_mem _
      · exact absurd rfl hcs0
      · exact absurd rfl hcs0
  let L : Submodule ℂ (BaseRing n) :=
    { carrier := {f | f ∈ J₁ ∧ f.IsHomogeneous 1 ∧ ∀ s ∈ f.support, monomialWeight w s ≤ w k}
      zero_mem' := ⟨Submodule.zero_mem _, isHomogeneous_zero _ _ _, by simp⟩
      add_mem' := fun hu hv => ⟨add_mem hu.1 hv.1, hu.2.1.add hv.2.1, fun s hs => by
        rcases Finset.mem_union.mp (support_add hs) with h | h
        · exact hu.2.2 s h
        · exact hv.2.2 s h⟩
      smul_mem' := fun c {u} hu => ⟨by rw [Algebra.smul_def]; exact J₁.mul_mem_left _ hu.1,
        by
          rw [Algebra.smul_def, algebraMap_eq]
          simpa using (isHomogeneous_C (Fin n) c).mul hu.2.1,
        fun s hs => hu.2.2 s (mem_support_iff.mpr fun h0 => mem_support_iff.mp hs (by simp [h0]))⟩ }
  let proj : BaseRing n →ₗ[ℂ] BaseRing n :=
    { toFun := wComp w (w k)
      map_add' := wComp_add w (w k)
      map_smul' := fun c f => by
        ext s; simp only [coeff_wComp, coeff_smul, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hS_sub : Submodule.span ℂ S ≤ Submodule.map proj L := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, hfhom, hmax, rfl⟩
    refine ⟨f, ⟨hf, hfhom, fun s hs => hmax ▸ le_maxWeight w hs⟩, ?_⟩
    ext s; simp [proj, coeff_wComp, coeff_weightInitialForm, hmax]
  have hxk_eq : wComp w (w k) (homogeneousComponent 1 (X k : BaseRing n)) = X k := by
    rw [homComp_eq_self (isHomogeneous_X ℂ k)]
    ext s
    simp only [coeff_wComp, coeff_X]
    by_cases hs : Finsupp.single k 1 = s
    · subst hs; simp [monomialWeight, Finsupp.single_apply]
    · simp [hs]
  rcases hS_sub (hxk_eq ▸ hmem_span (X k) hk) with ⟨f, ⟨hfJ, hfhom, hfle⟩, hfproj⟩
  refine ⟨fun j => if w j < w k then -coeff (Finsupp.single j 1) f else 0,
    fun j hj => if_neg (not_lt.mpr hj), ?_⟩
  convert hfJ using 1
  ext s
  simp only [coeff_sub, coeff_X, coeff_sum, coeff_C_mul]
  by_cases hs1 : ∃ j : Fin n, s = Finsupp.single j 1
  · rcases hs1 with ⟨j, rfl⟩
    have hsum : (∑ i : Fin n, (if w i < w k then -coeff (Finsupp.single i 1) f else 0) *
        if Finsupp.single i 1 = Finsupp.single j 1 then (1 : ℂ) else 0) =
        if w j < w k then -coeff (Finsupp.single j 1) f else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [if_neg (fun h => hij (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hsum]
    have hmwj : monomialWeight w (Finsupp.single j 1) = w j := by simp [monomialWeight,
      Finsupp.single_apply]
    by_cases hlt : w j < w k
    · rw [if_pos hlt, if_neg (fun h => (ne_of_lt hlt)
        (by simpa [monomialWeight, Finsupp.single_apply] using congrArg (monomialWeight w) h.symm))]
      ring
    · rw [if_neg hlt, sub_zero]
      by_cases heq : w j = w k
      · have hp := congrArg (coeff (Finsupp.single j 1)) hfproj
        simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, coeff_wComp, hmwj, if_pos heq,
          coeff_X] at hp
        exact hp.symm
      · have hgt : w k < w j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        rw [if_neg (fun h => (ne_of_lt hgt)
          (by simpa [monomialWeight, Finsupp.single_apply] using congrArg (monomialWeight w) h))]
        by_contra hcf
        exact not_le.mpr hgt (hmwj ▸ hfle _ (mem_support_iff.mpr (Ne.symm hcf)))
  · rw [if_neg (fun h => hs1 ⟨k, h.symm⟩),
      Finset.sum_eq_zero (fun i _ => by rw [if_neg (fun h : Finsupp.single i 1 = s => hs1 ⟨i,
        h.symm⟩), mul_zero]),
      sub_zero]
    by_contra hcf
    have hdeg : ∑ i : Fin n, s i = 1 := sum_eq_of_isHomogeneous hfhom (Ne.symm hcf)
    obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, s j ≠ 0 := by
      by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero hall] at hdeg; omega
    apply hs1; refine ⟨j, ?_⟩
    have hsj : s j = 1 := by
      have hle := Finset.single_le_sum (f :=
        fun i : Fin n => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := Nat.pos_of_ne_zero hj; omega
    ext i
    by_cases hij : i = j
    · subst hij; simp [hsj]
    · rw [Finsupp.single_eq_of_ne hij]
      by_contra hsi
      have hle := Finset.sum_le_sum_of_subset (f := fun x => s x)
        (show ({i, j} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
      rw [Finset.sum_pair hij] at hle
      have := Nat.pos_of_ne_zero hsi; omega

/-- Variable-elimination induction proving `HasRankTwoDerivation` for nontrivial weight initial
ideals. -/
lemma hasRankTwo_weightInitialIdeal : ∀ (n : ℕ) (w : Fin n → ℤ) (J₁ : Ideal (BaseRing n)),
    IsHomogeneousIdeal J₁ →
    IsEmpty ((BaseRing n ⧸ weightInitialIdeal w J₁) ≃ₐ[ℂ] (BaseRing n ⧸ J₁)) →
    HasRankTwoDerivation (BaseRing n ⧸ weightInitialIdeal w J₁)
  | 0, w, J₁, _, hemp => by
    exfalso
    have hwf : ∀ f : BaseRing 0, f ≠ 0 → weightInitialForm w f = f := by
      intro f hf0; ext s
      rw [coeff_weightInitialForm, if_pos]
      rcases maxWeight_mem w hf0 with ⟨t, _, htw⟩
      rw [← htw]; congr 1; exact Subsingleton.elim s t
    have heq : weightInitialIdeal w J₁ = J₁ := by
      apply le_antisymm
      · refine Ideal.span_le.mpr ?_
        rintro _ ⟨f, hf, hf0, rfl⟩; rwa [hwf f hf0]
      · intro f hf
        by_cases hf0 : f = 0
        · simp [hf0]
        · exact hwf f hf0 ▸ Ideal.subset_span ⟨f, hf, hf0, rfl⟩
    exact hemp.false (Ideal.quotientEquivAlgOfEq ℂ heq)
  | n + 1, w, J₁, hJ₁, hemp => by
    classical
    by_cases hex : ∃ k : Fin (n + 1), X k ∈ weightInitialIdeal w J₁
    · rcases hex with ⟨k, hk⟩
      rcases exists_elim_linear_of_X_mem w J₁ hJ₁ k hk with ⟨a, ha_zero, hlin⟩
      let w' : Fin n → ℤ := fun j => w (k.succAbove j)
      let ι : BaseRing n →ₐ[ℂ] BaseRing (n + 1) := rename k.succAbove
      let h : BaseRing n := ∑ j : Fin n, C (a (k.succAbove j)) * X j
      have h_eq : ι h = ∑ i : Fin (n + 1), C (a i) * X i := by
        rw [Fin.sum_univ_succAbove _ k, ha_zero k (le_refl _), map_zero, zero_mul, zero_add]
        simp [ι, h, map_sum, map_mul, rename_X]
      let π : BaseRing (n + 1) →ₐ[ℂ] BaseRing n :=
        aeval (k.insertNth h (fun j => X j))
      have hπι : ∀ g : BaseRing n, π (ι g) = g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [ι, π]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp => simp [ι, π, map_mul, hp, rename_X]
      let J₁' : Ideal (BaseRing n) := Ideal.comap ι.toRingHom J₁
      have hι_hom : ∀ (d : ℕ) (g : BaseRing n),
          homogeneousComponent d (ι g) = ι (homogeneousComponent d g) := by
        intro d g
        conv_lhs => rw [g.as_sum]
        conv_rhs => rw [g.as_sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h1 : (monomial s (coeff s g)).IsHomogeneous s.degree :=
          isHomogeneous_monomial_of_sum s _ (degree_eq_sum s).symm
        have h2 : (ι (monomial s (coeff s g))).IsHomogeneous s.degree := by
          simp only [ι, rename_monomial]
          refine isHomogeneous_monomial_of_sum _ _ ?_
          rw [Fin.sum_univ_succAbove _ k, mapDomain_succAbove_self, zero_add, degree_eq_sum]
          exact Finset.sum_congr rfl fun j _ =>
            Finsupp.mapDomain_apply Fin.succAbove_right_injective s j
        by_cases hsd : s.degree = d
        · subst hsd
          rw [homComp_eq_self h1,
            homComp_eq_self h2]
        · rw [homComp_eq_zero_of_ne h1 hsd,
            homComp_eq_zero_of_ne h2 hsd, map_zero]
      have hJ₁'_hom : IsHomogeneousIdeal J₁' := by
        intro g hg d
        change ι (homogeneousComponent d g) ∈ J₁
        rw [← hι_hom]; exact hJ₁ (ι g) hg d
      have hsub_lin : ∀ f : BaseRing (n + 1), f - ι (π f) ∈ Ideal.span ({X k - ι h} : Set _) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [ι, π]
        | add p q hp hq =>
          rw [show p + q - ι (π (p + q)) = (p - ι (π p)) + (q - ι (π q)) by
            simp [map_add]; ring]
          exact add_mem hp hq
        | mul_X p i hp =>
          have hXi : X i - ι (π (X i)) ∈ Ideal.span ({X k - ι h} : Set _) := by
            refine Fin.succAboveCases k ?_ ?_ i
            · simp only [π, aeval_X, Fin.insertNth_apply_same]
              exact Ideal.subset_span rfl
            · intro j; simp [ι, π, rename_X]
          rw [show p * X i - ι (π (p * X i)) =
            (p - ι (π p)) * X i + ι (π p) * (X i - ι (π (X i))) by simp [map_mul]; ring]
          exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXi)
      have hlin' : X k - ι h ∈ J₁ := by rwa [h_eq]
      have hπ_mem : ∀ f ∈ J₁, π f ∈ J₁' := by
        intro f hf
        change ι (π f) ∈ J₁
        have hdiff : f - ι (π f) ∈ J₁ :=
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hlin')) (hsub_lin f)
        have := sub_mem hf hdiff; rwa [sub_sub_cancel] at this
      let e₁ : (BaseRing (n + 1) ⧸ J₁) ≃ₐ[ℂ] (BaseRing n ⧸ J₁') :=
        AlgEquiv.ofAlgHom
          (Ideal.Quotient.liftₐ J₁ ((Ideal.Quotient.mkₐ ℂ J₁').comp π) fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hπ_mem f hf))
          (Ideal.Quotient.liftₐ J₁' ((Ideal.Quotient.mkₐ ℂ J₁).comp ι) fun g hg =>
            Ideal.Quotient.eq_zero_iff_mem.mpr hg)
          (AlgHom.ext fun x => by
            obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk J₁') (hπι g))
          (AlgHom.ext fun x => by
            obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; symm; rw [Ideal.Quotient.eq]
            exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hlin')) (hsub_lin f))
      have hh_wt : ∀ t ∈ h.support, monomialWeight w' t < w k := by
        intro t ht
        have hne := mem_support_iff.mp ht
        simp only [h, coeff_sum, coeff_C_mul, coeff_X] at hne
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        split_ifs at hj with heq
        · subst heq
          have haj : a (k.succAbove j) ≠ 0 := fun h0 => hj (by simp [h0])
          have hlt : w (k.succAbove j) < w k := by
            by_contra hge; exact haj (ha_zero _ (not_lt.mp hge))
          have : monomialWeight w' (Finsupp.single j 1) = w (k.succAbove j) :=
            by simp [monomialWeight, w', Finsupp.single_apply]
          rwa [this]
        · simp at hj
      have hwt_add : ∀ t1 t2 : Fin n →₀ ℕ,
          monomialWeight w' (t1 + t2) = monomialWeight w' t1 + monomialWeight w' t2 := by
        intro t1 t2
        simp [monomialWeight, add_mul, Finset.sum_add_distrib]
      have hsupport_mul : ∀ (p q : BaseRing n) {t}, t ∈ (p * q).support →
          ∃ t1 ∈ p.support, ∃ t2 ∈ q.support, t1 + t2 = t := by
        intro p q t ht
        have hne := mem_support_iff.mp ht
        rw [coeff_mul] at hne
        obtain ⟨⟨t1, t2⟩, hanti, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact ⟨t1, mem_support_iff.mpr (left_ne_zero_of_mul hmul),
          t2, mem_support_iff.mpr (right_ne_zero_of_mul hmul),
          Finset.mem_antidiagonal.mp hanti⟩
      have hpow_wt : ∀ m : ℕ, 0 < m → ∀ t ∈ (h ^ m).support,
          monomialWeight w' t < (m : ℤ) * w k := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          intro t ht
          rcases Nat.eq_zero_or_pos m with rfl | hm'
          · simpa using hh_wt t (by simpa using ht)
          · rw [pow_succ] at ht
            rcases hsupport_mul _ _ ht with ⟨t1, ht1, t2, ht2, rfl⟩
            have h1 := ih hm' t1 ht1
            have h2 := hh_wt t2 ht2
            rw [hwt_add]; push_cast; linarith
      have hπ_mon : ∀ (s : Fin (n + 1) →₀ ℕ) (c : ℂ),
          π (monomial s c) =
            monomial (s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) c *
              h ^ s k := by
        intro s c
        rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
          Fin.prod_univ_succAbove _ k]
        simp only [map_pow, π, aeval_X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [monomial_eq_C_mul_prod]
        simp only [Finsupp.comapDomain_apply]
        ring
      have hwt_split : ∀ s : Fin (n + 1) →₀ ℕ,
          monomialWeight w s =
            monomialWeight w' (s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) +
              (s k : ℤ) * w k := by
        intro s
        simp only [monomialWeight, w', Fin.sum_univ_succAbove _ k, Finsupp.comapDomain_apply]
        ring
      have hπ_mon_lt : ∀ (s : Fin (n + 1) →₀ ℕ) (c : ℂ), 0 < s k →
          ∀ t ∈ (π (monomial s c)).support, monomialWeight w' t < monomialWeight w s := by
        intro s c hsk t ht
        rw [hπ_mon] at ht
        rcases hsupport_mul _ _ ht with ⟨t1, ht1, t2, ht2, rfl⟩
        have ht1_eq : t1 = s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn :=
          Finset.mem_singleton.mp (support_monomial_subset ht1)
        subst ht1_eq
        have h2 := hpow_wt (s k) hsk t2 ht2
        rw [hwt_add, hwt_split]; linarith
      let J₀ := weightInitialIdeal w J₁
      let J₀' := weightInitialIdeal w' J₁'
      let π₀ : BaseRing (n + 1) →ₐ[ℂ] BaseRing n :=
        aeval (k.insertNth 0 (fun j => X j))
      have hπ₀ι : ∀ g : BaseRing n, π₀ (ι g) = g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [ι, π₀]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp => simp [ι, π₀, map_mul, hp, rename_X]
      have hsub_Xk : ∀ f : BaseRing (n + 1), f - ι (π₀ f) ∈ Ideal.span ({X k} : Set _) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp [ι, π₀]
        | add p q hp hq =>
          rw [show p + q - ι (π₀ (p + q)) = (p - ι (π₀ p)) + (q - ι (π₀ q)) by
            simp [map_add]; ring]
          exact add_mem hp hq
        | mul_X p i hp =>
          have hXi : X i - ι (π₀ (X i)) ∈ Ideal.span ({X k} : Set _) := by
            refine Fin.succAboveCases k ?_ ?_ i
            · simp only [π₀, aeval_X, Fin.insertNth_apply_same, map_zero, sub_zero]
              exact Ideal.subset_span rfl
            · intro j; simp [ι, π₀, rename_X]
          rw [show p * X i - ι (π₀ (p * X i)) =
            (p - ι (π₀ p)) * X i + ι (π₀ p) * (X i - ι (π₀ (X i))) by simp [map_mul]; ring]
          exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXi)
      have hι_wt : ∀ t : Fin n →₀ ℕ,
          monomialWeight w (t.mapDomain k.succAbove) = monomialWeight w' t := by
        intro t
        simp only [monomialWeight, w', Fin.sum_univ_succAbove _ k, mapDomain_succAbove_self,
          Nat.cast_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.mapDomain_apply Fin.succAbove_right_injective]
      have hcoeff_ι : ∀ (g : BaseRing n) (t : Fin n →₀ ℕ),
          coeff (t.mapDomain k.succAbove) (ι g) = coeff t g :=
        fun g t => coeff_rename_mapDomain k.succAbove Fin.succAbove_right_injective g t
      have hι_mem_J₀ : ∀ g ∈ J₀', ι g ∈ J₀ := by
        intro g hg
        refine Submodule.span_induction (p := fun g _ => ι g ∈ J₀) ?_ (by simp)
          (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
          (fun r u _ hu => by rw [smul_eq_mul, map_mul]; exact J₀.mul_mem_left _ hu) hg
        rintro _ ⟨g, hgJ, hg0, rfl⟩
        have hιg0 : ι g ≠ 0 := fun h0 => hg0 (by simpa [hπι] using congrArg π h0)
        have hsupp : (ι g).support = g.support.map
            ⟨Finsupp.mapDomain k.succAbove,
              Finsupp.mapDomain_injective Fin.succAbove_right_injective⟩ := by
          ext s
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_support_iff]
          constructor
          · intro hne
            have hne' : coeff s (∑ t ∈ g.support, ι (monomial t (coeff t g))) ≠ 0 := by
              rwa [← map_sum, ← g.as_sum]
            rw [coeff_sum] at hne'
            obtain ⟨t, htg, hts⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
            simp only [ι, rename_monomial, coeff_monomial] at hts
            split_ifs at hts with heq
            · exact ⟨t, hts, heq⟩
            · exact absurd rfl hts
          · rintro ⟨t, htg, rfl⟩
            rwa [hcoeff_ι]
        have hmax : maxWeight w (ι g) = maxWeight w' g := by
          have himg : (ι g).support.image (monomialWeight w) =
              g.support.image (monomialWeight w') := by
            ext M; simp [hsupp, hι_wt]
          simp [maxWeight, himg]
        have hinit_eq : ι (weightInitialForm w' g) = weightInitialForm w (ι g) := by
          simp only [weightInitialForm, map_sum]
          symm
          rw [hsupp, Finset.filter_map, Finset.sum_map]
          refine Finset.sum_congr (by ext t; simp [Function.comp, hι_wt, hmax]) fun t _ => ?_
          simp [Function.Embedding.coeFn_mk, hcoeff_ι, ι, rename_monomial]
        rw [hinit_eq]
        exact Ideal.subset_span ⟨ι g, hgJ, hιg0, rfl⟩
      have hπ₀_mem_J₀' : ∀ f ∈ J₀, π₀ f ∈ J₀' := by
        intro f hf
        refine Submodule.span_induction (p := fun f _ => π₀ f ∈ J₀') ?_ (by simp)
          (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
          (fun r u _ hu => by rw [smul_eq_mul, map_mul]; exact J₀'.mul_mem_left _ hu) hf
        rintro _ ⟨f, hfJ, _, rfl⟩
        set p := π₀ (weightInitialForm w f)
        by_cases hp0 : p = 0
        · simp [hp0]
        · have hπ₀_mon : ∀ (s : Fin (n + 1) →₀ ℕ) (c : ℂ) (t : Fin n →₀ ℕ),
              coeff t (π₀ (monomial s c)) =
                if s = t.mapDomain k.succAbove then c else 0 := by
            intro s c t
            rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
              Fin.prod_univ_succAbove _ k]
            simp only [map_pow, π₀, aeval_X, Fin.insertNth_apply_same,
              Fin.insertNth_apply_succAbove]
            rcases Nat.eq_zero_or_pos (s k) with hsk0 | hskp
            · rw [hsk0, pow_zero, one_mul]
              have hpr : C c * ∏ j : Fin n, (X j : BaseRing n) ^ s (k.succAbove j) =
                  monomial (s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) c := by
                rw [monomial_eq_C_mul_prod]; simp
              rw [hpr, coeff_monomial]
              have hiff : s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn = t ↔
                  s = t.mapDomain k.succAbove := by
                constructor
                · rintro rfl; ext i
                  refine Fin.succAboveCases k ?_ ?_ i
                  · rw [hsk0, mapDomain_succAbove_self]
                  · intro j; exact (Finsupp.mapDomain_apply Fin.succAbove_right_injective
                    (s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) j).symm
                · rintro rfl; ext j
                  simp [Finsupp.mapDomain_apply Fin.succAbove_right_injective]
              by_cases hs : s = t.mapDomain k.succAbove
              · rw [if_pos hs, if_pos (hiff.mpr hs)]
              · rw [if_neg hs, if_neg (mt hiff.mp hs)]
            · rw [zero_pow hskp.ne', zero_mul, mul_zero, coeff_zero, if_neg]
              rintro rfl; have := mapDomain_succAbove_self k t; omega
          have hcoeff_p : ∀ t : Fin n →₀ ℕ,
              coeff t p = if monomialWeight w' t = maxWeight w f then
                coeff (t.mapDomain k.succAbove) f else 0 := by
            intro t
            simp only [p, weightInitialForm, map_sum, coeff_sum, hπ₀_mon]
            set s0 := t.mapDomain k.succAbove
            by_cases hmw : monomialWeight w' t = maxWeight w f
            · rw [if_pos hmw]
              by_cases hs0 : s0 ∈ f.support
              · rw [Finset.sum_eq_single s0]
                · simp
                · intro b _ hb; exact if_neg hb
                · intro hnot
                  exact absurd (Finset.mem_filter.mpr ⟨hs0, (hι_wt t).trans hmw⟩) hnot
              · rw [Finset.sum_eq_zero, notMem_support_iff.mp hs0]
                intro b hb; exact if_neg (fun he : b = s0 => hs0 (he ▸ (Finset.mem_filter.mp hb).1))
            · rw [if_neg hmw, Finset.sum_eq_zero]
              intro b hb
              exact if_neg (fun he : b =
                s0 => hmw ((hι_wt t).symm.trans (show monomialWeight w s0 =
                  maxWeight w f from he ▸ (Finset.mem_filter.mp hb).2)))
          have hcoeff_πf : ∀ t : Fin n →₀ ℕ, maxWeight w f ≤ monomialWeight w' t →
              coeff t (π f) = coeff (t.mapDomain k.succAbove) f := by
            intro t hge
            conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
            set s0 := t.mapDomain k.succAbove
            have hterm : ∀ s ∈ f.support, s ≠ s0 → coeff t (π (monomial s (coeff s f))) = 0 := by
              intro s hs hne
              rcases Nat.eq_zero_or_pos (s k) with hsk0 | hskp
              · rw [hπ_mon, hsk0, pow_zero, mul_one, coeff_monomial, if_neg]
                intro heq; apply hne; subst heq; ext i
                refine Fin.succAboveCases k ?_ ?_ i
                · rw [hsk0, mapDomain_succAbove_self]
                · intro j; exact (Finsupp.mapDomain_apply Fin.succAbove_right_injective
                  (s.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) j).symm
              · by_contra hct
                have hlt := hπ_mon_lt s (coeff s f) hskp t (mem_support_iff.mpr hct)
                have hle := le_maxWeight w hs
                omega
            by_cases hs0 : s0 ∈ f.support
            · rw [Finset.sum_eq_single s0]
              · have hs0k : s0 k = 0 := mapDomain_succAbove_self k t
                have hcm : s0.comapDomain k.succAbove Fin.succAbove_right_injective.injOn = t := by
                  ext j; simp [s0, Finsupp.mapDomain_apply Fin.succAbove_right_injective]
                rw [hπ_mon, hs0k, pow_zero, mul_one, hcm, coeff_monomial, if_pos rfl]
              · exact hterm
              · intro hnot; exact absurd hs0 hnot
            · rw [Finset.sum_eq_zero (fun s hs => hterm s hs (fun he => hs0 (he ▸ hs))),
                notMem_support_iff.mp hs0]
          rcases support_nonempty.mpr hp0 with ⟨t0, ht0⟩
          have ht0_ne := mem_support_iff.mp ht0
          rw [hcoeff_p] at ht0_ne
          split_ifs at ht0_ne with ht0_wt
          · have hπf_ne : π f ≠ 0 := fun h0 => ht0_ne
              (by rw [← hcoeff_πf t0 (le_of_eq ht0_wt.symm), h0, coeff_zero])
            have hmax_πf : maxWeight w' (π f) = maxWeight w f := by
              apply le_antisymm
              · rcases maxWeight_mem w' hπf_ne with ⟨t, ht, htw⟩
                rw [← htw]; by_contra hgt; push Not at hgt
                have hct := mem_support_iff.mp ht
                rw [hcoeff_πf t (le_of_lt hgt)] at hct
                have hle := le_maxWeight w (mem_support_iff.mpr hct)
                rw [hι_wt] at hle; omega
              · rw [← ht0_wt]; refine le_maxWeight w' (mem_support_iff.mpr ?_)
                rw [hcoeff_πf t0 (le_of_eq ht0_wt.symm)]; exact ht0_ne
            have hp_eq : p = weightInitialForm w' (π f) := by
              ext t
              rw [hcoeff_p, coeff_weightInitialForm, hmax_πf]
              split_ifs with hmw
              · exact (hcoeff_πf t (le_of_eq hmw.symm)).symm
              · rfl
            rw [hp_eq]
            exact Ideal.subset_span ⟨π f, hπ_mem f hfJ, hπf_ne, rfl⟩
          · exact absurd rfl ht0_ne
      let e₀ : (BaseRing (n + 1) ⧸ J₀) ≃ₐ[ℂ] (BaseRing n ⧸ J₀') :=
        AlgEquiv.ofAlgHom
          (Ideal.Quotient.liftₐ J₀ ((Ideal.Quotient.mkₐ ℂ J₀').comp π₀) fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hπ₀_mem_J₀' f hf))
          (Ideal.Quotient.liftₐ J₀' ((Ideal.Quotient.mkₐ ℂ J₀).comp ι) fun g hg =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hι_mem_J₀ g hg))
          (AlgHom.ext fun x => by
            obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk J₀') (hπ₀ι g))
          (AlgHom.ext fun x => by
            obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _; symm; rw [Ideal.Quotient.eq]
            exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk)) (hsub_Xk f))
      exact hasRankTwoDerivation_of_algEquiv e₀
        (hasRankTwo_weightInitialIdeal n w' J₁' hJ₁'_hom
          ⟨fun e => hemp.false (e₀.trans (e.trans e₁.symm))⟩)
    · push Not at hex
      by_cases hconst : ∀ i j : Fin (n + 1), w i = w j
      · exfalso
        have hhom_self : ∀ (d : ℕ) (f : BaseRing (n + 1)), f.IsHomogeneous d → f ≠ 0 →
            weightInitialForm w f = f := by
          intro d f hfh hf0
          have hall : ∀ s ∈ f.support, monomialWeight w s = (d : ℤ) * w 0 := by
            intro s hs
            have hd := sum_eq_of_isHomogeneous hfh (mem_support_iff.mp hs)
            calc monomialWeight w s = ∑ i : Fin (n + 1), (s i : ℤ) * w 0 :=
                  Finset.sum_congr rfl fun i _ => by rw [hconst i 0]
              _ = (∑ i : Fin (n + 1), (s i : ℤ)) * w 0 := (Finset.sum_mul _ _ _).symm
              _ = (d : ℤ) * w 0 := by rw [← Nat.cast_sum, hd]
          rcases maxWeight_mem w hf0 with ⟨s0, hs0, hs0w⟩
          have hM : maxWeight w f = (d : ℤ) * w 0 := hs0w.symm.trans (hall s0 hs0)
          ext s; rw [coeff_weightInitialForm]
          by_cases hs : s ∈ f.support
          · rw [if_pos ((hall s hs).trans hM.symm)]
          · rw [notMem_support_iff.mp hs, ite_self]
        have hle : weightInitialIdeal w J₁ ≤ J₁ := by
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨f, hf, _, rfl⟩
          rw [← sum_homogeneousComponent (weightInitialForm w f)]
          refine sum_mem fun d _ => ?_
          set h := homogeneousComponent d (weightInitialForm w f)
          by_cases hh : h = 0
          · simp [hh]
          · set fd := homogeneousComponent d f
            rcases support_nonempty.mpr hh with ⟨s0, hs0⟩
            have hcs0 := mem_support_iff.mp hs0
            simp only [h, coeff_homogeneousComponent, coeff_weightInitialForm] at hcs0
            split_ifs at hcs0 with hs0d hs0w
            · have hfd_s0 : coeff s0 fd ≠ 0 := by
                rw [coeff_homogeneousComponent, if_pos hs0d]; exact hcs0
              have hfd_ne : fd ≠ 0 := fun h0 => hfd_s0 (by simp [h0])
              have hinit := hhom_self d fd (homogeneousComponent_isHomogeneous d f) hfd_ne
              have hM : maxWeight w fd = maxWeight w f := by
                apply le_antisymm
                · rcases maxWeight_mem w hfd_ne with ⟨s, hs, hsw⟩
                  rw [← hsw]; refine le_maxWeight w (mem_support_iff.mpr ?_)
                  have := mem_support_iff.mp hs
                  rw [coeff_homogeneousComponent] at this
                  split_ifs at this
                  · exact this
                  · exact absurd rfl this
                · rw [← hs0w]; exact le_maxWeight w (mem_support_iff.mpr hfd_s0)
              have hfd_eq : h = fd := by
                ext s
                have hc := congrArg (coeff s) hinit
                rw [coeff_weightInitialForm, hM] at hc
                simp only [h, fd, coeff_homogeneousComponent, coeff_weightInitialForm]
                split_ifs with hsd hmw
                · rfl
                · have hcfd : coeff s fd = coeff s f := by
                    simp only [fd, coeff_homogeneousComponent, if_pos hsd]
                  rw [← hcfd, ← hc, if_neg hmw]
                · rfl
              rw [hfd_eq]; exact hJ₁ f hf d
            · exact absurd rfl hcs0
            · exact absurd rfl hcs0
        have hge : J₁ ≤ weightInitialIdeal w J₁ := by
          intro f hf
          rw [← sum_homogeneousComponent f]
          refine sum_mem fun d _ => ?_
          set fd := homogeneousComponent d f
          by_cases hfd : fd = 0
          · simp [hfd]
          · rw [← hhom_self d fd (homogeneousComponent_isHomogeneous d f) hfd]
            exact Ideal.subset_span ⟨fd, hJ₁ f hf d, hfd, rfl⟩
        exact hemp.false (Ideal.quotientEquivAlgOfEq ℂ (le_antisymm hle hge))
      · push Not at hconst
        rcases hconst with ⟨i, j, hij⟩
        have hE : ∀ g ∈ weightInitialIdeal w J₁,
            diagDeriv (fun _ => 1) g ∈ weightInitialIdeal w J₁ := by
          intro g hg
          rw [← sum_homogeneousComponent g, map_sum]
          refine sum_mem fun d _ => ?_
          have hd := homogeneousComponent_weightInitialIdeal w J₁ hJ₁ hg d
          have heig : diagDeriv (fun _ => 1) (homogeneousComponent d g) =
              (d : ℂ) • homogeneousComponent d g := by
            conv_lhs => rw [(homogeneousComponent d g).as_sum, map_sum]
            conv_rhs => rw [(homogeneousComponent d g).as_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [diagDeriv_monomial]
            congr 1
            have hsd := sum_eq_of_isHomogeneous (homogeneousComponent_isHomogeneous d g)
              (mem_support_iff.mp hs)
            simp [← Nat.cast_sum, hsd]
          rw [heig, Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ hd
        have hD : ∀ g ∈ weightInitialIdeal w J₁,
            diagDeriv (fun k => (w k : ℂ)) g ∈ weightInitialIdeal w J₁ := by
          refine diagDeriv_mem_span _ _ ?_
          rintro _ ⟨f, _, _, rfl⟩
          refine ⟨(maxWeight w f : ℂ), ?_⟩
          conv_lhs => rw [weightInitialForm, map_sum]
          conv_rhs => rw [weightInitialForm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [diagDeriv_monomial]
          congr 1
          rw [← (Finset.mem_filter.mp hs).2]; simp [monomialWeight]
        exact hasRankTwo_of_diag_invariant (weightInitialIdeal w J₁) (fun k => (w k : ℂ))
          hE hD i j (hex i) (hex j) (by exact_mod_cast hij)

/-! ### Monomial-order initial ideals -/

lemma mem_monomialInitialIdeal_iff {n : ℕ} (ord : MonomialOrder.{0, 0} (Fin n))
    (J₁ : Ideal (BaseRing n)) (g : BaseRing n) :
    g ∈ monomialInitialIdeal ord J₁ ↔
      ∀ s ∈ g.support, ∃ f ∈ J₁, f ≠ 0 ∧ ord.degree f ≤ s := by
  classical
  constructor
  · intro hg
    refine Submodule.span_induction
      (p := fun g _ => ∀ s ∈ g.support, ∃ f ∈ J₁, f ≠ 0 ∧ ord.degree f ≤ s) ?_
      (by simp)
      (fun u v _ _ hu hv s hs => by
        rcases Finset.mem_union.mp (support_add hs) with h | h
        · exact hu s h
        · exact hv s h)
      (fun r u _ hu s hs => by
        have hne := mem_support_iff.mp hs
        rw [smul_eq_mul, coeff_mul] at hne
        obtain ⟨⟨t1, t2⟩, hanti, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rcases hu t2 (mem_support_iff.mpr (right_ne_zero_of_mul hmul)) with ⟨f, hf, hf0, hle⟩
        have hadd := Finset.mem_antidiagonal.mp hanti
        exact ⟨f, hf, hf0, fun i => le_trans (hle i) (by
          have h1 : t1 i + t2 i = s i := congrArg (fun q : Fin n →₀ ℕ => q i) hadd
          omega)⟩)
      hg
    rintro _ ⟨f, hf, hf0, rfl⟩ s hs
    have hse : s = ord.degree f := Finset.mem_singleton.mp (support_monomial_subset hs)
    exact ⟨f, hf, hf0, hse ▸ le_rfl⟩
  · intro h
    rw [g.as_sum]
    refine sum_mem fun s hs => ?_
    rcases h s hs with ⟨f, hf, hf0, hle⟩
    have hlc : ord.leadingCoeff f ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
    have heq : monomial s (coeff s g) =
        monomial (s - ord.degree f) (coeff s g * (ord.leadingCoeff f)⁻¹) *
          monomial (ord.degree f) (ord.leadingCoeff f) := by
      rw [monomial_mul, tsub_add_cancel_of_le hle, mul_assoc, inv_mul_cancel₀ hlc, mul_one]
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, hf0, rfl⟩)

lemma exists_hom1_deg_single {n : ℕ} (ord : MonomialOrder.{0, 0} (Fin n))
    (J₁ : Ideal (BaseRing n)) (hJ₁ : IsHomogeneousIdeal J₁)
    (h1 : (1 : BaseRing n) ∉ J₁) {k : Fin n} (hk : X k ∈ monomialInitialIdeal ord J₁) :
    ∃ f ∈ J₁, f.IsHomogeneous 1 ∧ f ≠ 0 ∧ ord.degree f = Finsupp.single k 1 := by
  classical
  have hs : Finsupp.single k 1 ∈ (X k : BaseRing n).support := by
    rw [mem_support_iff]; simp
  rcases (mem_monomialInitialIdeal_iff ord J₁ (X k)).mp hk _ hs with ⟨f, hf, hf0, hle⟩
  have hdeg_ne0 : ord.degree f ≠ 0 := by
    intro h0
    have hf0_c : coeff 0 f ≠ 0 := by
      rw [← h0]; exact MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
    have hc := hJ₁ f hf 0
    have heq : homogeneousComponent 0 f = C (coeff 0 f) := by
      ext s; simp only [coeff_homogeneousComponent, coeff_C, degree_eq_zero_iff]
      by_cases h : s = 0
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [heq] at hc
    apply h1
    have := J₁.mul_mem_left (C (coeff 0 f)⁻¹) hc
    rwa [← map_mul, inv_mul_cancel₀ hf0_c, map_one] at this
  have hdeg_eq : ord.degree f = Finsupp.single k 1 := by
    ext i
    by_cases hik : i = k
    · subst hik
      have hle_k : ord.degree f i ≤ 1 := by simpa using hle i
      rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hle_k) with h0 | h1'
      · exfalso; apply hdeg_ne0; ext j
        by_cases hjk : j = i
        · simp [hjk, h0]
        · have hj0 := hle j; rw [Finsupp.single_eq_of_ne hjk] at hj0; rw [Finsupp.zero_apply];
          exact Nat.eq_zero_of_le_zero hj0
      · simp [h1']
    · have hi0 := hle i; rw [Finsupp.single_eq_of_ne hik] at hi0; rw [Finsupp.single_eq_of_ne hik];
      exact Nat.eq_zero_of_le_zero hi0
  set f1 := homogeneousComponent 1 f
  have hf1_c : coeff (Finsupp.single k 1) f1 ≠ 0 := by
    rw [coeff_homogeneousComponent, if_pos (by simp [Finsupp.degree_single])]
    rw [← hdeg_eq]; exact MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
  have hf1_ne : f1 ≠ 0 := fun h0 => hf1_c (by simp [h0])
  refine ⟨f1, hJ₁ f hf 1, homogeneousComponent_isHomogeneous 1 f, hf1_ne, ?_⟩
  apply ord.toSyn.injective
  apply le_antisymm
  · rw [← hdeg_eq]
    refine ord.degree_le_iff.mpr fun s hs => ?_
    have hcs := mem_support_iff.mp hs
    rw [coeff_homogeneousComponent] at hcs
    split_ifs at hcs
    · exact ord.le_degree (mem_support_iff.mpr hcs)
    · exact absurd rfl hcs
  · exact ord.le_degree (mem_support_iff.mpr hf1_c)

lemma hasRankTwo_monomialInitialIdeal {n : ℕ} (ord : MonomialOrder.{0, 0} (Fin n))
    (J₁ : Ideal (BaseRing n)) (hJ₁ : IsHomogeneousIdeal J₁)
    (hemp : IsEmpty ((BaseRing n ⧸ monomialInitialIdeal ord J₁) ≃ₐ[ℂ] (BaseRing n ⧸ J₁))) :
    HasRankTwoDerivation (BaseRing n ⧸ monomialInitialIdeal ord J₁) := by
  classical
  let J₀ := monomialInitialIdeal ord J₁
  by_cases htwo : ∃ i j : Fin n, i ≠ j ∧ X i ∉ J₀ ∧ X j ∉ J₀
  · rcases htwo with ⟨i, j, hij, hi, hj⟩
    have hinv : ∀ c : Fin n → ℂ, ∀ f ∈ J₀, diagDeriv c f ∈ J₀ := fun c =>
      diagDeriv_mem_span c _ (by rintro _ ⟨f, _, _, rfl⟩; exact ⟨_,
        diagDeriv_monomial c (ord.degree f) (ord.leadingCoeff f)⟩)
    exact hasRankTwo_of_diag_invariant J₀ (fun k => if k = i then 1 else 0)
      (hinv _) (hinv _) i j hi hj (by simp [Ne.symm hij])
  · exfalso
    by_cases h1 : (1 : BaseRing n) ∈ J₁
    · have hJ₁_top : J₁ = ⊤ := Ideal.eq_top_of_isUnit_mem J₁ h1 isUnit_one
      have h10 : (1 : BaseRing n) ∈ J₀ :=
        (mem_monomialInitialIdeal_iff ord J₁ 1).mpr fun s _ =>
          ⟨1, h1, one_ne_zero, by simp⟩
      have hJ₀_top : J₀ = ⊤ := Ideal.eq_top_of_isUnit_mem J₀ h10 isUnit_one
      exact hemp.false (Ideal.quotientEquivAlgOfEq ℂ (hJ₀_top.trans hJ₁_top.symm))
    have h10 : (1 : BaseRing n) ∉ J₀ := by
      intro hmem
      have hs0 : (0 : Fin n →₀ ℕ) ∈ (1 : BaseRing n).support := by
        rw [mem_support_iff, coeff_one, if_pos rfl]; exact one_ne_zero
      rcases (mem_monomialInitialIdeal_iff ord J₁ 1).mp hmem 0 hs0 with ⟨f, hf, hf0, hle⟩
      have hd0 : ord.degree f = 0 := Finsupp.ext fun k => Nat.eq_zero_of_le_zero (hle k)
      have hc0 : coeff 0 f ≠ 0 := hd0 ▸ MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
      have h0 := hJ₁ f hf 0
      have heq : homogeneousComponent 0 f = C (coeff 0 f) := by
        ext s; simp only [coeff_homogeneousComponent, coeff_C, degree_eq_zero_iff]
        by_cases hs : s = 0
        · subst hs; simp
        · simp [hs, Ne.symm hs]
      rw [heq] at h0
      apply h1
      have := J₁.mul_mem_left (C (coeff 0 f)⁻¹) h0
      rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
    -- Upper-triangular back-substitution along `ord.toSyn (Finsupp.single k 1)`:
    -- every `k` with `X k ∈ J₀` reduces in `J₁` to a multiple of variables `X i` with `X i ∉ J₀`.
    have hred : ∀ k : Fin n, X k ∈ J₀ →
        ∃ a : Fin n → ℂ, (∀ j, X j ∈ J₀ → a j = 0) ∧
          (∀ j, a j ≠ 0 → ord.toSyn (Finsupp.single j 1) < ord.toSyn (Finsupp.single k 1)) ∧
          X k - ∑ j : Fin n, C (a j) * X j ∈ J₁ := by
      refine fun k => @WellFounded.induction (Fin n) _
        (InvImage.wf (fun k : Fin n => ord.toSyn (Finsupp.single k 1)) wellFounded_lt)
        (fun k => X k ∈ J₀ → ∃ a : Fin n → ℂ, (∀ j, X j ∈ J₀ → a j = 0) ∧
          (∀ j, a j ≠ 0 → ord.toSyn (Finsupp.single j 1) < ord.toSyn (Finsupp.single k 1)) ∧
          X k - ∑ j : Fin n, C (a j) * X j ∈ J₁) k ?_
      intro k ih hk
      rcases exists_hom1_deg_single ord J₁ hJ₁ h1 hk with ⟨f, hfJ, hfhom, hf0, hfdeg⟩
      have hck : coeff (Finsupp.single k 1) f ≠ 0 :=
        hfdeg ▸ MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
      let g : BaseRing n := C (coeff (Finsupp.single k 1) f)⁻¹ * f
      have hgJ : g ∈ J₁ := J₁.mul_mem_left _ hfJ
      let b : Fin n → ℂ := fun j => if j = k then 0 else -coeff (Finsupp.single j 1) g
      have hblt : ∀ j, b j ≠ 0 →
          ord.toSyn (Finsupp.single j 1) < ord.toSyn (Finsupp.single k 1) := by
        intro j hbj
        have hjk : j ≠ k := fun h => hbj (by simp [b, h])
        have hcj : coeff (Finsupp.single j 1) f ≠ 0 := fun h0 => hbj (by simp [b, g, hjk, h0])
        have hle : ord.toSyn (Finsupp.single j 1) ≤ ord.toSyn (Finsupp.single k 1) :=
          hfdeg ▸ ord.le_degree (mem_support_iff.mpr hcj)
        exact lt_of_le_of_ne hle fun he =>
          hjk (Finsupp.single_left_injective one_ne_zero (ord.toSyn.injective he))
      have hg_eq : g = X k - ∑ j : Fin n, C (b j) * X j := by
        ext s
        simp only [g, b, coeff_sub, coeff_C_mul, coeff_X, coeff_sum]
        by_cases hs1 : ∃ j : Fin n, s = Finsupp.single j 1
        · rcases hs1 with ⟨j, rfl⟩
          rw [Finset.sum_eq_single j (fun i _ hij => by
              rw [if_neg (fun h => hij (Finsupp.single_left_injective one_ne_zero h)), mul_zero])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp only [↓reduceIte, mul_one]
          by_cases hjk : j = k
          · subst hjk; simp [inv_mul_cancel₀ hck]
          · rw [if_neg hjk,
            if_neg (fun h => hjk (Finsupp.single_left_injective one_ne_zero h.symm))]
            ring
        · rw [if_neg (fun h => hs1 ⟨k, h.symm⟩),
            Finset.sum_eq_zero (fun i _ => by rw [if_neg (fun h : Finsupp.single i 1 =
              s => hs1 ⟨i, h.symm⟩), mul_zero]),
            sub_zero]
          suffices coeff s f = 0 by simp [this]
          by_contra hcf
          have hdeg := sum_eq_of_isHomogeneous hfhom hcf
          obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, s j ≠ 0 := by
            by_contra hall; push Not at hall
            rw [Finset.sum_eq_zero hall] at hdeg; omega
          apply hs1; refine ⟨j, ?_⟩
          have hsj : s j = 1 := by
            have := Finset.single_le_sum (f :=
              fun i : Fin n => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            have := Nat.pos_of_ne_zero hj; omega
          ext i
          by_cases hij : i = j
          · subst hij; simp [hsj]
          · rw [Finsupp.single_eq_of_ne hij]
            by_contra hsi
            have hle := Finset.sum_le_sum_of_subset (f := fun x => s x)
              (show ({i, j} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
            rw [Finset.sum_pair hij] at hle
            have := Nat.pos_of_ne_zero hsi; omega
      have hsub : ∀ j : Fin n, ∃ rj : Fin n → ℂ,
          (∀ m, X m ∈ J₀ → rj m = 0) ∧
          (∀ m, rj m ≠ 0 → ord.toSyn (Finsupp.single m 1) < ord.toSyn (Finsupp.single k 1)) ∧
          C (b j) * (X j - ∑ m : Fin n, C (rj m) * X m) ∈ J₁ := by
        intro j
        by_cases hbj : b j = 0
        · exact ⟨0, fun _ _ => rfl, fun _ h => absurd rfl h, by simp [hbj]⟩
        · by_cases hxj : X j ∈ J₀
          · rcases ih j (hblt j hbj) hxj with ⟨rj, hrj0, hrjlt, hrjJ⟩
            exact ⟨rj, hrj0, fun m hm => lt_trans (hrjlt m hm) (hblt j hbj),
              J₁.mul_mem_left _ hrjJ⟩
          · refine ⟨fun m => if m = j then 1 else 0,
              fun m hm => if_neg (fun he : m = j => hxj (he ▸ hm)),
              fun m hm => by
                by_cases hmj : m = j
                · subst hmj; exact hblt m hbj
                · simp [hmj] at hm,
              by simp⟩
      choose rj hrj0 hrjlt hrjJ using hsub
      refine ⟨fun m => ∑ j : Fin n, b j * rj j m,
        fun m hm => Finset.sum_eq_zero fun j _ => by simp [hrj0 j m hm],
        fun m hm => by
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          exact hrjlt j m (right_ne_zero_of_mul hj),
        ?_⟩
      have hsumJ : ∑ j : Fin n, C (b j) * (X j - ∑ m : Fin n, C (rj j m) * X m) ∈ J₁ :=
        sum_mem fun j _ => hrjJ j
      have hcomb := add_mem (hg_eq ▸ hgJ) hsumJ
      convert hcomb using 1
      simp only [map_sum, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j m => C (b j) * (C (rj j m) * X m))]
      simp only [mul_assoc]
      ring
    -- Now split into 0 surviving variables vs 1 surviving variable.
    by_cases hone : ∃ i₀ : Fin n, X i₀ ∉ J₀
    · rcases hone with ⟨i₀, hi₀⟩
      have hother : ∀ k : Fin n, k ≠ i₀ → X k ∈ J₀ := by
        intro k hki; by_contra hk
        exact htwo ⟨k, i₀, hki, hk, hi₀⟩
      have hlin : ∀ k : Fin n, k ≠ i₀ →
          ∃ ck : ℂ, (ck ≠ 0 → ord.toSyn (Finsupp.single i₀ 1) < ord.toSyn (Finsupp.single k 1)) ∧
            X k - C ck * X i₀ ∈ J₁ := by
        intro k hki
        rcases hred k (hother k hki) with ⟨a, ha0, halt, haJ⟩
        refine ⟨a i₀, halt i₀, ?_⟩
        convert haJ using 2
        rw [Finset.sum_eq_single i₀
          (fun j _ hji => by rw [ha0 j (hother j hji), map_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ i₀) h)]
      choose ck hck_lt hck_mem using hlin
      let cfun : Fin n → ℂ := fun k => if hki : k = i₀ then 1 else ck k hki
      let ev : BaseRing n →ₐ[ℂ] Polynomial ℂ :=
        aeval (fun k => Polynomial.C (cfun k) * Polynomial.X)
      let ι1 : Polynomial ℂ →ₐ[ℂ] BaseRing n := Polynomial.aeval (X i₀)
      have hev_ι1 : ∀ p : Polynomial ℂ, ev (ι1 p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial d a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [ev, ι1, cfun, map_mul,
          map_pow]
      have hsub_ev : ∀ f : BaseRing n, f - ι1 (ev f) ∈ J₁ := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a => simp [ev, ι1]
        | add p q hp hq =>
          rw [show p + q - ι1 (ev (p + q)) = (p - ι1 (ev p)) + (q - ι1 (ev q)) by
            simp [map_add]; ring]
          exact add_mem hp hq
        | mul_X p k hp =>
          have hXk : X k - ι1 (ev (X k)) ∈ J₁ := by
            by_cases hki : k = i₀
            · subst hki; simp [ev, ι1, cfun]
            · simpa [ev, ι1, cfun, dif_neg hki] using hck_mem k hki
          rw [show p * X k - ι1 (ev (p * X k)) =
            (p - ι1 (ev p)) * X k + ι1 (ev p) * (X k - ι1 (ev (X k))) by simp [map_mul]; ring]
          exact add_mem (J₁.mul_mem_right _ hp) (J₁.mul_mem_left _ hXk)
      -- Key fact: for any `d : ℕ`, `X i₀ ^ d ∈ J₀ ↔ X i₀ ^ d ∈ J₁`!
      have hpow_iff : ∀ d : ℕ, (X i₀ : BaseRing n) ^ d ∈ J₀ ↔ (X i₀ : BaseRing n) ^ d ∈ J₁ := by
        intro d
        have hmon_d : (X i₀ : BaseRing n) ^ d = monomial (Finsupp.single i₀ d) 1 := by
          rw [monomial_eq_C_mul_prod, map_one, one_mul, Finset.prod_eq_single i₀
            (fun j _ hji => by simp [Finsupp.single_eq_of_ne hji])
            (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same]
        constructor
        · intro hmem
          have hsd : Finsupp.single i₀ d ∈ ((X i₀ : BaseRing n) ^ d).support := by
            rw [hmon_d, mem_support_iff, coeff_monomial, if_pos rfl]; exact one_ne_zero
          rcases (mem_monomialInitialIdeal_iff ord J₁ _).mp hmem _ hsd with ⟨f, hf, hf0, hle⟩
          have hfdeg : ∃ e ≤ d, ord.degree f = Finsupp.single i₀ e := by
            refine ⟨ord.degree f i₀, by simpa using hle i₀, ?_⟩
            ext k
            by_cases hki : k = i₀
            · simp [hki]
            · have hk0 := hle k; rw [Finsupp.single_eq_of_ne hki] at hk0; rw
              [Finsupp.single_eq_of_ne hki]; exact Nat.eq_zero_of_le_zero hk0
          rcases hfdeg with ⟨e, hed, hfe⟩
          set fe := homogeneousComponent e f
          have hfe_mem : fe ∈ J₁ := hJ₁ f hf e
          have hfe_c : coeff (Finsupp.single i₀ e) fe ≠ 0 := by
            rw [coeff_homogeneousComponent, if_pos (by simp [Finsupp.degree_single]), ← hfe]
            exact MonomialOrder.leadingCoeff_ne_zero_iff.mpr hf0
          -- All other monomials `s ∈ fe.support` have `cfun^s = 0`, else `single i₀ e <_[ord] s`!
          have hev_fe : ev fe =
            Polynomial.C (coeff (Finsupp.single i₀ e) fe) * Polynomial.X ^ e := by
            rw [fe.as_sum, map_sum, Finset.sum_eq_single (Finsupp.single i₀ e)]
            · simp [ev, aeval_monomial, cfun, Finsupp.prod_single_index]
            · intro s hs hne
              have hdeg_s : ∑ k : Fin n, s k = e :=
                sum_eq_of_isHomogeneous (homogeneousComponent_isHomogeneous e f)
                  (mem_support_iff.mp hs)
              suffices ∃ k ≠ i₀, 0 < s k ∧ cfun k = 0 by
                rcases this with ⟨k, _, hsk, hck0⟩
                rw [monomial_eq_C_mul_prod, map_mul, map_prod]
                convert mul_zero _
                refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                simp [ev, hck0, zero_pow hsk.ne']
              by_contra hall; push Not at hall
              -- Then `single i₀ e <_[ord] s`, contradicting `s ≤_[ord] ord.degree f = single i₀ e`!
              have hlt_ord : ord.toSyn (Finsupp.single i₀ e) < ord.toSyn s := by
                have hsplit : s = ∑ k : Fin n, s k • Finsupp.single k 1 := by
                  ext m; simp
                have hsplit0 : Finsupp.single i₀ e =
                    ∑ k : Fin n, s k • Finsupp.single i₀ 1 := by
                  ext m; simp [Finset.sum_apply, Finsupp.single_apply, hdeg_s]
                obtain ⟨k0, hk0i, hk0pos⟩ : ∃ k ≠ i₀, 0 < s k := by
                  by_contra hno; push Not at hno
                  apply hne; ext k
                  by_cases hki : k = i₀
                  · subst hki
                    rw [Finsupp.single_eq_same, ← hdeg_s, Finset.sum_eq_single k
                      (fun j _ hjk => Nat.eq_zero_of_le_zero (hno j hjk))
                      (fun h => absurd (Finset.mem_univ k) h)]
                  · rw [Finsupp.single_eq_of_ne hki]; exact Nat.eq_zero_of_le_zero (hno k hki)
                have hnsmul_le : ∀ {x y : ord.syn}, x ≤ y → ∀ m : ℕ, m • x ≤ m • y := by
                  intro x y hxy m; induction m with
                  | zero => simp
                  | succ m ihm => rw [succ_nsmul, succ_nsmul]; exact add_le_add ihm hxy
                have hnsmul_lt : ∀ {x y : ord.syn}, x < y → ∀ m : ℕ, 0 < m → m • x < m • y := by
                  intro x y hxy m hm; cases m with
                  | zero => omega
                  | succ m =>
                    rw [succ_nsmul, succ_nsmul]
                    exact add_lt_add_of_le_of_lt (hnsmul_le hxy.le m) hxy
                conv_lhs => rw [hsplit0]
                conv_rhs => rw [hsplit]
                rw [map_sum, map_sum]
                refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
                · by_cases hki : k = i₀
                  · subst hki; exact le_rfl
                  · rcases Nat.eq_zero_or_pos (s k) with h0 | hp
                    · simp [h0]
                    · rw [map_nsmul, map_nsmul]
                      have hck_ne : ck k hki ≠ 0 := by simpa [cfun, dif_neg hki] using hall k hki hp
                      exact hnsmul_le (hck_lt k hki hck_ne).le (s k)
                · rw [map_nsmul, map_nsmul]
                  have hck_ne : ck k0 hk0i ≠ 0 := by
                    simpa [cfun, dif_neg hk0i] using hall k0 hk0i hk0pos
                  exact hnsmul_lt (hck_lt k0 hk0i hck_ne) (s k0) hk0pos
              have hcs := mem_support_iff.mp hs
              rw [coeff_homogeneousComponent] at hcs
              split_ifs at hcs
              · exact not_le.mpr hlt_ord (hfe ▸ ord.le_degree (mem_support_iff.mpr hcs))
              · exact absurd rfl hcs
            · intro hnot; exact absurd (mem_support_iff.mpr hfe_c) hnot
          have hι_mem : ι1 (ev fe) ∈ J₁ := by
            have := sub_mem hfe_mem (hsub_ev fe); rwa [sub_sub_cancel] at this
          rw [hev_fe, map_mul, map_pow] at hι_mem
          simp only [ι1, Polynomial.aeval_C, algebraMap_eq, Polynomial.aeval_X] at hι_mem
          have hpow_e : (X i₀ : BaseRing n) ^ e ∈ J₁ := by
            have := J₁.mul_mem_left (C (coeff (Finsupp.single i₀ e) fe)⁻¹) hι_mem
            rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hfe_c, map_one, one_mul] at this
          rw [show d = (d - e) + e by omega, pow_add]
          exact J₁.mul_mem_left _ hpow_e
        · intro hmem
          rw [hmon_d] at hmem ⊢
          have hne : (monomial (Finsupp.single i₀ d) (1 : ℂ)) ≠ 0 := by
            intro h0; have := congrArg (coeff (Finsupp.single i₀ d)) h0; simp at this
          have hdeg : ord.degree (monomial (Finsupp.single i₀ d) (1 : ℂ)) =
              Finsupp.single i₀ d := by rw [ord.degree_monomial, if_neg one_ne_zero]
          have hlc : ord.leadingCoeff (monomial (Finsupp.single i₀ d) (1 : ℂ)) = 1 := by
            simp [MonomialOrder.leadingCoeff, hdeg]
          exact Ideal.subset_span ⟨_, hmem, hne, by rw [hdeg, hlc]⟩
      -- Both `BaseRing n ⧸ J₁` and `BaseRing n ⧸ J₀` are isomorphic to `ℂ[T] ⧸ comap ι1 J₁`!
      let K : Ideal (Polynomial ℂ) := Ideal.comap ι1.toRingHom J₁
      have hev_mem1 : ∀ f ∈ J₁, ev f ∈ K := fun f hf => by
        change ι1 (ev f) ∈ J₁
        have := sub_mem hf (hsub_ev f); rwa [sub_sub_cancel] at this
      let e₁ : (BaseRing n ⧸ J₁) ≃ₐ[ℂ] (Polynomial ℂ ⧸ K) :=
        AlgEquiv.ofAlgHom
          (Ideal.Quotient.liftₐ J₁ ((Ideal.Quotient.mkₐ ℂ K).comp ev) fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hev_mem1 f hf))
          (Ideal.Quotient.liftₐ K ((Ideal.Quotient.mkₐ ℂ J₁).comp ι1) fun p hp =>
            Ideal.Quotient.eq_zero_iff_mem.mpr hp)
          (AlgHom.ext fun x => by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk K) (hev_ι1 p))
          (AlgHom.ext fun x => by
            obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ _ =
              Ideal.Quotient.mk _ _; symm; rw [Ideal.Quotient.eq]; exact hsub_ev f)
      let ev0 : BaseRing n →ₐ[ℂ] Polynomial ℂ :=
        aeval (fun k => if k = i₀ then Polynomial.X else 0)
      have hev0_ι1 : ∀ p : Polynomial ℂ, ev0 (ι1 p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial d a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [ev0, ι1, map_mul,
          map_pow]
      have hsub_ev0 : ∀ f : BaseRing n, f - ι1 (ev0 f) ∈ J₀ := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a => simp [ev0, ι1]
        | add p q hp hq =>
          rw [show p + q - ι1 (ev0 (p + q)) = (p - ι1 (ev0 p)) + (q - ι1 (ev0 q)) by
            simp [map_add]; ring]
          exact add_mem hp hq
        | mul_X p k hp =>
          have hXk : X k - ι1 (ev0 (X k)) ∈ J₀ := by
            by_cases hki : k = i₀
            · subst hki; simp [ev0, ι1]
            · simpa [ev0, ι1, hki] using hother k hki
          rw [show p * X k - ι1 (ev0 (p * X k)) =
            (p - ι1 (ev0 p)) * X k + ι1 (ev0 p) * (X k - ι1 (ev0 (X k))) by simp [map_mul]; ring]
          exact add_mem (J₀.mul_mem_right _ hp) (J₀.mul_mem_left _ hXk)
      have hι1_K_iff : ∀ p : Polynomial ℂ, p ∈ K ↔ ∀ d : ℕ, p.coeff d ≠ 0 →
          (X i₀ : BaseRing n) ^ d ∈ J₁ := by
        intro p; constructor
        · intro hp d hcd
          have hhom := hJ₁ (ι1 p) hp d
          have heq : homogeneousComponent d (ι1 p) = C (p.coeff d) * X i₀ ^ d := by
            conv_lhs => rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _), map_sum,
              map_sum]
            have hterm : ∀ m : ℕ, homogeneousComponent d (ι1 (Polynomial.monomial m (p.coeff m))) =
                if m = d then C (p.coeff d) * X i₀ ^ d else 0 := by
              intro m
              have : ι1 (Polynomial.monomial m (p.coeff m)) = C (p.coeff m) * X i₀ ^ m := by
                simp [ι1, ← Polynomial.C_mul_X_pow_eq_monomial]
              rw [this]
              have hhm : (C (p.coeff m) * (X i₀ : BaseRing n) ^ m).IsHomogeneous m := by
                simpa using (isHomogeneous_C (Fin n) (p.coeff m)).mul
                  ((isHomogeneous_X ℂ i₀).pow m)
              by_cases hmd : m = d
              · subst hmd; rw [if_pos rfl, homComp_eq_self hhm]
              · rw [if_neg hmd, homComp_eq_zero_of_ne hhm hmd]
            simp_rw [hterm]
            by_cases hlt : d < p.natDegree + 1
            · simp [Finset.mem_range.mpr hlt]
            · rw [Finset.sum_eq_zero (fun m hm => if_neg (by
                have := Finset.mem_range.mp hm; omega))]
              exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)) hcd
          rw [heq] at hhom
          have := J₁.mul_mem_left (C (p.coeff d)⁻¹) hhom
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcd, map_one, one_mul] at this
        · intro hall
          change ι1 p ∈ J₁
          rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
          refine sum_mem fun d _ => ?_
          by_cases hcd : p.coeff d = 0
          · simp [hcd]
          · simp only [ι1, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C,
              algebraMap_eq, Polynomial.aeval_X]
            exact J₁.mul_mem_left _ (hall d hcd)
      have hK_eq_J₀ : ∀ p : Polynomial ℂ, ι1 p ∈ J₀ ↔ p ∈ K := by
        intro p; rw [hι1_K_iff]
        constructor
        · intro hp d hcd
          rw [← hpow_iff]
          have hmem : Finsupp.single i₀ d ∈ (ι1 p).support := by
            rw [mem_support_iff]
            rw [p.as_sum_range' (max (p.natDegree + 1) (d + 1)) (by omega), map_sum, coeff_sum]
            rw [Finset.sum_eq_single d]
            · simp only [ι1, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.aeval_C,
                algebraMap_eq, Polynomial.aeval_X, coeff_C_mul]
              have : (X i₀ : BaseRing n) ^ d = monomial (Finsupp.single i₀ d) 1 := by
                rw [monomial_eq_C_mul_prod, map_one, one_mul, Finset.prod_eq_single i₀
                  (fun j _ hji => by simp [Finsupp.single_eq_of_ne hji])
                  (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same]
              simpa [this] using hcd
            · intro m _ hmd
              simp only [ι1, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                Polynomial.aeval_C,
                algebraMap_eq, Polynomial.aeval_X, coeff_C_mul]
              have : (X i₀ : BaseRing n) ^ m = monomial (Finsupp.single i₀ m) 1 := by
                rw [monomial_eq_C_mul_prod, map_one, one_mul, Finset.prod_eq_single i₀
                  (fun j _ hji => by simp [Finsupp.single_eq_of_ne hji])
                  (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same]
              rw [this, coeff_monomial, if_neg (fun h => hmd (by
                simpa using congrArg (fun q => q i₀) h)), mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          rcases (mem_monomialInitialIdeal_iff ord J₁ _).mp hp _ hmem with ⟨f, hf, hf0, hle⟩
          refine (mem_monomialInitialIdeal_iff ord J₁ _).mpr fun s hs => ?_
          have : (X i₀ : BaseRing n) ^ d = monomial (Finsupp.single i₀ d) 1 := by
            rw [monomial_eq_C_mul_prod, map_one, one_mul, Finset.prod_eq_single i₀
              (fun j _ hji => by simp [Finsupp.single_eq_of_ne hji])
              (fun h => absurd (Finset.mem_univ i₀) h), Finsupp.single_eq_same]
          rw [this] at hs
          have hse := Finset.mem_singleton.mp (support_monomial_subset hs)
          exact ⟨f, hf, hf0, hse ▸ hle⟩
        · intro hall
          rw [p.as_sum_range' (p.natDegree + 1) (Nat.lt_succ_self _), map_sum]
          refine sum_mem fun d _ => ?_
          by_cases hcd : p.coeff d = 0
          · simp [hcd]
          · simp only [ι1, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.aeval_C,
              algebraMap_eq, Polynomial.aeval_X]
            exact J₀.mul_mem_left _ ((hpow_iff d).mpr (hall d hcd))
      have hev0_mem : ∀ f ∈ J₀, ev0 f ∈ K := fun f hf => by
        rw [← hK_eq_J₀]
        have := sub_mem hf (hsub_ev0 f); rwa [sub_sub_cancel] at this
      let e₀ : (BaseRing n ⧸ J₀) ≃ₐ[ℂ] (Polynomial ℂ ⧸ K) :=
        AlgEquiv.ofAlgHom
          (Ideal.Quotient.liftₐ J₀ ((Ideal.Quotient.mkₐ ℂ K).comp ev0) fun f hf =>
            Ideal.Quotient.eq_zero_iff_mem.mpr (hev0_mem f hf))
          (Ideal.Quotient.liftₐ K ((Ideal.Quotient.mkₐ ℂ J₀).comp ι1) fun p hp =>
            Ideal.Quotient.eq_zero_iff_mem.mpr ((hK_eq_J₀ p).mpr hp))
          (AlgHom.ext fun x => by
            obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact congrArg (Ideal.Quotient.mk K) (hev0_ι1 p))
          (AlgHom.ext fun x => by
            obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk _ _ =
              Ideal.Quotient.mk _ _; symm; rw [Ideal.Quotient.eq]; exact hsub_ev0 f)
      exact hemp.false (e₀.trans e₁.symm)
    · push Not at hone
      have hX_J₁ : ∀ k : Fin n, (X k : BaseRing n) ∈ J₁ := by
        intro k
        rcases hred k (hone k) with ⟨a, ha0, _, haJ⟩
        have hsum0 : (∑ j : Fin n, C (a j) * (X j : BaseRing n)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [ha0 j (hone j)]
        rwa [hsum0, sub_zero] at haJ
      have hmax_eq : ∀ I : Ideal (BaseRing n), (1 : BaseRing n) ∉ I →
          (∀ k : Fin n, X k ∈ I) → I = Ideal.span (Set.range (X : Fin n → BaseRing n)) := by
        intro I h1I hXI
        apply le_antisymm
        · intro f hf
          have hsub : f - C (coeff 0 f) ∈ Ideal.span (Set.range (X : Fin n → BaseRing n)) := by
            have hsub_eq : f - C (coeff 0 f) =
                (∑ v ∈ f.support, monomial v (coeff v f)) - monomial 0 (coeff 0 f) :=
              congrArg (· - monomial 0 (coeff 0 f)) f.as_sum
            rw [hsub_eq]
            by_cases h0 : (0 : Fin n →₀ ℕ) ∈ f.support
            · rw [← Finset.add_sum_erase _ _ h0, add_sub_cancel_left]
              refine sum_mem fun s hs => ?_
              have hsne : s ≠ 0 := Finset.ne_of_mem_erase hs
              obtain ⟨k, hk⟩ : ∃ k : Fin n, s k ≠ 0 := by
                by_contra hall; push Not at hall; exact hsne (Finsupp.ext hall)
              rw [monomial_eq_C_mul_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
                show s k = (s k - 1) + 1 by omega, pow_succ]
              have hxk : (X k : BaseRing n) ∈ Ideal.span (Set.range X) :=
                Ideal.subset_span ⟨k, rfl⟩
              have := Ideal.mul_mem_left _ (C (coeff s f) *
                ((X k ^ (s k - 1)) * ∏ i ∈ Finset.univ.erase k, X i ^ s i)) hxk
              convert this using 1; ring
            · rw [notMem_support_iff.mp h0, map_zero, sub_zero]
              refine sum_mem fun s hs => ?_
              have hsne : s ≠ 0 := fun he => h0 (he ▸ hs)
              obtain ⟨k, hk⟩ : ∃ k : Fin n, s k ≠ 0 := by
                by_contra hall; push Not at hall; exact hsne (Finsupp.ext hall)
              rw [monomial_eq_C_mul_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
                show s k = (s k - 1) + 1 by omega, pow_succ]
              have hxk : (X k : BaseRing n) ∈ Ideal.span (Set.range X) :=
                Ideal.subset_span ⟨k, rfl⟩
              have := Ideal.mul_mem_left _ (C (coeff s f) *
                ((X k ^ (s k - 1)) * ∏ i ∈ Finset.univ.erase k, X i ^ s i)) hxk
              convert this using 1; ring
          have hsubI : f - C (coeff 0 f) ∈ I :=
            (Ideal.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hXI k)) hsub
          have hcI : C (coeff 0 f) ∈ I := by simpa using sub_mem hf hsubI
          have hc0 : coeff 0 f = 0 := by
            by_contra hc; apply h1I
            have := I.mul_mem_left (C (coeff 0 f)⁻¹) hcI
            rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at this
          simpa [hc0] using hsub
        · refine Ideal.span_le.mpr ?_; rintro _ ⟨k, rfl⟩; exact hXI k
      have heq : J₀ = J₁ := (hmax_eq J₀ h10 hone).trans (hmax_eq J₁ h1 hX_J₁).symm
      exact hemp.false (Ideal.quotientEquivAlgOfEq ℂ heq)

/-- **Master Initial-Ideal Obstruction:** if `J₁` is homogeneous, `J₀` is an initial ideal of `J₁`
(for any monomial order or `ℤ`-grading), and `A₀ ≃ₐ[ℂ] R₀ ⧸ J₀`, `A₁ ≃ₐ[ℂ] R₀ ⧸ J₁` with
`A₀ ≄ A₁`, then `A₀` has a rank-two diagonalizable derivation pair. -/
theorem hasRankTwoDerivation_of_initialIdeal
    {A₀ A₁ : Type} [CommRing A₀] [Algebra ℂ A₀] [CommRing A₁] [Algebra ℂ A₁]
    (hnoniso : IsEmpty (A₀ ≃ₐ[ℂ] A₁))
    {m : ℕ} (J₁ J₀ : Ideal (BaseRing m))
    (hJ₁ : IsHomogeneousIdeal J₁) (hinit : IsInitialIdeal J₁ J₀)
    (e₁ : A₁ ≃ₐ[ℂ] (BaseRing m ⧸ J₁)) (e₀ : A₀ ≃ₐ[ℂ] (BaseRing m ⧸ J₀)) :
    HasRankTwoDerivation A₀ := by
  have hemp : IsEmpty ((BaseRing m ⧸ J₀) ≃ₐ[ℂ] (BaseRing m ⧸ J₁)) :=
    ⟨fun e => hnoniso.false (e₀.trans (e.trans e₁.symm))⟩
  refine hasRankTwoDerivation_of_algEquiv e₀ ?_
  rcases hinit with ⟨ord, rfl⟩ | ⟨w, rfl⟩
  · exact hasRankTwo_monomialInitialIdeal ord J₁ hJ₁ hemp
  · exact hasRankTwo_weightInitialIdeal m w J₁ hJ₁ hemp

end Mo353119Sec1

namespace Mo353119Sec2

open scoped BigOperators
open MvPolynomial

open OMA.S_mo_353119

lemma monomial_eq_C_mul_prod {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) :
    monomial s a = C a * ∏ i : σ, X i ^ s i := by
  classical
  rw [monomial_eq, Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
  intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

lemma sum_eq_of_isHomogeneous {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) {s : σ →₀ ℕ} (hs : coeff s f ≠ 0) :
    ∑ i : σ, s i = d := by
  classical
  have h := hf hs
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  have h1 : ∑ i ∈ s.support, s i • (1 : σ → ℕ) i = ∑ i ∈ s.support, s i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [← h, h1]
  exact (Finset.sum_subset (Finset.subset_univ s.support)
    fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm

lemma isHomogeneous_monomial_of_sum {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) {d : ℕ} (hd : ∑ i : σ, s i = d) :
    (monomial s a).IsHomogeneous d := by
  classical
  intro t ht
  rw [coeff_monomial] at ht
  split_ifs at ht with hst
  · subst hst
    rw [Finsupp.weight_apply, Finsupp.sum, ← hd]
    have h1 : ∑ i ∈ s.support, s i • (1 : σ → ℕ) i = ∑ i ∈ s.support, s i :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ s.support)
      fun i _ hi => Finsupp.notMem_support_iff.mp hi
  · exact absurd rfl ht

lemma homComp_eq_self {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) :
    homogeneousComponent d f = f := by
  classical
  ext s; rw [coeff_homogeneousComponent]
  by_cases hs : coeff s f = 0
  · simp [hs]
  · have hd : s.degree = ∑ i : σ, s i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    rw [if_pos (hd.trans (sum_eq_of_isHomogeneous hf hs))]

lemma homComp_eq_zero_of_ne {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d e : ℕ} (hf : f.IsHomogeneous d) (hde : d ≠ e) :
    homogeneousComponent e f = 0 := by
  classical
  ext s; rw [coeff_homogeneousComponent, coeff_zero]
  by_cases hs : coeff s f = 0
  · simp [hs]
  · have hd : s.degree = ∑ i : σ, s i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    rw [if_neg fun h => hde ((sum_eq_of_isHomogeneous hf hs).symm.trans (hd.symm.trans h))]

/-! ### The 20 cubic monomials in 4 variables `x₀, x₁, x₂, x₃` -/

def cubTuple (i : Fin 20) : Fin 4 → ℕ :=
  if i.1 = 0 then ![3, 0, 0, 0]
  else if i.1 = 1 then ![2, 1, 0, 0]
  else if i.1 = 2 then ![2, 0, 1, 0]
  else if i.1 = 3 then ![2, 0, 0, 1]
  else if i.1 = 4 then ![1, 2, 0, 0]
  else if i.1 = 5 then ![1, 1, 1, 0]
  else if i.1 = 6 then ![1, 1, 0, 1]
  else if i.1 = 7 then ![1, 0, 2, 0]
  else if i.1 = 8 then ![1, 0, 1, 1]
  else if i.1 = 9 then ![1, 0, 0, 2]
  else if i.1 = 10 then ![0, 3, 0, 0]
  else if i.1 = 11 then ![0, 2, 1, 0]
  else if i.1 = 12 then ![0, 2, 0, 1]
  else if i.1 = 13 then ![0, 1, 2, 0]
  else if i.1 = 14 then ![0, 1, 1, 1]
  else if i.1 = 15 then ![0, 1, 0, 2]
  else if i.1 = 16 then ![0, 0, 3, 0]
  else if i.1 = 17 then ![0, 0, 2, 1]
  else if i.1 = 18 then ![0, 0, 1, 2]
  else ![0, 0, 0, 3]

lemma cubTuple_sum (i : Fin 20) : ∑ r : Fin 4, cubTuple i r = 3 := by
  fin_cases i <;> simp [cubTuple, Fin.sum_univ_four]

lemma cubTuple_injective : Function.Injective cubTuple := by
  intro i j hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  have h2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;> simp [cubTuple] at h0 h1 h2 ⊢

lemma cubTuple_surj (s : Fin 4 → ℕ) (hs : ∑ r : Fin 4, s r = 3) :
    ∃ i : Fin 20, cubTuple i = s := by
  simp only [Fin.sum_univ_four] at hs
  have h0 : s 0 ≤ 3 := by omega
  have h1 : s 1 ≤ 3 := by omega
  have h2 : s 2 ≤ 3 := by omega
  have mk_eq : ∀ i : Fin 20, cubTuple i 0 = s 0 → cubTuple i 1 = s 1 →
      cubTuple i 2 = s 2 → cubTuple i 3 = s 3 → ∃ j : Fin 20, cubTuple j = s := fun i a b c d =>
    ⟨i, funext fun r => by fin_cases r <;> assumption⟩
  interval_cases h_0 : s 0 <;> interval_cases h_1 : s 1 <;>
    interval_cases h_2 : s 2 <;> try omega
  · exact mk_eq 19 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 18 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 17 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 16 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 15 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 14 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 13 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 12 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 11 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 10 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 9 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 8 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 7 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 6 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 5 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 4 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 3 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 2 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 1 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)
  · exact mk_eq 0 (by simp [cubTuple]) (by simp [cubTuple])
      (by simp [cubTuple]) (by simp [cubTuple]; omega)

lemma decomp_deg_3k : ∀ (k : ℕ) (s : Fin 4 → ℕ), ∑ r : Fin 4, s r = 3 * k →
    ∃ m : Fin 20 → ℕ, (∑ i : Fin 20, m i = k) ∧
      ∀ r : Fin 4, ∑ i : Fin 20, m i * cubTuple i r = s r
  | 0, s, hs => by
    refine ⟨0, by simp, fun r => ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    simp only [Fin.sum_univ_four, mul_zero] at hs
    fin_cases r <;> first | omega | (simp; omega)
  | k + 1, s, hs => by
    simp only [Fin.sum_univ_four] at hs
    let a0 := min (s 0) 3
    let a1 := min (s 1) (3 - a0)
    let a2 := min (s 2) (3 - a0 - a1)
    let a3 := 3 - a0 - a1 - a2
    let a : Fin 4 → ℕ := ![a0, a1, a2, a3]
    have ha_le : ∀ r : Fin 4, a r ≤ s r := fun r => by
      fin_cases r <;> (simp [a, a0, a1, a2, a3]; try omega)
    have ha_sum : ∑ r : Fin 4, a r = 3 := by
      simp [a, a0, a1, a2, a3, Fin.sum_univ_four]
    rcases cubTuple_surj a ha_sum with ⟨i0, hi0⟩
    rcases decomp_deg_3k k (fun r => s r - a r)
      (by simp [a, a0, a1, a2, a3, Fin.sum_univ_four]; omega) with ⟨m, hm_sum, hm_eq⟩
    refine ⟨fun i => m i + if i = i0 then 1 else 0,
      by simp [Finset.sum_add_distrib, hm_sum], fun r => ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, hm_eq r, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi0]
    exact Nat.sub_add_cancel (ha_le r)

noncomputable def cubPoly (R : Type) [CommSemiring R] (i : Fin 20) : MvPolynomial (Fin 4) R :=
  ∏ r : Fin 4, X r ^ cubTuple i r

lemma cubPoly_isHomogeneous (R : Type) [CommSemiring R] (i : Fin 20) :
    (cubPoly R i).IsHomogeneous 3 := by
  classical
  have hm : cubPoly R i = monomial (Finsupp.equivFunOnFinite.symm (cubTuple i)) 1 := by
    rw [monomial_eq_C_mul_prod, map_one, one_mul]; rfl
  rw [hm]
  exact isHomogeneous_monomial_of_sum _ (1 : R) (by simpa using cubTuple_sum i)

lemma isHomogeneous_C_mul {σ A : Type} [CommSemiring A] (a : A) {d : ℕ}
    {f : MvPolynomial σ A} (hf : f.IsHomogeneous d) : (C a * f).IsHomogeneous d := by
  convert (isHomogeneous_C σ a).mul hf; exact (zero_add d).symm

noncomputable def ver3Map (R : Type) [CommSemiring R] :
    MvPolynomial (Fin 20) R →ₐ[R] MvPolynomial (Fin 4) R :=
  aeval (cubPoly R)

lemma ver3Map_surj_deg {R : Type} [CommRing R] (k : ℕ) (F : MvPolynomial (Fin 4) R)
    (hF : F.IsHomogeneous (3 * k)) :
    ∃ g : MvPolynomial (Fin 20) R, g.IsHomogeneous k ∧ ver3Map R g = F := by
  classical
  have hmon : ∀ s ∈ F.support, ∃ g : MvPolynomial (Fin 20) R, g.IsHomogeneous k ∧
      ver3Map R g = monomial s (coeff s F) := by
    intro s hs
    have hsd := sum_eq_of_isHomogeneous hF (mem_support_iff.mp hs)
    rcases decomp_deg_3k k (fun r => s r) hsd with ⟨m, hm_sum, hm_eq⟩
    let ms : Fin 20 →₀ ℕ := Finsupp.equivFunOnFinite.symm m
    refine ⟨monomial ms (coeff s F),
      isHomogeneous_monomial_of_sum ms _ (by simpa [ms] using hm_sum), ?_⟩
    rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
    simp only [map_pow, ver3Map, aeval_X, cubPoly]
    have hswap : (∏ i : Fin 20, (∏ r : Fin 4, (X r : MvPolynomial (Fin 4) R) ^ cubTuple i r) ^
        ms i) = ∏ r : Fin 4, (X r : MvPolynomial (Fin 4) R) ^ s r := by
      simp_rw [← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      have hexp : (∑ x : Fin 20, cubTuple x r * ms x) = s r := by
        simpa [ms, mul_comm] using hm_eq r
      rw [hexp]
    rw [hswap, ← monomial_eq_C_mul_prod]
  choose g hg_hom hg_eq using hmon
  refine ⟨∑ s ∈ F.support.attach, g s.1 s.2, ?_, ?_⟩
  · have hsum : ∀ S : Finset {x // x ∈ F.support},
        (∑ s ∈ S, g s.1 s.2).IsHomogeneous k := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using isHomogeneous_zero (Fin 20) R k
      | @insert s S hs ih => rw [Finset.sum_insert hs]; exact (hg_hom s.1 s.2).add ih
    exact hsum F.support.attach
  · rw [map_sum]
    conv_rhs => rw [F.as_sum, ← Finset.sum_attach F.support]
    exact Finset.sum_congr rfl fun s _ => hg_eq s.1 s.2

/-! ### The six skew lines and moving point `P(t) = [1 : t : 4 : 4t]` in `ℙ³` -/

noncomputable def lineCoord (A : Type) [CommRing A] (ℓ : Fin 6) :
    Fin 4 → MvPolynomial (Fin 2) A :=
  let u : MvPolynomial (Fin 2) A := X 0
  let v : MvPolynomial (Fin 2) A := X 1
  match ℓ with
  | 0 => ![0, 0, u, v]
  | 1 => ![u, v, 0, 0]
  | 2 => ![u, v, u, v]
  | 3 => ![u, v, 2 * u, 2 * v]
  | 4 => ![u, v, 3 * u + v, 3 * v]
  | 5 => ![u, v, 5 * u + v, 5 * v]

def ptCoord {A : Type} [CommRing A] (t : A) : Fin 4 → A :=
  ![1, t, 4, 4 * t]

noncomputable def evalLine (A : Type) [CommRing A] (ℓ : Fin 6) :
    MvPolynomial (Fin 4) A →ₐ[A] MvPolynomial (Fin 2) A :=
  aeval (lineCoord A ℓ)

abbrev TargetFam : Type :=
  (Fin 6 → MvPolynomial (Fin 2) (Polynomial ℂ)) × Polynomial (Polynomial ℂ)

abbrev TargetFib : Type :=
  (Fin 6 → MvPolynomial (Fin 2) ℂ) × Polynomial ℂ

noncomputable def phiFamGen (i : Fin 20) : TargetFam :=
  (fun ℓ => ∏ r : Fin 4, lineCoord (Polynomial ℂ) ℓ r ^ cubTuple i r,
   Polynomial.C (∏ r : Fin 4, ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r) *
     Polynomial.X)

noncomputable def phiFamT : TargetFam :=
  (fun _ => C (Polynomial.X : Polynomial ℂ), Polynomial.C (Polynomial.X : Polynomial ℂ))

noncomputable def phiFam : FamRing 20 →ₐ[ℂ] TargetFam :=
  aeval (fun v : Option (Fin 20) => Option.casesOn v phiFamT phiFamGen)

noncomputable def witnessIdeal : Ideal (FamRing 20) :=
  RingHom.ker phiFam.toRingHom

noncomputable def phiFibGen (c : ℂ) (i : Fin 20) : TargetFib :=
  (fun ℓ => ∏ r : Fin 4, lineCoord ℂ ℓ r ^ cubTuple i r,
   Polynomial.C (∏ r : Fin 4, ptCoord c r ^ cubTuple i r) * Polynomial.X)

noncomputable def phiFib (c : ℂ) : BaseRing 20 →ₐ[ℂ] TargetFib :=
  aeval (phiFibGen c)

/-- Evaluation `ℂ[x₁, …, x₂₀][t]`-style map `MvPolynomial (Fin 20) (Polynomial ℂ) →+* TargetFam`. -/
noncomputable def phiFamPoly : MvPolynomial (Fin 20) (Polynomial ℂ) →ₐ[Polynomial ℂ] TargetFam :=
  aeval phiFamGen

/-- Convert `MvPolynomial (Fin 20) (Polynomial ℂ)` into `FamRing 20`. -/
noncomputable def fromPolyRing : MvPolynomial (Fin 20) (Polynomial ℂ) →+* FamRing 20 :=
  eval₂Hom (tEmbed 20).toRingHom (fun i => X (some i))

/-- Convert `FamRing 20` into `MvPolynomial (Fin 20) (Polynomial ℂ)`. -/
noncomputable def toPolyRing : FamRing 20 →+* MvPolynomial (Fin 20) (Polynomial ℂ) :=
  eval₂Hom (C.comp Polynomial.C) (fun v => Option.casesOn v (C Polynomial.X) X)

lemma toPolyRing_fromPolyRing (g : MvPolynomial (Fin 20) (Polynomial ℂ)) :
    toPolyRing (fromPolyRing g) = g := by
  induction g using MvPolynomial.induction_on with
  | C p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial d a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [fromPolyRing, toPolyRing, tEmbed, map_mul, map_pow]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [fromPolyRing, toPolyRing]

lemma fromPolyRing_toPolyRing (f : FamRing 20) :
    fromPolyRing (toPolyRing f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [fromPolyRing, toPolyRing, tEmbed]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, hp]; cases v <;> simp [fromPolyRing, toPolyRing, tEmbed]

lemma phiFam_fromPolyRing (g : MvPolynomial (Fin 20) (Polynomial ℂ)) :
    phiFam (fromPolyRing g) = phiFamPoly g := by
  induction g using MvPolynomial.induction_on with
  | C p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial d a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hl : phiFam (fromPolyRing (C (Polynomial.C a * Polynomial.X ^ d))) =
          phiFam (C a) * phiFam (X none) ^ d := by
        simp [fromPolyRing, tEmbed, map_mul, map_pow]
      have hr : phiFamPoly (C (Polynomial.C a * Polynomial.X ^ d)) =
          algebraMap (Polynomial ℂ) TargetFam (Polynomial.C a) *
            algebraMap (Polynomial ℂ) TargetFam Polynomial.X ^ d := by
        rw [algHom_C, map_mul, map_pow]
      rw [hl, hr]
      have h1 : phiFam (C a) = algebraMap (Polynomial ℂ) TargetFam (Polynomial.C a) := by
        rw [algHom_C]; rfl
      have h2 : phiFam (X none) = algebraMap (Polynomial ℂ) TargetFam Polynomial.X := by
        simp only [phiFam, aeval_X]; rfl
      rw [h1, h2]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [fromPolyRing, phiFam, phiFamPoly]

lemma phiFam_tEmbed (p : Polynomial ℂ) (f : FamRing 20) :
    phiFam (tEmbed 20 p * f) = p • phiFam f := by
  have : tEmbed 20 p = fromPolyRing (C p) := by simp [fromPolyRing]
  rw [this, map_mul, phiFam_fromPolyRing, algHom_C, Algebra.smul_def]

lemma phiFamPoly_eq_ver3 (g : MvPolynomial (Fin 20) (Polynomial ℂ)) (k : ℕ)
    (hg : g.IsHomogeneous k) :
    phiFamPoly g =
      (fun ℓ => evalLine (Polynomial ℂ) ℓ (ver3Map (Polynomial ℂ) g),
       Polynomial.C (aeval (ptCoord (Polynomial.X : Polynomial ℂ)) (ver3Map (Polynomial ℂ) g)) *
         Polynomial.X ^ k) := by
  classical
  have hmon : ∀ s ∈ g.support,
      phiFamPoly (monomial s (coeff s g)) =
        (fun ℓ => evalLine (Polynomial ℂ) ℓ (ver3Map (Polynomial ℂ) (monomial s (coeff s g))),
         Polynomial.C (aeval (ptCoord (Polynomial.X : Polynomial ℂ))
           (ver3Map (Polynomial ℂ) (monomial s (coeff s g)))) * Polynomial.X ^ k) := by
    intro s hs
    have hsd := sum_eq_of_isHomogeneous hg (mem_support_iff.mp hs)
    rw [monomial_eq_C_mul_prod]
    rw [map_mul, map_prod, algHom_C, map_mul, map_prod, algHom_C]
    simp only [map_pow, phiFamPoly, ver3Map, aeval_X]
    refine Prod.ext (funext fun ℓ => ?_) ?_
    · dsimp only
      have hc1 : (algebraMap (Polynomial ℂ) TargetFam (coeff s g)).1 ℓ = C (coeff s g) := rfl
      have hc2 : evalLine (Polynomial ℂ) ℓ
          (algebraMap (Polynomial ℂ) (MvPolynomial (Fin 4) (Polynomial ℂ)) (coeff s g)) =
          C (coeff s g) := by simp [algebraMap_eq]
      rw [Prod.fst_mul, Pi.mul_apply, hc1, map_mul, hc2, Prod.fst_prod, Finset.prod_apply,
        map_prod]
      refine congrArg (C (coeff s g) * ·) (Finset.prod_congr rfl fun i _ => ?_)
      simp [phiFamGen, cubPoly, evalLine, map_prod, map_pow]
    · dsimp only
      have hc1 : (algebraMap (Polynomial ℂ) TargetFam (coeff s g)).2 =
          Polynomial.C (coeff s g) := rfl
      have hc2 : (aeval (ptCoord (Polynomial.X : Polynomial ℂ)))
          (algebraMap (Polynomial ℂ) (MvPolynomial (Fin 4) (Polynomial ℂ)) (coeff s g)) =
          coeff s g := by simp
      rw [Prod.snd_mul, hc1, map_mul, hc2, Prod.snd_prod, map_prod]
      have hpr : (∏ i : Fin 20, ((phiFamGen i) ^ s i).2) =
          Polynomial.C (∏ i : Fin 20, (∏ r : Fin 4,
            ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r) ^ s i) *
            Polynomial.X ^ k := by
        simp only [Prod.pow_snd, phiFamGen, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, hsd]
        have hc : (∏ i : Fin 20, Polynomial.C (∏ r : Fin 4,
              ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r) ^ s i) =
            Polynomial.C (∏ i : Fin 20, (∏ r : Fin 4,
              ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r) ^ s i) := by
          rw [map_prod]; exact Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm
        rw [hc]
      rw [hpr, ← mul_assoc, ← Polynomial.C_mul]
      have harg : (∏ i : Fin 20, (∏ r : Fin 4,
            ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r) ^ s i) =
          (∏ x : Fin 20, aeval (ptCoord (Polynomial.X : Polynomial ℂ))
            (cubPoly (Polynomial ℂ) x) ^ s x) :=
        Finset.prod_congr rfl fun i _ => by simp [cubPoly, map_prod, map_pow]
      rw [harg]; simp only [map_pow]
  conv_lhs => rw [g.as_sum, map_sum]
  conv_rhs => rw [g.as_sum, map_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Prod.ext (funext fun ℓ => ?_) ?_
  · simp only [Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s hs => congrFun (congrArg Prod.fst (hmon s hs)) ℓ
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun s hs => congrArg Prod.snd (hmon s hs)

lemma phiFib_eq_ver3 (c : ℂ) (g : BaseRing 20) (k : ℕ) (hg : g.IsHomogeneous k) :
    phiFib c g =
      (fun ℓ => evalLine ℂ ℓ (ver3Map ℂ g),
       Polynomial.C (aeval (ptCoord c) (ver3Map ℂ g)) * Polynomial.X ^ k) := by
  classical
  have hmon : ∀ s ∈ g.support,
      phiFib c (monomial s (coeff s g)) =
        (fun ℓ => evalLine ℂ ℓ (ver3Map ℂ (monomial s (coeff s g))),
         Polynomial.C (aeval (ptCoord c) (ver3Map ℂ (monomial s (coeff s g)))) *
           Polynomial.X ^ k) := by
    intro s hs
    have hsd := sum_eq_of_isHomogeneous hg (mem_support_iff.mp hs)
    rw [monomial_eq_C_mul_prod]
    rw [map_mul, map_prod, algHom_C, map_mul, map_prod, algHom_C]
    simp only [map_pow, phiFib, ver3Map, aeval_X]
    refine Prod.ext (funext fun ℓ => ?_) ?_
    · dsimp only
      have hc1 : (algebraMap ℂ TargetFib (coeff s g)).1 ℓ = C (coeff s g) := rfl
      have hc2 : evalLine ℂ ℓ (algebraMap ℂ (MvPolynomial (Fin 4) ℂ) (coeff s g)) =
          C (coeff s g) := by simp [algebraMap_eq]
      rw [Prod.fst_mul, Pi.mul_apply, hc1, map_mul, hc2, Prod.fst_prod, Finset.prod_apply,
        map_prod]
      refine congrArg (C (coeff s g) * ·) (Finset.prod_congr rfl fun i _ => ?_)
      simp [phiFibGen, cubPoly, evalLine, map_prod, map_pow]
    · dsimp only
      have hc1 : (algebraMap ℂ TargetFib (coeff s g)).2 = Polynomial.C (coeff s g) := rfl
      have hc2 : (aeval (ptCoord c)) (algebraMap ℂ (MvPolynomial (Fin 4) ℂ) (coeff s g)) =
          coeff s g := by simp
      rw [Prod.snd_mul, hc1, map_mul, hc2, Prod.snd_prod, map_prod]
      have hpr : (∏ i : Fin 20, ((phiFibGen c i) ^ s i).2) =
          Polynomial.C (∏ i : Fin 20, (∏ r : Fin 4, ptCoord c r ^ cubTuple i r) ^ s i) *
            Polynomial.X ^ k := by
        simp only [Prod.pow_snd, phiFibGen, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, hsd]
        have hc : (∏ i : Fin 20, Polynomial.C (∏ r : Fin 4,
              ptCoord c r ^ cubTuple i r) ^ s i) =
            Polynomial.C (∏ i : Fin 20, (∏ r : Fin 4, ptCoord c r ^ cubTuple i r) ^ s i) := by
          rw [map_prod]; exact Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm
        rw [hc]
      rw [hpr, ← mul_assoc, ← Polynomial.C_mul]
      have harg : (∏ i : Fin 20, (∏ r : Fin 4, ptCoord c r ^ cubTuple i r) ^ s i) =
          (∏ x : Fin 20, aeval (ptCoord c) (cubPoly ℂ x) ^ s x) :=
        Finset.prod_congr rfl fun i _ => by simp [cubPoly, map_prod, map_pow]
      rw [harg]; simp only [map_pow]
  conv_lhs => rw [g.as_sum, map_sum]
  conv_rhs => rw [g.as_sum, map_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Prod.ext (funext fun ℓ => ?_) ?_
  · simp only [Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun s hs => congrFun (congrArg Prod.fst (hmon s hs)) ℓ
  · rw [Prod.snd_sum]
    exact Finset.sum_congr rfl fun s hs => congrArg Prod.snd (hmon s hs)

noncomputable def specTarget (c : ℂ) : TargetFam →+* TargetFib where
  toFun z := (fun ℓ => map (Polynomial.evalRingHom c) (z.1 ℓ),
              Polynomial.map (Polynomial.evalRingHom c) z.2)
  map_one' := by ext ℓ <;> simp
  map_mul' a b := by ext ℓ <;> simp [Polynomial.map_mul]
  map_zero' := by ext ℓ <;> simp
  map_add' a b := by ext ℓ <;> simp [Polynomial.map_add]

lemma specTarget_phiFam (c : ℂ) (f : FamRing 20) :
    specTarget c (phiFam f) = phiFib c (evalT c f) := by
  have heq : (specTarget c).comp phiFam.toRingHom =
    (phiFib c).toRingHom.comp (evalT c).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change specTarget c (phiFam (C a)) = phiFib c (evalT c (C a))
      have h1 : phiFam (C a) = (fun _ => C (Polynomial.C a), Polynomial.C (Polynomial.C a)) := by
        rw [← algebraMap_eq, AlgHom.commutes]; rfl
      have h2 : phiFib c (evalT c (C a)) = (fun _ => C a, Polynomial.C a) := by
        rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
      rw [h1, h2]; refine Prod.ext (funext fun _ => by simp [specTarget]) (by simp [specTarget])
    · rintro (_ | i)
      · change specTarget c (phiFam (X none)) = phiFib c (evalT c (X none))
        have h1 : phiFam (X none) = phiFamT := by simp [phiFam]
        have h2 : phiFib c (evalT c (X none)) = (fun _ => C c, Polynomial.C c) := by
          have he : evalT c (X none) = algebraMap ℂ (BaseRing 20) c := by
            simp [evalT, algebraMap_eq]
          rw [he, AlgHom.commutes]; rfl
        rw [h1, h2]
        refine Prod.ext (funext fun _ => by simp [specTarget, phiFamT])
          (by simp [specTarget, phiFamT])
      · change specTarget c (phiFam (X (some i))) = phiFib c (evalT c (X (some i)))
        have h1 : phiFam (X (some i)) = phiFamGen i := by simp [phiFam]
        have h2 : phiFib c (evalT c (X (some i))) = phiFibGen c i := by simp [evalT, phiFib]
        rw [h1, h2]
        refine Prod.ext (funext fun ℓ => ?_) ?_
        · change map (Polynomial.evalRingHom c) ((phiFamGen i).1 ℓ) = (phiFibGen c i).1 ℓ
          simp only [phiFamGen, phiFibGen, map_prod, map_pow]
          refine Finset.prod_congr rfl fun r _ => congrArg (· ^ cubTuple i r) ?_
          fin_cases ℓ <;> fin_cases r <;> simp [lineCoord, map_add, map_mul]
        · change Polynomial.map (Polynomial.evalRingHom c) (phiFamGen i).2 = (phiFibGen c i).2
          dsimp only [phiFamGen, phiFibGen]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_prod]
          have harg : (∏ r : Fin 4, Polynomial.evalRingHom c
              (ptCoord (Polynomial.X : Polynomial ℂ) r ^ cubTuple i r)) =
              ∏ r : Fin 4, ptCoord c r ^ cubTuple i r :=
            Finset.prod_congr rfl fun r _ => by rw [map_pow]; congr 1; fin_cases r <;> simp
              [ptCoord]
          rw [harg]
  exact RingHom.congr_fun heq f

lemma evalT_fromPolyRing (c : ℂ) (g : MvPolynomial (Fin 20) (Polynomial ℂ)) :
    evalT c (fromPolyRing g) = map (Polynomial.evalRingHom c) g := by
  induction g using MvPolynomial.induction_on with
  | C p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial d a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [fromPolyRing, tEmbed, evalT, map_mul, map_pow]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [fromPolyRing, evalT]

/-! ### 1. `witnessIdeal` is `x`-homogeneous and radical -/

noncomputable def targetFamComp (k : ℕ) (z : TargetFam) : TargetFam :=
  (fun ℓ => homogeneousComponent (3 * k) (z.1 ℓ), Polynomial.monomial k (z.2.coeff k))

lemma lineCoord_isHomogeneous (A : Type) [CommRing A] (ℓ : Fin 6) (r : Fin 4) :
    (lineCoord A ℓ r).IsHomogeneous 1 := by
  have hc : ∀ n : A, (C n * (X 0 : MvPolynomial (Fin 2) A)).IsHomogeneous 1 ∧
      (C n * (X 1 : MvPolynomial (Fin 2) A)).IsHomogeneous 1 := fun n =>
    ⟨by simpa using (isHomogeneous_C (Fin 2) n).mul (isHomogeneous_X A (0 : Fin 2)),
     by simpa using (isHomogeneous_C (Fin 2) n).mul (isHomogeneous_X A (1 : Fin 2))⟩
  fin_cases ℓ <;> fin_cases r <;> dsimp [lineCoord]
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_zero _ _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · simpa only [map_ofNat] using isHomogeneous_C_mul (2 : A) (isHomogeneous_X A (0 : Fin 2))
  · simpa only [map_ofNat] using isHomogeneous_C_mul (2 : A) (isHomogeneous_X A (1 : Fin 2))
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact (show (3 * X 0 : MvPolynomial (Fin 2) A).IsHomogeneous 1 by
      simpa only [map_ofNat] using isHomogeneous_C_mul (3 : A) (isHomogeneous_X A 0)).add
      (isHomogeneous_X _ _)
  · simpa only [map_ofNat] using isHomogeneous_C_mul (3 : A) (isHomogeneous_X A (1 : Fin 2))
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact (show (5 * X 0 : MvPolynomial (Fin 2) A).IsHomogeneous 1 by
      simpa only [map_ofNat] using isHomogeneous_C_mul (5 : A) (isHomogeneous_X A 0)).add
      (isHomogeneous_X _ _)
  · simpa only [map_ofNat] using isHomogeneous_C_mul (5 : A) (isHomogeneous_X A (1 : Fin 2))

lemma evalLine_isHomogeneous {A : Type} [CommRing A] (ℓ : Fin 6) {d : ℕ}
    {F : MvPolynomial (Fin 4) A} (hF : F.IsHomogeneous d) :
    (evalLine A ℓ F).IsHomogeneous d := by
  classical
  rw [F.as_sum, map_sum]
  have hmon : ∀ s ∈ F.support, (evalLine A ℓ (monomial s (coeff s F))).IsHomogeneous d := by
    intro s hs
    have hsd := sum_eq_of_isHomogeneous hF (mem_support_iff.mp hs)
    rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
    have hpr : ∀ S : Finset (Fin 4),
        (∏ r ∈ S, lineCoord A ℓ r ^ s r).IsHomogeneous (∑ r ∈ S, s r) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 2) A
      | @insert r S hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        have hpow : (lineCoord A ℓ r ^ s r).IsHomogeneous (s r) :=
          by simpa using (lineCoord_isHomogeneous A ℓ r).pow (s r)
        exact hpow.mul ih
    rw [← hsd]
    exact isHomogeneous_C_mul (coeff s F) (by simpa [evalLine] using hpr Finset.univ)
  have hsum : ∀ S : Finset (Fin 4 →₀ ℕ), S ⊆ F.support →
      (∑ s ∈ S, evalLine A ℓ (monomial s (coeff s F))).IsHomogeneous d := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact isHomogeneous_zero _ _ _
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs]
      exact (hmon s (hS (Finset.mem_insert_self s S))).add
        (ih (Finset.Subset.trans (Finset.subset_insert s S) hS))
  exact hsum F.support (Finset.Subset.refl _)

lemma phiFamPoly_homogeneous (k : ℕ) (g : MvPolynomial (Fin 20) (Polynomial ℂ))
    (hg : g.IsHomogeneous k) :
    (∀ ℓ : Fin 6, ((phiFamPoly g).1 ℓ).IsHomogeneous (3 * k)) ∧
    ∃ p : Polynomial ℂ, (phiFamPoly g).2 = Polynomial.monomial k p := by
  have hver : (ver3Map (Polynomial ℂ) g).IsHomogeneous (3 * k) := by
    classical
    rw [g.as_sum, map_sum]
    have hmon : ∀ s ∈ g.support,
        (ver3Map (Polynomial ℂ) (monomial s (coeff s g))).IsHomogeneous (3 * k) := by
      intro s hs
      have hsd := sum_eq_of_isHomogeneous hg (mem_support_iff.mp hs)
      rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
      have hcb : ∀ i : Fin 20, (cubPoly (Polynomial ℂ) i).IsHomogeneous 3 :=
        cubPoly_isHomogeneous (Polynomial ℂ)
      have hpr : ∀ S : Finset (Fin 20),
          (∏ i ∈ S, cubPoly (Polynomial ℂ) i ^ s i).IsHomogeneous (∑ i ∈ S, 3 * s i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using isHomogeneous_one (Fin 4) (Polynomial ℂ)
        | @insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          exact ((hcb i).pow (s i)).mul ih
      have : ∑ i : Fin 20, 3 * s i = 3 * k := by rw [← Finset.mul_sum, hsd]
      rw [← this]
      simpa [ver3Map] using (isHomogeneous_C (Fin 4) (coeff s g)).mul (hpr Finset.univ)
    have hsum : ∀ S : Finset (Fin 20 →₀ ℕ), S ⊆ g.support →
        (∑ s ∈ S, ver3Map (Polynomial ℂ) (monomial s (coeff s g))).IsHomogeneous (3 * k) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact isHomogeneous_zero _ _ _
      | @insert s S hs ih =>
        rw [Finset.sum_insert hs]
        exact (hmon s (hS (Finset.mem_insert_self s S))).add
          (ih (Finset.Subset.trans (Finset.subset_insert s S) hS))
    exact hsum g.support (Finset.Subset.refl _)
  rw [phiFamPoly_eq_ver3 g k hg]
  exact ⟨fun ℓ => evalLine_isHomogeneous ℓ hver,
    ⟨_, Polynomial.C_mul_X_pow_eq_monomial⟩⟩

lemma toPolyRing_xHomogeneousComponent (k : ℕ) (f : FamRing 20) :
    toPolyRing (xHomogeneousComponent k f) = homogeneousComponent k (toPolyRing f) := by
  classical
  have hmon : ∀ (s : Option (Fin 20) →₀ ℕ) (a : ℂ),
      (toPolyRing (monomial s a)).IsHomogeneous (xDegree s) := by
    intro s a
    rw [monomial_eq_C_mul_prod, map_mul, map_prod, Fintype.prod_option]
    simp only [toPolyRing, eval₂Hom_C, RingHom.coe_comp, Function.comp_apply, map_pow, eval₂Hom_X']
    let t : Fin 20 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s (some i))
    have hpr : C (Polynomial.C a) * (C Polynomial.X ^ s none * ∏ i : Fin 20, X i ^ s (some i)) =
        monomial t (Polynomial.C a * Polynomial.X ^ s none) := by
      rw [monomial_eq_C_mul_prod, map_mul, map_pow, mul_assoc]
      refine congrArg (fun z => C (Polynomial.C a) * (C Polynomial.X ^ s none * z))
        (Finset.prod_congr rfl fun i _ => ?_)
      simp [t]
    rw [hpr]
    exact isHomogeneous_monomial_of_sum t _ (by simp [t, xDegree])
  conv_rhs => rw [f.as_sum, map_sum, map_sum]
  rw [xHomogeneousComponent, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsk : xDegree s = k
  · rw [if_pos hsk, ← hsk, homComp_eq_self (hmon s (coeff s f))]
  · rw [if_neg hsk, homComp_eq_zero_of_ne (hmon s (coeff s f)) hsk]

lemma phiFam_xHomogeneousComponent (k : ℕ) (f : FamRing 20) :
    phiFam (xHomogeneousComponent k f) = targetFamComp k (phiFam f) := by
  have hadd : ∀ a b : TargetFam, targetFamComp k (a + b) = targetFamComp k a + targetFamComp k b :=
    fun a b => by ext ℓ <;> simp [targetFamComp, map_add, map_add (Polynomial.monomial _)]
  have hsum : ∀ (ι : Type) (S : Finset ι) (F : ι → TargetFam),
      targetFamComp k (∑ i ∈ S, F i) = ∑ i ∈ S, targetFamComp k (F i) := by
    intro ι S F; classical
    induction S using Finset.induction_on with
    | empty => ext ℓ <;> simp [targetFamComp]
    | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  set g := toPolyRing f
  have hf_eq : f = fromPolyRing g := (fromPolyRing_toPolyRing f).symm
  have hxc : xHomogeneousComponent k f = fromPolyRing (homogeneousComponent k g) := by
    rw [← fromPolyRing_toPolyRing (xHomogeneousComponent k f), toPolyRing_xHomogeneousComponent]
  rw [hxc, phiFam_fromPolyRing, hf_eq, phiFam_fromPolyRing]
  conv_rhs => rw [← sum_homogeneousComponent g, map_sum]
  rw [hsum]
  have hterm : ∀ d : ℕ, targetFamComp k (phiFamPoly (homogeneousComponent d g)) =
      if d = k then phiFamPoly (homogeneousComponent k g) else 0 := by
    intro d
    rcases phiFamPoly_homogeneous d _ (homogeneousComponent_isHomogeneous d g) with ⟨hl, p, hp⟩
    by_cases hdk : d = k
    · subst hdk; rw [if_pos rfl]
      refine Prod.ext (funext fun ℓ => homComp_eq_self (hl ℓ)) ?_
      simp [targetFamComp, hp]
    · rw [if_neg hdk]
      refine Prod.ext (funext fun ℓ => homComp_eq_zero_of_ne (hl ℓ) (by intro h; omega)) ?_
      simp [targetFamComp, hp, Polynomial.coeff_monomial, hdk]
  simp_rw [hterm]
  by_cases hmem : k ∈ Finset.range (g.totalDegree + 1)
  · simp [hmem]
  · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun he : d = k => hmem (he ▸ hd)))]
    have h0 : homogeneousComponent k g = 0 :=
      homogeneousComponent_eq_zero k g (by rw [Finset.mem_range, not_lt] at hmem; omega)
    simp [h0]

lemma witnessIdeal_isXHomogeneous : IsXHomogeneous witnessIdeal := by
  intro f hf k
  change phiFam (xHomogeneousComponent k f) = 0
  have hf0 : phiFam f = 0 := hf
  rw [phiFam_xHomogeneousComponent, hf0]
  ext ℓ <;> simp [targetFamComp]

lemma witnessIdeal_isRadical : witnessIdeal.IsRadical := by
  intro f ⟨m, hm⟩
  change phiFam f = 0
  have hpow : phiFam f ^ m = 0 := by rw [← map_pow]; exact hm
  refine Prod.ext (funext fun ℓ => ?_) ?_
  · exact IsReduced.eq_zero _ ⟨m, by simpa using congrFun (congrArg Prod.fst hpow) ℓ⟩
  · exact IsReduced.eq_zero _ ⟨m, by simpa using congrArg Prod.snd hpow⟩

/-! ### 2. Cubic injectivity (`k = 1`) -/

lemma coeff_uv {A : Type} [CommRing A] (a b p q : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm ![a, b])
      ((X 0 : MvPolynomial (Fin 2) A) ^ p * X 1 ^ q) =
      if p = a ∧ q = b then 1 else 0 := by
  have hpr : (X 0 : MvPolynomial (Fin 2) A) ^ p * X 1 ^ q =
      monomial (Finsupp.equivFunOnFinite.symm ![p, q]) 1 := by
    rw [monomial_eq_C_mul_prod, map_one, one_mul, Fin.prod_univ_two]; simp
  rw [hpr, coeff_monomial]
  by_cases h : p = a ∧ q = b
  · rw [if_pos h, if_pos (by ext r; fin_cases r <;> (simp [h.1, h.2]))]
  · rw [if_neg h, if_neg (fun he => h
      ⟨by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) he,
       by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) he⟩)]

/-- Evaluate `coeff ![a, b] (evalLine A ℓ G)` by setting `u = X 0`, `v = X 1`. -/
lemma cubic_eq_zero_of_vanish_lines {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    (G : MvPolynomial (Fin 4) A) (hG : G.IsHomogeneous 3)
    (hvan : ∀ ℓ : Fin 6, evalLine A ℓ G = 0) : G = 0 := by
  classical
  have h2ne : (2 : A) ≠ 0 := by norm_num
  have cub4 : ∀ c0 c1 c2 c3 : A,
      c3 = 0 → c0 = 0 → c0 + c1 + c2 + c3 = 0 → c0 + 2 * c1 + 4 * c2 + 8 * c3 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    intro c0 c1 c2 c3 h3 h0 h1 h2
    subst h3; subst h0
    have hc2 : c2 = 0 := (mul_eq_zero.mp (show 2 * c2 = 0 by
      linear_combination h2 - 2 * h1)).resolve_left h2ne
    subst hc2
    exact ⟨rfl, by linear_combination h1, rfl, rfl⟩
  let cf (i : Fin 20) : A := coeff (Finsupp.equivFunOnFinite.symm (cubTuple i)) G
  have hG_expand : G = ∑ i : Fin 20, C (cf i) * cubPoly A i := by
    conv_lhs => rw [G.as_sum]
    have hsub : G.support ⊆ Finset.univ.image
        (fun i : Fin 20 => Finsupp.equivFunOnFinite.symm (cubTuple i)) := by
      intro s hs
      rcases cubTuple_surj (fun r => s r) (sum_eq_of_isHomogeneous hG (mem_support_iff.mp hs))
        with ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by ext r; simp [hi]⟩
    rw [Finset.sum_subset hsub (fun _ _ h => by simp [notMem_support_iff.mp h]),
      Finset.sum_image (fun i _ j _ hij => cubTuple_injective
        (funext fun r => by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f r) hij))]
    exact Finset.sum_congr rfl fun i _ => by simp [cf, cubPoly, monomial_eq_C_mul_prod]
  -- Extract degree-3 monomial coefficients of a bivariate cubic via `coeff_uv` after normalizing!
  have extract : ∀ (ℓ : Fin 6) (a b : ℕ), a + b = 3 →
      coeff (Finsupp.equivFunOnFinite.symm ![a, b])
        (∑ i : Fin 20, C (cf i) * ∏ r : Fin 4, lineCoord A ℓ r ^ cubTuple i r) = 0 := by
    intro ℓ a b _
    have h0 := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![a, b])) (hvan ℓ)
    rw [coeff_zero] at h0
    convert h0 using 2
    conv_rhs => rw [hG_expand]
    simp [evalLine, cubPoly, map_sum, map_mul, map_prod, map_pow]
  -- For any `ℓ ∈ {0, 1, 2, 3}`, normalize `evalLine A ℓ G` directly into the 4 monomials!
  have expand_line : ∀ c : A,
      aeval (![X 0, X 1, C c * X 0, C c * X 1] : Fin 4 → MvPolynomial (Fin 2) A) G =
        C (cf 0 + c * cf 2 + c ^ 2 * cf 7 + c ^ 3 * cf 16) * (X 0 ^ 3 * X 1 ^ 0) +
        C (cf 1 + c * (cf 3 + cf 5) + c ^ 2 * (cf 8 + cf 13) + c ^ 3 * cf 17) *
          (X 0 ^ 2 * X 1 ^ 1) +
        C (cf 4 + c * (cf 6 + cf 11) + c ^ 2 * (cf 9 + cf 14) + c ^ 3 * cf 18) *
          (X 0 ^ 1 * X 1 ^ 2) +
        C (cf 10 + c * cf 12 + c ^ 2 * cf 15 + c ^ 3 * cf 19) * (X 0 ^ 0 * X 1 ^ 3) := by
    intro c
    have hterm : ∀ i : Fin 20,
        aeval (![X 0, X 1, C c * X 0, C c * X 1] : Fin 4 → MvPolynomial (Fin 2) A) (cubPoly A i) =
          C c ^ (cubTuple i 2 + cubTuple i 3) *
            (X 0 ^ (cubTuple i 0 + cubTuple i 2) * X 1 ^ (cubTuple i 1 + cubTuple i 3)) := by
      intro i
      simp [cubPoly, Fin.prod_univ_four, mul_pow, pow_add]
      ring
    conv_lhs => rw [hG_expand, map_sum]
    simp only [map_mul, algHom_C, algebraMap_eq, hterm]
    have sum20 : ∀ {B : Type} [AddCommMonoid B] (f : Fin 20 → B), (∑ i : Fin 20, f i) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; abel
    rw [sum20]
    simp only [cubTuple, (show (0:Fin 20).1 = 0 from rfl), (show (1:Fin 20).1 = 1 from rfl),
      (show (2:Fin 20).1 = 2 from rfl), (show (3:Fin 20).1 = 3 from rfl),
      (show (4:Fin 20).1 = 4 from rfl), (show (5:Fin 20).1 = 5 from rfl),
      (show (6:Fin 20).1 = 6 from rfl), (show (7:Fin 20).1 = 7 from rfl),
      (show (8:Fin 20).1 = 8 from rfl), (show (9:Fin 20).1 = 9 from rfl),
      (show (10:Fin 20).1 = 10 from rfl), (show (11:Fin 20).1 = 11 from rfl),
      (show (12:Fin 20).1 = 12 from rfl), (show (13:Fin 20).1 = 13 from rfl),
      (show (14:Fin 20).1 = 14 from rfl), (show (15:Fin 20).1 = 15 from rfl),
      (show (16:Fin 20).1 = 16 from rfl), (show (17:Fin 20).1 = 17 from rfl),
      (show (18:Fin 20).1 = 18 from rfl), (show (19:Fin 20).1 = 19 from rfl),
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [map_add C, map_mul C, map_pow C]; ring
  have expand_L0 : evalLine A 0 G =
      C (cf 16) * (X 0 ^ 3 * X 1 ^ 0) + C (cf 17) * (X 0 ^ 2 * X 1 ^ 1) +
      C (cf 18) * (X 0 ^ 1 * X 1 ^ 2) + C (cf 19) * (X 0 ^ 0 * X 1 ^ 3) := by
    have hterm : ∀ i : Fin 20, evalLine A 0 (cubPoly A i) =
        (0 : MvPolynomial (Fin 2) A) ^ cubTuple i 0 * 0 ^ cubTuple i 1 *
          X 0 ^ cubTuple i 2 * X 1 ^ cubTuple i 3 := by
      intro i
      simp [evalLine, lineCoord, cubPoly, Fin.prod_univ_four]
    conv_lhs => rw [hG_expand, map_sum]
    simp only [map_mul, algHom_C, algebraMap_eq, hterm]
    have sum20 : ∀ {B : Type} [AddCommMonoid B] (f : Fin 20 → B), (∑ i : Fin 20, f i) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; abel
    rw [sum20]
    simp only [cubTuple, (show (0:Fin 20).1 = 0 from rfl), (show (1:Fin 20).1 = 1 from rfl),
      (show (2:Fin 20).1 = 2 from rfl), (show (3:Fin 20).1 = 3 from rfl),
      (show (4:Fin 20).1 = 4 from rfl), (show (5:Fin 20).1 = 5 from rfl),
      (show (6:Fin 20).1 = 6 from rfl), (show (7:Fin 20).1 = 7 from rfl),
      (show (8:Fin 20).1 = 8 from rfl), (show (9:Fin 20).1 = 9 from rfl),
      (show (10:Fin 20).1 = 10 from rfl), (show (11:Fin 20).1 = 11 from rfl),
      (show (12:Fin 20).1 = 12 from rfl), (show (13:Fin 20).1 = 13 from rfl),
      (show (14:Fin 20).1 = 14 from rfl), (show (15:Fin 20).1 = 15 from rfl),
      (show (16:Fin 20).1 = 16 from rfl), (show (17:Fin 20).1 = 17 from rfl),
      (show (18:Fin 20).1 = 18 from rfl), (show (19:Fin 20).1 = 19 from rfl),
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have eq4_zero : ∀ a0 a1 a2 a3 : A,
      C a0 * (X 0 ^ 3 * X 1 ^ 0 : MvPolynomial (Fin 2) A) + C a1 * (X 0 ^ 2 * X 1 ^ 1) +
      C a2 * (X 0 ^ 1 * X 1 ^ 2) + C a3 * (X 0 ^ 0 * X 1 ^ 3) = 0 →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    intro a0 a1 a2 a3 h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![3, 0])) h
      simp only [coeff_add, coeff_C_mul, coeff_uv, coeff_zero] at hc
      norm_num at hc; exact hc
    · have hc := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![2, 1])) h
      simp only [coeff_add, coeff_C_mul, coeff_uv, coeff_zero] at hc
      norm_num at hc; exact hc
    · have hc := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![1, 2])) h
      simp only [coeff_add, coeff_C_mul, coeff_uv, coeff_zero] at hc
      norm_num at hc; exact hc
    · have hc := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![0, 3])) h
      simp only [coeff_add, coeff_C_mul, coeff_uv, coeff_zero] at hc
      norm_num at hc; exact hc
  obtain ⟨h16, h17, h18, h19⟩ := eq4_zero _ _ _ _ (expand_L0.symm.trans (hvan 0))
  have hc_eq : ∀ (c : A) (ℓ : Fin 6),
      (![X 0, X 1, C c * X 0, C c * X 1] : Fin 4 → MvPolynomial (Fin 2) A) = lineCoord A ℓ →
      (cf 0 + c * cf 2 + c ^ 2 * cf 7 + c ^ 3 * cf 16 = 0) ∧
      (cf 1 + c * (cf 3 + cf 5) + c ^ 2 * (cf 8 + cf 13) + c ^ 3 * cf 17 = 0) ∧
      (cf 4 + c * (cf 6 + cf 11) + c ^ 2 * (cf 9 + cf 14) + c ^ 3 * cf 18 = 0) ∧
      (cf 10 + c * cf 12 + c ^ 2 * cf 15 + c ^ 3 * cf 19 = 0) := fun c ℓ hcl =>
    eq4_zero _ _ _ _ ((expand_line c).symm.trans (by rw [hcl]; exact hvan ℓ))
  obtain ⟨u0, p0, q0, v0⟩ := hc_eq 0 1 (by ext r; fin_cases r <;> simp [lineCoord])
  obtain ⟨u1, p1, q1, v1⟩ := hc_eq 1 2 (by ext r; fin_cases r <;> simp [lineCoord])
  obtain ⟨u2, p2, q2, v2⟩ := hc_eq 2 3 (by ext r; fin_cases r <;> simp [lineCoord, map_ofNat])
  clear extract
  obtain ⟨hc0, hc2, hc7, _⟩ := cub4 (cf 0) (cf 2) (cf 7) (cf 16) h16 (by simpa using u0)
    (by linear_combination u1) (by linear_combination u2)
  obtain ⟨hc1, hc35, hc813,
    _⟩ := cub4 (cf 1) (cf 3 + cf 5) (cf 8 + cf 13) (cf 17) h17 (by simpa using p0)
    (by linear_combination p1) (by linear_combination p2)
  obtain ⟨hc4, hc611, hc914,
    _⟩ := cub4 (cf 4) (cf 6 + cf 11) (cf 9 + cf 14) (cf 18) h18 (by simpa using q0)
    (by linear_combination q1) (by linear_combination q2)
  obtain ⟨hc10, hc12, hc15, _⟩ := cub4 (cf 10) (cf 12) (cf 15) (cf 19) h19 (by simpa using v0)
    (by linear_combination v1) (by linear_combination v2)
  have hfact : G = (X 0 * X 3 - X 1 * X 2) *
      (C (cf 3) * X 0 + C (cf 8) * X 2 + C (cf 6) * X 1 + C (cf 9) * X 3) := by
    rw [hG_expand]
    have h5 : cf 5 = -cf 3 := eq_neg_of_add_eq_zero_right hc35
    have h13 : cf 13 = -cf 8 := eq_neg_of_add_eq_zero_right hc813
    have h11 : cf 11 = -cf 6 := eq_neg_of_add_eq_zero_right hc611
    have h14 : cf 14 = -cf 9 := eq_neg_of_add_eq_zero_right hc914
    have sum20 : ∀ {B : Type} [AddCommMonoid B] (f : Fin 20 → B), (∑ i : Fin 20, f i) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := fun f => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; abel
    rw [sum20]
    simp only [Fin.isValue, hc0, hc1, hc2, hc4, h5, hc7, hc10, h11, hc12, h13, h14, hc15,
      h16, h17, h18, h19, map_zero, map_neg, zero_mul, add_zero, zero_add]
    simp only [cubPoly, Fin.prod_univ_four]
    simp only [cubTuple, (show (5:Fin 20).1 = 5 from rfl), (show (11:Fin 20).1 = 11 from rfl),
      (show (13:Fin 20).1 = 13 from rfl), (show (14:Fin 20).1 = 14 from rfl),
        (show (3:Fin 20).1 = 3 from rfl),
      (show (6:Fin 20).1 = 6 from rfl), (show (8:Fin 20).1 = 8 from rfl),
        (show (9:Fin 20).1 = 9 from rfl),
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hL45 : ∀ (m : A) (ℓ : Fin 6),
      lineCoord A ℓ = ![X 0, X 1, C m * X 0 + X 1, C m * X 1] →
      cf 3 + m * cf 8 = 0 ∧ cf 8 + cf 6 + m * cf 9 = 0 := by
    intro m ℓ hml
    have hev : evalLine A ℓ G =
        C (-(cf 3 + m * cf 8)) * (X 0 ^ 1 * X 1 ^ 2) +
        C (-(cf 8 + cf 6 + m * cf 9)) * (X 0 ^ 0 * X 1 ^ 3) := by
      rw [hfact, evalLine, hml]
      simp only [map_mul, map_sub, map_add, aeval_X, algHom_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg]
      ring
    have h0 := hev.symm.trans (hvan ℓ)
    obtain ⟨_, _, e1, e2⟩ := eq4_zero 0 0 (-(cf 3 + m * cf 8)) (-(cf 8 + cf 6 + m * cf 9))
      (by simpa using h0)
    exact ⟨neg_eq_zero.mp e1, neg_eq_zero.mp e2⟩
  obtain ⟨e41, e42⟩ := hL45 3 4 (by ext r; fin_cases r <;> simp [lineCoord, map_ofNat])
  obtain ⟨e51, e52⟩ := hL45 5 5 (by ext r; fin_cases r <;> simp [lineCoord, map_ofNat])
  have hc8 : cf 8 = 0 := (mul_eq_zero.mp (show 2 * cf 8 = 0 by
    linear_combination e51 - e41)).resolve_left h2ne
  have hc3 : cf 3 = 0 := by linear_combination e41 - 3 * hc8
  have hc9 : cf 9 = 0 := (mul_eq_zero.mp (show 2 * cf 9 = 0 by
    linear_combination e52 - e42)).resolve_left h2ne
  have hc6 : cf 6 = 0 := by linear_combination e42 - hc8 - 3 * hc9
  rw [hfact, hc3, hc8, hc6, hc9]; simp

/-! ### 3. Sextic+ surjectivity (`k ≥ 2`) over `ℂ[t]` and `ℂ` -/

/-- Two canonical linear forms `linF ℓ` and `linG ℓ` vanishing on line `L_ℓ`. -/
noncomputable def linF (A : Type) [CommRing A] : Fin 6 → MvPolynomial (Fin 4) A
  | 0 => X 0
  | 1 => X 2
  | 2 => X 2 - X 0
  | 3 => X 2 - 2 * X 0
  | 4 => X 2 - 3 * X 0 - X 1
  | 5 => X 2 - 5 * X 0 - X 1

noncomputable def linG (A : Type) [CommRing A] : Fin 6 → MvPolynomial (Fin 4) A
  | 0 => X 1
  | 1 => X 3
  | 2 => X 3 - X 1
  | 3 => X 3 - 2 * X 1
  | 4 => X 3 - 3 * X 1
  | 5 => X 3 - 5 * X 1

lemma linFG_isHomogeneous (A : Type) [CommRing A] (ℓ : Fin 6) :
    (linF A ℓ).IsHomogeneous 1 ∧ (linG A ℓ).IsHomogeneous 1 := by
  have hc : ∀ (n : A) (r : Fin 4), (C n * (X r : MvPolynomial (Fin 4) A)).IsHomogeneous 1 :=
    fun n r => isHomogeneous_C_mul n (isHomogeneous_X A r)
  have h20 : (2 * X 0 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 2 0
  have h30 : (3 * X 0 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 3 0
  have h50 : (5 * X 0 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 5 0
  have h21 : (2 * X 1 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 2 1
  have h31 : (3 * X 1 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 3 1
  have h51 : (5 * X 1 : MvPolynomial (Fin 4) A).IsHomogeneous 1 := by simpa [map_ofNat] using hc 5 1
  fin_cases ℓ <;> dsimp [linF, linG]
  · exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩
  · exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩
  · exact ⟨(isHomogeneous_X _ _).sub (isHomogeneous_X _ _),
      (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)⟩
  · exact ⟨(isHomogeneous_X _ _).sub h20, (isHomogeneous_X _ _).sub h21⟩
  · exact ⟨((isHomogeneous_X _ _).sub h30).sub (isHomogeneous_X _ _),
      (isHomogeneous_X _ _).sub h31⟩
  · exact ⟨((isHomogeneous_X _ _).sub h50).sub (isHomogeneous_X _ _),
      (isHomogeneous_X _ _).sub h51⟩

lemma evalLine_linF_self (A : Type) [CommRing A] (ℓ : Fin 6) :
    evalLine A ℓ (linF A ℓ) = 0 ∧ evalLine A ℓ (linG A ℓ) = 0 := by
  fin_cases ℓ <;> simp [evalLine, lineCoord, linF, linG]

lemma evalLine_linFG_ne (ℓ ℓ' : Fin 6) (h : ℓ' ≠ ℓ) :
    ∃ c d : ℂ, c ≠ 0 ∧
      evalLine ℂ ℓ (linF ℂ ℓ') = C c * X 0 + C d * X 1 ∧
      evalLine ℂ ℓ (linG ℂ ℓ') = C c * X 1 := by
  let mu : Fin 6 → ℂ := ![0, 0, 1, 2, 3, 5]
  let ep : Fin 6 → ℂ := ![0, 0, 0, 0, 1, 1]
  have hlin : ∀ b : Fin 6, b ≠ 0 →
      linF ℂ b = X 2 - C (mu b) * X 0 - C (ep b) * X 1 ∧
      linG ℂ b = X 3 - C (mu b) * X 1 := by
    intro b hb; fin_cases b
    · exact absurd rfl hb
    all_goals simp [linF, linG, mu, ep, map_ofNat]
  have hcoord : ∀ a : Fin 6, a ≠ 0 →
      lineCoord ℂ a = ![X 0, X 1, C (mu a) * X 0 + C (ep a) * X 1, C (mu a) * X 1] := by
    intro a ha; ext r; fin_cases a
    · exact absurd rfl ha
    all_goals fin_cases r <;> simp [lineCoord, mu, ep, map_ofNat]
  by_cases h0 : ℓ = 0
  · subst h0
    rcases hlin ℓ' h with ⟨hf, hg⟩
    refine ⟨1, 0, one_ne_zero, ?_, ?_⟩
    · simp [hf, evalLine, lineCoord]
    · simp [hg, evalLine, lineCoord]
  · by_cases h0' : ℓ' = 0
    · subst h0'
      refine ⟨1, 0, one_ne_zero, ?_, ?_⟩
      · simp [linF, evalLine, hcoord ℓ h0]
      · simp [linG, evalLine, hcoord ℓ h0]
    · rcases hlin ℓ' h0' with ⟨hf, hg⟩
      have hne : mu ℓ - mu ℓ' ≠ 0 := by
        fin_cases ℓ <;> fin_cases ℓ' <;>
          (first | exact absurd rfl h | exact absurd rfl h0 | exact absurd rfl h0' |
            (dsimp [mu]; norm_num))
      refine ⟨mu ℓ - mu ℓ', ep ℓ - ep ℓ', hne, ?_, ?_⟩
      · simp [hf, evalLine, hcoord ℓ h0, map_sub, map_mul]; ring
      · simp [hg, evalLine, hcoord ℓ h0, map_sub, map_mul]; ring

/-- Point-isolating polynomial of degree `d ≥ 6`: vanishes on all 6 lines and evaluates to `1` on
`P(t) = (1, t, 4, 4t)` identically in `t`. -/
lemma exists_pt_isolator {d : ℕ} (hd : 6 ≤ d) :
    ∃ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous d ∧
      (∀ ℓ : Fin 6, evalLine ℂ ℓ G = 0) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (t : A),
        aeval (ptCoord t) G = 1) := by
  let H1 : MvPolynomial (Fin 4) ℂ :=
    linF ℂ 0 * linF ℂ 1 * linF ℂ 2 * linF ℂ 3 * linF ℂ 4 * linF ℂ 5
  let H2 : MvPolynomial (Fin 4) ℂ :=
    linF ℂ 0 * linF ℂ 1 * linF ℂ 2 * linF ℂ 3 * linG ℂ 4 * linG ℂ 5
  let G : MvPolynomial (Fin 4) ℂ := C (-(1 / 24 : ℂ)) * X 0 ^ (d - 6) * (H1 + H2)
  have hf := fun ℓ => (linFG_isHomogeneous ℂ ℓ).1
  have hg := fun ℓ => (linFG_isHomogeneous ℂ ℓ).2
  have hH1 : H1.IsHomogeneous 6 :=
    (((((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)).mul (hf 4)).mul (hf 5)
  have hH2 : H2.IsHomogeneous 6 :=
    (((((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)).mul (hg 4)).mul (hg 5)
  refine ⟨G, ?_, ?_, ?_⟩
  · have hx : (C (-(1 / 24 : ℂ)) * (X 0 : MvPolynomial (Fin 4) ℂ) ^ (d - 6)).IsHomogeneous
        (d - 6) := by
      simpa using (isHomogeneous_C (Fin 4) (-(1 / 24 : ℂ))).mul
        ((isHomogeneous_X ℂ (0 : Fin 4)).pow (d - 6))
    convert hx.mul (hH1.add hH2) using 1; omega
  · intro ℓ
    fin_cases ℓ
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 0).1]
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 1).1]
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 2).1]
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 3).1]
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 4).1, (evalLine_linF_self ℂ 4).2]
    · simp [G, H1, H2, map_mul, map_add, (evalLine_linF_self ℂ 5).1, (evalLine_linF_self ℂ 5).2]
  · intro A _ _ t
    have hev : aeval (ptCoord t) (H1 + H2) = (24 : A) * (-1) := by
      simp only [H1, H2, linF, linG, ptCoord, map_add, map_mul, map_sub, aeval_X, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_ofNat]
      ring
    have hGev : aeval (ptCoord t) G = algebraMap ℂ A (-(1 / 24 : ℂ)) * (24 : A) * (-1) := by
      simp only [G, map_mul, map_pow, aeval_C, aeval_X, hev]
      simp only [ptCoord, Fin.isValue, Matrix.cons_val_zero, one_pow, mul_one]
      ring
    rw [hGev]
    have h24 : algebraMap ℂ A (-(1 / 24 : ℂ)) * (24 : A) = -1 := by
      rw [show (24 : A) = algebraMap ℂ A 24 from (map_ofNat _ 24).symm, ← map_mul]
      norm_num
    rw [h24]; ring

/-- Line-isolating polynomials of degree `d ≥ 6`: for every line `ℓ` and every `j ≤ d`, there is a
degree-`d` homogeneous polynomial in `ℂ[x₀, x₁, x₂, x₃]` evaluating to `u^{d-j} v^j` on `L_ℓ` and
`0` on all other lines `L_{ℓ'}`. -/
lemma exists_line_isolator {d : ℕ} (hd : 6 ≤ d) (ℓ : Fin 6) :
    ∀ j : ℕ, j ≤ d → ∃ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous d ∧
      evalLine ℂ ℓ G = X 0 ^ (d - j) * X 1 ^ j ∧
      ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine ℂ ℓ' G = 0 := by
  classical
  -- Dual linear forms `(uForm, vForm)` evaluating to `(u, v)` on `L_ℓ`.
  let uForm : MvPolynomial (Fin 4) ℂ := if ℓ = 0 then X 2 else X 0
  let vForm : MvPolynomial (Fin 4) ℂ := if ℓ = 0 then X 3 else X 1
  have huv_hom : uForm.IsHomogeneous 1 ∧ vForm.IsHomogeneous 1 := by
    dsimp [uForm, vForm]; split_ifs <;> exact ⟨isHomogeneous_X _ _, isHomogeneous_X _ _⟩
  have huv_ev : evalLine ℂ ℓ uForm = X 0 ∧ evalLine ℂ ℓ vForm = X 1 := by
    fin_cases ℓ <;> simp [uForm, vForm, evalLine, lineCoord]
  let others : Finset (Fin 6) := Finset.univ.erase ℓ
  have hcard : others.card = 5 := by simp [others]
  -- Downward induction on `d - j` (`r = d - j`, so `j = d - r`).
  suffices ∀ r : ℕ, r ≤ d → ∃ G : MvPolynomial (Fin 4) ℂ, G.IsHomogeneous d ∧
      evalLine ℂ ℓ G = X 0 ^ r * X 1 ^ (d - r) ∧
      ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine ℂ ℓ' G = 0 by
    intro j hj
    rcases this (d - j) (Nat.sub_le d j) with ⟨G, hGh, hGℓ, hGo⟩
    exact ⟨G, hGh, by rwa [Nat.sub_sub_self hj] at hGℓ, hGo⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hrd
    set j := d - r
    have hjr : r = d - j := by omega
    by_cases hj5 : 5 ≤ j
    · -- Pure `linG` product times `uForm^r * vForm^(j - 5)`.
      let P : MvPolynomial (Fin 4) ℂ :=
        uForm ^ r * vForm ^ (j - 5) * ∏ ℓ' ∈ others, linG ℂ ℓ'
      have hP_hom : P.IsHomogeneous d := by
        have hpr : ∀ S : Finset (Fin 6), (∏ ℓ' ∈ S, linG ℂ ℓ').IsHomogeneous S.card := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using isHomogeneous_one (Fin 4) ℂ
          | @insert a S ha ihS =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
            exact (linFG_isHomogeneous ℂ a).2.mul ihS
        convert ((huv_hom.1.pow r).mul (huv_hom.2.pow (j - 5))).mul (hpr others) using 1
        rw [hcard]; simp; omega
      have hcg : ∀ ℓ' ∈ others, ∃ c : ℂ, c ≠ 0 ∧ evalLine ℂ ℓ (linG ℂ ℓ') = C c * X 1 := by
        intro ℓ' hℓ'
        rcases evalLine_linFG_ne ℓ ℓ' (Finset.ne_of_mem_erase hℓ') with ⟨c, _, hc, _, hg⟩
        exact ⟨c, hc, hg⟩
      choose cg hcg_ne hcg_eq using hcg
      have hcprod : ∏ ℓ' ∈ others.attach, cg ℓ'.1 ℓ'.2 ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun a _ => hcg_ne a.1 a.2
      have hP_ev : evalLine ℂ ℓ P =
          C (∏ ℓ' ∈ others.attach, cg ℓ'.1 ℓ'.2) * (X 0 ^ r * X 1 ^ j) := by
        simp only [P, map_mul, map_pow, huv_ev.1, huv_ev.2, map_prod]
        rw [← Finset.prod_attach others]
        rw [Finset.prod_congr rfl fun a _ => hcg_eq a.1 a.2]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach, hcard, ← map_prod]
        rw [show (X 0 : MvPolynomial (Fin 2) ℂ) ^ r * X 1 ^ (j - 5) *
            (C (∏ x ∈ others.attach, cg x.1 x.2) * X 1 ^ 5) =
            C (∏ x ∈ others.attach, cg x.1 x.2) * (X 0 ^ r * (X 1 ^ (j - 5) * X 1 ^ 5)) by ring,
          ← pow_add, show j - 5 + 5 = j by omega]
      refine ⟨C (∏ ℓ' ∈ others.attach, cg ℓ'.1 ℓ'.2)⁻¹ * P,
        by simpa using (isHomogeneous_C (Fin 4) _).mul hP_hom, ?_, ?_⟩
      · rw [map_mul, algHom_C, algebraMap_eq, hP_ev, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hcprod, map_one, one_mul]
      · intro ℓ' hℓ'
        have hmem : ℓ' ∈ others := Finset.mem_erase.mpr ⟨hℓ', Finset.mem_univ _⟩
        simp only [P, map_mul, map_prod]
        rw [Finset.prod_eq_zero hmem (evalLine_linF_self ℂ ℓ').2, mul_zero, mul_zero]
    · -- `j < 5`: choose a subset `S ⊆ others` of size `j`, multiply `linG` on `S`, `linF` on
      -- `others \ S`, and `uForm^(d - 5)`; subtract strictly lower `r' < r` by IH!
      have hj_le : j ≤ others.card := by omega
      rcases Finset.exists_subset_card_eq hj_le with ⟨S, hSo, hSc⟩
      let T := others \ S
      have hTc : T.card = 5 - j := by
        rw [Finset.card_sdiff_of_subset hSo, hcard, hSc]
      let P : MvPolynomial (Fin 4) ℂ :=
        uForm ^ (d - 5) * (∏ ℓ' ∈ S, linG ℂ ℓ') * (∏ ℓ' ∈ T, linF ℂ ℓ')
      have hP_hom : P.IsHomogeneous d := by
        have hprG : ∀ U : Finset (Fin 6), (∏ a ∈ U, linG ℂ a).IsHomogeneous U.card := by
          intro U; induction U using Finset.induction_on with
          | empty => simpa using isHomogeneous_one (Fin 4) ℂ
          | @insert a U ha ihU =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
            exact (linFG_isHomogeneous ℂ a).2.mul ihU
        have hprF : ∀ U : Finset (Fin 6), (∏ a ∈ U, linF ℂ a).IsHomogeneous U.card := by
          intro U; induction U using Finset.induction_on with
          | empty => simpa using isHomogeneous_one (Fin 4) ℂ
          | @insert a U ha ihU =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
            exact (linFG_isHomogeneous ℂ a).1.mul ihU
        convert ((huv_hom.1.pow (d - 5)).mul (hprG S)).mul (hprF T) using 1
        rw [hSc, hTc]; simp; omega
      have hP_other : ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine ℂ ℓ' P = 0 := by
        intro ℓ' hℓ'
        have hmem : ℓ' ∈ others := Finset.mem_erase.mpr ⟨hℓ', Finset.mem_univ _⟩
        simp only [P, map_mul, map_prod]
        by_cases hS : ℓ' ∈ S
        · rw [Finset.prod_eq_zero hS (evalLine_linF_self ℂ ℓ').2, mul_zero, zero_mul]
        · have hT : ℓ' ∈ T := Finset.mem_sdiff.mpr ⟨hmem, hS⟩
          rw [Finset.prod_eq_zero hT (evalLine_linF_self ℂ ℓ').1, mul_zero]
      -- Expand `evalLine ℂ ℓ P` as `c0 * u^r v^j + ∑_{r' < r} c_{r'} * u^{r'} v^{d - r'}` with `c0
      -- ≠ 0`.
      have hlead : ∃ c0 : ℂ, c0 ≠ 0 ∧
          coeff (Finsupp.equivFunOnFinite.symm ![r, j]) (evalLine ℂ ℓ P) = c0 ∧
          ∀ r' : ℕ, r < r' → r' ≤ d →
            coeff (Finsupp.equivFunOnFinite.symm ![r', d - r']) (evalLine ℂ ℓ P) = 0 := by
        have hlin : ∀ U : Finset (Fin 6), U ⊆ others →
            ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : MvPolynomial (Fin 2) ℂ,
              (∏ a ∈ U, evalLine ℂ ℓ (linF ℂ a)) = C c * X 0 ^ U.card + X 1 * Q := by
          intro U hU
          induction U using Finset.induction_on with
          | empty => exact ⟨1, one_ne_zero, 0, by simp⟩
          | @insert a U ha ihU =>
            rcases ihU (Finset.Subset.trans (Finset.subset_insert a U) hU) with ⟨c1, hc1, Q1, hQ1⟩
            rcases evalLine_linFG_ne ℓ a
              (Finset.ne_of_mem_erase (hU (Finset.mem_insert_self a U))) with ⟨ca, da, hca, hfa, _⟩
            refine ⟨ca * c1, mul_ne_zero hca hc1,
              C da * (C c1 * X 0 ^ U.card + X 1 * Q1) + C ca * X 0 * Q1, ?_⟩
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hfa, hQ1, pow_succ,
              map_mul]
            ring
        rcases hlin T (Finset.sdiff_subset.trans (Finset.Subset.refl _)) with ⟨cT, hcT, QT, hQT⟩
        have hGpr : ∀ U : Finset (Fin 6), U ⊆ others →
            ∃ c : ℂ, c ≠ 0 ∧ (∏ a ∈ U, evalLine ℂ ℓ (linG ℂ a)) = C c * X 1 ^ U.card := by
          intro U hU
          induction U using Finset.induction_on with
          | empty => exact ⟨1, one_ne_zero, by simp⟩
          | @insert a U ha ihU =>
            rcases ihU (Finset.Subset.trans (Finset.subset_insert a U) hU) with ⟨c1, hc1, h1⟩
            rcases evalLine_linFG_ne ℓ a
              (Finset.ne_of_mem_erase (hU (Finset.mem_insert_self a U))) with ⟨ca, _, hca, _, hga⟩
            refine ⟨ca * c1, mul_ne_zero hca hc1, ?_⟩
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, hga, h1, pow_succ, map_mul]
            ring
        rcases hGpr S hSo with ⟨cS, hcS, hS_eq⟩
        have hP_form : evalLine ℂ ℓ P =
            C (cS * cT) * (X 0 ^ r * X 1 ^ j) + X 1 ^ (j + 1) * (C cS * X 0 ^ (d - 5) * QT) := by
          simp only [P, map_mul, map_pow, huv_ev.1, map_prod]
          rw [hS_eq, hQT, hSc, hTc]
          have hr_eq : d - 5 + (5 - j) = r := by omega
          rw [show (X 0 : MvPolynomial (Fin 2) ℂ) ^ (d - 5) * (C cS * X 1 ^ j) *
              (C cT * X 0 ^ (5 - j) + X 1 * QT) =
              C cS * C cT * ((X 0 ^ (d - 5) * X 0 ^ (5 - j)) * X 1 ^ j) +
              (X 1 ^ j * X 1) * (C cS * X 0 ^ (d - 5) * QT) by ring,
            ← pow_add, hr_eq, ← pow_succ]
        have hdvd_zero : ∀ (a b : ℕ) (R : MvPolynomial (Fin 2) ℂ), b < j + 1 →
            coeff (Finsupp.equivFunOnFinite.symm ![a, b]) (X 1 ^ (j + 1) * R) = 0 := by
          intro a b R hb
          have hmon1 : (X 1 : MvPolynomial (Fin 2) ℂ) ^ (j + 1) =
              monomial (Finsupp.single 1 (j + 1)) 1 := by
            rw [monomial_eq_C_mul_prod, map_one, one_mul, Fin.prod_univ_two]; simp
          rw [hmon1, coeff_monomial_mul', if_neg]
          intro hle
          have : j + 1 ≤ b := by simpa using hle 1
          omega
        refine ⟨cS * cT, mul_ne_zero hcS hcT, ?_, ?_⟩
        · rw [hP_form, coeff_add, hdvd_zero r j _ (Nat.lt_succ_self j), add_zero,
            coeff_C_mul, coeff_uv, if_pos ⟨rfl, rfl⟩, mul_one]
        · intro r' hr' hrd'
          rw [hP_form, coeff_add, hdvd_zero r' (d - r') _ (by omega), add_zero,
            coeff_C_mul, coeff_uv, if_neg (by omega), mul_zero]
      rcases hlead with ⟨c0, hc0, hcr, hgt⟩
      -- Decompose `evalLine ℂ ℓ P` into `∑_{r' ≤ d} coeff ![r', d - r'] * u^{r'} v^{d - r'}`.
      have hP_decomp : evalLine ℂ ℓ P = c0 • (X 0 ^ r * X 1 ^ j) +
          ∑ r' ∈ Finset.range r,
            C (coeff (Finsupp.equivFunOnFinite.symm ![r', d - r']) (evalLine ℂ ℓ P)) *
              (X 0 ^ r' * X 1 ^ (d - r')) := by
        have hhomP : (evalLine ℂ ℓ P).IsHomogeneous d := evalLine_isHomogeneous ℓ hP_hom
        ext s
        by_cases hsd : s 0 + s 1 = d
        · have hs_eq : s = Finsupp.equivFunOnFinite.symm ![s 0, d - s 0] := by
            ext i; fin_cases i <;> simp ; omega
          rw [hs_eq]
          simp only [coeff_add, coeff_smul, smul_eq_mul, coeff_sum, coeff_C_mul, coeff_uv]
          rcases lt_trichotomy (s 0) r with hlt | heq | hgt'
          · rw [if_neg (by omega), mul_zero, zero_add, Finset.sum_eq_single (s 0)
              (fun b _ hb => by rw [if_neg (by omega), mul_zero])
              (fun h => absurd (Finset.mem_range.mpr hlt) h),
              if_pos ⟨rfl, rfl⟩, mul_one]
          · subst heq
            rw [if_pos ⟨rfl, rfl⟩, mul_one, Finset.sum_eq_zero (fun b hb => by
              have := Finset.mem_range.mp hb; rw [if_neg (by omega), mul_zero]), add_zero, hcr]
          · rw [if_neg (by omega), mul_zero, zero_add, Finset.sum_eq_zero (fun b hb => by
              have := Finset.mem_range.mp hb; rw [if_neg (by omega), mul_zero]),
              hgt (s 0) hgt' (by omega)]
        · have hlhs : coeff s (evalLine ℂ ℓ P) = 0 := by
            by_contra hne
            have := sum_eq_of_isHomogeneous hhomP hne
            rw [Fin.sum_univ_two] at this; exact hsd this
          have hmon_z : ∀ a b : ℕ, a + b = d →
              coeff s ((X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b) = 0 := by
            intro a b hab
            have : (X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b =
                monomial (Finsupp.equivFunOnFinite.symm ![a, b]) 1 := by
              rw [monomial_eq_C_mul_prod, map_one, one_mul, Fin.prod_univ_two]; simp
            rw [this, coeff_monomial, if_neg]
            rintro rfl; simp at hsd; omega
          rw [hlhs, coeff_add, coeff_smul, smul_eq_mul, hmon_z r j (by omega), mul_zero, zero_add,
            coeff_sum, Finset.sum_eq_zero fun r' hr' => by
              have := Finset.mem_range.mp hr'
              rw [coeff_C_mul, hmon_z r' (d - r') (by omega), mul_zero]]
      have hih : ∀ r' ∈ Finset.range r, ∃ Gr : MvPolynomial (Fin 4) ℂ, Gr.IsHomogeneous d ∧
          evalLine ℂ ℓ Gr = X 0 ^ r' * X 1 ^ (d - r') ∧
          ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine ℂ ℓ' Gr = 0 := fun r' hr' =>
        ih r' (Finset.mem_range.mp hr') (by have := Finset.mem_range.mp hr'; omega)
      choose Gr hGr_hom hGr_ev hGr_oth using hih
      let Q : MvPolynomial (Fin 4) ℂ := P - ∑ r' ∈ (Finset.range r).attach,
        C (coeff (Finsupp.equivFunOnFinite.symm ![r'.1, d - r'.1]) (evalLine ℂ ℓ P)) *
          Gr r'.1 r'.2
      have hQ_hom : Q.IsHomogeneous d := by
        refine hP_hom.sub ?_
        have hsum : ∀ U : Finset {x // x ∈ Finset.range r},
            (∑ r' ∈ U, C (coeff (Finsupp.equivFunOnFinite.symm ![r'.1, d - r'.1])
              (evalLine ℂ ℓ P)) * Gr r'.1 r'.2).IsHomogeneous d := by
          intro U; induction U using Finset.induction_on with
          | empty => exact isHomogeneous_zero _ _ _
          | @insert a U ha ihU =>
            rw [Finset.sum_insert ha]
            exact (isHomogeneous_C_mul _ (hGr_hom a.1 a.2)).add ihU
        exact hsum _
      refine ⟨C c0⁻¹ * Q, by simpa using (isHomogeneous_C (Fin 4) c0⁻¹).mul hQ_hom, ?_, ?_⟩
      · simp only [Q, map_mul, map_sub, map_sum, algHom_C, algebraMap_eq]
        simp_rw [hGr_ev]
        rw [Finset.sum_attach (Finset.range r) (fun r' =>
          C (coeff (Finsupp.equivFunOnFinite.symm ![r', d - r']) (evalLine ℂ ℓ P)) *
            (X 0 ^ r' * X 1 ^ (d - r')))]
        have hsub' : evalLine ℂ ℓ P - ∑ x ∈ Finset.range r,
            C (coeff (Finsupp.equivFunOnFinite.symm ![x, d - x]) (evalLine ℂ ℓ P)) *
              (X 0 ^ x * X 1 ^ (d - x)) = C c0 * (X 0 ^ r * X 1 ^ j) := by
          have he := congrArg (· - ∑ x ∈ Finset.range r,
            C (coeff (Finsupp.equivFunOnFinite.symm ![x, d - x]) (evalLine ℂ ℓ P)) *
              (X 0 ^ x * X 1 ^ (d - x))) hP_decomp
          simpa [Algebra.smul_def, algebraMap_eq] using he
        rw [hsub', ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      · intro ℓ' hℓ'
        simp only [Q, map_mul, map_sub, map_sum, hP_other ℓ' hℓ', hGr_oth _ _ ℓ' hℓ',
          mul_zero, Finset.sum_const_zero, sub_zero]

/-- Full surjectivity in every degree `k ≥ 2` over `ℂ[t]`: every graded degree-`k` element of
`TargetFam` is the image under `phiFam` of an `x`-degree-`k` element of `FamRing 20`. -/
lemma phiFam_surj_deg {k : ℕ} (hk : 2 ≤ k) (z : TargetFam)
    (hzl : ∀ ℓ : Fin 6, (z.1 ℓ).IsHomogeneous (3 * k))
    (hzp : ∃ p : Polynomial ℂ, z.2 = Polynomial.monomial k p) :
    ∃ g : MvPolynomial (Fin 20) (Polynomial ℂ), g.IsHomogeneous k ∧ phiFamPoly g = z := by
  classical
  have hd : 6 ≤ 3 * k := by omega
  let lift4 : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 4) (Polynomial ℂ) :=
    map Polynomial.C
  have hlift_hom : ∀ {F : MvPolynomial (Fin 4) ℂ}, F.IsHomogeneous (3 * k) →
      (lift4 F).IsHomogeneous (3 * k) := by
    intro F hF s hs
    rw [coeff_map] at hs
    have hne : coeff s F ≠ 0 := fun h0 => hs (by simp [h0])
    exact hF hne
  have hlift_line : ∀ (ℓ : Fin 6) (F : MvPolynomial (Fin 4) ℂ),
      evalLine (Polynomial ℂ) ℓ (lift4 F) = map Polynomial.C (evalLine ℂ ℓ F) := by
    intro ℓ F
    induction F using MvPolynomial.induction_on with
    | C a => simp [lift4, evalLine]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p r hp =>
      have h1 : evalLine (Polynomial ℂ) ℓ (lift4 (p * X r)) =
          evalLine (Polynomial ℂ) ℓ (lift4 p) * lineCoord (Polynomial ℂ) ℓ r := by
        simp [lift4, evalLine]
      have h2 : map Polynomial.C (evalLine ℂ ℓ (p * X r)) =
          map Polynomial.C (evalLine ℂ ℓ p) * map Polynomial.C (lineCoord ℂ ℓ r) := by
        simp [evalLine]
      rw [h1, h2, hp]
      congr 1; fin_cases ℓ <;> fin_cases r <;> simp [lineCoord, map_add, map_mul]
  have hlift_pt : ∀ F : MvPolynomial (Fin 4) ℂ,
      aeval (ptCoord (Polynomial.X : Polynomial ℂ)) (lift4 F) =
        aeval (ptCoord (Polynomial.X : Polynomial ℂ)) F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simp [lift4]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p r hp => simp [lift4, map_mul, hp]
  -- Step 1: build `F_lines` matching `z.1 ℓ` on every line `ℓ`.
  have hline_hit : ∀ ℓ : Fin 6, ∃ F : MvPolynomial (Fin 4) (Polynomial ℂ),
      F.IsHomogeneous (3 * k) ∧
      evalLine (Polynomial ℂ) ℓ F = z.1 ℓ ∧
      ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine (Polynomial ℂ) ℓ' F = 0 := by
    intro ℓ
    have hmon : ∀ s ∈ (z.1 ℓ).support, ∃ F : MvPolynomial (Fin 4) (Polynomial ℂ),
        F.IsHomogeneous (3 * k) ∧
        evalLine (Polynomial ℂ) ℓ F = monomial s (coeff s (z.1 ℓ)) ∧
        ∀ ℓ' : Fin 6, ℓ' ≠ ℓ → evalLine (Polynomial ℂ) ℓ' F = 0 := by
      intro s hs
      have hsd : s 0 + s 1 = 3 * k := by
        simpa [Fin.sum_univ_two] using sum_eq_of_isHomogeneous (hzl ℓ) (mem_support_iff.mp hs)
      rcases exists_line_isolator hd ℓ (s 1) (by omega) with ⟨G, hGh, hGℓ, hGo⟩
      refine ⟨C (coeff s (z.1 ℓ)) * lift4 G,
        by simpa using (isHomogeneous_C (Fin 4) _).mul (hlift_hom hGh), ?_, ?_⟩
      · rw [map_mul, algHom_C, algebraMap_eq, hlift_line, hGℓ, map_mul, map_pow, map_pow,
          map_X, map_X, show 3 * k - s 1 = s 0 by omega, monomial_eq_C_mul_prod, Fin.prod_univ_two]
      · intro ℓ' hℓ'
        rw [map_mul, hlift_line, hGo ℓ' hℓ', map_zero, mul_zero]
    choose Fm hFm_h hFm_ℓ hFm_o using hmon
    refine ⟨∑ s ∈ (z.1 ℓ).support.attach, Fm s.1 s.2, ?_, ?_, ?_⟩
    · have hsum : ∀ U : Finset {x // x ∈ (z.1 ℓ).support},
          (∑ s ∈ U, Fm s.1 s.2).IsHomogeneous (3 * k) := by
        intro U; induction U using Finset.induction_on with
        | empty => exact isHomogeneous_zero _ _ _
        | @insert a U ha ihU => rw [Finset.sum_insert ha]; exact (hFm_h a.1 a.2).add ihU
      exact hsum _
    · rw [map_sum]; simp_rw [hFm_ℓ]
      rw [Finset.sum_attach (z.1 ℓ).support (fun s => monomial s (coeff s (z.1 ℓ))),
        ← (z.1 ℓ).as_sum]
    · intro ℓ' hℓ'; rw [map_sum]; simp [hFm_o _ _ ℓ' hℓ']
  choose Fl hFl_h hFl_ℓ hFl_o using hline_hit
  let Flines : MvPolynomial (Fin 4) (Polynomial ℂ) := ∑ ℓ : Fin 6, Fl ℓ
  have hFlines_h : Flines.IsHomogeneous (3 * k) := by
    have hsum : ∀ U : Finset (Fin 6), (∑ ℓ ∈ U, Fl ℓ).IsHomogeneous (3 * k) := by
      intro U; induction U using Finset.induction_on with
      | empty => exact isHomogeneous_zero _ _ _
      | @insert a U ha ihU => rw [Finset.sum_insert ha]; exact (hFl_h a).add ihU
    exact hsum Finset.univ
  -- Step 2: adjust point coordinate using `exists_pt_isolator`.
  rcases hzp with ⟨p, hp⟩
  rcases exists_pt_isolator hd with ⟨Gpt, hGpt_h, hGpt_l, hGpt_p⟩
  let q : Polynomial ℂ := p - aeval (ptCoord (Polynomial.X : Polynomial ℂ)) Flines
  let Ftot : MvPolynomial (Fin 4) (Polynomial ℂ) := Flines + C q * lift4 Gpt
  have hFtot_h : Ftot.IsHomogeneous (3 * k) :=
    hFlines_h.add (by simpa using (isHomogeneous_C (Fin 4) q).mul (hlift_hom hGpt_h))
  rcases ver3Map_surj_deg k Ftot hFtot_h with ⟨g, hgh, hgF⟩
  refine ⟨g, hgh, ?_⟩
  rw [phiFamPoly_eq_ver3 g k hgh, hgF]
  ext ℓ
  · simp only [Ftot, Flines, map_add, map_mul, map_sum, hlift_line, hGpt_l ℓ, map_zero, mul_zero,
      add_zero]
    rw [Finset.sum_eq_single ℓ (fun b _ hb => hFl_o b ℓ hb.symm)
      (fun h => absurd (Finset.mem_univ ℓ) h), hFl_ℓ ℓ]
  · have hpt : aeval (ptCoord (Polynomial.X : Polynomial ℂ)) Ftot = p := by
      simp only [Ftot, q, map_add, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        hlift_pt, hGpt_p (Polynomial ℂ) Polynomial.X, mul_one, add_sub_cancel]
    rw [hpt, Polynomial.C_mul_X_pow_eq_monomial, hp]

/-! ### 4. Freeness (hence flatness) over `ℂ[t]`, exact fiber ideals, and `c ≠ 0` isomorphism -/

/-- Index type for a `ℂ[t]`-basis of `phiFam.range`: degree `0` (1), degree `1` (20), and every
degree `k ≥ 2` (6 line monomials of degree `3k` plus 1 point monomial). -/
abbrev BasisIdx : Type :=
  Unit ⊕ Fin 20 ⊕ (Σ k : {k : ℕ // 2 ≤ k}, (Fin 6 × Fin (3 * k.1 + 1)) ⊕ Unit)

noncomputable def basisVec : BasisIdx → TargetFam
  | Sum.inl () => 1
  | Sum.inr (Sum.inl i) => phiFamGen i
  | Sum.inr (Sum.inr ⟨k, Sum.inl (ℓ, j)⟩) =>
      (fun ℓ' => if ℓ' = ℓ then X 0 ^ (3 * k.1 - j.1) * X 1 ^ j.1 else 0, 0)
  | Sum.inr (Sum.inr ⟨k, Sum.inr ()⟩) =>
      (0, Polynomial.monomial k.1 1)

lemma witnessIdeal_flat :
    let _ : Algebra (Polynomial ℂ) (FamRing 20 ⧸ witnessIdeal) :=
      ((Ideal.Quotient.mk witnessIdeal).comp (tEmbed 20).toRingHom).toAlgebra
    Module.Flat (Polynomial ℂ) (FamRing 20 ⧸ witnessIdeal) := by
  classical
  let _ : Algebra (Polynomial ℂ) (FamRing 20 ⧸ witnessIdeal) :=
    ((Ideal.Quotient.mk witnessIdeal).comp (tEmbed 20).toRingHom).toAlgebra
  -- Construct `Polynomial ℂ`-submodule `M = Set.range phiFam ⊆ TargetFam` and prove it is free!
  let M : Submodule (Polynomial ℂ) TargetFam :=
    { carrier := Set.range phiFam
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      smul_mem' := by rintro p _ ⟨a, rfl⟩; exact ⟨tEmbed 20 p * a, phiFam_tEmbed p a⟩ }
  -- `FamRing 20 ⧸ witnessIdeal ≃ₗ[Polynomial ℂ] M`
  let toM : (FamRing 20 ⧸ witnessIdeal) →ₗ[Polynomial ℂ] M :=
    { toFun := Quotient.lift (fun f => (⟨phiFam f, f, rfl⟩ : M)) fun a b hab =>
        Subtype.ext (by
          have : phiFam (a - b) = 0 := Ideal.Quotient.eq.mp (Quotient.sound hab)
          rw [map_sub] at this; exact sub_eq_zero.mp this)
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Subtype.ext (map_add phiFam a b)
      map_smul' := fun p x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Subtype.ext (phiFam_tEmbed p a) }
  have hbij : Function.Bijective toM := by
    refine ⟨fun x y hxy => ?_, fun ⟨_, f, rfl⟩ => ⟨Ideal.Quotient.mk witnessIdeal f, rfl⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.eq]
    change phiFam (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  let eQM : (FamRing 20 ⧸ witnessIdeal) ≃ₗ[Polynomial ℂ] M :=
    LinearEquiv.ofBijective toM hbij
  -- Every `basisVec b` lies in `M`!
  have hbv_mem : ∀ b : BasisIdx, basisVec b ∈ M := by
    rintro (_ | i | ⟨⟨k, hk⟩, ⟨ℓ, j⟩ | _⟩)
    · exact ⟨1, map_one _⟩
    · exact ⟨X (some i), by simp [phiFam, basisVec]⟩
    · have hhom : ∀ ℓ' : Fin 6,
          ((basisVec (Sum.inr (Sum.inr ⟨⟨k, hk⟩, Sum.inl (ℓ, j)⟩))).1 ℓ').IsHomogeneous
            (3 * k) := by
        intro ℓ'; dsimp [basisVec]
        split_ifs
        · convert ((isHomogeneous_X (Polynomial ℂ) (0 : Fin 2)).pow (3 * k - j.1)).mul
            ((isHomogeneous_X (Polynomial ℂ) (1 : Fin 2)).pow j.1) using 1
          have hj := j.2; dsimp only at *; omega
        · exact isHomogeneous_zero _ _ _
      rcases phiFam_surj_deg hk _ hhom ⟨0, by simp [basisVec]⟩ with ⟨g, _, hg⟩
      exact ⟨fromPolyRing g, (phiFam_fromPolyRing g).trans hg⟩
    · rcases phiFam_surj_deg hk (basisVec (Sum.inr (Sum.inr ⟨⟨k, hk⟩, Sum.inr ()⟩)))
        (fun _ => isHomogeneous_zero _ _ _) ⟨1, rfl⟩ with ⟨g, _, hg⟩
      exact ⟨fromPolyRing g, (phiFam_fromPolyRing g).trans hg⟩
  let mVec (b : BasisIdx) : M := ⟨basisVec b, hbv_mem b⟩
  -- Helper: `targetFamComp k (basisVec b)` isolates the degree `k` of `b`.
  have hcomp_smul : ∀ (k : ℕ) (p : Polynomial ℂ) (z : TargetFam),
      targetFamComp k (p • z) = p • targetFamComp k z := by
    intro k p z
    refine Prod.ext (funext fun ℓ => ?_) ?_
    · change homogeneousComponent (3 * k) (p • z.1 ℓ) = p • homogeneousComponent (3 * k) (z.1 ℓ)
      exact map_smul _ p (z.1 ℓ)
    · simp [targetFamComp, Polynomial.smul_monomial]
  -- Linear independence of `mVec` over `Polynomial ℂ`:
  have hli : LinearIndependent (Polynomial ℂ) mVec := by
    refine (@linearIndependent_iff' BasisIdx (Polynomial ℂ) M _ _ _ mVec).mpr ?_
    intro S c hsum b hb
    have hsumV : ∑ x ∈ S, c x • basisVec x = 0 := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hsum
    have hcomp_sum : ∀ (k : ℕ) (U : Finset BasisIdx),
        targetFamComp k (∑ x ∈ U, c x • basisVec x) =
          ∑ x ∈ U, c x • targetFamComp k (basisVec x) := by
      intro k U
      induction U using Finset.induction_on with
      | empty => ext ℓ <;> simp [targetFamComp]
      | @insert a U ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hcomp_smul, ← ih]
        ext ℓ <;> simp [targetFamComp, map_add]
    have hsumK : ∀ k : ℕ, ∑ x ∈ S, c x • targetFamComp k (basisVec x) = 0 := by
      intro k
      rw [← hcomp_sum k S, hsumV]
      ext ℓ <;> simp [targetFamComp]
    have hbv_comp : ∀ (k : ℕ) (x : BasisIdx),
        (match x with
         | Sum.inl () => 0
         | Sum.inr (Sum.inl _) => 1
         | Sum.inr (Sum.inr ⟨k', _⟩) => k'.1) ≠ k →
        targetFamComp k (basisVec x) = 0 := by
      intro k x hne
      rcases x with _ | i | ⟨⟨k', hk'⟩, s⟩
      · dsimp only [basisVec]
        have h0 := (isHomogeneous_one (Fin 2) (Polynomial ℂ))
        refine Prod.ext (funext fun ℓ =>
          homComp_eq_zero_of_ne h0 (by dsimp at hne; intro h; omega)) ?_
        dsimp only [targetFamComp]
        simp [Polynomial.coeff_one, Ne.symm hne]
      · dsimp only [basisVec]
        have hhl : ∀ ℓ : Fin 6, ((phiFamGen i).1 ℓ).IsHomogeneous 3 := fun ℓ => by
          simpa [phiFamGen, evalLine, cubPoly] using
            evalLine_isHomogeneous (A := Polynomial ℂ) ℓ
              (cubPoly_isHomogeneous (Polynomial ℂ) i)
        refine Prod.ext (funext fun ℓ =>
          homComp_eq_zero_of_ne (hhl ℓ) (by dsimp at hne; intro h; omega)) ?_
        dsimp at hne
        simp only [targetFamComp, phiFamGen,
          Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial, if_neg hne, map_zero,
          Prod.snd_zero]
      · have hkk : k' ≠ k := fun he => hne (by dsimp only; exact he)
        rcases s with ⟨ℓ, j⟩ | _
        · refine Prod.ext (funext fun ℓ' => ?_) ?_
          · dsimp only [targetFamComp, basisVec]
            split_ifs
            · refine homComp_eq_zero_of_ne ?_
                (fun h => hkk (Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h))
              convert ((isHomogeneous_X (Polynomial ℂ) (0 : Fin 2)).pow (3 * k' - j.1)).mul
                ((isHomogeneous_X (Polynomial ℂ) (1 : Fin 2)).pow j.1) using 1
              have hj := j.2; dsimp only at *; omega
            · simp
          · simp [targetFamComp, basisVec]
        · refine Prod.ext (funext fun ℓ' => ?_) ?_ <;>
            simp [targetFamComp, basisVec, Polynomial.coeff_monomial, hne]
    rcases b with _ | i | ⟨⟨k, hk⟩, ⟨ℓ, j⟩ | _⟩
    · have h0 := hsumK 0
      rw [Finset.sum_eq_single (Sum.inl ()) (fun x _ hx => by
          rcases x with _ | j | ⟨⟨k', hk'⟩, s'⟩
          · exact absurd rfl hx
          · rw [hbv_comp 0 (Sum.inr (Sum.inl j)) (by dsimp; omega), smul_zero]
          · rw [hbv_comp 0 (Sum.inr (Sum.inr ⟨⟨k', hk'⟩, s'⟩)) (by dsimp; omega), smul_zero])
        (fun h => absurd hb h)] at h0
      have := congrArg (fun z : TargetFam => z.2.coeff 0) h0
      simpa [targetFamComp, basisVec, Polynomial.coeff_one, Polynomial.smul_monomial] using this
    · have h1 := hsumK 1
      let G : MvPolynomial (Fin 4) (Polynomial ℂ) :=
        ∑ j : Fin 20, C (if Sum.inr (Sum.inl j) ∈ S then c (Sum.inr (Sum.inl j)) else 0) *
          cubPoly (Polynomial ℂ) j
      have hGh : G.IsHomogeneous 3 := by
        have hsumG : ∀ U : Finset (Fin 20),
            (∑ j ∈ U, C (if Sum.inr (Sum.inl j) ∈ S then c (Sum.inr (Sum.inl j)) else 0) *
              cubPoly (Polynomial ℂ) j).IsHomogeneous 3 := by
          intro U; induction U using Finset.induction_on with
          | empty => exact isHomogeneous_zero _ _ _
          | @insert j U hj ih =>
            rw [Finset.sum_insert hj]
            have hcj : (cubPoly (Polynomial ℂ) j).IsHomogeneous 3 :=
              cubPoly_isHomogeneous (Polynomial ℂ) j
            have hterm : (C (if Sum.inr (Sum.inl j) ∈ S then c (Sum.inr (Sum.inl j)) else 0) *
                cubPoly (Polynomial ℂ) j).IsHomogeneous 3 := by
              simpa using (isHomogeneous_C (Fin 4)
                (if Sum.inr (Sum.inl j) ∈ S then c (Sum.inr (Sum.inl j)) else 0)).mul hcj
            exact hterm.add ih
        exact hsumG Finset.univ
      have hGvan : ∀ ℓ : Fin 6, evalLine (Polynomial ℂ) ℓ G = 0 := by
        intro ℓ
        have h1ℓ := congrFun (congrArg Prod.fst h1) ℓ
        simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply] at h1ℓ
        rw [← h1ℓ]
        simp only [G, map_sum, map_mul, algHom_C, algebraMap_eq]
        -- Keep only `Sum.inr (Sum.inl j)` terms in `S`.
        have hterm : ∀ j : Fin 20,
            (targetFamComp 1 (basisVec (Sum.inr (Sum.inl j)))).1 ℓ =
              evalLine (Polynomial ℂ) ℓ (cubPoly (Polynomial ℂ) j) := by
          intro j
          have hcj : (cubPoly (Polynomial ℂ) j).IsHomogeneous 3 :=
            cubPoly_isHomogeneous (Polynomial ℂ) j
          have heq : (phiFamGen j).1 ℓ = evalLine (Polynomial ℂ) ℓ (cubPoly (Polynomial ℂ) j) := by
            simp [phiFamGen, evalLine, cubPoly, map_prod, map_pow]
          change homogeneousComponent 3 ((phiFamGen j).1 ℓ) = _
          rw [heq]; exact homComp_eq_self (evalLine_isHomogeneous ℓ hcj)
        symm
        trans ∑ x ∈ S.filter (fun x => ∃ j : Fin 20, x = Sum.inr (Sum.inl j)),
            (c x • targetFamComp 1 (basisVec x)).1 ℓ
        · symm; refine Finset.sum_subset (Finset.filter_subset _ S) fun x hx hnx => ?_
          rw [Finset.mem_filter] at hnx
          have hnot : ¬ ∃ j : Fin 20, x = Sum.inr (Sum.inl j) := fun h => hnx ⟨hx, h⟩
          rcases x with _ | j | ⟨⟨k', hk'⟩, s'⟩
          · rw [hbv_comp 1 (Sum.inl ()) (by dsimp; omega), smul_zero]; rfl
          · exact absurd ⟨j, rfl⟩ hnot
          · rw [hbv_comp 1 (Sum.inr (Sum.inr ⟨⟨k', hk'⟩, s'⟩)) (by dsimp; omega), smul_zero]; rfl
        · symm
          have hif : ∀ j : Fin 20,
              C (if Sum.inr (Sum.inl j) ∈ S then c (Sum.inr (Sum.inl j)) else 0) *
                evalLine (Polynomial ℂ) ℓ (cubPoly (Polynomial ℂ) j) =
              if Sum.inr (Sum.inl j) ∈ S then
                C (c (Sum.inr (Sum.inl j))) * evalLine (Polynomial ℂ) ℓ (cubPoly (Polynomial ℂ) j)
              else 0 := fun j => by split_ifs <;> simp
          simp_rw [hif, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => (Sum.inr (Sum.inl j) : BasisIdx))
            (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j, rfl⟩)
            (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))
            (fun x hx => by
              rcases (Finset.mem_filter.mp hx).2 with ⟨j, rfl⟩
              exact ⟨j, Finset.mem_filter.mpr
                ⟨Finset.mem_univ j, (Finset.mem_filter.mp hx).1⟩, rfl⟩)
            (fun j _ => by rw [← hterm j]; exact (smul_eq_C_mul _ _).symm)
      have hG0 := cubic_eq_zero_of_vanish_lines G hGh hGvan
      have hci := congrArg (coeff (Finsupp.equivFunOnFinite.symm (cubTuple i))) hG0
      simp only [G, coeff_sum, coeff_C_mul, coeff_zero, cubPoly] at hci
      have hprod_mon : ∀ j : Fin 20,
          (∏ r : Fin 4, (X r : MvPolynomial (Fin 4) (Polynomial ℂ)) ^ cubTuple j r) =
            monomial (Finsupp.equivFunOnFinite.symm (cubTuple j)) 1 := fun j => by
        rw [monomial_eq_C_mul_prod, map_one, one_mul]; simp
      rw [Finset.sum_eq_single i (fun j _ hji => by
          have hne_s : Finsupp.equivFunOnFinite.symm (cubTuple j) ≠
              Finsupp.equivFunOnFinite.symm (cubTuple i) :=
            fun he => hji (cubTuple_injective
              (funext fun r => by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f r) he))
          rw [hprod_mon j, coeff_monomial, if_neg hne_s, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)] at hci
      simpa [hprod_mon i, hb] using hci
    · have hk_eq := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![3 * k - j.1, j.1]))
        (congrFun (congrArg Prod.fst (hsumK k)) ℓ)
      simp only [Prod.fst_sum, Finset.sum_apply, coeff_sum, Prod.fst_zero, Pi.zero_apply,
        coeff_zero] at hk_eq
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ⟨⟨k, hk⟩, Sum.inl (ℓ, j)⟩))] at hk_eq
      · have hhl : ((X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ (3 * k - j.1) *
            X 1 ^ j.1).IsHomogeneous (3 * k) := by
          convert ((isHomogeneous_X (Polynomial ℂ) (0 : Fin 2)).pow (3 * k - j.1)).mul
            ((isHomogeneous_X (Polynomial ℂ) (1 : Fin 2)).pow j.1) using 1
          have hj := j.2; dsimp only at hj ⊢; omega
        rw [Prod.smul_fst, Pi.smul_apply, smul_eq_C_mul] at hk_eq
        dsimp only [targetFamComp, basisVec] at hk_eq
        rw [if_pos rfl, homComp_eq_self hhl,
          coeff_C_mul, coeff_uv, if_pos ⟨rfl, rfl⟩, mul_one] at hk_eq
        exact hk_eq
      · intro x _ hne
        rcases x with _ | i' | ⟨⟨k', hk'⟩, ⟨ℓ', j'⟩ | _⟩
        · rw [hbv_comp k (Sum.inl ()) (by dsimp; omega), smul_zero]; rfl
        · rw [hbv_comp k (Sum.inr (Sum.inl i')) (by dsimp; omega), smul_zero]; rfl
        · by_cases hkk : k' = k
          · subst hkk
            have hhl : ((X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ (3 * k' - j'.1) *
                X 1 ^ j'.1).IsHomogeneous (3 * k') := by
              convert ((isHomogeneous_X (Polynomial ℂ) (0 : Fin 2)).pow (3 * k' - j'.1)).mul
                ((isHomogeneous_X (Polynomial ℂ) (1 : Fin 2)).pow j'.1) using 1
              have hj' := j'.2; dsimp only at hj' ⊢; omega
            rw [Prod.smul_fst, Pi.smul_apply, smul_eq_C_mul]
            dsimp only [targetFamComp, basisVec]
            by_cases hℓℓ : ℓ = ℓ'
            · subst hℓℓ
              have hjj : j'.1 ≠ j.1 := fun he => hne (by congr; exact Fin.ext he)
              rw [if_pos rfl, homComp_eq_self hhl, coeff_C_mul, coeff_uv,
                if_neg (fun h => hjj h.2), mul_zero]
            · rw [if_neg hℓℓ, map_zero, mul_zero, coeff_zero]
          · rw [hbv_comp k (Sum.inr (Sum.inr ⟨⟨k', hk'⟩, Sum.inl (ℓ', j')⟩))
              (by dsimp; exact hkk), smul_zero]; rfl
        · simp [targetFamComp, basisVec]
      · intro h; exact absurd hb h
    · have hk_eq := congrArg (fun z : TargetFam => z.2.coeff k) (hsumK k)
      simp only [Prod.snd_sum, Polynomial.finsetSum_coeff, Prod.snd_zero,
        Polynomial.coeff_zero] at hk_eq
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ⟨⟨k, hk⟩, Sum.inr ()⟩))] at hk_eq
      · simpa [targetFamComp, basisVec, Polynomial.smul_monomial] using hk_eq
      · intro x _ hne
        rcases x with _ | i' | ⟨⟨k', hk'⟩, ⟨ℓ', j'⟩ | _⟩
        · rw [hbv_comp k (Sum.inl ()) (by dsimp; omega), smul_zero]; rfl
        · rw [hbv_comp k (Sum.inr (Sum.inl i')) (by dsimp; omega), smul_zero]; rfl
        · simp [targetFamComp, basisVec]
        · have hkk : k' ≠ k := fun he => hne (by subst he; rfl)
          rw [hbv_comp k (Sum.inr (Sum.inr ⟨⟨k', hk'⟩, Sum.inr ()⟩))
            (by dsimp; exact hkk), smul_zero]; rfl
      · intro h; exact absurd hb h
  -- Spanning of `mVec` over `Polynomial ℂ`:
  have hspan : ⊤ ≤ Submodule.span (Polynomial ℂ) (Set.range mVec) := by
    rintro ⟨_, f, rfl⟩ _
    have hmem_of : ∀ z : TargetFam,
        (∃ z' ∈ Submodule.span (Polynomial ℂ) (Set.range mVec), (z' : TargetFam) = z) →
        ∀ (h : z ∈ M), (⟨z, h⟩ : M) ∈ Submodule.span (Polynomial ℂ) (Set.range mVec) := by
      rintro z ⟨⟨z', hz'⟩, hsp, rfl⟩ _; exact hsp
    set g := toPolyRing f
    have hfg : phiFam f = phiFamPoly g := by
      rw [← fromPolyRing_toPolyRing f, phiFam_fromPolyRing]
    suffices ∀ k : ℕ, ∃ z' ∈ Submodule.span (Polynomial ℂ) (Set.range mVec),
        (z' : TargetFam) = phiFamPoly (homogeneousComponent k g) by
      apply hmem_of (phiFam f)
      rw [hfg, ← sum_homogeneousComponent g, map_sum]
      choose z' hz' heq using this
      refine ⟨∑ k ∈ Finset.range (g.totalDegree + 1), z' k,
        sum_mem fun k _ => hz' k, ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun k _ => heq k
    intro k
    set gk := homogeneousComponent k g
    have hgk : gk.IsHomogeneous k := homogeneousComponent_isHomogeneous k g
    rcases k with _ | _ | k2
    · -- `k = 0`: `gk = C p`
      have hgk_eq : gk = C (coeff 0 gk) := by
        refine MvPolynomial.ext _ _ fun s => ?_; rw [coeff_C]
        by_cases hs : s = 0
        · subst hs; simp
        · rw [if_neg (Ne.symm hs)]
          by_contra hc
          have := sum_eq_of_isHomogeneous hgk hc
          apply hs; ext i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans this.le)
      refine ⟨coeff 0 gk • mVec (Sum.inl ()),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inl ()))), ?_⟩
      change coeff 0 gk • (1 : TargetFam) = phiFamPoly gk
      conv_rhs => rw [hgk_eq]
      rw [algHom_C, Algebra.smul_def, mul_one]
    · -- `k = 1`: `gk = ∑ i, C (coeff (single i 1) gk) * X i`
      have hgk_eq : gk = ∑ i : Fin 20, C (coeff (Finsupp.single i 1) gk) * X i := by
        refine MvPolynomial.ext _ _ fun s => ?_
        simp only [coeff_sum, coeff_C_mul, coeff_X]
        by_cases hs1 : ∃ i : Fin 20, s = Finsupp.single i 1
        · rcases hs1 with ⟨i, rfl⟩
          rw [Finset.sum_eq_single i (fun j _ hji => by
              rw [if_neg (fun h => hji (Finsupp.single_left_injective one_ne_zero h)), mul_zero])
            (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, mul_one]
        · rw [Finset.sum_eq_zero fun i _ => by
            rw [if_neg (fun h => hs1 ⟨i, h.symm⟩), mul_zero]]
          by_contra hc
          have hdeg := sum_eq_of_isHomogeneous hgk hc
          obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, s i ≠ 0 := by
            by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hdeg; omega
          apply hs1; refine ⟨i, ?_⟩
          have hsi : s i = 1 := by
            have := Finset.single_le_sum (f :=
              fun l : Fin 20 => s l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have := Nat.pos_of_ne_zero hi; omega
          ext j
          by_cases hji : j = i
          · subst hji; simp [hsi]
          · rw [Finsupp.single_eq_of_ne hji]
            by_contra hsj
            have hle := Finset.sum_le_sum_of_subset (f := fun x => s x)
              (show ({j, i} : Finset (Fin 20)) ⊆ Finset.univ from Finset.subset_univ _)
            rw [Finset.sum_pair hji] at hle; have := Nat.pos_of_ne_zero hsj; omega
      refine ⟨∑ i : Fin 20, coeff (Finsupp.single i 1) gk • mVec (Sum.inr (Sum.inl i)),
        sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self
          (Sum.inr (Sum.inl i)))), ?_⟩
      conv_rhs => rw [hgk_eq, map_sum]
      change ∑ i : Fin 20, coeff (Finsupp.single i 1) gk • phiFamGen i = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, algHom_C, ← Algebra.smul_def]; simp [phiFamPoly]
    · -- `k = k2 + 2 ≥ 2`: expand directly in line monomials and point monomial!
      let kk : {m : ℕ // 2 ≤ m} := ⟨k2 + 2, by omega⟩
      rcases phiFamPoly_homogeneous kk.1 gk hgk with ⟨hzl, p, hzp⟩
      let el :=
        (∑ ℓ : Fin 6, ∑ j : Fin (3 * kk.1 + 1),
          coeff (Finsupp.equivFunOnFinite.symm ![3 * kk.1 - j.1, j.1]) ((phiFamPoly gk).1 ℓ) •
            mVec (Sum.inr (Sum.inr ⟨kk, Sum.inl (ℓ, j)⟩))) +
        p • mVec (Sum.inr (Sum.inr ⟨kk, Sum.inr ()⟩))
      have hel : el ∈ Submodule.span (Polynomial ℂ) (Set.range mVec) :=
        add_mem (sum_mem fun ℓ _ => sum_mem fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inr (Sum.inr ⟨kk,
            Sum.inl (ℓ, j)⟩) : BasisIdx))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inr (Sum.inr ⟨kk,
            Sum.inr ()⟩) : BasisIdx))))
      refine ⟨el, hel, ?_⟩
      refine Prod.ext (funext fun ℓ => ?_) (Polynomial.ext fun ℓ => ?_)
      · have hel1 : el.1.1 ℓ = (∑ ℓ' : Fin 6, ∑ j : Fin (3 * kk.1 + 1),
            C (coeff (Finsupp.equivFunOnFinite.symm ![3 * kk.1 - j.1, j.1])
              ((phiFamPoly gk).1 ℓ')) *
              (if ℓ = ℓ' then X 0 ^ (3 * kk.1 - j.1) * X 1 ^ j.1 else 0)) + 0 := by
          simp only [el, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
            Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ' _ =>
            Finset.sum_congr rfl fun j _ => ?_) (by
              rw [Prod.smul_fst, Pi.smul_apply]; dsimp only [mVec, basisVec]; exact smul_zero _)
          dsimp only [mVec, basisVec]
          exact smul_eq_C_mul _ _
        rw [hel1, add_zero, Finset.sum_eq_single ℓ (fun ℓ' _ hne =>
            Finset.sum_eq_zero fun _ _ => by rw [if_neg hne.symm, mul_zero])
          (fun h => absurd (Finset.mem_univ ℓ) h)]
        refine MvPolynomial.ext _ _ fun s => ?_; rw [coeff_sum]
        by_cases hsd : s 0 + s 1 = 3 * kk.1
        · let js : Fin (3 * kk.1 + 1) := ⟨s 1, by omega⟩
          have hs_eq : s = Finsupp.equivFunOnFinite.symm ![3 * kk.1 - js.1, js.1] := by
            ext r; fin_cases r <;> (simp [js]; try omega)
          rw [hs_eq, Finset.sum_eq_single js (fun j _ hne => by
              rw [if_pos rfl, coeff_C_mul, coeff_uv, if_neg (fun h => hne (Fin.ext h.2)),
                mul_zero])
            (fun h => absurd (Finset.mem_univ js) h),
            if_pos rfl, coeff_C_mul, coeff_uv, if_pos ⟨rfl, rfl⟩, mul_one]
        · rw [Finset.sum_eq_zero fun j _ => by
            rw [if_pos rfl, coeff_C_mul]
            have : (X 0 : MvPolynomial (Fin 2) (Polynomial ℂ)) ^ (3 * kk.1 - j.1) * X 1 ^ j.1 =
                monomial (Finsupp.equivFunOnFinite.symm ![3 * kk.1 - j.1, j.1]) 1 := by
              rw [monomial_eq_C_mul_prod, map_one, one_mul, Fin.prod_univ_two]; simp
            rw [this, coeff_monomial, if_neg (by rintro rfl; have := j.2; simp at hsd; omega),
              mul_zero]]
          symm; by_contra hc
          have := sum_eq_of_isHomogeneous (hzl ℓ) (hc : coeff s ((phiFamPoly gk).1 ℓ) ≠ 0)
          rw [Fin.sum_univ_two] at this; exact hsd this
      · have hel2 : el.1.2 = Polynomial.monomial kk.1 p := by
          simp only [el, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
            Prod.snd_add, Prod.snd_sum]
          have h0' : (∑ x : Fin 6, ∑ x_1 : Fin (3 * kk.1 + 1),
              (coeff (Finsupp.equivFunOnFinite.symm ![3 * kk.1 - x_1.1, x_1.1])
                ((phiFamPoly gk).1 x) •
                basisVec (Sum.inr (Sum.inr ⟨kk, Sum.inl (x, x_1)⟩))).2) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              dsimp only [basisVec]; exact smul_zero _
          dsimp only [mVec]
          rw [h0', zero_add]
          dsimp only [basisVec]
          rw [Prod.smul_snd, Polynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hel2, hzp]
  let B : Module.Basis BasisIdx (Polynomial ℂ) M := Module.Basis.mk hli hspan
  let _ : Module.Free (Polynomial ℂ) M := Module.Free.of_basis B
  let _ : Module.Free (Polynomial ℂ) (FamRing 20 ⧸ witnessIdeal) :=
    Module.Free.of_equiv eQM.symm
  exact Module.Flat.of_free

/-- Exact fiber ideal identification: `I(c) = ker Φ_c` for EVERY `c ∈ ℂ` (including `c = 0`). -/
lemma fiberIdeal_witnessIdeal (c : ℂ) :
    fiberIdeal witnessIdeal c = RingHom.ker (phiFib c).toRingHom := by
  classical
  apply le_antisymm
  · rw [fiberIdeal, Ideal.map_le_iff_le_comap]
    intro f hf
    change phiFib c (evalT c f) = 0
    rw [← specTarget_phiFam]
    have hf0 : phiFam f = 0 := hf
    rw [hf0, map_zero]
  · intro g hg
    change phiFib c g = 0 at hg
    rw [← sum_homogeneousComponent g]
    refine sum_mem fun k _ => ?_
    set gk := homogeneousComponent k g
    have hgk : gk.IsHomogeneous k := homogeneousComponent_isHomogeneous k g
    have hgk0 : phiFib c gk = 0 := by
      -- Extract degree-`k` component of `phiFib c g = 0`!
      have hsum0 : ∑ d ∈ Finset.range (g.totalDegree + 1), phiFib c (homogeneousComponent d g) =
          0 := by rw [← map_sum, sum_homogeneousComponent]; exact hg
      ext ℓ
      · have h1 := congrArg (homogeneousComponent (3 * k))
          (congrFun (congrArg Prod.fst hsum0) ℓ)
        simp only [Prod.fst_sum, Finset.sum_apply, map_sum, Prod.fst_zero, Pi.zero_apply,
          map_zero] at h1
        rw [Finset.sum_eq_single k] at h1
        · have hhl : ((phiFib c gk).1 ℓ).IsHomogeneous (3 * k) := by
            rw [phiFib_eq_ver3 c gk k hgk]
            refine evalLine_isHomogeneous ℓ ?_
            -- `ver3Map ℂ gk` is homogeneous of degree `3 * k`
            rw [gk.as_sum, map_sum]
            have hm : ∀ s ∈ gk.support,
                (ver3Map ℂ (monomial s (coeff s gk))).IsHomogeneous (3 * k) := by
              intro s hs
              have hsd := sum_eq_of_isHomogeneous hgk (mem_support_iff.mp hs)
              rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
              have hpr : ∀ U : Finset (Fin 20),
                  (∏ i ∈ U, cubPoly ℂ i ^ s i).IsHomogeneous (∑ i ∈ U, 3 * s i) := by
                intro U; induction U using Finset.induction_on with
                | empty => simpa using isHomogeneous_one (Fin 4) ℂ
                | @insert i U hi ih =>
                  rw [Finset.prod_insert hi, Finset.sum_insert hi]
                  exact ((cubPoly_isHomogeneous ℂ i).pow (s i)).mul ih
              have : ∑ i : Fin 20, 3 * s i = 3 * k := by rw [← Finset.mul_sum, hsd]
              rw [← this]
              simpa [ver3Map] using (isHomogeneous_C (Fin 4) (coeff s gk)).mul (hpr Finset.univ)
            have hs' : ∀ U : Finset (Fin 20 →₀ ℕ), U ⊆ gk.support →
                (∑ s ∈ U, ver3Map ℂ (monomial s (coeff s gk))).IsHomogeneous (3 * k) := by
              intro U hU; induction U using Finset.induction_on with
              | empty => exact isHomogeneous_zero _ _ _
              | @insert s U hs ih =>
                rw [Finset.sum_insert hs]
                exact (hm s (hU (Finset.mem_insert_self s U))).add
                  (ih (Finset.Subset.trans (Finset.subset_insert s U) hU))
            exact hs' gk.support (Finset.Subset.refl _)
          rw [homComp_eq_self hhl] at h1; exact congrArg (coeff _) h1
        · intro d _ hdk
          rw [phiFib_eq_ver3 c _ d (homogeneousComponent_isHomogeneous d g)]
          have hne3 : 3 * d ≠ 3 * k := by omega
          refine homComp_eq_zero_of_ne (evalLine_isHomogeneous ℓ ?_) hne3
          set gd := homogeneousComponent d g
          rw [gd.as_sum, map_sum]
          have hs' : ∀ U : Finset (Fin 20 →₀ ℕ), U ⊆ gd.support →
              (∑ s ∈ U, ver3Map ℂ (monomial s (coeff s gd))).IsHomogeneous (3 * d) := by
            intro U hU; induction U using Finset.induction_on with
            | empty => exact isHomogeneous_zero _ _ _
            | @insert s U hs ih =>
              rw [Finset.sum_insert hs]
              refine IsHomogeneous.add ?_ (ih (Finset.Subset.trans (Finset.subset_insert s U) hU))
              have hsd := sum_eq_of_isHomogeneous (homogeneousComponent_isHomogeneous d g)
                (mem_support_iff.mp (hU (Finset.mem_insert_self s U)))
              rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
              have hpr : ∀ W : Finset (Fin 20),
                  (∏ i ∈ W, cubPoly ℂ i ^ s i).IsHomogeneous (∑ i ∈ W, 3 * s i) := by
                intro W; induction W using Finset.induction_on with
                | empty => simpa using isHomogeneous_one (Fin 4) ℂ
                | @insert i W hi ihW =>
                  rw [Finset.prod_insert hi, Finset.sum_insert hi]
                  exact ((cubPoly_isHomogeneous ℂ i).pow (s i)).mul ihW
              have : ∑ i : Fin 20, 3 * s i = 3 * d := by rw [← Finset.mul_sum, hsd]
              rw [← this]
              simpa [ver3Map] using (isHomogeneous_C (Fin 4) (coeff s gd)).mul (hpr Finset.univ)
          exact hs' gd.support (Finset.Subset.refl _)
        · intro hnot
          have hgkz : (homogeneousComponent k) g = 0 := homogeneousComponent_eq_zero k g
            (by rw [Finset.mem_range, not_lt] at hnot; omega)
          simp [hgkz]
      · have h2 := congrArg (fun z : TargetFib => z.2.coeff ℓ) hsum0
        simp only [Prod.snd_sum, Polynomial.finsetSum_coeff, Prod.snd_zero,
          Polynomial.coeff_zero] at h2
        rw [phiFib_eq_ver3 c gk k hgk, Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.coeff_monomial]
        by_cases hkℓ : k = ℓ
        · subst hkℓ; rw [if_pos rfl]
          rw [Finset.sum_eq_single k (fun d _ hdk => by
              rw [phiFib_eq_ver3 c _ d (homogeneousComponent_isHomogeneous d g),
                Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, if_neg hdk])
            (fun hnot => by
              have hgkz : (homogeneousComponent k) g = 0 := homogeneousComponent_eq_zero k g
                (by rw [Finset.mem_range, not_lt] at hnot; omega)
              simp [hgkz])] at h2
          have h2' : ((phiFib c) gk).2.coeff k = 0 := h2
          rw [phiFib_eq_ver3 c gk k hgk, Polynomial.C_mul_X_pow_eq_monomial,
            Polynomial.coeff_monomial, if_pos rfl] at h2'
          exact h2'
        · exact if_neg hkℓ
    rcases k with _ | _ | k2
    · -- `k = 0`: `gk = 0`
      have hgk_eq : gk = C (coeff 0 gk) := by
        refine MvPolynomial.ext _ _ fun s => ?_; rw [coeff_C]
        by_cases hs : s = 0
        · subst hs; simp
        · rw [if_neg (Ne.symm hs)]; by_contra hc
          have := sum_eq_of_isHomogeneous hgk hc
          apply hs; ext i
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans this.le)
      have hc0 : coeff 0 gk = 0 := by
        have := congrArg (fun z : TargetFib => z.2.coeff 0) hgk0
        have h0c : phiFib c (C (coeff 0 gk)) = (fun _ => C (coeff 0 gk),
          Polynomial.C (coeff 0 gk)) := by
          rw [← algebraMap_eq, AlgHom.commutes]; rfl
        rw [hgk_eq, h0c, Polynomial.coeff_C_zero] at this; exact this
      rw [hgk_eq, hc0, map_zero]; exact Submodule.zero_mem _
    · -- `k = 1`: `gk = 0` by `cubic_eq_zero_of_vanish_lines`!
      have hver : (ver3Map ℂ gk).IsHomogeneous 3 := by
        rw [gk.as_sum, map_sum]
        have hs' : ∀ U : Finset (Fin 20 →₀ ℕ), U ⊆ gk.support →
            (∑ s ∈ U, ver3Map ℂ (monomial s (coeff s gk))).IsHomogeneous 3 := by
          intro U hU; induction U using Finset.induction_on with
          | empty => exact isHomogeneous_zero _ _ _
          | @insert s U hs ih =>
            rw [Finset.sum_insert hs]
            refine IsHomogeneous.add ?_ (ih (Finset.Subset.trans (Finset.subset_insert s U) hU))
            have hsd := sum_eq_of_isHomogeneous hgk
              (mem_support_iff.mp (hU (Finset.mem_insert_self s U)))
            obtain ⟨i, rfl⟩ : ∃ i : Fin 20, s = Finsupp.single i 1 := by
              obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, s i ≠ 0 := by
                by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsd; omega
              refine ⟨i, ?_⟩
              have hsi : s i = 1 := by
                have := Finset.single_le_sum (f :=
                  fun l : Fin 20 => s l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                have := Nat.pos_of_ne_zero hi; omega
              ext j; by_cases hji : j = i
              · subst hji; simp [hsi]
              · rw [Finsupp.single_eq_of_ne hji]; by_contra hsj
                have hle := Finset.sum_le_sum_of_subset (f := fun x => s x)
                  (show ({j, i} : Finset (Fin 20)) ⊆ Finset.univ from Finset.subset_univ _)
                rw [Finset.sum_pair hji] at hle; have := Nat.pos_of_ne_zero hsj; omega
            have hci : (cubPoly ℂ i).IsHomogeneous 3 := cubPoly_isHomogeneous ℂ i
            have : ver3Map ℂ (monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) gk)) =
                C (coeff (Finsupp.single i 1) gk) * cubPoly ℂ i := by
              rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
                Finset.prod_eq_single i (fun j _ hji => by
                  rw [Finsupp.single_eq_of_ne hji, pow_zero, map_one])
                (fun h => absurd (Finset.mem_univ i) h)]
              simp [ver3Map]
            rw [this]; simpa using (isHomogeneous_C (Fin 4) _).mul hci
        exact hs' gk.support (Finset.Subset.refl _)
      have hvan : ∀ ℓ : Fin 6, evalLine ℂ ℓ (ver3Map ℂ gk) = 0 := fun ℓ => by
        have := congrFun (congrArg Prod.fst hgk0) ℓ
        rwa [phiFib_eq_ver3 c gk 1 hgk] at this
      have hv0 := cubic_eq_zero_of_vanish_lines (ver3Map ℂ gk) hver hvan
      have hgk_zero : gk = 0 := by
        ext s
        by_cases hs1 : ∃ i : Fin 20, s = Finsupp.single i 1
        · rcases hs1 with ⟨i, rfl⟩
          have hc := congrArg (coeff (Finsupp.equivFunOnFinite.symm (cubTuple i))) hv0
          rw [coeff_zero] at hc
          rw [coeff_zero, ← hc]
          conv_rhs => rw [gk.as_sum, map_sum, coeff_sum]
          by_cases hmem : Finsupp.single i 1 ∈ gk.support
          · rw [Finset.sum_eq_single (Finsupp.single i 1)]
            · have : ver3Map ℂ (monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) gk)) =
                  monomial (Finsupp.equivFunOnFinite.symm (cubTuple i))
                    (coeff (Finsupp.single i 1) gk) := by
                rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
                  Finset.prod_eq_single i (fun j _ hji => by
                    rw [Finsupp.single_eq_of_ne hji, pow_zero, map_one])
                  (fun h => absurd (Finset.mem_univ i) h)]
                simp [ver3Map, cubPoly, monomial_eq_C_mul_prod]
              simp [this]
            · intro s' hs' hne
              have hsd := sum_eq_of_isHomogeneous hgk (mem_support_iff.mp hs')
              obtain ⟨j, rfl⟩ : ∃ j : Fin 20, s' = Finsupp.single j 1 := by
                obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, s' j ≠ 0 := by
                  by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsd; omega
                refine ⟨j, ?_⟩
                have hsj : s' j = 1 := by
                  have := Finset.single_le_sum (f :=
                    fun l : Fin 20 => s' l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  have := Nat.pos_of_ne_zero hj; omega
                ext m; by_cases hmj : m = j
                · subst hmj; simp [hsj]
                · rw [Finsupp.single_eq_of_ne hmj]; by_contra hsm
                  have hle := Finset.sum_le_sum_of_subset (f := fun x => s' x)
                    (show ({m, j} : Finset (Fin 20)) ⊆ Finset.univ from Finset.subset_univ _)
                  rw [Finset.sum_pair hmj] at hle; have := Nat.pos_of_ne_zero hsm; omega
              have hji : j ≠ i := fun he => hne (he ▸ rfl)
              have : ver3Map ℂ (monomial (Finsupp.single j 1) (coeff (Finsupp.single j 1) gk)) =
                  monomial (Finsupp.equivFunOnFinite.symm (cubTuple j))
                    (coeff (Finsupp.single j 1) gk) := by
                rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
                  Finset.prod_eq_single j (fun m _ hmj => by
                    rw [Finsupp.single_eq_of_ne hmj, pow_zero, map_one])
                  (fun h => absurd (Finset.mem_univ j) h)]
                simp [ver3Map, cubPoly, monomial_eq_C_mul_prod]
              rw [this, coeff_monomial, if_neg (fun he => hji (cubTuple_injective
                (funext fun r => by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f r) he)))]
            · intro h; exact absurd hmem h
          · rw [notMem_support_iff.mp hmem]
            refine Eq.symm (Finset.sum_eq_zero fun s' hs' => ?_)
            have hne : s' ≠ Finsupp.single i 1 :=
              fun he : s' = Finsupp.single i 1 => hmem (he ▸ hs')
            have hsd := sum_eq_of_isHomogeneous hgk (mem_support_iff.mp hs')
            obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, s' j ≠ 0 := by
              by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsd; omega
            have hsj1 : s' = Finsupp.single j 1 := by
              have hsj : s' j = 1 := by
                have := Finset.single_le_sum (f := fun l : Fin 20 => s' l)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                have := Nat.pos_of_ne_zero hj; omega
              ext m; by_cases hmj : m = j
              · subst hmj; simp [hsj]
              · rw [Finsupp.single_eq_of_ne hmj]; by_contra hsm
                have hle := Finset.sum_le_sum_of_subset (f := fun x => s' x)
                  (show ({m, j} : Finset (Fin 20)) ⊆ Finset.univ from Finset.subset_univ _)
                rw [Finset.sum_pair hmj] at hle; have := Nat.pos_of_ne_zero hsm; omega
            subst hsj1
            have hji : j ≠ i := fun he => hne (by rw [he])
            have hmv : ver3Map ℂ (monomial (Finsupp.single j 1) (coeff (Finsupp.single j 1) gk)) =
                monomial (Finsupp.equivFunOnFinite.symm (cubTuple j))
                  (coeff (Finsupp.single j 1) gk) := by
              rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod,
                Finset.prod_eq_single j (fun m _ hmj => by
                  rw [Finsupp.single_eq_of_ne hmj, pow_zero, map_one])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp [ver3Map, cubPoly, monomial_eq_C_mul_prod]
            rw [hmv, coeff_monomial,
              if_neg (fun he : Finsupp.equivFunOnFinite.symm (cubTuple j) =
                Finsupp.equivFunOnFinite.symm (cubTuple i) => hji (cubTuple_injective
              (funext fun r => by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f r) he)))]
        · rw [coeff_zero]; by_contra hc
          have hsd := sum_eq_of_isHomogeneous hgk hc
          obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, s i ≠ 0 := by
            by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsd; omega
          apply hs1; refine ⟨i, ?_⟩
          have hsi : s i = 1 := by
            have := Finset.single_le_sum (f :=
              fun l : Fin 20 => s l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have := Nat.pos_of_ne_zero hi; omega
          ext j; by_cases hji : j = i
          · subst hji; simp [hsi]
          · rw [Finsupp.single_eq_of_ne hji]; by_contra hsj
            have hle := Finset.sum_le_sum_of_subset (f := fun x => s x)
              (show ({j, i} : Finset (Fin 20)) ⊆ Finset.univ from Finset.subset_univ _)
            rw [Finset.sum_pair hji] at hle; have := Nat.pos_of_ne_zero hsj; omega
      rw [hgk_zero]; exact Submodule.zero_mem _
    · -- `k = k2 + 2 ≥ 2`: lift `gk` to `gLift := map Polynomial.C gk`, then `phiFamPoly gLift`
      -- vanishes on all 6 lines and has point coeff `p(t)` with `p(c) = 0`, so divisible by `t -
      -- c`!
      set k := k2 + 2
      let gLift : MvPolynomial (Fin 20) (Polynomial ℂ) := map Polynomial.C gk
      have hgLift_h : gLift.IsHomogeneous k := fun s hs => by
        rw [coeff_map] at hs
        exact hgk (fun h0 => hs (by simp [h0]))
      have heval_lift : evalT c (fromPolyRing gLift) = gk := by
        rw [evalT_fromPolyRing, map_map]
        have : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by
          ext a; simp
        rw [this, map_id]
      rcases phiFamPoly_homogeneous k gLift hgLift_h with ⟨_, p, hp⟩
      have hspec : specTarget c (phiFamPoly gLift) = 0 := by
        rw [← phiFam_fromPolyRing, specTarget_phiFam, heval_lift, hgk0]
      have hl0 : ∀ ℓ : Fin 6, (phiFamPoly gLift).1 ℓ = 0 := by
        intro ℓ
        -- `(phiFamPoly gLift).1 ℓ` has constant coefficients in `ℂ`, and evaluates at `c` to `0`!
        have hconst : (phiFamPoly gLift).1 ℓ = map Polynomial.C ((phiFib c gk).1 ℓ) := by
          dsimp only [gLift]; conv_lhs => rw [gk.as_sum, map_sum, map_sum]
          conv_rhs => rw [gk.as_sum, map_sum]
          simp only [Prod.fst_sum, Finset.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_monomial, monomial_eq_C_mul_prod, map_mul, algHom_C, map_prod,
            monomial_eq_C_mul_prod, map_mul, algHom_C, map_prod]
          simp only [phiFamPoly, phiFib, map_pow, aeval_X]
          have hcl : (algebraMap (Polynomial ℂ) TargetFam (Polynomial.C (coeff s gk))).1 ℓ =
              C (Polynomial.C (coeff s gk)) := rfl
          have hcr : (algebraMap ℂ TargetFib (coeff s gk)).1 ℓ = C (coeff s gk) := rfl
          rw [Prod.fst_mul, Pi.mul_apply, hcl, Prod.fst_mul, Pi.mul_apply, hcr, map_mul, map_C,
            Prod.fst_prod, Finset.prod_apply, Prod.fst_prod, Finset.prod_apply, map_prod]
          refine congrArg (C (Polynomial.C (coeff s gk)) * ·) (Finset.prod_congr rfl fun i _ => ?_)
          simp only [Prod.pow_fst, Pi.pow_apply, phiFamGen, phiFibGen, map_pow, map_prod]
          refine congrArg (· ^ s i)
            (Finset.prod_congr rfl fun r _ => congrArg (· ^ cubTuple i r) ?_)
          fin_cases ℓ <;> fin_cases r <;> simp [lineCoord, map_add, map_mul]
        rw [hconst, hgk0]; simp
      have hpc0 : Polynomial.eval c p = 0 := by
        have := congrArg (fun z : TargetFib => z.2.coeff k) hspec
        simpa [specTarget, hp] using this
      obtain ⟨q, hq⟩ : (Polynomial.X - Polynomial.C c) ∣ p :=
        Polynomial.dvd_iff_isRoot.mpr hpc0
      rcases phiFam_surj_deg (k := k) (by omega)
        (0, Polynomial.monomial k q) (fun _ => isHomogeneous_zero _ _ _) ⟨q, rfl⟩
        with ⟨h, _, hh⟩
      let w : FamRing 20 := fromPolyRing (gLift - C (Polynomial.X - Polynomial.C c) * h)
      have hw_mem : w ∈ witnessIdeal := by
        change phiFam w = 0
        rw [phiFam_fromPolyRing, map_sub, map_mul, algHom_C, hh]
        refine Prod.ext (funext fun ℓ => ?_) ?_
        · change (phiFamPoly gLift).1 ℓ - C (Polynomial.X - Polynomial.C c) * 0 = 0
          simp [hl0 ℓ]
        · change (phiFamPoly gLift).2 -
            Polynomial.C (Polynomial.X - Polynomial.C c) * Polynomial.monomial k q = 0
          rw [hp, Polynomial.C_mul_monomial, ← hq, sub_self]
      have hw_ev : evalT c w = gk := by
        simp only [w, map_sub, map_mul, evalT_fromPolyRing, map_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, sub_zero]
        rw [← evalT_fromPolyRing, heval_lift]
      exact hw_ev ▸ Ideal.mem_map_of_mem (evalT c).toRingHom hw_mem

/-- For every `c ≠ 0`, `R₀ ⧸ I(c) ≃ₐ[ℂ] R₀ ⧸ I(1)` via the unipotent shear `U_{c⁻¹ - 1}`. -/
lemma fiber_algEquiv_one {c : ℂ} (hc : c ≠ 0) :
    Nonempty ((BaseRing 20 ⧸ fiberIdeal witnessIdeal c) ≃ₐ[ℂ]
      (BaseRing 20 ⧸ fiberIdeal witnessIdeal 1)) := by
  let shear (b : ℂ) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    aeval ![X 0 + C b * X 1, X 1, X 2 + C b * X 3, X 3]
  have hshear_hom : ∀ (b : ℂ) (i : Fin 20), (shear b (cubPoly ℂ i)).IsHomogeneous 3 := by
    intro b i
    have h1 : ∀ r : Fin 4,
        ((![X 0 + C b * X 1, X 1, X 2 + C b * X 3, X 3] :
          Fin 4 → MvPolynomial (Fin 4) ℂ) r).IsHomogeneous 1 := by
      intro r; fin_cases r <;> dsimp
      · exact (isHomogeneous_X _ _).add
          (by simpa using (isHomogeneous_C (Fin 4) b).mul (isHomogeneous_X ℂ (1 : Fin 4)))
      · exact isHomogeneous_X _ _
      · exact (isHomogeneous_X _ _).add
          (by simpa using (isHomogeneous_C (Fin 4) b).mul (isHomogeneous_X ℂ (3 : Fin 4)))
      · exact isHomogeneous_X _ _
    simp only [cubPoly, map_prod, map_pow, shear, aeval_X]
    have hpr : ∀ U : Finset (Fin 4),
        (∏ r ∈ U, (![X 0 + C b * X 1, X 1, X 2 + C b * X 3, X 3] :
          Fin 4 → MvPolynomial (Fin 4) ℂ) r ^ cubTuple i r).IsHomogeneous
          (∑ r ∈ U, cubTuple i r) := by
      intro U; induction U using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 4) ℂ
      | @insert r U hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        have hpw : ((![X 0 + C b * X 1, X 1, X 2 + C b * X 3,
          X 3] : Fin 4 →
            MvPolynomial (Fin 4) ℂ) r ^ cubTuple i r).IsHomogeneous (cubTuple i r) := by
          simpa using (h1 r).pow (cubTuple i r)
        exact hpw.mul ih
    convert hpr Finset.univ; exact (cubTuple_sum i).symm
  let liftShear (b : ℂ) : BaseRing 20 →ₐ[ℂ] BaseRing 20 :=
    aeval fun i => (ver3Map_surj_deg 1 (shear b (cubPoly ℂ i)) (hshear_hom b i)).choose
  have hlift_ver : ∀ (b : ℂ) (g : BaseRing 20),
      ver3Map ℂ (liftShear b g) = shear b (ver3Map ℂ g) := by
    intro b g
    have : (ver3Map ℂ).comp (liftShear b) = (shear b).comp (ver3Map ℂ) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, liftShear, ver3Map, aeval_X]
      exact (ver3Map_surj_deg 1 (shear b (cubPoly ℂ i)) (hshear_hom b i)).choose_spec.2
    exact AlgHom.congr_fun this g
  -- Automorphism `Θ_b` of `TargetFib` matching `shear b` between `c₁` and `c₂` when `1 + b c₂ =
  -- c₁/c₂`!
  let uvShear (b : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval ![X 0 + C b * X 1, X 1]
  have huv_line : ∀ (b : ℂ) (ℓ : Fin 6),
      (evalLine ℂ ℓ).comp (shear b) = (uvShear b).comp (evalLine ℂ ℓ) := by
    intro b ℓ; apply MvPolynomial.algHom_ext; intro r
    fin_cases ℓ <;> fin_cases r <;> simp [evalLine, shear, uvShear, lineCoord] <;> ring
  have hker_map : ∀ (c₁ c₂ : ℂ), c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ g ∈ RingHom.ker (phiFib c₁).toRingHom,
        liftShear (c₁⁻¹ - c₂⁻¹) g ∈ RingHom.ker (phiFib c₂).toRingHom := by
    intro c₁ c₂ hc₁ hc₂ g hg
    let b := c₁⁻¹ - c₂⁻¹
    let α : ℂ := c₁⁻¹ * c₂
    have hpt_b : ∀ r : Fin 4,
        aeval (ptCoord c₂) ((![X 0 + C b * X 1, X 1, X 2 + C b * X 3, X 3] :
          Fin 4 → MvPolynomial (Fin 4) ℂ) r) = α * ptCoord c₁ r := by
      intro r
      have h1 : 1 + b * c₂ = α * 1 := by
        dsimp [b, α]; rw [sub_mul, inv_mul_cancel₀ hc₂]; ring
      have h2 : c₂ = α * c₁ := by
        dsimp [α]; rw [mul_comm (c₁⁻¹) c₂, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]
      fin_cases r <;> simp [ptCoord]
      · linear_combination h1
      · exact h2
      · linear_combination 4 * h1
      · linear_combination 4 * h2
    -- Build the compatibility `phiFib c₂ (liftShear b g) = Θ (phiFib c₁ g)`!
    let Θ : TargetFib →ₐ[ℂ] TargetFib :=
      { toRingHom :=
          { toFun := fun z => (fun ℓ => uvShear b (z.1 ℓ),
              z.2.comp (Polynomial.C (α ^ 3) * Polynomial.X))
            map_one' := by ext ℓ <;> simp
            map_mul' := fun x y => by ext ℓ <;> simp [Polynomial.mul_comp]
            map_zero' := by ext ℓ <;> simp
            map_add' := fun x y => by ext ℓ <;> simp [Polynomial.add_comp] }
        commutes' := fun a => by
          have ha : algebraMap ℂ TargetFib a = (fun _ => C a, Polynomial.C a) := rfl
          rw [ha]; refine Prod.ext (funext fun ℓ => by simp) (by simp) }
    have hcomp : (phiFib c₂).comp (liftShear b) = Θ.comp (phiFib c₁) := by
      apply MvPolynomial.algHom_ext; intro i
      have hspec := (ver3Map_surj_deg 1 (shear b (cubPoly ℂ i)) (hshear_hom b i)).choose_spec
      simp only [AlgHom.comp_apply, liftShear, aeval_X]
      rw [phiFib_eq_ver3 c₂ _ 1 hspec.1, hspec.2]
      refine Prod.ext (funext fun ℓ => ?_) ?_
      · have := AlgHom.congr_fun (huv_line b ℓ) (cubPoly ℂ i)
        simpa [Θ, phiFib, phiFibGen, evalLine, cubPoly, map_prod, map_pow] using this
      · simp only [pow_one, Θ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          phiFib, aeval_X, phiFibGen, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        simp only [cubPoly, shear, map_prod, map_pow, aeval_X, hpt_b, mul_pow,
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, cubTuple_sum]
        ring
    change (phiFib c₂).comp (liftShear b) g = 0
    rw [hcomp, AlgHom.comp_apply]
    have hg0 : phiFib c₁ g = 0 := hg
    rw [hg0, map_zero]
  have hcomp_id : ∀ (b₁ b₂ : ℂ) (g : BaseRing 20),
      b₁ + b₂ = 0 →
      liftShear b₁ (liftShear b₂ g) - g ∈ RingHom.ker (phiFib 1).toRingHom ∧
      liftShear b₁ (liftShear b₂ g) - g ∈ RingHom.ker (phiFib c).toRingHom := by
    intro b₁ b₂ g hb
    have hsh : ∀ F : MvPolynomial (Fin 4) ℂ, shear b₁ (shear b₂ F) = F := by
      intro F
      have : (shear b₁).comp (shear b₂) = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext; intro r
        fin_cases r <;> simp [shear, map_add, map_mul]
        · rw [add_assoc, show C b₁ * (X 1 : MvPolynomial (Fin 4) ℂ) + C b₂ * X 1 =
            C (b₁ + b₂) * X 1 by rw [map_add]; ring, hb]; simp
        · rw [add_assoc, show C b₁ * (X 3 : MvPolynomial (Fin 4) ℂ) + C b₂ * X 3 =
            C (b₁ + b₂) * X 3 by rw [map_add]; ring, hb]; simp
      exact AlgHom.congr_fun this F
    have hhom_ls : ∀ (b : ℂ) (k : ℕ) (p : BaseRing 20), p.IsHomogeneous k →
        (liftShear b p).IsHomogeneous k := by
      intro b k p hp; classical
      rw [p.as_sum, map_sum]
      have hs' : ∀ U : Finset (Fin 20 →₀ ℕ), U ⊆ p.support →
          (∑ s ∈ U, liftShear b (monomial s (coeff s p))).IsHomogeneous k := by
        intro U hU; induction U using Finset.induction_on with
        | empty => exact isHomogeneous_zero _ _ _
        | @insert s U hs ih =>
          rw [Finset.sum_insert hs]
          refine IsHomogeneous.add ?_ (ih (Finset.Subset.trans (Finset.subset_insert s U) hU))
          have hsd := sum_eq_of_isHomogeneous hp
            (mem_support_iff.mp (hU (Finset.mem_insert_self s U)))
          rw [monomial_eq_C_mul_prod, map_mul, algHom_C, algebraMap_eq, map_prod]
          have hpr : ∀ W : Finset (Fin 20),
              (∏ i ∈ W, liftShear b (X i) ^ s i).IsHomogeneous (∑ i ∈ W, s i) := by
            intro W; induction W using Finset.induction_on with
            | empty => simpa using isHomogeneous_one (Fin 20) ℂ
            | @insert i W hi ihW =>
              rw [Finset.prod_insert hi, Finset.sum_insert hi]
              have h1i := (ver3Map_surj_deg 1 (shear b (cubPoly ℂ i)) (hshear_hom b
                i)).choose_spec.1
              have hpw : (liftShear b (X i) ^ s i).IsHomogeneous (s i) := by
                simpa [liftShear] using h1i.pow (s i)
              exact hpw.mul ihW
          rw [← hsd]
          simpa using (isHomogeneous_C (Fin 20) (coeff s p)).mul (hpr Finset.univ)
      exact hs' p.support (Finset.Subset.refl _)
    have hker : ∀ c₀ : ℂ, phiFib c₀ (liftShear b₁ (liftShear b₂ g) - g) = 0 := by
      intro c₀
      rw [← sum_homogeneousComponent g, map_sub]
      simp only [map_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      set gk := homogeneousComponent k g
      have hgk : gk.IsHomogeneous k := homogeneousComponent_isHomogeneous k g
      have hll : (liftShear b₁ (liftShear b₂ gk)).IsHomogeneous k :=
        hhom_ls b₁ k _ (hhom_ls b₂ k gk hgk)
      rw [phiFib_eq_ver3 c₀ _ k hll, phiFib_eq_ver3 c₀ gk k hgk,
        hlift_ver, hlift_ver, hsh]
    exact ⟨hker 1, hker c⟩
  let Ic := fiberIdeal witnessIdeal c
  let I1 := fiberIdeal witnessIdeal 1
  have hIc : Ic = RingHom.ker (phiFib c).toRingHom := fiberIdeal_witnessIdeal c
  have hI1 : I1 = RingHom.ker (phiFib 1).toRingHom := fiberIdeal_witnessIdeal 1
  let toF : (BaseRing 20 ⧸ Ic) →ₐ[ℂ] (BaseRing 20 ⧸ I1) :=
    Ideal.Quotient.liftₐ Ic ((Ideal.Quotient.mkₐ ℂ I1).comp (liftShear (c⁻¹ - 1⁻¹))) fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [hI1]; exact hker_map c 1 hc one_ne_zero g (by rwa [← hIc]))
  let invF : (BaseRing 20 ⧸ I1) →ₐ[ℂ] (BaseRing 20 ⧸ Ic) :=
    Ideal.Quotient.liftₐ I1 ((Ideal.Quotient.mkₐ ℂ Ic).comp (liftShear (1⁻¹ - c⁻¹))) fun g hg =>
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [hIc]; exact hker_map 1 c one_ne_zero hc g (by rwa [← hI1]))
  refine ⟨AlgEquiv.ofAlgHom toF invF
    (AlgHom.ext fun x => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I1 (liftShear (c⁻¹ - 1⁻¹) (liftShear (1⁻¹ - c⁻¹) g)) =
        Ideal.Quotient.mk I1 g
      rw [Ideal.Quotient.eq, hI1]
      exact (hcomp_id (c⁻¹ - 1⁻¹) (1⁻¹ - c⁻¹) g (by ring)).1)
    (AlgHom.ext fun x => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Ic (liftShear (1⁻¹ - c⁻¹) (liftShear (c⁻¹ - 1⁻¹) g)) =
        Ideal.Quotient.mk Ic g
      rw [Ideal.Quotient.eq, hIc]
      exact (hcomp_id (1⁻¹ - c⁻¹) (c⁻¹ - 1⁻¹) g (by ring)).2)⟩

theorem witnessIdeal_isFlatFamily : IsFlatFamily 20 witnessIdeal :=
  ⟨witnessIdeal_isXHomogeneous, witnessIdeal_isRadical,
   fun _ _ hc₁ hc₂ =>
     ⟨(Classical.choice (fiber_algEquiv_one hc₁)).trans
       (Classical.choice (fiber_algEquiv_one hc₂)).symm⟩,
   witnessIdeal_flat⟩

end Mo353119Sec2

namespace Mo353119Sec3

noncomputable section

open scoped BigOperators
open MvPolynomial OMA.S_mo_353119
open Mo353119Sec2 (cubTuple lineCoord ptCoord evalLine cubPoly ver3Map TargetFib phiFibGen phiFib)

def HasRankTwoDerivation (A : Type) [CommRing A] [Algebra ℂ A] : Prop :=
  ∃ E D : Derivation ℂ A A,
    (Submodule.span ℂ {a : A | ∃ μ : ℂ, D a = μ • a} = ⊤) ∧
    ∃ (x y : A) (μ ν : ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ μ ≠ ν ∧
      E x = x ∧ E y = y ∧ D x = μ • x ∧ D y = ν • y

/-- Hypotheses supplied directly by Section 2. -/
structure Sec2Exports : Prop where
  phiFib_ver3 : ∀ (c : ℂ) (g : BaseRing 20) (k : ℕ), g.IsHomogeneous k →
    phiFib c g = (fun ℓ => evalLine ℂ ℓ (ver3Map ℂ g),
      Polynomial.C (aeval (ptCoord c) (ver3Map ℂ g)) * Polynomial.X ^ k)
  ver3_surj : ∀ (k : ℕ) (F : MvPolynomial (Fin 4) ℂ), F.IsHomogeneous (3 * k) →
    ∃ g : BaseRing 20, g.IsHomogeneous k ∧ ver3Map ℂ g = F
  evalLine_hom : ∀ (ℓ : Fin 6) {d : ℕ} {F : MvPolynomial (Fin 4) ℂ},
    F.IsHomogeneous d → (evalLine ℂ ℓ F).IsHomogeneous d
  cubPoly_hom : ∀ i : Fin 20, (cubPoly ℂ i).IsHomogeneous 3
  surj_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ (c : ℂ) (z : TargetFib),
    (∀ ℓ : Fin 6, (z.1 ℓ).IsHomogeneous (3 * k)) →
    (∃ a : ℂ, z.2 = Polynomial.monomial k a) →
    ∃ g : BaseRing 20, g.IsHomogeneous k ∧ phiFib c g = z

lemma monomial_eq_C_mul_prod' {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) : monomial s a = C a * ∏ i : σ, X i ^ s i := by
  classical
  rw [show (∏ i : σ, (X i : MvPolynomial σ R) ^ s i) = s.prod (fun i e => X i ^ e) from
    (Finsupp.prod_fintype s _ (fun _ => pow_zero _)).symm, monomial_eq]

lemma ideal_c_smul_mem {A : Type} [CommRing A] [Algebra ℂ A]
    (I : Ideal A) (a : ℂ) {x : A} (hx : x ∈ I) : a • x ∈ I := by
  rw [Algebra.smul_def]; exact I.mul_mem_left _ hx

lemma sum_eq_of_hom {σ R : Type} [Fintype σ] [CommSemiring R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d)
    {s : σ →₀ ℕ} (hs : coeff s f ≠ 0) : ∑ i : σ, s i = d := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf hs

lemma hom_monomial_of_sum {σ R : Type} [Fintype σ] [CommSemiring R]
    (s : σ →₀ ℕ) (a : R) {d : ℕ} (h : ∑ i : σ, s i = d) :
    (monomial s a).IsHomogeneous d := by
  classical
  intro t ht; rw [coeff_monomial] at ht; split_ifs at ht with hst
  · subst hst; simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  · exact absurd rfl ht

lemma homComp_self {σ R : Type} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    homogeneousComponent d f = f := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hc
    have hd := hf (Ne.symm hc)
    exact h (by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hd)

lemma homComp_zero_of_ne {σ R : Type} [CommSemiring R] {d k : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (hdk : d ≠ k) :
    homogeneousComponent k f = 0 := by
  ext s
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hc
    have hd : Finsupp.degree s = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hf hc
    exact hdk (hd.symm.trans h)
  · rfl

lemma coeff_uv' (a b p q : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm ![a, b])
      ((X 0 : MvPolynomial (Fin 2) ℂ) ^ p * X 1 ^ q) =
      if p = a ∧ q = b then 1 else 0 := by
  have hpr : (X 0 : MvPolynomial (Fin 2) ℂ) ^ p * X 1 ^ q =
      monomial (Finsupp.equivFunOnFinite.symm ![p, q]) 1 := by
    rw [monomial_eq_C_mul_prod', map_one, one_mul, Fin.prod_univ_two]; simp
  rw [hpr, coeff_monomial]
  by_cases h : p = a ∧ q = b
  · rw [if_pos h, if_pos (by ext r; fin_cases r <;> simp [h.1, h.2])]
  · rw [if_neg h, if_neg (fun he => h
      ⟨by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) he,
       by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) he⟩)]

lemma ver3Map_isHomogeneous (ex : Sec2Exports) {k : ℕ} {g : BaseRing 20}
    (hg : g.IsHomogeneous k) : (ver3Map ℂ g).IsHomogeneous (3 * k) := by
  classical
  rw [g.as_sum, map_sum]
  have hs' : ∀ U : Finset (Fin 20 →₀ ℕ), U ⊆ g.support →
      (∑ s ∈ U, ver3Map ℂ (monomial s (coeff s g))).IsHomogeneous (3 * k) := by
    intro U hU; induction U using Finset.induction_on with
    | empty => exact isHomogeneous_zero _ _ _
    | @insert s U hs ih =>
      rw [Finset.sum_insert hs]
      refine IsHomogeneous.add ?_ (ih (Finset.Subset.trans (Finset.subset_insert s U) hU))
      have hsd := sum_eq_of_hom hg (mem_support_iff.mp (hU (Finset.mem_insert_self s U)))
      rw [monomial_eq_C_mul_prod', map_mul, algHom_C, algebraMap_eq, map_prod]
      have hpr : ∀ W : Finset (Fin 20),
          (∏ i ∈ W, cubPoly ℂ i ^ s i).IsHomogeneous (∑ i ∈ W, 3 * s i) := by
        intro W; induction W using Finset.induction_on with
        | empty => simpa using isHomogeneous_one (Fin 4) ℂ
        | @insert i W hi ihW =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          exact ((ex.cubPoly_hom i).pow (s i)).mul ihW
      have hsum3 : ∑ i : Fin 20, 3 * s i = 3 * k := by rw [← Finset.mul_sum, hsd]
      rw [← hsum3]
      convert (isHomogeneous_C (Fin 4) (coeff s g)).mul (hpr Finset.univ) using 1
      · simp [ver3Map]
      · exact (zero_add _).symm
  exact hs' g.support (Finset.Subset.refl _)

/-! ### 1. The 3rd Veronese subalgebra `Ver3 ⊆ ℂ[u, v]` and non-UFD property -/

def Ver3 : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) where
  carrier := {p | ∀ s : Fin 2 →₀ ℕ, coeff s p ≠ 0 → 3 ∣ s 0 + s 1}
  mul_mem' := by
    classical
    intro p q hp hq s hs
    rw [coeff_mul] at hs
    obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have h1 := hp ab.1 (left_ne_zero_of_mul hne)
    have h2 := hq ab.2 (right_ne_zero_of_mul hne)
    have hsum : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    rw [← hsum, Finsupp.add_apply, Finsupp.add_apply,
      show ab.1 0 + ab.2 0 + (ab.1 1 + ab.2 1) = (ab.1 0 + ab.1 1) + (ab.2 0 + ab.2 1) by ring]
    exact dvd_add h1 h2
  one_mem' := by
    classical
    intro s hs; rw [coeff_one] at hs
    split_ifs at hs with h
    · subst h; simp
    · exact absurd rfl hs
  add_mem' := by
    intro p q hp hq s hs
    rw [coeff_add] at hs
    by_cases h1 : coeff s p = 0
    · rw [h1, zero_add] at hs; exact hq s hs
    · exact hp s h1
  zero_mem' := fun s hs => by rw [coeff_zero] at hs; exact absurd rfl hs
  algebraMap_mem' := by
    classical
    intro a s hs; rw [algebraMap_eq, coeff_C] at hs
    split_ifs at hs with h
    · subst h; simp
    · exact absurd rfl hs

lemma mem_ver3_of_hom {k : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.IsHomogeneous (3 * k)) : p ∈ Ver3 := fun s hs => by
  have hd := sum_eq_of_hom hp hs
  rw [Fin.sum_univ_two] at hd
  exact ⟨k, hd⟩

lemma hom_uv (a b : ℕ) :
    ((X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b).IsHomogeneous (a + b) := by
  simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).pow a).mul
    ((isHomogeneous_X ℂ (1 : Fin 2)).pow b)

def verZ (j : Fin 4) : Ver3 :=
  ⟨X 0 ^ (3 - j.1) * X 1 ^ j.1,
   mem_ver3_of_hom (k := 1) (by convert hom_uv (3 - j.1) j.1 using 1; have := j.2; omega)⟩

lemma ver3_homComp_zero {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ Ver3) {d : ℕ} (hd : ¬ 3 ∣ d) :
    homogeneousComponent d p = 0 := by
  ext s
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hc
    have hsum : s 0 + s 1 = d := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_two] using h
    exact hd (hsum ▸ hp s hc)
  · rfl

lemma ver3_eq_sum_3k {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ Ver3) {N : ℕ}
    (hN : p.totalDegree < 3 * N) :
    p = ∑ k ∈ Finset.range N, homogeneousComponent (3 * k) p := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  have h1 : ∑ d ∈ Finset.range (p.totalDegree + 1), homogeneousComponent d p =
      ∑ d ∈ Finset.range (3 * N), homogeneousComponent d p :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnot =>
      homogeneousComponent_eq_zero d p (by rw [Finset.mem_range, not_lt] at hnot; omega)
  rw [h1]
  have hsub : (Finset.range N).image (fun k => 3 * k) ⊆ Finset.range (3 * N) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => by omega)]
  intro d hd hnot
  refine ver3_homComp_zero hp fun ⟨k, hk⟩ => hnot ?_
  subst hk
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
    (by have := Finset.mem_range.mp hd; omega), rfl⟩

lemma ver3_totalDegree_dvd (v : Ver3) : 3 ∣ v.1.totalDegree := by
  classical
  by_cases hv : v.1 = 0
  · simp [hv]
  · have hne : v.1.support.Nonempty := support_nonempty.mpr hv
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup v.1.support hne
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    rw [totalDegree, hsup]
    have hsum : (s.sum fun _ e => e) = s 0 + s 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    rw [hsum]
    exact v.2 s (mem_support_iff.mp hs)

lemma totalDegree_uv (a b : ℕ) :
    ((X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b).totalDegree = a + b := by
  apply le_antisymm
  · exact (hom_uv a b).totalDegree_le
  · classical
    have hmem : Finsupp.equivFunOnFinite.symm ![a, b] ∈
        ((X 0 : MvPolynomial (Fin 2) ℂ) ^ a * X 1 ^ b).support := by
      rw [mem_support_iff, coeff_uv', if_pos ⟨rfl, rfl⟩]; exact one_ne_zero
    have hle := le_totalDegree hmem
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle

lemma totalDegree_mul_of_isDomain' {p q : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  have hdp : homogeneousComponent p.totalDegree p ≠ 0 := by
    classical
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    intro h0; have hc := congrArg (coeff s) h0
    rw [coeff_homogeneousComponent, coeff_zero, if_pos] at hc
    · exact mem_support_iff.mp hs hc
    · rw [totalDegree, hsup]; simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  have hdq : homogeneousComponent q.totalDegree q ≠ 0 := by
    classical
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup q.support (support_nonempty.mpr hq)
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    intro h0; have hc := congrArg (coeff s) h0
    rw [coeff_homogeneousComponent, coeff_zero, if_pos] at hc
    · exact mem_support_iff.mp hs hc
    · rw [totalDegree, hsup]; simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  have hmul_ne : homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q ≠ 0 :=
    mul_ne_zero hdp hdq
  have hcomp : homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
    have hpq : p * q = (∑ i ∈ Finset.range (p.totalDegree + 1), homogeneousComponent i p) *
        (∑ j ∈ Finset.range (q.totalDegree + 1), homogeneousComponent j q) := by
      conv_lhs => rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q]
    rw [hpq, Finset.sum_mul_sum, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_eq_single p.totalDegree]
    · rw [Finset.sum_eq_single q.totalDegree]
      · exact homComp_self ((homogeneousComponent_isHomogeneous _ p).mul
          (homogeneousComponent_isHomogeneous _ q))
      · intro b _ hb; exact homComp_zero_of_ne ((homogeneousComponent_isHomogeneous _ p).mul
          (homogeneousComponent_isHomogeneous b q)) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    · intro a ha hne; refine Finset.sum_eq_zero fun b hb => ?_
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      exact homComp_zero_of_ne ((homogeneousComponent_isHomogeneous a p).mul
        (homogeneousComponent_isHomogeneous b q)) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  by_contra hlt
  exact hmul_ne (hcomp ▸ homogeneousComponent_eq_zero _ (p * q) (by omega))

lemma isEmpty_ver3_equiv_poly : IsEmpty (Ver3 ≃ₐ[ℂ] Polynomial ℂ) := by
  refine ⟨fun e => ?_⟩
  have hunit : ∀ v : Ver3, IsUnit v ↔ v.1 ≠ 0 ∧ v.1.totalDegree = 0 := by
    intro v; constructor
    · rintro ⟨u, rfl⟩
      have hmul : (u : Ver3).1 * ((u⁻¹ : Units Ver3) : Ver3).1 = 1 :=
        congrArg Subtype.val u.mul_inv
      have hu0 : (u : Ver3).1 ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
      have hw0 : ((u⁻¹ : Units Ver3) : Ver3).1 ≠ 0 := fun h => by
        rw [h, mul_zero] at hmul; exact zero_ne_one hmul
      have htd := congrArg totalDegree hmul
      rw [totalDegree_mul_of_isDomain' hu0 hw0, totalDegree_one] at htd
      exact ⟨hu0, by omega⟩
    · rintro ⟨hv0, htd⟩
      have hvc : v.1 = C (coeff 0 v.1) := totalDegree_eq_zero_iff_eq_C.mp htd
      have ha0 : coeff 0 v.1 ≠ 0 := fun h => hv0 (by rw [hvc, h, map_zero])
      let a : ℂ := coeff 0 v.1
      have hveq : v = algebraMap ℂ Ver3 a := Subtype.ext hvc
      refine ⟨⟨v, algebraMap ℂ Ver3 a⁻¹, ?_, ?_⟩, rfl⟩
      · rw [hveq, ← map_mul, mul_inv_cancel₀ ha0, map_one]
      · rw [hveq, ← map_mul, inv_mul_cancel₀ ha0, map_one]
  have htd0 : (verZ 0).1.totalDegree = 3 := by
    simp [verZ]
  have htd1 : (verZ 1).1.totalDegree = 3 := by
    simpa [verZ] using totalDegree_uv 2 1
  have hirr : Irreducible (verZ 0) := by
    refine ⟨fun hu => by have := (hunit _).mp hu; omega, fun a b hab => ?_⟩
    have hab1 : (verZ 0).1 = a.1 * b.1 := congrArg Subtype.val hab
    have hz0 : (verZ 0).1 ≠ 0 := fun h => by rw [h, totalDegree_zero] at htd0; omega
    have ha0 : a.1 ≠ 0 := fun h => hz0 (by rw [hab1, h, zero_mul])
    have hb0 : b.1 ≠ 0 := fun h => hz0 (by rw [hab1, h, mul_zero])
    have hsum : a.1.totalDegree + b.1.totalDegree = 3 := by
      rw [← totalDegree_mul_of_isDomain' ha0 hb0, ← hab1, htd0]
    rcases ver3_totalDegree_dvd a with ⟨ka, hka⟩
    rcases ver3_totalDegree_dvd b with ⟨kb, hkb⟩
    rcases (show a.1.totalDegree = 0 ∨ b.1.totalDegree = 0 by omega) with ha | hb
    · exact Or.inl ((hunit a).mpr ⟨ha0, ha⟩)
    · exact Or.inr ((hunit b).mpr ⟨hb0, hb⟩)
  have hirr' : Irreducible (e (verZ 0)) :=
    (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mpr hirr
  have hpr' : Prime (e (verZ 0)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr'
  have hpr : Prime (verZ 0) := (MulEquiv.prime_iff e.toRingEquiv.toMulEquiv).mp hpr'
  have hdvd_sq : verZ 0 ∣ verZ 1 * verZ 1 :=
    ⟨verZ 2, Subtype.ext (by dsimp [verZ]; ring)⟩
  have hdvd : verZ 0 ∣ verZ 1 := (hpr.dvd_or_dvd hdvd_sq).elim id id
  rcases hdvd with ⟨q, hq⟩
  have hq1 : (verZ 1).1 = (verZ 0).1 * q.1 := congrArg Subtype.val hq
  have hz0 : (verZ 0).1 ≠ 0 := fun h => by rw [h, totalDegree_zero] at htd0; omega
  have hq0 : q.1 ≠ 0 := fun h => by
    rw [h, mul_zero] at hq1; rw [hq1, totalDegree_zero] at htd1; omega
  have hqtd : q.1.totalDegree = 0 := by
    have := congrArg totalDegree hq1
    rw [htd1, totalDegree_mul_of_isDomain' hz0 hq0, htd0] at this; omega
  have hqc : q.1 = C (coeff 0 q.1) := totalDegree_eq_zero_iff_eq_C.mp hqtd
  have hcf := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![2, 1])) hq1
  have hlhs : coeff (Finsupp.equivFunOnFinite.symm ![2, 1]) (verZ 1).1 = 1 := by
    simpa [verZ] using coeff_uv' 2 1 2 1
  have hrhs : coeff (Finsupp.equivFunOnFinite.symm ![2, 1]) ((verZ 0).1 * q.1) = 0 := by
    rw [hqc, mul_comm, coeff_C_mul]
    have h0 : coeff (Finsupp.equivFunOnFinite.symm ![2, 1]) (verZ 0).1 = 0 := by
      have := coeff_uv' 2 1 3 0; norm_num at this; simpa [verZ] using this
    rw [h0, mul_zero]
  exact one_ne_zero (hlhs.symm.trans (hcf.trans hrhs))

/-! ### 2. Fiber subalgebra `FibAlg c`, ambient `BAlg`, conductor, and `mFib c` -/

def BAlg : Subalgebra ℂ TargetFib where
  carrier := {z | ∀ ℓ : Fin 6, z.1 ℓ ∈ Ver3}
  mul_mem' ha hb ℓ := Ver3.mul_mem (ha ℓ) (hb ℓ)
  one_mem' _ := Ver3.one_mem
  add_mem' ha hb ℓ := Ver3.add_mem (ha ℓ) (hb ℓ)
  zero_mem' _ := Ver3.zero_mem
  algebraMap_mem' a _ := Ver3.algebraMap_mem a

def FibAlg (c : ℂ) : Subalgebra ℂ TargetFib := (phiFib c).range

def targetFibComp (k : ℕ) (z : TargetFib) : TargetFib :=
  (fun ℓ => homogeneousComponent (3 * k) (z.1 ℓ), Polynomial.monomial k (z.2.coeff k))

lemma targetFibComp_add (k : ℕ) (x y : TargetFib) :
    targetFibComp k (x + y) = targetFibComp k x + targetFibComp k y := by
  refine Prod.ext (funext fun ℓ => by simp [targetFibComp, map_add])
    (by simp [targetFibComp, map_add (Polynomial.monomial k)])

lemma targetFibComp_sum {ι : Type} (k : ℕ) (S : Finset ι) (f : ι → TargetFib) :
    targetFibComp k (∑ i ∈ S, f i) = ∑ i ∈ S, targetFibComp k (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Prod.ext (funext fun _ => by simp [targetFibComp]) (by simp [targetFibComp])
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, targetFibComp_add, ih]

lemma targetFibComp_zero (k : ℕ) : targetFibComp k 0 = 0 :=
  Prod.ext (funext fun _ => by simp [targetFibComp]) (by simp [targetFibComp])

lemma targetFibComp_smul (k : ℕ) (a : ℂ) (z : TargetFib) :
    targetFibComp k (a • z) = a • targetFibComp k z := by
  refine Prod.ext (funext fun ℓ => ?_) (by simp [targetFibComp, Polynomial.smul_monomial])
  change homogeneousComponent (3 * k) (a • z.1 ℓ) = a • homogeneousComponent (3 * k) (z.1 ℓ)
  exact map_smul _ _ _

lemma targetFibComp_phiFib_hom (ex : Sec2Exports) (c : ℂ) {d : ℕ} {g : BaseRing 20}
    (hg : g.IsHomogeneous d) (k : ℕ) :
    targetFibComp k (phiFib c g) = if d = k then phiFib c g else 0 := by
  have hfg := ex.phiFib_ver3 c g d hg
  have hhl : ∀ ℓ : Fin 6, ((phiFib c g).1 ℓ).IsHomogeneous (3 * d) := fun ℓ => by
    rw [hfg]; exact ex.evalLine_hom ℓ (ver3Map_isHomogeneous ex hg)
  by_cases hdk : d = k
  · subst hdk; rw [if_pos rfl]
    refine Prod.ext (funext fun ℓ => homComp_self (hhl ℓ)) ?_
    simp [targetFibComp, hfg, Polynomial.C_mul_X_pow_eq_monomial]
  · rw [if_neg hdk]
    refine Prod.ext (funext fun ℓ => homComp_zero_of_ne (hhl ℓ) (by omega)) ?_
    simp [targetFibComp, hfg, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, hdk]

lemma targetFibComp_phiFib (ex : Sec2Exports) (c : ℂ) (g : BaseRing 20) (k : ℕ) :
    targetFibComp k (phiFib c g) = phiFib c (homogeneousComponent k g) := by
  conv_lhs => rw [← sum_homogeneousComponent g, map_sum, targetFibComp_sum]
  simp_rw [fun d => targetFibComp_phiFib_hom ex c (homogeneousComponent_isHomogeneous d g) k]
  by_cases hk : k ∈ Finset.range (g.totalDegree + 1)
  · simp [hk]
  · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun h : d = k => hk (h ▸ hd))),
      homogeneousComponent_eq_zero k g (by rw [Finset.mem_range, not_lt] at hk; omega), map_zero]

lemma fibAlg_le_bAlg (ex : Sec2Exports) (c : ℂ) : FibAlg c ≤ BAlg := by
  rintro z ⟨g, rfl⟩ ℓ
  rw [← sum_homogeneousComponent g, map_sum, Prod.fst_sum, Finset.sum_apply]
  refine Subalgebra.sum_mem Ver3 fun k _ => ?_
  change ((phiFib c (homogeneousComponent k g)).1 ℓ) ∈ Ver3
  rw [ex.phiFib_ver3 c _ k (homogeneousComponent_isHomogeneous k g)]
  exact mem_ver3_of_hom (ex.evalLine_hom ℓ
    (ver3Map_isHomogeneous ex (homogeneousComponent_isHomogeneous k g)))

lemma bAlg_eq_sum (z : TargetFib) (hz : z ∈ BAlg) :
    ∃ N : ℕ, z = ∑ k ∈ Finset.range N, targetFibComp k z := by
  let N : ℕ := (Finset.univ.sup fun ℓ : Fin 6 => (z.1 ℓ).totalDegree) + z.2.natDegree + 1
  refine ⟨N, Prod.ext (funext fun ℓ => ?_) ?_⟩
  · rw [Prod.fst_sum, Finset.sum_apply]
    refine ver3_eq_sum_3k (hz ℓ) ?_
    have hle : (z.1 ℓ).totalDegree ≤ Finset.univ.sup fun b : Fin 6 => (z.1 b).totalDegree :=
      Finset.le_sup (f := fun b : Fin 6 => (z.1 b).totalDegree) (Finset.mem_univ ℓ)
    dsimp only [N]; omega
  · rw [Prod.snd_sum]; dsimp only [targetFibComp]
    exact z.2.as_sum_range' N (by dsimp only [N]; omega)

def Bge (K : ℕ) (z : TargetFib) : Prop :=
  z ∈ BAlg ∧ ∀ k < K, targetFibComp k z = 0

lemma bge_zero (K : ℕ) : Bge K 0 :=
  ⟨BAlg.zero_mem, fun k _ => targetFibComp_zero k⟩

lemma bge_add {K : ℕ} {x y : TargetFib} (hx : Bge K x) (hy : Bge K y) : Bge K (x + y) :=
  ⟨BAlg.add_mem hx.1 hy.1, fun k hk => by rw [targetFibComp_add, hx.2 k hk, hy.2 k hk, add_zero]⟩

lemma bge_smul {K : ℕ} (a : ℂ) {x : TargetFib} (hx : Bge K x) : Bge K (a • x) :=
  ⟨BAlg.smul_mem hx.1 a, fun k hk => by rw [targetFibComp_smul, hx.2 k hk, smul_zero]⟩

lemma targetFibComp_mul_of_bAlg {x y : TargetFib} (hx : x ∈ BAlg) (hy : y ∈ BAlg) (k : ℕ) :
    targetFibComp k (x * y) =
      ∑ ab ∈ Finset.antidiagonal k, targetFibComp ab.1 x * targetFibComp ab.2 y := by
  classical
  refine Prod.ext (funext fun ℓ => ?_) ?_
  · dsimp only [targetFibComp, Prod.fst_mul, Pi.mul_apply]
    rw [Prod.fst_sum, Finset.sum_apply]
    let M : ℕ := (x.1 ℓ).totalDegree + (y.1 ℓ).totalDegree + k + 1
    have hxℓ : x.1 ℓ = ∑ a ∈ Finset.range M, homogeneousComponent (3 * a) (x.1 ℓ) :=
      ver3_eq_sum_3k (hx ℓ) (by dsimp [M]; omega)
    have hyℓ : y.1 ℓ = ∑ b ∈ Finset.range M, homogeneousComponent (3 * b) (y.1 ℓ) :=
      ver3_eq_sum_3k (hy ℓ) (by dsimp [M]; omega)
    conv_lhs => rw [hxℓ, hyℓ, Finset.sum_mul_sum, map_sum]
    simp_rw [map_sum]
    have hterm : ∀ a b : ℕ,
        homogeneousComponent (3 * k)
          (homogeneousComponent (3 * a) (x.1 ℓ) * homogeneousComponent (3 * b) (y.1 ℓ)) =
        if a + b = k then
          homogeneousComponent (3 * a) (x.1 ℓ) * homogeneousComponent (3 * b) (y.1 ℓ)
        else 0 := by
      intro a b
      have hhom := (homogeneousComponent_isHomogeneous (3 * a) (x.1 ℓ)).mul
        (homogeneousComponent_isHomogeneous (3 * b) (y.1 ℓ))
      by_cases hab : a + b = k
      · rw [if_pos hab]; exact homComp_self (by convert hhom using 1; omega)
      · rw [if_neg hab]; exact homComp_zero_of_ne hhom (by omega)
    simp_rw [hterm, ← Finset.sum_product', ← Finset.sum_filter]
    have hfilt : (Finset.range M ×ˢ Finset.range M).filter (fun ab : ℕ × ℕ => ab.1 + ab.2 = k) =
        Finset.antidiagonal k := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨fun h => h.2, fun h => ⟨⟨by dsimp [M]; omega, by dsimp [M]; omega⟩, h⟩⟩
    rw [hfilt]; rfl
  · simp only [targetFibComp, Prod.snd_mul, Prod.snd_sum, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_mul, map_sum (Polynomial.monomial k)]
    exact Finset.sum_congr rfl fun ab hab => by rw [Finset.mem_antidiagonal.mp hab]

lemma bge_mul {K₁ K₂ : ℕ} {x y : TargetFib} (hx : Bge K₁ x) (hy : Bge K₂ y) :
    Bge (K₁ + K₂) (x * y) := by
  refine ⟨BAlg.mul_mem hx.1 hy.1, fun k hk => ?_⟩
  rw [targetFibComp_mul_of_bAlg hx.1 hy.1 k]
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
  rcases (show ab.1 < K₁ ∨ ab.2 < K₂ by omega) with h1 | h2
  · rw [hx.2 ab.1 h1, zero_mul]
  · rw [hy.2 ab.2 h2, mul_zero]

lemma bge2_mem_fibAlg (ex : Sec2Exports) (c : ℂ) {z : TargetFib} (hz : Bge 2 z) :
    z ∈ FibAlg c := by
  rcases bAlg_eq_sum z hz.1 with ⟨N, hN⟩
  rw [hN]
  refine Subalgebra.sum_mem (FibAlg c) fun k _ => ?_
  by_cases hk : k < 2
  · rw [hz.2 k hk]; exact (FibAlg c).zero_mem
  · have hk2 : 2 ≤ k := by omega
    rcases ex.surj_ge2 hk2 c (targetFibComp k z)
      (fun ℓ => homogeneousComponent_isHomogeneous (3 * k) (z.1 ℓ))
      ⟨z.2.coeff k, rfl⟩ with ⟨g, _, hg⟩
    exact ⟨g, hg⟩

lemma fibAlg_deg0 (ex : Sec2Exports) (c : ℂ) (x : FibAlg c) :
    targetFibComp 0 x.1 = (fun _ => C (x.1.2.coeff 0), Polynomial.C (x.1.2.coeff 0)) := by
  rcases x with ⟨z, g, rfl⟩
  change targetFibComp 0 (phiFib c g) = _
  rw [targetFibComp_phiFib ex c g 0]
  have hg0 : homogeneousComponent 0 g = C (coeff 0 g) := by
    ext s; rw [coeff_homogeneousComponent, coeff_C]
    by_cases hs : s = 0
    · subst hs; simp
    · rw [if_neg (Ne.symm hs), if_neg]
      intro hd
      apply hs; ext i
      have hsum : ∑ j : Fin 20, s j = 0 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype] using hd
      exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (f := fun j : Fin 20 => s j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
  have hmap : phiFib c (C (coeff 0 g)) = (fun _ => C (coeff 0 g), Polynomial.C (coeff 0 g)) := by
    rw [← algebraMap_eq, AlgHom.commutes]; rfl
  have hc0 : (phiFib c g).2.coeff 0 = coeff 0 g := by
    have := congrArg (fun w : TargetFib => w.2.coeff 0) (targetFibComp_phiFib ex c g 0)
    simpa [targetFibComp, hg0, hmap] using this
  change phiFib c (homogeneousComponent 0 g) = (fun _ => C ((phiFib c g).2.coeff 0),
    Polynomial.C ((phiFib c g).2.coeff 0))
  rw [hg0, hmap, hc0]

lemma fibAlg_deg1 (ex : Sec2Exports) (c : ℂ) (x : FibAlg c) :
    ∃ F : MvPolynomial (Fin 4) ℂ, F.IsHomogeneous 3 ∧
      targetFibComp 1 x.1 =
        (fun ℓ => evalLine ℂ ℓ F, Polynomial.monomial 1 (aeval (ptCoord c) F)) := by
  rcases x with ⟨z, g, rfl⟩
  change ∃ F : MvPolynomial (Fin 4) ℂ, F.IsHomogeneous 3 ∧ targetFibComp 1 (phiFib c g) = _
  rw [targetFibComp_phiFib ex c g 1]
  have h1 := homogeneousComponent_isHomogeneous 1 g
  refine ⟨ver3Map ℂ (homogeneousComponent 1 g), by simpa using ver3Map_isHomogeneous ex h1, ?_⟩
  rw [ex.phiFib_ver3 c _ 1 h1, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

/-- The augmentation ideal of `FibAlg c`. -/
def mFib (_ex : Sec2Exports) (c : ℂ) : Ideal (FibAlg c) where
  carrier := {x | x.1.2.coeff 0 = 0}
  add_mem' {x y} hx hy := by
    change (x.1.2 + y.1.2).coeff 0 = 0; rw [Polynomial.coeff_add, hx, hy, add_zero]
  zero_mem' := Polynomial.coeff_zero 0
  smul_mem' r {x} hx := by
    change (r.1.2 * x.1.2).coeff 0 = 0
    rw [Polynomial.mul_coeff_zero, hx, mul_zero]

lemma mem_mFib_iff_bge1 (ex : Sec2Exports) (c : ℂ) (x : FibAlg c) :
    x ∈ mFib ex c ↔ Bge 1 x.1 := by
  constructor
  · intro hx
    refine ⟨fibAlg_le_bAlg ex c x.2, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have hd := fibAlg_deg0 ex c x
    have hx0 : x.1.2.coeff 0 = 0 := hx
    rw [hd, hx0, map_zero, map_zero]; rfl
  · intro hx
    have h0 := congrArg (fun w : TargetFib => w.2.coeff 0) (hx.2 0 (by omega))
    change x.1.2.coeff 0 = 0; simpa [targetFibComp] using h0

lemma mFib_pow_le_bge (ex : Sec2Exports) (c : ℂ) :
    ∀ (K : ℕ) {x : FibAlg c}, x ∈ (mFib ex c) ^ K → Bge K x.1
  | 0, x, _ => ⟨fibAlg_le_bAlg ex c x.2, fun _ hk => by omega⟩
  | K + 1, x, hx => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h1 := (mem_mFib_iff_bge1 ex c a).mp ha
      have h2 := mFib_pow_le_bge ex c K hb
      simpa [add_comm] using bge_mul h1 h2
    · intro a b ha hb; exact bge_add ha hb

def fibGen (c : ℂ) (i : Fin 20) : FibAlg c :=
  ⟨phiFib c (X i), ⟨X i, rfl⟩⟩

lemma fibGen_mem_mFib (ex : Sec2Exports) (c : ℂ) (i : Fin 20) : fibGen c i ∈ mFib ex c := by
  change (phiFib c (X i)).2.coeff 0 = 0
  simp [phiFib, phiFibGen]

lemma mem_mFib_sq_iff_bge2 (ex : Sec2Exports) (c : ℂ) (x : FibAlg c) :
    x ∈ (mFib ex c) ^ 2 ↔ Bge 2 x.1 := by
  classical
  refine ⟨mFib_pow_le_bge ex c 2, fun hx => ?_⟩
  rcases bAlg_eq_sum x.1 hx.1 with ⟨N, hN⟩
  have hcomp_mem : ∀ k : ℕ, ∃ y : FibAlg c, y ∈ (mFib ex c) ^ 2 ∧ y.1 = targetFibComp k x.1 := by
    intro k
    by_cases hk : k < 2
    · exact ⟨0, Submodule.zero_mem _, (hx.2 k hk).symm⟩
    · have hk2 : 2 ≤ k := by omega
      rcases ex.surj_ge2 hk2 c (targetFibComp k x.1)
        (fun ℓ => homogeneousComponent_isHomogeneous (3 * k) (x.1.1 ℓ))
        ⟨x.1.2.coeff k, rfl⟩ with ⟨g, hgh, hgeq⟩
      -- Every monomial `s` of `g` has degree `k ≥ 2`, so `phiFib c (monomial s a) ∈ (mFib c)^2`!
      have hmon : ∀ s ∈ g.support,
          (⟨phiFib c (monomial s (coeff s g)), ⟨_, rfl⟩⟩ : FibAlg c) ∈ (mFib ex c) ^ 2 := by
        intro s hs
        have hsd : ∑ i : Fin 20, s i = k := sum_eq_of_hom hgh (mem_support_iff.mp hs)
        obtain ⟨i0, _, hi0⟩ : ∃ i ∈ Finset.univ, s i ≠ 0 := by
          by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsd; omega
        let s1 : Fin 20 →₀ ℕ := s - Finsupp.single i0 1
        have hs_split : s = Finsupp.single i0 1 + s1 := by
          ext j; simp only [s1, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; have := Nat.pos_of_ne_zero hi0; omega
          · omega
        have hs1_sum : ∑ i : Fin 20, s1 i = k - 1 := by
          have h1 : ∑ i : Fin 20, (Finsupp.single i0 1 i + s1 i) = k := by
            rw [← hsd]; exact Finset.sum_congr rfl fun i _ => by
              have := congrArg (fun f : Fin 20 →₀ ℕ => f i) hs_split; simpa using this.symm
          simp only [Finset.sum_add_distrib, Finsupp.single_apply, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte] at h1
          omega
        obtain ⟨i1, _, hi1⟩ : ∃ i ∈ Finset.univ, s1 i ≠ 0 := by
          by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hs1_sum; omega
        let s2 : Fin 20 →₀ ℕ := s1 - Finsupp.single i1 1
        have hs1_split : s1 = Finsupp.single i1 1 + s2 := by
          ext j; simp only [s2, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; have := Nat.pos_of_ne_zero hi1; omega
          · omega
        have hfac : monomial s (coeff s g) =
            X i0 * (X i1 * monomial s2 (coeff s g)) := by
          have hx : ∀ i : Fin 20,
            (X i : BaseRing 20) = monomial (Finsupp.single i 1) 1 := fun _ => rfl
          rw [hx i0, hx i1, monomial_mul, monomial_mul, one_mul, one_mul, ← hs1_split, ← hs_split]
        let r2 : FibAlg c := ⟨phiFib c (monomial s2 (coeff s g)), ⟨_, rfl⟩⟩
        have heq_el : (⟨phiFib c (monomial s (coeff s g)), ⟨_, rfl⟩⟩ : FibAlg c) =
            r2 * (fibGen c i0 * fibGen c i1) := by
          apply Subtype.ext; change phiFib c (monomial s (coeff s g)) = _
          rw [hfac, map_mul, map_mul]; dsimp [r2, fibGen]; ring
        rw [heq_el, sq]
        exact Ideal.mul_mem_left _ r2
          (Ideal.mul_mem_mul (fibGen_mem_mFib ex c i0) (fibGen_mem_mFib ex c i1))
      refine ⟨∑ s ∈ g.support.attach, ⟨phiFib c (monomial s.1 (coeff s.1 g)), ⟨_, rfl⟩⟩,
        Submodule.sum_mem _ fun s _ => hmon s.1 s.2, ?_⟩
      rw [← hgeq]
      conv_rhs => rw [g.as_sum, map_sum]
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_attach g.support fun s => phiFib c (monomial s (coeff s g))
  choose y hy_mem hy_eq using hcomp_mem
  have hxeq : x = ∑ k ∈ Finset.range N, y k := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp_rw [hy_eq]; exact hN
  rw [hxeq]
  exact Submodule.sum_mem _ fun k _ => hy_mem k

/-- Conductor `{x ∈ FibAlg c | ∀ b ∈ BAlg, x * b ∈ FibAlg c}`: its radical is `mFib c`! -/
def condFib (c : ℂ) : Ideal (FibAlg c) where
  carrier := {x | ∀ b : TargetFib, b ∈ BAlg → x.1 * b ∈ FibAlg c}
  add_mem' {x y} hx hy b hb := by
    change (x.1 + y.1) * b ∈ FibAlg c; rw [add_mul]; exact (FibAlg c).add_mem (hx b hb) (hy b hb)
  zero_mem' b _ := by change 0 * b ∈ FibAlg c; rw [zero_mul]; exact (FibAlg c).zero_mem
  smul_mem' r {x} hx b hb := by
    change (r.1 * x.1) * b ∈ FibAlg c; rw [mul_assoc]
    exact (FibAlg c).mul_mem r.2 (hx b hb)

lemma mem_condFib_of_bge2 (ex : Sec2Exports) (c : ℂ) {x : FibAlg c} (hx : Bge 2 x.1) :
    x ∈ condFib c := fun b hb =>
  bge2_mem_fibAlg ex c (by simpa using bge_mul hx (⟨hb, fun _ h => by omega⟩ : Bge 0 b))

lemma radical_condFib (ex : Sec2Exports) (c : ℂ) : (condFib c).radical = mFib ex c := by
  ext x; constructor
  · rintro ⟨m, hm⟩
    let a : ℂ := x.1.2.coeff 0
    change a = 0
    have hxm : ∀ k : ℕ, (x ^ k).1.2.coeff 0 = a ^ k := fun k => by
      induction k with
      | zero => change (1 : Polynomial ℂ).coeff 0 = a ^ 0; simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        change ((x ^ m).1.2 * x.1.2).coeff 0 = a ^ m * a
        rw [Polynomial.mul_coeff_zero, ih]
    let b0 : TargetFib := (fun ℓ => if ℓ = 0 then 1 else 0, 0)
    have hb0 : b0 ∈ BAlg := fun ℓ => by
      dsimp [b0]; split_ifs; · exact Ver3.one_mem
      · exact Ver3.zero_mem
    have hprod : (x ^ m).1 * b0 ∈ FibAlg c := hm b0 hb0
    have hd0 := fibAlg_deg0 ex c ⟨(x ^ m).1 * b0, hprod⟩
    have hsnd : ((x ^ m).1 * b0).2.coeff 0 = 0 := by simp [b0]
    rw [hsnd] at hd0
    have hfst := congrArg (coeff 0) (congrFun (congrArg Prod.fst hd0) 0)
    have hxm0 := congrArg (coeff 0) (congrFun (congrArg Prod.fst (fibAlg_deg0 ex c (x ^ m))) 0)
    have hdz : Finsupp.degree (0 : Fin 2 →₀ ℕ) = 0 := rfl
    simp only [targetFibComp, coeff_homogeneousComponent, hdz, Nat.mul_zero, ↓reduceIte,
      hxm m, Prod.fst_mul, Pi.mul_apply, b0, mul_one, map_zero, coeff_zero, coeff_C,
      ↓reduceIte] at hfst hxm0
    exact IsReduced.eq_zero a ⟨m, hxm0.symm.trans hfst⟩
  · intro hx
    have h1 : Bge 1 x.1 := (mem_mFib_iff_bge1 ex c x).mp hx
    have h2 : Bge 2 (x ^ 2).1 := by rw [sq]; exact bge_mul h1 h1
    exact ⟨2, mem_condFib_of_bge2 ex c h2⟩

/-! ### 3. The 7 minimal primes of `FibAlg c` (`none` = point, `some ℓ` = line `ℓ`) -/

abbrev CompIdx : Type := Option (Fin 6)

def pComp (c : ℂ) : CompIdx → Ideal (FibAlg c)
  | none =>
    { carrier := {x | x.1.2 = 0}
      add_mem' := fun {x y} hx hy => by change x.1.2 + y.1.2 = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx => by change r.1.2 * x.1.2 = 0; rw [hx, mul_zero] }
  | some ℓ =>
    { carrier := {x | x.1.1 ℓ = 0}
      add_mem' := fun {x y} hx hy => by change x.1.1 ℓ + y.1.1 ℓ = 0; rw [hx, hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx => by change r.1.1 ℓ * x.1.1 ℓ = 0; rw [hx, mul_zero] }

def projPt (c : ℂ) : FibAlg c →ₐ[ℂ] Polynomial ℂ where
  toFun x := x.1.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def projLine (ex : Sec2Exports) (c : ℂ) (ℓ : Fin 6) : FibAlg c →ₐ[ℂ] Ver3 where
  toFun x := ⟨x.1.1 ℓ, fibAlg_le_bAlg ex c x.2 ℓ⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma projPt_surjective (c : ℂ) : Function.Surjective (projPt c) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨x, rfl⟩; rcases hq with ⟨y, rfl⟩
    exact ⟨x + y, map_add _ x y⟩
  | monomial k a =>
    have hx : projPt c (fibGen c 0) = Polynomial.X := by
      have hfg : fibGen c 0 = ⟨phiFibGen c 0, ⟨X 0, by simp [phiFib]⟩⟩ := by
        apply Subtype.ext; simp [fibGen, phiFib]
      rw [hfg]; change (phiFibGen c 0).2 = Polynomial.X
      simp [phiFibGen, cubTuple, Fin.prod_univ_four, ptCoord]
    refine ⟨algebraMap ℂ (FibAlg c) a * fibGen c 0 ^ k, ?_⟩
    rw [map_mul, AlgHom.commutes, Polynomial.algebraMap_eq, map_pow, hx,
      Polynomial.C_mul_X_pow_eq_monomial]

lemma exists_fib_line_z (ex : Sec2Exports) (c : ℂ) (ℓ : Fin 6) (j : Fin 4) :
    ∃ x ∈ mFib ex c, projLine ex c ℓ x = verZ j := by
  let F : MvPolynomial (Fin 4) ℂ :=
    if ℓ = 0 then X 2 ^ (3 - j.1) * X 3 ^ j.1 else X 0 ^ (3 - j.1) * X 1 ^ j.1
  have hF : F.IsHomogeneous 3 := by
    have hj := j.2
    dsimp only [F]; split_ifs
    · convert ((isHomogeneous_X ℂ (2 : Fin 4)).pow (3 - j.1)).mul
        ((isHomogeneous_X ℂ (3 : Fin 4)).pow j.1) using 1; omega
    · convert ((isHomogeneous_X ℂ (0 : Fin 4)).pow (3 - j.1)).mul
        ((isHomogeneous_X ℂ (1 : Fin 4)).pow j.1) using 1; omega
  rcases ex.ver3_surj 1 F (by simpa using hF) with ⟨g, hgh, hgv⟩
  refine ⟨⟨phiFib c g, ⟨g, rfl⟩⟩, ?_, Subtype.ext ?_⟩
  · change (phiFib c g).2.coeff 0 = 0
    rw [ex.phiFib_ver3 c g 1 hgh]; simp
  · change (phiFib c g).1 ℓ = X 0 ^ (3 - j.1) * X 1 ^ j.1
    rw [ex.phiFib_ver3 c g 1 hgh, hgv]
    fin_cases ℓ <;> simp [F, evalLine, lineCoord]

lemma projLine_surjective (ex : Sec2Exports) (c : ℂ) (ℓ : Fin 6) :
    Function.Surjective (projLine ex c ℓ) := by
  intro v
  rcases v with ⟨p, hp⟩
  classical
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (hs : s ∈ p.support),
      (⟨monomial s (coeff s p), fun t ht => by
        rw [coeff_monomial] at ht; split_ifs at ht with h
        · subst h; exact hp s (mem_support_iff.mp hs)
        · exact absurd rfl ht⟩ : Ver3) ∈
        (projLine ex c ℓ).range := by
    intro s hs
    rcases hp s (mem_support_iff.mp hs) with ⟨k, hk⟩
    have hmon_eq : monomial s (coeff s p) = C (coeff s p) * (X 0 ^ s 0 * X 1 ^ s 1) := by
      rw [monomial_eq_C_mul_prod', Fin.prod_univ_two]
    rcases k with _ | _ | k2
    · have hs0 : s 0 = 0 ∧ s 1 = 0 := by omega
      refine ⟨algebraMap ℂ (FibAlg c) (coeff s p), Subtype.ext ?_⟩
      change C (coeff s p) = monomial s (coeff s p)
      rw [hmon_eq, hs0.1, hs0.2]; simp
    · have hj : s 1 < 4 := by omega
      rcases exists_fib_line_z ex c ℓ ⟨s 1, hj⟩ with ⟨x, _, hx⟩
      refine ⟨algebraMap ℂ (FibAlg c) (coeff s p) * x, Subtype.ext ?_⟩
      change (projLine ex c ℓ (algebraMap ℂ (FibAlg c) (coeff s p) * x)).1 = _
      rw [map_mul, AlgHom.commutes, hx]
      change C (coeff s p) * (X 0 ^ (3 - s 1) * X 1 ^ s 1) = monomial s (coeff s p)
      rw [hmon_eq, show 3 - s 1 = s 0 by omega]
    · let z : TargetFib := (fun ℓ' => if ℓ' = ℓ then monomial s (coeff s p) else 0, 0)
      have hzb : Bge 2 z := by
        refine ⟨fun ℓ' => ?_, fun m hm => ?_⟩
        · dsimp [z]; split_ifs
          · exact mem_ver3_of_hom (k := k2 + 2)
              (hom_monomial_of_sum s _ (by rw [Fin.sum_univ_two]; exact hk))
          · exact Ver3.zero_mem
        · refine Prod.ext (funext fun ℓ' => ?_) (by simp [targetFibComp, z])
          dsimp [targetFibComp, z]; split_ifs
          · exact homComp_zero_of_ne
              (hom_monomial_of_sum s _ (by simpa [Fin.sum_univ_two] using hk))
              (by intro h; omega)
          · exact map_zero _
      exact ⟨⟨z, bge2_mem_fibAlg ex c hzb⟩, Subtype.ext (if_pos rfl)⟩
  have hsum_mem : (∑ s ∈ p.support.attach,
      (⟨monomial s.1 (coeff s.1 p), fun t ht => by
        rw [coeff_monomial] at ht; split_ifs at ht with h
        · subst h; exact hp s.1 (mem_support_iff.mp s.2)
        · exact absurd rfl ht⟩ : Ver3)) ∈
      (projLine ex c ℓ).range :=
    Subalgebra.sum_mem _ fun s _ => hmon s.1 s.2
  have hveq : (⟨p, hp⟩ : Ver3) = ∑ s ∈ p.support.attach,
      (⟨monomial s.1 (coeff s.1 p), fun t ht => by
        rw [coeff_monomial] at ht; split_ifs at ht with h
        · subst h; exact hp s.1 (mem_support_iff.mp s.2)
        · exact absurd rfl ht⟩ : Ver3) := by
    apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
    change p = _; conv_lhs => rw [p.as_sum]
    exact (Finset.sum_attach p.support fun s => monomial s (coeff s p)).symm
  rw [hveq]; exact hsum_mem

lemma quotEquiv_pt (c : ℂ) :
    Nonempty ((FibAlg c ⧸ pComp c none) ≃ₐ[ℂ] Polynomial ℂ) := by
  have hker : RingHom.ker (projPt c).toRingHom = pComp c none := rfl
  exact ⟨hker ▸ Ideal.quotientKerAlgEquivOfSurjective (projPt_surjective c)⟩

lemma quotEquiv_line (ex : Sec2Exports) (c : ℂ) (ℓ : Fin 6) :
    Nonempty ((FibAlg c ⧸ pComp c (some ℓ)) ≃ₐ[ℂ] Ver3) := by
  have hker : RingHom.ker (projLine ex c ℓ).toRingHom = pComp c (some ℓ) := by
    ext x; exact Subtype.ext_iff
  exact ⟨hker ▸ Ideal.quotientKerAlgEquivOfSurjective (projLine_surjective ex c ℓ)⟩

def sepComp (ex : Sec2Exports) (c : ℂ) : CompIdx → FibAlg c
  | none =>
    ⟨(0, Polynomial.X ^ 2), bge2_mem_fibAlg ex c
      ⟨fun _ => Ver3.zero_mem, fun k hk => Prod.ext (funext fun _ => by simp [targetFibComp])
        (by rw [show (Polynomial.X : Polynomial ℂ) ^ 2 = Polynomial.monomial 2 1 by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]]
            simp [targetFibComp, Polynomial.coeff_monomial, show 2 ≠ k by omega])⟩⟩
  | some ℓ =>
    ⟨(fun ℓ' => if ℓ' = ℓ then X 0 ^ 6 else 0, 0), bge2_mem_fibAlg ex c
      ⟨fun ℓ' => by
        dsimp only; split_ifs
        · exact mem_ver3_of_hom (k := 2) (by simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 6)
        · exact Ver3.zero_mem,
       fun k hk => Prod.ext (funext fun ℓ' => by
        dsimp only [targetFibComp]; split_ifs
        · exact homComp_zero_of_ne (d := 6)
            (by simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 6) (by omega)
        · simp) (by simp [targetFibComp])⟩⟩

lemma sepComp_not_mem (ex : Sec2Exports) (c : ℂ) (u : CompIdx) :
    sepComp ex c u ∉ pComp c u := by
  cases u with
  | none => exact pow_ne_zero 2 Polynomial.X_ne_zero
  | some ℓ =>
    change (if ℓ = ℓ then (X 0 : MvPolynomial (Fin 2) ℂ) ^ 6 else 0) ≠ 0
    rw [if_pos rfl]; exact pow_ne_zero 6 (X_ne_zero 0)

lemma sepComp_mem_of_ne (ex : Sec2Exports) (c : ℂ) {u v : CompIdx} (h : u ≠ v) :
    sepComp ex c u ∈ pComp c v := by
  cases u <;> cases v
  · exact absurd rfl h
  · rfl
  · rfl
  · rename_i ℓ ℓ'
    change (if ℓ' = ℓ then (X 0 : MvPolynomial (Fin 2) ℂ) ^ 6 else 0) = 0
    exact if_neg (fun he => h (by rw [he]))

lemma sepComp_mul_eq_zero (ex : Sec2Exports) (c : ℂ) (u : CompIdx) {x : FibAlg c}
    (hx : x ∈ pComp c u) : sepComp ex c u * x = 0 := by
  apply Subtype.ext
  cases u with
  | none =>
    have hx' : x.1.2 = 0 := hx
    exact Prod.ext (funext fun _ => by simp [sepComp]) (by change _ * x.1.2 = 0; rw [hx', mul_zero])
  | some ℓ =>
    have hx' : x.1.1 ℓ = 0 := hx
    refine Prod.ext (funext fun ℓ' => ?_) (by change 0 * x.1.2 = 0; rw [zero_mul])
    change (if ℓ' = ℓ then (X 0 : MvPolynomial (Fin 2) ℂ) ^ 6 else 0) * x.1.1 ℓ' = 0
    split_ifs with h
    · subst h; rw [hx', mul_zero]
    · rw [zero_mul]

lemma pComp_isPrime (ex : Sec2Exports) (c : ℂ) (u : CompIdx) : (pComp c u).IsPrime := by
  cases u with
  | none =>
    refine ⟨fun h1 => sepComp_not_mem ex c none (h1 ▸ Submodule.mem_top), fun {x y} hxy => ?_⟩
    exact mul_eq_zero.mp hxy
  | some ℓ =>
    refine ⟨fun h1 => sepComp_not_mem ex c (some ℓ) (h1 ▸ Submodule.mem_top), fun {x y} hxy => ?_⟩
    exact mul_eq_zero.mp hxy

lemma pComp_injective (ex : Sec2Exports) (c : ℂ) : Function.Injective (pComp c) := by
  intro u v huv; by_contra hne
  exact sepComp_not_mem ex c u (huv.symm ▸ sepComp_mem_of_ne ex c hne)

def IsMinPrime {R : Type} [CommRing R] (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → Q = P

lemma isMinPrime_iff_pComp (ex : Sec2Exports) (c : ℂ) (P : Ideal (FibAlg c)) :
    IsMinPrime P ↔ ∃ u : CompIdx, P = pComp c u := by
  have hex_le : ∀ I : Ideal (FibAlg c), I.IsPrime → ∃ u : CompIdx, pComp c u ≤ I := by
    intro I hI; by_contra hall; push Not at hall
    choose y hy_p hy_not using fun u => Set.not_subset.mp (hall u)
    have hprod_zero : ∏ u : CompIdx, y u = 0 := by
      apply Subtype.ext
      refine Prod.ext (funext fun ℓ => ?_) ?_
      · change (∏ u : CompIdx, (y u).1.1 ℓ) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ (some ℓ)) (hy_p (some ℓ))
      · change (∏ u : CompIdx, (y u).1.2) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ none) (hy_p none)
    have hmem : ∏ u : CompIdx, y u ∈ I := hprod_zero ▸ I.zero_mem
    obtain ⟨u, _, hu⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hy_not u hu
  constructor
  · rintro ⟨hP, hmin⟩
    rcases hex_le P hP with ⟨u, hu⟩
    exact ⟨u, (hmin _ (pComp_isPrime ex c u) hu).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨pComp_isPrime ex c u, fun Q hQ hle => ?_⟩
    rcases hex_le Q hQ with ⟨v, hv⟩
    have hvu : v = u := by
      by_contra hne
      exact sepComp_not_mem ex c u (hv.trans hle (sepComp_mem_of_ne ex c (Ne.symm hne)))
    subst hvu
    exact le_antisymm hle hv

/-! ### 4. Non-isomorphism `IsEmpty (FibAlg 0 ≃ₐ[ℂ] FibAlg 1)` -/

/-- Any homogeneous cubic in `ℂ[x₀, x₁, x₂, x₃]` vanishing on 4 of the 6 lines vanishes at
`P(0) = (1, 0, 4, 0)`. -/
lemma eval_pt0_eq_zero_of_four_lines {G : MvPolynomial (Fin 4) ℂ} (hG : G.IsHomogeneous 3)
    (S : Finset (Fin 6)) (hSc : S.card = 4) (hvan : ∀ ℓ ∈ S, evalLine ℂ ℓ G = 0) :
    aeval (ptCoord (0 : ℂ)) G = 0 := by
  classical
  let uni : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial ℂ := aeval ![1, 0, Polynomial.X, 0]
  set p : Polynomial ℂ := uni G
  have hdeg : p.natDegree ≤ 3 := by
    dsimp only [p, uni]; rw [G.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs => ?_)
    have hsd := sum_eq_of_hom hG (mem_support_iff.mp hs)
    dsimp only [Function.comp_apply]
    rw [Fin.sum_univ_four] at hsd
    rw [monomial_eq_C_mul_prod', map_mul, algHom_C, Polynomial.algebraMap_eq, map_prod,
      Fin.prod_univ_four]
    simp only [map_pow, aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_pow, one_mul]
    by_cases h13 : s 1 = 0 ∧ s 3 = 0
    · rw [h13.1, h13.2, pow_zero, one_mul, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
      exact le_trans (Polynomial.natDegree_monomial_le (a := coeff s G) (m := s 2)) (by omega)
    · have hz : (0 : Polynomial ℂ) ^ s 1 = 0 ∨ (0 : Polynomial ℂ) ^ s 3 = 0 := by
        rcases (show s 1 ≠ 0 ∨ s 3 ≠ 0 by omega) with h1 | h3
        · exact Or.inl (zero_pow h1)
        · exact Or.inr (zero_pow h3)
      rcases hz with h | h <;> simp [h]
  have hcoeff3 : p.coeff 3 = aeval (![0, 0, 1, 0] : Fin 4 → ℂ) G := by
    dsimp only [p, uni]; rw [G.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsd := sum_eq_of_hom hG (mem_support_iff.mp hs)
    rw [Fin.sum_univ_four] at hsd
    rw [monomial_eq_C_mul_prod', map_mul, map_mul, algHom_C, algHom_C, Polynomial.algebraMap_eq,
      Algebra.algebraMap_self, RingHom.id_apply, map_prod, map_prod, Fin.prod_univ_four,
      Fin.prod_univ_four]
    simp only [map_pow, aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_pow, one_mul, Polynomial.coeff_C_mul]
    by_cases h13 : s 1 = 0 ∧ s 3 = 0
    · rw [h13.1, h13.2, pow_zero, one_mul, mul_one, Polynomial.coeff_X_pow]
      by_cases hs2 : s 2 = 3
      · have hs0 : s 0 = 0 := by omega
        simp [hs2, hs0]
      · have hs0 : s 0 ≠ 0 := by omega
        simp [Ne.symm hs2, zero_pow hs0]
    · rcases (show s 1 ≠ 0 ∨ s 3 ≠ 0 by omega) with h1 | h3
      · simp [zero_pow h1]
      · simp [zero_pow h3]
  let mu : Fin 6 → ℂ := ![0, 0, 1, 2, 3, 5]
  have hroot : ∀ ℓ ∈ S, ℓ ≠ 0 → p.eval (mu ℓ) = 0 := by
    intro ℓ hℓ hℓ0
    have hev : (Polynomial.aeval (mu ℓ)).comp uni =
        (aeval (![1, 0] : Fin 2 → ℂ)).comp (evalLine ℂ ℓ) := by
      -- Simpler: use `Polynomial.aeval (mu ℓ)`!
      apply MvPolynomial.algHom_ext; intro r
      fin_cases ℓ
      · exact absurd rfl hℓ0
      all_goals fin_cases r <;> simp [uni, evalLine, lineCoord, mu]
    have h := AlgHom.congr_fun hev G
    simpa [p, hvan ℓ hℓ] using h
  have hp0 : p = 0 := by
    by_contra hpne
    let T : Finset (Fin 6) := S.erase 0
    have hmu_inj : Set.InjOn mu (T : Set (Fin 6)) := by
      intro a ha b hb hab
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      fin_cases a <;> fin_cases b <;>
        (first | rfl | exact absurd rfl ha0 | exact absurd rfl hb0 |
          (dsimp [mu] at hab; norm_num at hab))
    have hsub : T.image mu ⊆ p.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨ℓ, hℓ, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
      exact hroot ℓ (Finset.mem_of_mem_erase hℓ) (Finset.ne_of_mem_erase hℓ)
    have hcard_le : T.card ≤ p.natDegree := by
      calc T.card = (T.image mu).card := (Finset.card_image_of_injOn hmu_inj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    by_cases h0S : (0 : Fin 6) ∈ S
    · have hTc : T.card = 3 := by rw [Finset.card_erase_of_mem h0S, hSc]
      have hc3 : p.coeff 3 = 0 := by
        rw [hcoeff3]
        have hev0 : aeval (![0, 0, 1, 0] : Fin 4 → ℂ) G =
            aeval (![1, 0] : Fin 2 → ℂ) (evalLine ℂ 0 G) := by
          have : (aeval (![0, 0, 1, 0] : Fin 4 → ℂ) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ) =
              (aeval (![1, 0] : Fin 2 → ℂ)).comp (evalLine ℂ 0) := by
            apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [evalLine, lineCoord]
          exact AlgHom.congr_fun this G
        rw [hev0, hvan 0 h0S, map_zero]
      have hdeg2 : p.natDegree ≤ 2 := by
        by_contra hgt
        have hd3 : p.natDegree = 3 := by omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hpne (by rw [Polynomial.leadingCoeff, hd3, hc3])
      omega
    · have hTc : T.card = 4 := by dsimp [T]; rw [Finset.erase_eq_of_notMem h0S, hSc]
      omega
  have hev4 : aeval (ptCoord (0 : ℂ)) G = Polynomial.aeval (4 : ℂ) p := by
    have : (aeval (ptCoord (0 : ℂ)) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ) =
        (Polynomial.aeval (4 : ℂ)).comp uni := by
      apply MvPolynomial.algHom_ext; intro r; fin_cases r <;> simp [ptCoord, uni]
    exact AlgHom.congr_fun this G
  rw [hev4, hp0, map_zero]

lemma isEmpty_fibAlg0_equiv_fibAlg1 (ex : Sec2Exports) :
    IsEmpty (FibAlg 0 ≃ₐ[ℂ] FibAlg 1) := by
  classical
  refine ⟨fun φ => ?_⟩
  have hcomap_le : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (ψ : A ≃ₐ[ℂ] B) {P : Ideal A} {J : Ideal B},
      P ≤ Ideal.comap ψ.toAlgHom.toRingHom J → Ideal.comap ψ.symm.toAlgHom.toRingHom P ≤ J := by
    intro A B _ _ _ _ ψ P J h y hy
    simpa using (h hy : ψ (ψ.symm y) ∈ J)
  have hcomap_eq_inj : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (ψ : A ≃ₐ[ℂ] B) {J₁ J₂ : Ideal B},
      Ideal.comap ψ.toAlgHom.toRingHom J₁ = Ideal.comap ψ.toAlgHom.toRingHom J₂ → J₁ = J₂ := by
    intro A B _ _ _ _ ψ J₁ J₂ h
    refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
    · have h1 : ψ.symm y ∈ Ideal.comap ψ.toAlgHom.toRingHom J₁ := by
        change ψ (ψ.symm y) ∈ J₁; simpa using hy
      rw [h] at h1; simpa using (h1 : ψ (ψ.symm y) ∈ J₂)
    · have h1 : ψ.symm y ∈ Ideal.comap ψ.toAlgHom.toRingHom J₂ := by
        change ψ (ψ.symm y) ∈ J₂; simpa using hy
      rw [← h] at h1; simpa using (h1 : ψ (ψ.symm y) ∈ J₁)
  have hquot_of_comap : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (ψ : A ≃ₐ[ℂ] B) (P : Ideal A) (J : Ideal B),
      Ideal.comap ψ.toAlgHom.toRingHom J = P → Nonempty ((A ⧸ P) ≃ₐ[ℂ] (B ⧸ J)) := by
    intro A B _ _ _ _ ψ P J h
    let toQ : (A ⧸ P) →ₐ[ℂ] (B ⧸ J) :=
      Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ ℂ J).comp ψ.toAlgHom) fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← h] at hx; exact hx)
    let invQ : (B ⧸ J) →ₐ[ℂ] (A ⧸ P) :=
      Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ P).comp ψ.symm.toAlgHom) fun y hy =>
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [← h]; change ψ (ψ.symm y) ∈ J; rwa [ψ.apply_symm_apply])
    exact ⟨AlgEquiv.ofAlgHom toQ invQ
      (AlgHom.ext fun q => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk J (ψ (ψ.symm y)) = Ideal.Quotient.mk J y
        rw [ψ.apply_symm_apply])
      (AlgHom.ext fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk P (ψ.symm (ψ x)) = Ideal.Quotient.mk P x
        rw [ψ.symm_apply_apply])⟩
  -- `φ` transports minimal primes of `FibAlg 1` via `Ideal.comap φ` to minimal primes of `FibAlg
  -- 0`.
  have hcomap_min : ∀ v : CompIdx, ∃ u : CompIdx,
      Ideal.comap φ.toAlgHom.toRingHom (pComp 1 v) = pComp 0 u := by
    intro v
    refine (isMinPrime_iff_pComp ex 0 _).mp ⟨?_, fun Q hQ hle => ?_⟩
    · exact Ideal.IsPrime.comap (hK := pComp_isPrime ex 1 v) φ.toAlgHom.toRingHom
    · have hmapQ : (Ideal.comap φ.symm.toAlgHom.toRingHom Q).IsPrime :=
        Ideal.IsPrime.comap (hK := hQ) φ.symm.toAlgHom.toRingHom
      have heq := ((isMinPrime_iff_pComp ex 1 _).mpr ⟨v, rfl⟩).2 _ hmapQ (hcomap_le φ hle)
      refine le_antisymm hle ?_
      rw [← heq]; exact hcomap_le φ.symm le_rfl
  choose f hf using hcomap_min
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hv
    refine pComp_injective ex 1 (hcomap_eq_inj φ ?_)
    rw [hf, hf, hv]
  have hquot_eq : ∀ v : CompIdx,
      Nonempty ((FibAlg 0 ⧸ pComp 0 (f v)) ≃ₐ[ℂ] (FibAlg 1 ⧸ pComp 1 v)) :=
    fun v => hquot_of_comap φ (pComp 0 (f v)) (pComp 1 v) (hf v)
  have hf_none : f none = none := by
    rcases h : f none with _ | ℓ
    · rfl
    · have eQ := Classical.choice (hquot_eq none)
      rw [h] at eQ
      have eL := Classical.choice (quotEquiv_line ex 0 ℓ)
      have eP := Classical.choice (quotEquiv_pt 1)
      exact False.elim (isEmpty_ver3_equiv_poly.false (eL.symm.trans (eQ.trans eP)))
  have hf_some : ∀ ℓ' : Fin 6, ∃ ℓ : Fin 6, f (some ℓ') = some ℓ := by
    intro ℓ'
    rcases h : f (some ℓ') with _ | ℓ
    · exact absurd (hf_inj (h.trans hf_none.symm)) (by simp)
    · exact ⟨ℓ, rfl⟩
  choose g hg using hf_some
  -- Lift `φ` to an algebra equivalence `Φ : BAlg ≃ₐ[ℂ] BAlg` with `(Φ ⟨x.1, _⟩).1 = (φ x).1`!
  have hpt_equiv : ∃ ePt : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ,
      ∀ x : FibAlg 0, (φ x).1.2 = ePt x.1.2 := by
    have hmap : ∀ x : FibAlg 0, x ∈ pComp 0 none ↔ φ x ∈ pComp 1 none := fun x => by
      have hfn : Ideal.comap φ.toAlgHom.toRingHom (pComp 1 none) = pComp 0 none := by
        rw [hf none, hf_none]
      rw [← hfn]; exact Iff.rfl
    let toP : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
      { toFun := fun p => (φ (projPt_surjective 0 p).choose).1.2
        map_one' := by
          have hs := (projPt_surjective 0 1).choose_spec
          have hmem : (projPt_surjective 0 1).choose - 1 ∈ pComp 0 none := by
            change (projPt 0 _ - 1) = 0; rw [hs, sub_self]
          have h1 : (φ ((projPt_surjective 0 1).choose - 1)).1.2 = 0 := (hmap _).mp hmem
          rw [map_sub, map_one] at h1; exact sub_eq_zero.mp h1
        map_mul' := fun p q => by
          set xp := (projPt_surjective 0 p).choose
          set xq := (projPt_surjective 0 q).choose
          set xpq := (projPt_surjective 0 (p * q)).choose
          have hmem : xpq - xp * xq ∈ pComp 0 none := by
            change projPt 0 xpq - projPt 0 xp * projPt 0 xq = 0
            rw [(projPt_surjective 0 (p * q)).choose_spec,
              (projPt_surjective 0 p).choose_spec, (projPt_surjective 0 q).choose_spec, sub_self]
          have h1 : (φ (xpq - xp * xq)).1.2 = 0 := (hmap _).mp hmem
          rw [map_sub, map_mul] at h1; exact sub_eq_zero.mp h1
        map_zero' := by
          have hmem : (projPt_surjective 0 0).choose ∈ pComp 0 none :=
            (projPt_surjective 0 0).choose_spec
          exact (hmap _).mp hmem
        map_add' := fun p q => by
          set xp := (projPt_surjective 0 p).choose
          set xq := (projPt_surjective 0 q).choose
          set xpq := (projPt_surjective 0 (p + q)).choose
          have hmem : xpq - (xp + xq) ∈ pComp 0 none := by
            change projPt 0 xpq - (projPt 0 xp + projPt 0 xq) = 0
            rw [(projPt_surjective 0 (p + q)).choose_spec,
              (projPt_surjective 0 p).choose_spec, (projPt_surjective 0 q).choose_spec, sub_self]
          have h1 : (φ (xpq - (xp + xq))).1.2 = 0 := (hmap _).mp hmem
          rw [map_sub, map_add] at h1; exact sub_eq_zero.mp h1
        commutes' := fun a => by
          set xa := (projPt_surjective 0 (algebraMap ℂ (Polynomial ℂ) a)).choose
          have hmem : xa - algebraMap ℂ (FibAlg 0) a ∈ pComp 0 none := by
            change projPt 0 xa - algebraMap ℂ (Polynomial ℂ) a = 0
            rw [(projPt_surjective 0 _).choose_spec, sub_self]
          have h1 : (φ (xa - algebraMap ℂ (FibAlg 0) a)).1.2 = 0 := (hmap _).mp hmem
          rw [map_sub, AlgEquiv.commutes] at h1; exact sub_eq_zero.mp h1 }
    have htoP : ∀ x : FibAlg 0, toP x.1.2 = (φ x).1.2 := fun x => by
      have hmem : (projPt_surjective 0 x.1.2).choose - x ∈ pComp 0 none := by
        change projPt 0 _ - x.1.2 = 0; rw [(projPt_surjective 0 x.1.2).choose_spec, sub_self]
      have h1 : (φ ((projPt_surjective 0 x.1.2).choose - x)).1.2 = 0 := (hmap _).mp hmem
      rw [map_sub] at h1; exact sub_eq_zero.mp h1
    let invP : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
      { toFun := fun p => (φ.symm (projPt_surjective 1 p).choose).1.2
        map_one' := by
          have hmem : (projPt_surjective 1 1).choose - 1 ∈ pComp 1 none := by
            change projPt 1 _ - 1 = 0; rw [(projPt_surjective 1 1).choose_spec, sub_self]
          have h1 : (φ.symm ((projPt_surjective 1 1).choose - 1)).1.2 = 0 :=
            (hmap _).mpr (by rwa [φ.apply_symm_apply])
          rw [map_sub, map_one] at h1; exact sub_eq_zero.mp h1
        map_mul' := fun p q => by
          have hmem : (projPt_surjective 1 (p * q)).choose -
              (projPt_surjective 1 p).choose * (projPt_surjective 1 q).choose ∈ pComp 1 none := by
            change projPt 1 _ - projPt 1 _ * projPt 1 _ = 0
            rw [(projPt_surjective 1 (p * q)).choose_spec,
              (projPt_surjective 1 p).choose_spec, (projPt_surjective 1 q).choose_spec, sub_self]
          have h1 : (φ.symm _).1.2 = 0 := (hmap _).mpr (by rwa [φ.apply_symm_apply])
          rw [map_sub, map_mul] at h1; exact sub_eq_zero.mp h1
        map_zero' := (hmap _).mpr (by
          rw [φ.apply_symm_apply]
          exact (projPt_surjective 1 0).choose_spec)
        map_add' := fun p q => by
          have hmem : (projPt_surjective 1 (p + q)).choose -
              ((projPt_surjective 1 p).choose + (projPt_surjective 1 q).choose) ∈ pComp 1 none := by
            change projPt 1 _ - (projPt 1 _ + projPt 1 _) = 0
            rw [(projPt_surjective 1 (p + q)).choose_spec,
              (projPt_surjective 1 p).choose_spec, (projPt_surjective 1 q).choose_spec, sub_self]
          have h1 : (φ.symm _).1.2 = 0 := (hmap _).mpr (by rwa [φ.apply_symm_apply])
          rw [map_sub, map_add] at h1; exact sub_eq_zero.mp h1
        commutes' := fun a => by
          have hmem : (projPt_surjective 1 (algebraMap ℂ (Polynomial ℂ) a)).choose -
              algebraMap ℂ (FibAlg 1) a ∈ pComp 1 none := by
            change projPt 1 _ - algebraMap ℂ (Polynomial ℂ) a = 0
            rw [(projPt_surjective 1 _).choose_spec, sub_self]
          have h1 : (φ.symm _).1.2 = 0 := (hmap _).mpr (by rwa [φ.apply_symm_apply])
          rw [map_sub, AlgEquiv.commutes] at h1; exact sub_eq_zero.mp h1 }
    have hinvP : ∀ y : FibAlg 1, invP y.1.2 = (φ.symm y).1.2 := fun y => by
      have hmem : (projPt_surjective 1 y.1.2).choose - y ∈ pComp 1 none := by
        change projPt 1 _ - y.1.2 = 0; rw [(projPt_surjective 1 y.1.2).choose_spec, sub_self]
      have h1 : (φ.symm _).1.2 = 0 := (hmap _).mpr (by rwa [φ.apply_symm_apply])
      rw [map_sub] at h1; exact sub_eq_zero.mp h1
    refine ⟨AlgEquiv.ofAlgHom toP invP
      (AlgHom.ext fun p => by
        rcases projPt_surjective 1 p with ⟨y, rfl⟩
        change toP (invP y.1.2) = y.1.2; rw [hinvP, htoP, φ.apply_symm_apply])
      (AlgHom.ext fun p => by
        rcases projPt_surjective 0 p with ⟨x, rfl⟩
        change invP (toP x.1.2) = x.1.2; rw [htoP, hinvP, φ.symm_apply_apply]),
      fun x => (htoP x).symm⟩
  -- Exact same factor lifting for each line `ℓ' : Fin 6`: `g ℓ' ↦ ℓ'`.
  have hline_surj : ∀ ℓ' : Fin 6, ∃ toL : Ver3 → Ver3, Function.Surjective toL ∧
      (∀ a b : Ver3, toL (a * b) = toL a * toL b) ∧
      ∀ x : FibAlg 0, (φ x).1.1 ℓ' = (toL ⟨x.1.1 (g ℓ'), fibAlg_le_bAlg ex 0 x.2 (g ℓ')⟩).1 := by
    intro ℓ'
    have hmap : ∀ x : FibAlg 0, x ∈ pComp 0 (some (g ℓ')) ↔ φ x ∈ pComp 1 (some ℓ') := fun x => by
      rw [← hg ℓ', ← hf (some ℓ')]; rfl
    let surj0 := projLine_surjective ex 0 (g ℓ')
    let toL : Ver3 → Ver3 := fun v => projLine ex 1 ℓ' (φ (surj0 v).choose)
    have htoL : ∀ x : FibAlg 0, toL (projLine ex 0 (g ℓ') x) = projLine ex 1 ℓ' (φ x) := fun x => by
      apply Subtype.ext
      have hmem : (surj0 (projLine ex 0 (g ℓ') x)).choose - x ∈ pComp 0 (some (g ℓ')) := by
        have hs := congrArg Subtype.val (surj0 (projLine ex 0 (g ℓ') x)).choose_spec
        exact sub_eq_zero.mpr hs
      have h1 : (φ _).1.1 ℓ' = 0 := (hmap _).mp hmem
      rw [map_sub] at h1; exact sub_eq_zero.mp h1
    refine ⟨toL, fun w => ?_, fun a b => ?_, fun x => (congrArg Subtype.val (htoL x)).symm⟩
    · rcases projLine_surjective ex 1 ℓ' w with ⟨y, rfl⟩
      exact ⟨projLine ex 0 (g ℓ') (φ.symm y), by rw [htoL, φ.apply_symm_apply]⟩
    · rcases surj0 a with ⟨xa, rfl⟩; rcases surj0 b with ⟨xb, rfl⟩
      rw [← map_mul, htoL, htoL, htoL, map_mul, map_mul]
  rcases hpt_equiv with ⟨ePt, hePt⟩
  choose toL htoL_surj htoL_mul htoL_eq using hline_surj
  -- Therefore `φ` preserves `condFib`, hence its radical `mFib`, hence `mFib ^ 2`!
  have hcond_iff : ∀ x : FibAlg 0, x ∈ condFib 0 ↔ φ x ∈ condFib 1 := by
    intro x
    have hΦ : ∀ b0 : TargetFib, (hb0 : b0 ∈ BAlg) →
        ∃ b1 ∈ BAlg, (φ x).1 * b1 =
          (fun ℓ' => (toL ℓ' ⟨(x.1 * b0).1 (g ℓ'),
            BAlg.mul_mem (fibAlg_le_bAlg ex 0 x.2) hb0 (g ℓ')⟩).1,
           ePt (x.1 * b0).2) := by
      intro b0 hb0
      refine ⟨(fun ℓ' => (toL ℓ' ⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩).1, ePt b0.2),
        fun ℓ' => (toL ℓ' _).2, Prod.ext (funext fun ℓ' => ?_) ?_⟩
      · have hmul := htoL_mul ℓ'
          ⟨x.1.1 (g ℓ'), fibAlg_le_bAlg ex 0 x.2 (g ℓ')⟩ ⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩
        -- use exact same `toL ℓ'`!
        change (φ x).1.1 ℓ' * (toL ℓ' _).1 = (toL ℓ' _).1
        rw [htoL_eq ℓ' x]; exact (congrArg Subtype.val hmul).symm
      · change (φ x).1.2 * ePt b0.2 = ePt (x.1.2 * b0.2)
        rw [hePt x, map_mul]
    have hg_inj : Function.Injective g := fun a b hab =>
      Option.some.inj (hf_inj (by rw [hg a, hg b, hab]))
    have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
    constructor
    · intro hx b1 hb1
      choose v hv using fun ℓ' => htoL_surj ℓ' ⟨b1.1 ℓ', hb1 ℓ'⟩
      obtain ⟨ginv, hginv_l, _⟩ := Function.bijective_iff_has_inverse.mp hg_bij
      let b0 : TargetFib := (fun ℓ => (v (ginv ℓ)).1, ePt.symm b1.2)
      have hb0 : b0 ∈ BAlg := fun ℓ => (v (ginv ℓ)).2
      let y0 : FibAlg 0 := ⟨x.1 * b0, hx b0 hb0⟩
      have heq : (φ y0).1 = (φ x).1 * b1 := by
        refine Prod.ext (funext fun ℓ' => ?_) ?_
        · rw [htoL_eq ℓ' y0]
          have hmul := htoL_mul ℓ'
            ⟨x.1.1 (g ℓ'), fibAlg_le_bAlg ex 0 x.2 (g ℓ')⟩ ⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩
          have hsub : (⟨(x.1 * b0).1 (g ℓ'), fibAlg_le_bAlg ex 0 y0.2 (g ℓ')⟩ : Ver3) =
              ⟨x.1.1 (g ℓ'), fibAlg_le_bAlg ex 0 x.2 (g ℓ')⟩ * ⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩ :=
            Subtype.ext rfl
          rw [hsub, hmul, MulMemClass.coe_mul, ← htoL_eq ℓ' x]
          have hbv : (toL ℓ' ⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩).1 = b1.1 ℓ' := by
            have : (⟨b0.1 (g ℓ'), hb0 (g ℓ')⟩ : Ver3) = v ℓ' := by
              apply Subtype.ext; dsimp [b0]; rw [hginv_l ℓ']
            rw [this, hv ℓ']
          rw [hbv]; rfl
        · rw [hePt y0]; change ePt (x.1.2 * ePt.symm b1.2) = (φ x).1.2 * b1.2
          rw [map_mul, ePt.apply_symm_apply, hePt x]
      rw [← heq]; exact (φ y0).2
    · intro hx b0 hb0
      rcases hΦ b0 hb0 with ⟨b1, hb1, hprod⟩
      let y1 : FibAlg 1 := ⟨(φ x).1 * b1, hx b1 hb1⟩
      have heq : (φ.symm y1).1 = x.1 * b0 := by
        have hφ : (φ (φ.symm y1)).1 = y1.1 := by rw [φ.apply_symm_apply]
        refine Prod.ext (funext fun ℓ => ?_) ?_
        · obtain ⟨ℓ', rfl⟩ := hg_bij.2 ℓ
          have h1 := congrFun (congrArg Prod.fst hφ) ℓ'
          rw [htoL_eq ℓ' (φ.symm y1)] at h1
          have h2 := congrFun (congrArg Prod.fst hprod) ℓ'
          have htoL_inj : Function.Injective (toL ℓ') := by
            intro a b hab
            rcases projLine_surjective ex 0 (g ℓ') a with ⟨xa, rfl⟩
            rcases projLine_surjective ex 0 (g ℓ') b with ⟨xb, rfl⟩
            have hsub : (φ (xa - xb)).1.1 ℓ' = 0 := by
              rw [map_sub]; change (φ xa).1.1 ℓ' - (φ xb).1.1 ℓ' = 0
              rw [htoL_eq ℓ' xa, htoL_eq ℓ' xb]
              exact sub_eq_zero.mpr (congrArg Subtype.val hab)
            have h0 : xa - xb ∈ pComp 0 (some (g ℓ')) := by rw [← hg ℓ', ← hf (some ℓ')]; exact hsub
            exact Subtype.ext (sub_eq_zero.mp h0)
          have hinj := htoL_inj (Subtype.ext (h1.trans h2))
          exact congrArg Subtype.val hinj
        · have h1 := congrArg Prod.snd hφ
          rw [hePt (φ.symm y1)] at h1
          have h2 := congrArg Prod.snd hprod
          exact ePt.injective (h1.trans h2)
      rw [← heq]; exact (φ.symm y1).2
  have hm_iff : ∀ x : FibAlg 0, x ∈ mFib ex 0 ↔ φ x ∈ mFib ex 1 := by
    intro x
    rw [← radical_condFib ex 0, ← radical_condFib ex 1]
    constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
    · rw [← map_pow]; exact (hcond_iff (x ^ m)).mp hm
    · exact (hcond_iff (x ^ m)).mpr (by rwa [map_pow])
  have hmsq_map : ∀ x ∈ (mFib ex 0) ^ 2, φ x ∈ (mFib ex 1) ^ 2 := by
    intro x hx; rw [sq] at hx ⊢
    refine Submodule.mul_induction_on hx
      (fun a ha b hb => by rw [map_mul]; exact Ideal.mul_mem_mul ((hm_iff a).mp ha) ((hm_iff b).mp
        hb))
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  -- Construct the distinguishing cubic `F₁` in `FibAlg 1`!
  let F₁ : MvPolynomial (Fin 4) ℂ :=
    (X 3 - X 1) * (3 * X 1 * X 2 - 3 * X 0 * X 3 - X 1 * X 3)
  have hF₁_hom : F₁.IsHomogeneous 3 := by
    have h1 : (X 3 - X 1 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 3).sub (isHomogeneous_X ℂ 1)
    have hc3 : ∀ a b : Fin 4, (3 * X a * X b : MvPolynomial (Fin 4) ℂ).IsHomogeneous 2 := by
      intro a b
      rw [show (3 : MvPolynomial (Fin 4) ℂ) = C 3 from (map_ofNat C 3).symm]
      convert ((isHomogeneous_C (Fin 4) (3 : ℂ)).mul (isHomogeneous_X ℂ a)).mul
        (isHomogeneous_X ℂ b) using 1
    have h2 : (3 * X 1 * X 2 - 3 * X 0 * X 3 - X 1 * X 3 :
        MvPolynomial (Fin 4) ℂ).IsHomogeneous 2 :=
      ((hc3 1 2).sub (hc3 0 3)).sub ((isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 3))
    exact h1.mul h2
  let S₁ : Finset (Fin 6) := {0, 1, 2, 4}
  have hF₁_van : ∀ ℓ' ∈ S₁, evalLine ℂ ℓ' F₁ = 0 := by
    intro ℓ' hℓ'
    rcases (by simpa [S₁] using hℓ' : ℓ' = 0 ∨ ℓ' = 1 ∨ ℓ' = 2 ∨ ℓ' = 4) with
      rfl | rfl | rfl | rfl <;>
      (simp only [F₁, evalLine, lineCoord, map_mul, map_sub, map_ofNat, aeval_X,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  have hF₁_pt : aeval (ptCoord (1 : ℂ)) F₁ = -12 := by
    simp [F₁, ptCoord]; norm_num
  rcases ex.ver3_surj 1 F₁ (by simpa using hF₁_hom) with ⟨g₁, hg₁h, hg₁v⟩
  let y₁ : FibAlg 1 := ⟨phiFib 1 g₁, ⟨g₁, rfl⟩⟩
  have hy₁_m : y₁ ∈ mFib ex 1 := by
    change (phiFib 1 g₁).2.coeff 0 = 0
    rw [ex.phiFib_ver3 1 g₁ 1 hg₁h]; simp
  have hy₁_c1 : y₁.1.2.coeff 1 = -12 := by
    change (phiFib 1 g₁).2.coeff 1 = -12
    rw [ex.phiFib_ver3 1 g₁ 1 hg₁h, hg₁v, hF₁_pt, pow_one]; simp
  let x₀ : FibAlg 0 := φ.symm y₁
  have hφx : φ x₀ = y₁ := φ.apply_symm_apply y₁
  have hx₀_m : x₀ ∈ mFib ex 0 := (hm_iff x₀).mpr (hφx.symm ▸ hy₁_m)
  have hg_inj : Function.Injective g := fun a b hab =>
    Option.some.inj (hf_inj (by rw [hg a, hg b, hab]))
  let S₀ : Finset (Fin 6) := S₁.image g
  have hS₀_card : S₀.card = 4 := by
    rw [Finset.card_image_of_injective S₁ hg_inj]; rfl
  have hx₀_van : ∀ ℓ ∈ S₀, x₀.1.1 ℓ = 0 := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨ℓ', hℓ', rfl⟩
    change x₀ ∈ pComp 0 (some (g ℓ'))
    rw [← hg ℓ', ← hf (some ℓ')]
    change (φ x₀).1.1 ℓ' = 0
    rw [hφx]; change (phiFib 1 g₁).1 ℓ' = 0
    rw [ex.phiFib_ver3 1 g₁ 1 hg₁h, hg₁v]; exact hF₁_van ℓ' hℓ'
  rcases fibAlg_deg1 ex 0 x₀ with ⟨G₀, hG₀h, hG₀eq⟩
  have hG₀_van : ∀ ℓ ∈ S₀, evalLine ℂ ℓ G₀ = 0 := by
    intro ℓ hℓ
    have h1 := congrFun (congrArg Prod.fst hG₀eq) ℓ
    simpa [targetFibComp, hx₀_van ℓ hℓ] using h1.symm
  have hG₀_pt : aeval (ptCoord (0 : ℂ)) G₀ = 0 :=
    eval_pt0_eq_zero_of_four_lines hG₀h S₀ hS₀_card hG₀_van
  have hx₀_c0 : x₀.1.2.coeff 0 = 0 := hx₀_m
  have hx₀_c1 : x₀.1.2.coeff 1 = 0 := by
    have h1 := congrArg (fun w : TargetFib => w.2.coeff 1) hG₀eq
    simpa [targetFibComp, hG₀_pt] using h1
  have hzb : Bge 2 ((0, x₀.1.2) : TargetFib) := by
    refine ⟨fun _ => Ver3.zero_mem, fun k hk => ?_⟩
    refine Prod.ext (funext fun _ => by simp [targetFibComp]) ?_
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [targetFibComp, hx₀_c0, hx₀_c1]
  let z₀ : FibAlg 0 := ⟨(0, x₀.1.2), bge2_mem_fibAlg ex 0 hzb⟩
  have hz₀_sq : z₀ ∈ (mFib ex 0) ^ 2 := (mem_mFib_sq_iff_bge2 ex 0 z₀).mpr hzb
  have hdiff_pt : x₀ - z₀ ∈ pComp 0 none := by
    change x₀.1.2 - x₀.1.2 = 0; exact sub_self _
  have hφz_sq : φ z₀ ∈ (mFib ex 1) ^ 2 := hmsq_map z₀ hz₀_sq
  have hφz_c1 : (φ z₀).1.2.coeff 1 = 0 := by
    have hb2 := (mem_mFib_sq_iff_bge2 ex 1 (φ z₀)).mp hφz_sq
    have h1 := congrArg (fun w : TargetFib => w.2.coeff 1) (hb2.2 1 (by omega))
    simpa [targetFibComp] using h1
  have hφd_pt : (φ (x₀ - z₀)).1.2 = 0 := by
    change φ (x₀ - z₀) ∈ pComp 1 none
    have : x₀ - z₀ ∈ Ideal.comap φ.toAlgHom.toRingHom (pComp 1 none) := by
      rw [hf none, hf_none]; exact hdiff_pt
    exact this
  have hy₁_zero : y₁.1.2.coeff 1 = 0 := by
    have : y₁ = φ z₀ + φ (x₀ - z₀) := by rw [← map_add, add_sub_cancel, hφx]
    rw [this]; change ((φ z₀).1.2 + (φ (x₀ - z₀)).1.2).coeff 1 = 0
    rw [hφd_pt, add_zero, hφz_c1]
  rw [hy₁_c1] at hy₁_zero; norm_num at hy₁_zero

/-! ### 5. No rank-two derivation on `FibAlg 0` -/

/-- Step 5a: Every `ℂ`-derivation of `FibAlg 0` preserves all 7 minimal primes, `condFib 0`,
`mFib 0`, and `(mFib 0)^2`, and acts on degree 1 via a matrix `M ℓ` of `𝔤𝔩₂`-symmetric-cube form
on each line `ℓ` and a scalar `cpt` on the point. -/
def sym3Mat (p s r q : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![3 * p, 3 * r, 0, 0],
    ![q, 2 * p + s, 2 * r, 0],
    ![0, 2 * q, p + 2 * s, r],
    ![0, 0, 3 * q, 3 * s]]

lemma derivation_deg1_sym3 (ex : Sec2Exports) (D : Derivation ℂ (FibAlg 0) (FibAlg 0)) :
    (∀ x ∈ mFib ex 0, D x ∈ mFib ex 0) ∧
    (∀ x ∈ (mFib ex 0) ^ 2, D x ∈ (mFib ex 0) ^ 2) ∧
    ∃ (p s r q : Fin 6 → ℂ) (cpt : ℂ),
      (∀ x ∈ mFib ex 0, (D x).1.2.coeff 1 = cpt * x.1.2.coeff 1) ∧
      (∀ (x : FibAlg 0), x ∈ mFib ex 0 → ∀ (ℓ : Fin 6) (b : Fin 4),
        coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) ((D x).1.1 ℓ) =
          ∑ a : Fin 4,
            coeff (Finsupp.equivFunOnFinite.symm ![3 - a.1, a.1]) (x.1.1 ℓ) *
              sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a b) := by
  classical
  -- 1. `D` preserves every `pComp 0 u`.
  have hpres_p : ∀ (u : CompIdx) {x : FibAlg 0}, x ∈ pComp 0 u → D x ∈ pComp 0 u := by
    intro u x hx
    have hmul : D (sepComp ex 0 u * x) = 0 := by
      rw [sepComp_mul_eq_zero ex 0 u hx, map_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hmul
    have hmem : sepComp ex 0 u * D x ∈ pComp 0 u := by
      have : sepComp ex 0 u * D x = -(x * D (sepComp ex 0 u)) := eq_neg_of_add_eq_zero_left hmul
      rw [this, mul_comm]
      exact (pComp 0 u).neg_mem ((pComp 0 u).mul_mem_left _ hx)
    exact ((pComp_isPrime ex 0 u).mem_or_mem hmem).resolve_left (sepComp_not_mem ex 0 u)
  -- 2. Factor derivations `dPt` on `Polynomial ℂ` and `dLine ℓ` on `Ver3`.
  let dPt : Polynomial ℂ → Polynomial ℂ := fun f => (D (projPt_surjective 0 f).choose).1.2
  have hdPt_eq : ∀ x : FibAlg 0, dPt x.1.2 = (D x).1.2 := fun x => by
    have hmem : (projPt_surjective 0 x.1.2).choose - x ∈ pComp 0 none := by
      change projPt 0 _ - x.1.2 = 0; rw [(projPt_surjective 0 x.1.2).choose_spec, sub_self]
    have h1 : (D _).1.2 = 0 := hpres_p none hmem
    rw [map_sub] at h1; exact sub_eq_zero.mp h1
  have hdPt_leib : ∀ f g : Polynomial ℂ, dPt (f * g) = f * dPt g + g * dPt f := by
    intro f g
    rcases projPt_surjective 0 f with ⟨x, rfl⟩; rcases projPt_surjective 0 g with ⟨y, rfl⟩
    change dPt (x * y).1.2 = x.1.2 * dPt y.1.2 + y.1.2 * dPt x.1.2
    rw [hdPt_eq, hdPt_eq, hdPt_eq, Derivation.leibniz]; rfl
  let dLine (ℓ : Fin 6) (v : Ver3) : Ver3 :=
    projLine ex 0 ℓ (D (projLine_surjective ex 0 ℓ v).choose)
  have hdLine_eq : ∀ (ℓ : Fin 6) (x : FibAlg 0),
      dLine ℓ (projLine ex 0 ℓ x) = projLine ex 0 ℓ (D x) := fun ℓ x => by
    apply Subtype.ext
    have hmem : (projLine_surjective ex 0 ℓ (projLine ex 0 ℓ x)).choose - x ∈
        pComp 0 (some ℓ) :=
      sub_eq_zero.mpr (congrArg Subtype.val
        (projLine_surjective ex 0 ℓ (projLine ex 0 ℓ x)).choose_spec)
    have h1 : (D _).1.1 ℓ = 0 := hpres_p (some ℓ) hmem
    rw [map_sub] at h1; exact sub_eq_zero.mp h1
  have hdLine_leib : ∀ (ℓ : Fin 6) (a b : Ver3),
      dLine ℓ (a * b) = a * dLine ℓ b + b * dLine ℓ a := by
    intro ℓ a b
    rcases projLine_surjective ex 0 ℓ a with ⟨x, rfl⟩
    rcases projLine_surjective ex 0 ℓ b with ⟨y, rfl⟩
    rw [← map_mul, hdLine_eq, hdLine_eq, hdLine_eq, Derivation.leibniz, map_add,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  -- 3. `D` preserves `condFib 0`, hence `mFib 0 = (condFib 0).radical`, hence `(mFib 0)^2`!
  have hpres_cond : ∀ {x : FibAlg 0}, x ∈ condFib 0 → D x ∈ condFib 0 := by
    intro x hx b hb
    let y : FibAlg 0 := ⟨x.1 * b, hx b hb⟩
    let db : TargetFib := (fun ℓ => (dLine ℓ ⟨b.1 ℓ, hb ℓ⟩).1, dPt b.2)
    have hdb : db ∈ BAlg := fun ℓ => (dLine ℓ _).2
    have heq : (D x).1 * b = (D y).1 - x.1 * db := by
      refine Prod.ext (funext fun ℓ => ?_) ?_
      · have h1 := congrArg Subtype.val (hdLine_eq ℓ y)
        change (dLine ℓ (projLine ex 0 ℓ x * ⟨b.1 ℓ, hb ℓ⟩)).1 = (D y).1.1 ℓ at h1
        rw [hdLine_leib, hdLine_eq ℓ x] at h1
        change (D x).1.1 ℓ * b.1 ℓ = (D y).1.1 ℓ - x.1.1 ℓ * (dLine ℓ ⟨b.1 ℓ, hb ℓ⟩).1
        rw [← h1]; change _ = (x.1.1 ℓ * (dLine ℓ _).1 + b.1 ℓ * (D x).1.1 ℓ) - _; ring
      · have h1 := hdPt_eq y
        change dPt (x.1.2 * b.2) = (D y).1.2 at h1
        rw [hdPt_leib, hdPt_eq x] at h1
        change (D x).1.2 * b.2 = (D y).1.2 - x.1.2 * dPt b.2
        rw [← h1]; ring
    rw [heq]
    exact (FibAlg 0).sub_mem (D y).2 (hx db hdb)
  have hpres_m : ∀ x ∈ mFib ex 0, D x ∈ mFib ex 0 := by
    intro x hx
    have hx2 : x ^ 2 ∈ condFib 0 :=
      mem_condFib_of_bge2 ex 0 (mFib_pow_le_bge ex 0 2 (Ideal.pow_mem_pow hx 2))
    have hd1 : (2 : ℂ) • (x * D x) ∈ condFib 0 := by
      have h := hpres_cond hx2
      rw [sq, Derivation.leibniz, smul_eq_mul, ← two_smul ℂ (x * D x)] at h
      exact h
    have hxdx : x * D x ∈ condFib 0 := by
      have h2m : ((2 : ℂ)⁻¹ • (2 : ℂ) • (x * D x)) ∈ condFib 0 := by
        intro b hb
        have h' := hd1 b hb
        have heq : (((2 : ℂ)⁻¹ • (2 : ℂ) • (x * D x)).1 * b) =
            (2 : ℂ)⁻¹ • (((2 : ℂ) • (x * D x)).1 * b) := by
          change ((2 : ℂ)⁻¹ • ((2 : ℂ) • (x * D x)).1) * b = _; exact smul_mul_assoc _ _ _
        rw [heq]; exact (FibAlg 0).smul_mem h' (2 : ℂ)⁻¹
      rwa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] at h2m
    have hd2 : D x * D x + x * D (D x) ∈ condFib 0 := by
      have h := hpres_cond hxdx
      rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm] at h
    have hdx4 : D x ^ 4 ∈ condFib 0 := by
      have hid : D x ^ 4 = (D x * D x + x * D (D x)) * (D x * D x + x * D (D x)) -
          (2 * D x * D (D x)) * (x * D x) - (D (D x) * D (D x)) * x ^ 2 := by ring
      rw [hid]
      exact (condFib 0).sub_mem
        ((condFib 0).sub_mem ((condFib 0).mul_mem_left _ hd2) ((condFib 0).mul_mem_left _ hxdx))
        ((condFib 0).mul_mem_left _ hx2)
    rw [← radical_condFib ex 0]; exact ⟨4, hdx4⟩
  have hpres_msq : ∀ x ∈ (mFib ex 0) ^ 2, D x ∈ (mFib ex 0) ^ 2 := by
    intro x hx; rw [sq] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Submodule.add_mem _ (Ideal.mul_mem_mul ha (hpres_m b hb))
      (Ideal.mul_mem_mul hb (hpres_m a ha))
  -- 4. Action on point degree-1 component:
  let cpt : ℂ := (dPt Polynomial.X).coeff 1
  have hdPt_X0 : (dPt Polynomial.X).coeff 0 = 0 := by
    have hx : (fibGen 0 0).1.2 = Polynomial.X := by
      simp [fibGen, phiFib, phiFibGen, cubTuple, Fin.prod_univ_four, ptCoord]
    rw [← hx, hdPt_eq]; exact hpres_m _ (fibGen_mem_mFib ex 0 0)
  have hpt_act : ∀ x ∈ mFib ex 0, (D x).1.2.coeff 1 = cpt * x.1.2.coeff 1 := by
    intro x hx
    let a1 : ℂ := x.1.2.coeff 1
    let y : FibAlg 0 := x - algebraMap ℂ (FibAlg 0) a1 * fibGen 0 0
    have hxg : (fibGen 0 0).1.2 = Polynomial.X := by
      simp [fibGen, phiFib, phiFibGen, cubTuple, Fin.prod_univ_four, ptCoord]
    have hy0 : y.1.2.coeff 0 = 0 := by
      change (x.1.2 - Polynomial.C a1 * (fibGen 0 0).1.2).coeff 0 = 0
      rw [hxg, Polynomial.coeff_sub, hx]; simp
    have hy1 : y.1.2.coeff 1 = 0 := by
      change (x.1.2 - Polynomial.C a1 * (fibGen 0 0).1.2).coeff 1 = 0
      rw [hxg, Polynomial.coeff_sub]; simp [a1]
    have hzb : Bge 2 ((0, y.1.2) : TargetFib) :=
      ⟨fun _ => Ver3.zero_mem, fun k hk => Prod.ext (funext fun _ => by simp [targetFibComp])
        (by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
              simp [targetFibComp, hy0, hy1])⟩
    let z : FibAlg 0 := ⟨(0, y.1.2), bge2_mem_fibAlg ex 0 hzb⟩
    have hz_sq : z ∈ (mFib ex 0) ^ 2 := (mem_mFib_sq_iff_bge2 ex 0 z).mpr hzb
    have hdz_c1 : (D z).1.2.coeff 1 = 0 := by
      have hb := (mem_mFib_sq_iff_bge2 ex 0 (D z)).mp (hpres_msq z hz_sq)
      simpa [targetFibComp] using congrArg (fun w : TargetFib => w.2.coeff 1) (hb.2 1 (by omega))
    have hyz : y - z ∈ pComp 0 none := sub_self y.1.2
    have hdyz : (D (y - z)).1.2 = 0 := hpres_p none hyz
    have hdy_c1 : (D y).1.2.coeff 1 = 0 := by
      have : D y = D z + D (y - z) := by rw [← map_add, add_sub_cancel]
      rw [this]; change ((D z).1.2 + (D (y - z)).1.2).coeff 1 = 0; rw [hdyz, add_zero, hdz_c1]
    have hdx : D x = D y + a1 • D (fibGen 0 0) := by
      have : x = y + a1 • fibGen 0 0 := by simp [y, Algebra.smul_def]
      conv_lhs => rw [this, map_add, Derivation.map_smul]
    rw [hdx]; change ((D y).1.2 + a1 • (D (fibGen 0 0)).1.2).coeff 1 = cpt * a1
    rw [Polynomial.coeff_add, hdy_c1, zero_add, Polynomial.coeff_smul, smul_eq_mul,
      ← hdPt_eq, hxg, mul_comm]
  -- 5. Action on each line factor `ℓ : Fin 6`:
  let M (ℓ : Fin 6) (a b : Fin 4) : ℂ :=
    coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) (dLine ℓ (verZ a)).1
  have hdZ_c0 : ∀ (ℓ : Fin 6) (a : Fin 4), coeff 0 (dLine ℓ (verZ a)).1 = 0 := by
    intro ℓ a
    rcases exists_fib_line_z ex 0 ℓ a with ⟨x, hxm, hx⟩
    rw [← hx, hdLine_eq]
    have hb := (mem_mFib_iff_bge1 ex 0 (D x)).mp (hpres_m x hxm)
    have h0' := congrArg (coeff 0) (congrFun (congrArg Prod.fst (hb.2 0 (by omega))) ℓ)
    change coeff 0 ((D x).1.1 ℓ) = 0
    simpa [targetFibComp] using h0'
  have hdZ_hom3 : ∀ (ℓ : Fin 6) (a : Fin 4),
      homogeneousComponent 3 (dLine ℓ (verZ a)).1 =
        ∑ b : Fin 4, C (M ℓ a b) * (verZ b).1 := by
    intro ℓ a; ext s
    rw [coeff_homogeneousComponent, coeff_sum]
    simp only [coeff_C_mul]
    by_cases hsd : Finsupp.degree s = 3
    · rw [if_pos hsd]
      have hs01 : s 0 + s 1 = 3 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
          Fin.sum_univ_two] using hsd
      let b0 : Fin 4 := ⟨s 1, by omega⟩
      have hseq : s = Finsupp.equivFunOnFinite.symm ![3 - b0.1, b0.1] := by
        ext i; fin_cases i <;> simp [b0]; omega
      rw [Finset.sum_eq_single b0]
      · dsimp only [verZ]
        rw [hseq, coeff_uv', if_pos ⟨rfl, rfl⟩, mul_one]; rfl
      · intro b _ hb
        rw [hseq]; dsimp only [verZ]; rw [coeff_uv', if_neg, mul_zero]
        rintro ⟨_, h2⟩; exact hb (Fin.ext h2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hsd]; symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : coeff s (verZ b).1 = 0 := by
        by_contra hc
        have := sum_eq_of_hom (d := 3)
          (by dsimp [verZ]; convert hom_uv (3 - b.1) b.1 using 1; have := b.2; omega) hc
        apply hsd
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
          Fin.sum_univ_two] using this
      rw [h0, mul_zero]
  have hhom6_mul : ∀ (ℓ : Fin 6) (a b : Fin 4),
      homogeneousComponent 6 ((verZ a).1 * (dLine ℓ (verZ b)).1) =
        (verZ a).1 * ∑ j : Fin 4, C (M ℓ b j) * (verZ j).1 := by
    intro ℓ a b
    set w := dLine ℓ (verZ b)
    have hw_sum := ver3_eq_sum_3k w.2 (N := w.1.totalDegree + 1) (by omega)
    conv_lhs => rw [hw_sum, Finset.mul_sum, map_sum]
    have hw0 : homogeneousComponent 0 w.1 = 0 := by
      ext s; rw [coeff_homogeneousComponent, coeff_zero]
      split_ifs with h
      · have hs0 : s = 0 := by
          ext i
          have hsum : s 0 + s 1 = 0 := by
            simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
              Fin.sum_univ_two] using h
          fin_cases i <;> (dsimp; omega)
        rw [hs0]; exact hdZ_c0 ℓ b
      · rfl
    have hza : (verZ a).1.IsHomogeneous 3 := by
      dsimp [verZ]; convert hom_uv (3 - a.1) a.1 using 1; have := a.2; omega
    by_cases h1 : 1 ∈ Finset.range (w.1.totalDegree + 1)
    · rw [Finset.sum_eq_single 1]
      · rw [Nat.mul_one]
        have hself : homogeneousComponent 6 ((verZ a).1 * homogeneousComponent 3 w.1) =
            (verZ a).1 * homogeneousComponent 3 w.1 :=
          homComp_self (d := 6) (hza.mul (homogeneousComponent_isHomogeneous 3 w.1))
        rw [hself, hdZ_hom3 ℓ b]
      · intro k _ hk1
        rcases k with _ | k'
        · simp [hw0]
        · exact homComp_zero_of_ne
            (hza.mul (homogeneousComponent_isHomogeneous (3 * (k' + 1)) w.1)) (by omega)
      · exact fun h => absurd h1 h
    · have htd0 : w.1.totalDegree = 0 := by rw [Finset.mem_range, not_lt] at h1; omega
      have hh3 : homogeneousComponent 3 w.1 = 0 := homogeneousComponent_eq_zero 3 w.1 (by omega)
      rw [← hdZ_hom3 ℓ b, hh3, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k = 0 := by rw [Finset.mem_range] at hk; omega
      subst hk0; simp [hw0]
  let p (ℓ : Fin 6) : ℂ := M ℓ 0 0 / 3
  let s (ℓ : Fin 6) : ℂ := M ℓ 3 3 / 3
  let r (ℓ : Fin 6) : ℂ := M ℓ 0 1 / 3
  let q (ℓ : Fin 6) : ℂ := M ℓ 1 0
  have hM_eq : ∀ (ℓ : Fin 6) (a b : Fin 4),
      M ℓ a b = sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a b := by
    intro ℓ
    have hrel1 : verZ 0 * verZ 2 = verZ 1 * verZ 1 := Subtype.ext (by dsimp [verZ]; ring)
    have hrel2 : verZ 0 * verZ 3 = verZ 1 * verZ 2 := Subtype.ext (by dsimp [verZ]; ring)
    have hd1 := congrArg (fun v : Ver3 => homogeneousComponent 6 v.1) (congrArg (dLine ℓ) hrel1)
    simp only [hdLine_leib, AddMemClass.coe_add, MulMemClass.coe_mul, map_add, hhom6_mul] at hd1
    have hd2 := congrArg (fun v : Ver3 => homogeneousComponent 6 v.1) (congrArg (dLine ℓ) hrel2)
    simp only [hdLine_leib, AddMemClass.coe_add, MulMemClass.coe_mul, map_add, hhom6_mul] at hd2
    have hexp1 : ∀ m : ℕ, m ≤ 6 →
        coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])
          (C (M ℓ 2 0) * (X 0 ^ 6 * X 1 ^ 0) +
           C (M ℓ 2 1) * (X 0 ^ 5 * X 1 ^ 1) +
           C (M ℓ 2 2 + M ℓ 0 0) * (X 0 ^ 4 * X 1 ^ 2) +
           C (M ℓ 2 3 + M ℓ 0 1) * (X 0 ^ 3 * X 1 ^ 3) +
           C (M ℓ 0 2) * (X 0 ^ 2 * X 1 ^ 4) +
           C (M ℓ 0 3) * (X 0 ^ 1 * X 1 ^ 5)) =
        coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])
          (C (2 * M ℓ 1 0) * (X 0 ^ 5 * X 1 ^ 1) +
           C (2 * M ℓ 1 1) * (X 0 ^ 4 * X 1 ^ 2) +
           C (2 * M ℓ 1 2) * (X 0 ^ 3 * X 1 ^ 3) +
           C (2 * M ℓ 1 3) * (X 0 ^ 2 * X 1 ^ 4)) := by
      intro m _; convert congrArg (coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])) hd1 using 2
      · simp only [Fin.sum_univ_four, verZ, map_add]; norm_num; ring
      · simp only [Fin.sum_univ_four, verZ, map_mul, map_ofNat]; norm_num; ring
    have hexp2 : ∀ m : ℕ, m ≤ 6 →
        coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])
          (C (M ℓ 3 0) * (X 0 ^ 6 * X 1 ^ 0) +
           C (M ℓ 3 1) * (X 0 ^ 5 * X 1 ^ 1) +
           C (M ℓ 3 2) * (X 0 ^ 4 * X 1 ^ 2) +
           C (M ℓ 3 3 + M ℓ 0 0) * (X 0 ^ 3 * X 1 ^ 3) +
           C (M ℓ 0 1) * (X 0 ^ 2 * X 1 ^ 4) +
           C (M ℓ 0 2) * (X 0 ^ 1 * X 1 ^ 5) +
           C (M ℓ 0 3) * (X 0 ^ 0 * X 1 ^ 6)) =
        coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])
          (C (M ℓ 2 0) * (X 0 ^ 5 * X 1 ^ 1) +
           C (M ℓ 2 1 + M ℓ 1 0) * (X 0 ^ 4 * X 1 ^ 2) +
           C (M ℓ 2 2 + M ℓ 1 1) * (X 0 ^ 3 * X 1 ^ 3) +
           C (M ℓ 2 3 + M ℓ 1 2) * (X 0 ^ 2 * X 1 ^ 4) +
           C (M ℓ 1 3) * (X 0 ^ 1 * X 1 ^ 5)) := by
      intro m _; convert congrArg (coeff (Finsupp.equivFunOnFinite.symm ![6 - m, m])) hd2 using 2
      · simp only [Fin.sum_univ_four, verZ, map_add]; norm_num; ring
      · simp only [Fin.sum_univ_four, verZ, map_add]; norm_num; ring
    have e10 : M ℓ 2 0 = 0 := by
      have h := hexp1 0 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e11 : M ℓ 2 1 = 2 * M ℓ 1 0 := by
      have h := hexp1 1 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e12 : M ℓ 2 2 + M ℓ 0 0 = 2 * M ℓ 1 1 := by
      have h := hexp1 2 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e13 : M ℓ 2 3 + M ℓ 0 1 = 2 * M ℓ 1 2 := by
      have h := hexp1 3 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e14 : M ℓ 0 2 = 2 * M ℓ 1 3 := by
      have h := hexp1 4 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e15 : M ℓ 0 3 = 0 := by
      have h := hexp1 5 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e20 : M ℓ 3 0 = 0 := by
      have h := hexp2 0 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e21 : M ℓ 3 1 = M ℓ 2 0 := by
      have h := hexp2 1 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e22 : M ℓ 3 2 = M ℓ 2 1 + M ℓ 1 0 := by
      have h := hexp2 2 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e23 : M ℓ 3 3 + M ℓ 0 0 = M ℓ 2 2 + M ℓ 1 1 := by
      have h := hexp2 3 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e24 : M ℓ 0 1 = M ℓ 2 3 + M ℓ 1 2 := by
      have h := hexp2 4 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have e25 : M ℓ 0 2 = M ℓ 1 3 := by
      have h := hexp2 5 (by omega); simp only [coeff_add, coeff_C_mul, coeff_uv'] at h
      norm_num at h; exact h
    have hm20 : M ℓ 2 0 = 0 := e10
    have hm03 : M ℓ 0 3 = 0 := e15
    have hm30 : M ℓ 3 0 = 0 := e20
    have hm31 : M ℓ 3 1 = 0 := by rw [e21, e10]
    have hm21 : M ℓ 2 1 = 2 * q ℓ := e11
    have hm32 : M ℓ 3 2 = 3 * q ℓ := by dsimp only [q]; linear_combination e22 + e11
    have hm13 : M ℓ 1 3 = 0 := by linear_combination -e14 + e25
    have hm02 : M ℓ 0 2 = 0 := by linear_combination e14 + 2 * hm13
    have hm11 : M ℓ 1 1 = 2 * p ℓ + s ℓ := by
      dsimp only [p, s]; linear_combination (-e12 - e23) / 3
    have hm22 : M ℓ 2 2 = p ℓ + 2 * s ℓ := by
      dsimp only [p, s]; linear_combination (e12 - 2 * e23) / 3
    have hm12 : M ℓ 1 2 = 2 * r ℓ := by dsimp only [r]; linear_combination (-e13 - e24) / 3
    have hm23 : M ℓ 2 3 = r ℓ := by dsimp only [r]; linear_combination (e13 - 2 * e24) / 3
    have hm00 : M ℓ 0 0 = 3 * p ℓ := by dsimp only [p]; ring
    have hm33 : M ℓ 3 3 = 3 * s ℓ := by dsimp only [s]; ring
    have hm01 : M ℓ 0 1 = 3 * r ℓ := by dsimp only [r]; ring
    have hm10 : M ℓ 1 0 = q ℓ := rfl
    have hrow : ∀ a : Fin 4,
        (![M ℓ a 0, M ℓ a 1, M ℓ a 2, M ℓ a 3] : Fin 4 → ℂ) =
          sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a := by
      intro a; fin_cases a
      · rw [hm00, hm01, hm02, hm03]; rfl
      · rw [hm10, hm11, hm12, hm13]; rfl
      · rw [hm20, hm21, hm22, hm23]; rfl
      · rw [hm30, hm31, hm32, hm33]; rfl
    intro a b
    rw [← hrow a]
    fin_cases b <;> rfl
  refine ⟨hpres_m, hpres_msq, p, s, r, q, cpt, hpt_act, ?_⟩
  intro x hxm ℓ b
  let ca (a : Fin 4) : ℂ := coeff (Finsupp.equivFunOnFinite.symm ![3 - a.1, a.1]) (x.1.1 ℓ)
  choose zx hzx_m hzx_eq using fun a : Fin 4 => exists_fib_line_z ex 0 ℓ a
  let y : FibAlg 0 := x - ∑ a : Fin 4, ca a • zx a
  have hy_m : y ∈ mFib ex 0 :=
    (mFib ex 0).sub_mem hxm
      (Submodule.sum_mem _ fun a _ => ideal_c_smul_mem (mFib ex 0) (ca a) (hzx_m a))
  have hy_h0 : homogeneousComponent 0 (y.1.1 ℓ) = 0 := by
    have hb := (mem_mFib_iff_bge1 ex 0 y).mp hy_m
    simpa [targetFibComp] using congrFun (congrArg Prod.fst (hb.2 0 (by omega))) ℓ
  have hy_h3 : homogeneousComponent 3 (y.1.1 ℓ) = 0 := by
    ext t; rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with htd; swap; · rfl
    have ht01 : t 0 + t 1 = 3 := by
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_two] using htd
    let a0 : Fin 4 := ⟨t 1, by omega⟩
    have hteq : t = Finsupp.equivFunOnFinite.symm ![3 - a0.1, a0.1] := by
      ext i; fin_cases i <;> simp [a0]; omega
    have hyl : y.1.1 ℓ = x.1.1 ℓ - ∑ a : Fin 4, C (ca a) * (verZ a).1 := by
      change (projLine ex 0 ℓ y).1 = _
      simp only [y, map_sub, map_sum, map_smul, hzx_eq, AddSubgroupClass.coe_sub,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Algebra.smul_def, algebraMap_eq]
    rw [hyl, coeff_sub, coeff_sum]
    simp only [coeff_C_mul]
    rw [Finset.sum_eq_single a0]
    · dsimp only [verZ]; rw [hteq, coeff_uv', if_pos ⟨rfl, rfl⟩, mul_one, sub_self]
    · intro a _ ha
      rw [hteq]; dsimp only [verZ]; rw [coeff_uv', if_neg, mul_zero]
      rintro ⟨_, h2⟩; exact ha (Fin.ext h2)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hzb : Bge 2 ((fun ℓ' => if ℓ' = ℓ then y.1.1 ℓ else 0, 0) : TargetFib) := by
    refine ⟨fun ℓ' => ?_, fun k hk => Prod.ext (funext fun ℓ' => ?_) (by simp [targetFibComp])⟩
    · dsimp only; split_ifs
      · exact fibAlg_le_bAlg ex 0 y.2 ℓ
      · exact Ver3.zero_mem
    · dsimp only [targetFibComp]; split_ifs
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [hy_h0, hy_h3]
      · simp
  let z : FibAlg 0 := ⟨_, bge2_mem_fibAlg ex 0 hzb⟩
  have hdz_b : coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) ((D z).1.1 ℓ) = 0 := by
    have hb2 := (mem_mFib_sq_iff_bge2 ex 0 (D z)).mp
      (hpres_msq z ((mem_mFib_sq_iff_bge2 ex 0 z).mpr hzb))
    have h1 := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]))
      (congrFun (congrArg Prod.fst (hb2.2 1 (by omega))) ℓ)
    dsimp only [targetFibComp] at h1
    rw [coeff_homogeneousComponent, if_pos (by
      have hb := b.2; simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
        Finsupp.sum_fintype, Fin.sum_univ_two]; omega)] at h1
    simpa using h1
  have hyz : y - z ∈ pComp 0 (some ℓ) := by
    change y.1.1 ℓ - (if ℓ = ℓ then y.1.1 ℓ else 0) = 0; simp
  have hdyz : (D (y - z)).1.1 ℓ = 0 := hpres_p (some ℓ) hyz
  have hdy_b : coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) ((D y).1.1 ℓ) = 0 := by
    have : D y = D z + D (y - z) := by rw [← map_add, add_sub_cancel]
    rw [this]; change coeff _ ((D z).1.1 ℓ + (D (y - z)).1.1 ℓ) = 0
    rw [hdyz, add_zero, hdz_b]
  have hdx : (D x).1.1 ℓ = (D y).1.1 ℓ + ∑ a : Fin 4, ca a • (dLine ℓ (verZ a)).1 := by
    have hx_eq : x = y + ∑ a : Fin 4, ca a • zx a := by simp [y]
    have h1 := congrArg (fun u : FibAlg 0 => (projLine ex 0 ℓ (D u)).1) hx_eq
    simp only [map_add, map_sum, Derivation.map_smul, map_smul,
      AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h1
    refine h1.trans (congrArg ((D y).1.1 ℓ + ·) (Finset.sum_congr rfl fun a _ => ?_))
    rw [← hdLine_eq, hzx_eq]
  rw [hdx, coeff_add, hdy_b, zero_add, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_smul, smul_eq_mul, ← hM_eq ℓ a b]

/-! ### 5b. The 5 annihilators in `V₀^⊥` force `p ℓ = s ℓ = p₀`, `q ℓ = 0`, `r ℓ = r₀`,
  `cpt = 3 p₀` -/

abbrev Deg1Space : Type := (Fin 6 → Fin 4 → ℂ) × ℂ

def deg1Of (z : TargetFib) : Deg1Space :=
  (fun ℓ b => coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) (z.1 ℓ), z.2.coeff 1)

def deg1Lin (p s r q : Fin 6 → ℂ) (cpt : ℂ) : Deg1Space →ₗ[ℂ] Deg1Space where
  toFun v := (fun ℓ b => ∑ a : Fin 4, v.1 ℓ a * sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a b, cpt * v.2)
  map_add' u v := Prod.ext (funext fun ℓ => funext fun b => by
      simp [add_mul, Finset.sum_add_distrib]) (by dsimp; ring)
  map_smul' c v := Prod.ext (funext fun ℓ => funext fun b => by
      change (∑ a : Fin 4, (c * v.1 ℓ a) * sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a b) =
        c * ∑ a : Fin 4, v.1 ℓ a * sym3Mat (p ℓ) (s ℓ) (r ℓ) (q ℓ) a b
      simp only [mul_assoc, Finset.mul_sum])
      (by dsimp; ring)

def annW : Fin 5 → (Fin 6 → Fin 4 → ℂ) × ℂ
  | 0 => (![![-6, 0, 0, 0], ![-1, 0, 0, 0], ![3, 0, 0, 0], ![-3, 0, 0, 0], ![1, 0, 0, 0],
            ![0, 0, 0, 0]], 0)
  | 1 => (![![-22, -12, 0, 0], ![-3, -2, 0, 0], ![8, 6, 0, 0], ![-5, -6, 0, 0], ![0, 2, 0, 0],
            ![0, 0, 0, 0]], 0)
  | 2 => (![![-60, 0, 0, 0], ![-6, 0, 0, 0], ![15, 0, 0, 0], ![-10, 0, 0, 0], ![0, 0, 0, 0],
            ![1, 0, 0, 0]], 0)
  | 3 => (![![-94, -120, 0, 0], ![-7, -12, 0, 0], ![16, 30, 0, 0], ![-9, -20, 0, 0],
            ![0, 0, 0, 0], ![0, 2, 0, 0]], 0)
  | 4 => (![![-24, 0, 0, 0], ![-3, 0, 0, 0], ![8, 0, 0, 0], ![-6, 0, 0, 0], ![0, 0, 0, 0],
            ![0, 0, 0, 0]], 1)

def annPair (m : Fin 5) (v : Deg1Space) : ℂ :=
  (∑ ℓ : Fin 6, ∑ b : Fin 4, (annW m).1 ℓ b * v.1 ℓ b) + (annW m).2 * v.2

def deg1Mon (e0 e1 e2 e3 : ℕ) : Deg1Space :=
  (fun ℓ b =>
    coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1])
      (evalLine ℂ ℓ ((X 0 : MvPolynomial (Fin 4) ℂ) ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3)),
   aeval (ptCoord (0 : ℂ))
     ((X 0 : MvPolynomial (Fin 4) ℂ) ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3))

/-- Direct evaluation of `annPair m (deg1Of z) = 0` for every `z ∈ mFib 0`! -/
lemma annPair_fibAlg0 (ex : Sec2Exports) (m : Fin 5) (x : FibAlg 0) :
    annPair m (deg1Of x.1) = 0 := by
  rcases fibAlg_deg1 ex 0 x with ⟨F, hFh, hFeq⟩
  have hdeg1 : deg1Of x.1 =
      (fun ℓ b => coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) (evalLine ℂ ℓ F),
       aeval (ptCoord (0 : ℂ)) F) := by
    refine Prod.ext (funext fun ℓ => funext fun b => ?_) ?_
    · have h1 := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]))
        (congrFun (congrArg Prod.fst hFeq) ℓ)
      dsimp only [targetFibComp] at h1
      rw [coeff_homogeneousComponent, if_pos (by
        have hb := b.2; simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype, Fin.sum_univ_two]; omega)]
        at h1
      exact h1
    · have h1 := congrArg (fun w : TargetFib => w.2.coeff 1) hFeq
      simpa [deg1Of, targetFibComp] using h1
  rw [hdeg1]
  -- Evaluate `coeff ![3, 0]` and `coeff ![2, 1]` of `evalLine ℂ ℓ F` as evaluations of `F`!
  -- Notice `coeff ![3, 0] (g(u, v)) = g(1, 0)` for any degree-3 homogeneous `g`, and
  -- `coeff ![2, 1] (g(u, v)) = coeff 1 (g(1, T))`!
  let evT (ℓ : Fin 6) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial ℂ :=
    (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)).comp (evalLine ℂ ℓ)
  have hcoeff_evT : ∀ (ℓ : Fin 6) (b : Fin 2),
      coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) (evalLine ℂ ℓ F) =
        (evT ℓ F).coeff b.1 := by
    intro ℓ b
    have hG := ex.evalLine_hom ℓ hFh
    set G := evalLine ℂ ℓ F
    change coeff _ G = (aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) G).coeff b.1
    classical
    rw [G.as_sum, coeff_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsd := sum_eq_of_hom hG (mem_support_iff.mp hs)
    rw [Fin.sum_univ_two] at hsd
    rw [monomial_eq_C_mul_prod', Fin.prod_univ_two, map_mul, algHom_C, Polynomial.algebraMap_eq,
      map_mul, map_pow, map_pow, aeval_X, aeval_X]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      coeff_C_mul, Polynomial.coeff_C_mul, coeff_uv', Polynomial.coeff_X_pow]
    have hb := b.2
    by_cases hsb : s 1 = b.1
    · rw [if_pos hsb.symm, if_pos ⟨by omega, hsb⟩]
    · rw [if_neg (Ne.symm hsb), if_neg (fun h => hsb h.2)]
  have hann_lin : ∀ s : Fin 4 →₀ ℕ, ∑ r : Fin 4, s r = 3 →
      (∑ ℓ : Fin 6, ((annW m).1 ℓ 0 * (evT ℓ (monomial s (1 : ℂ))).coeff 0 +
                     (annW m).1 ℓ 1 * (evT ℓ (monomial s (1 : ℂ))).coeff 1)) +
        (annW m).2 * aeval (ptCoord (0 : ℂ)) (monomial s (1 : ℂ)) = 0 := by
    intro s hsd
    rw [Fin.sum_univ_four] at hsd
    have hmon : (monomial s (1 : ℂ)) = X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ s 2 * X 3 ^ s 3 := by
      rw [monomial_eq_C_mul_prod', map_one, one_mul, Fin.prod_univ_four]
    have hbin : ∀ (a : ℂ) (d j : ℕ),
        ((Polynomial.C a + Polynomial.X) ^ d).coeff j = (Nat.choose d j : ℂ) * a ^ (d - j) :=
      fun a d j => by rw [add_comm, Polynomial.coeff_X_add_C_pow, mul_comm]
    have hsh : ∀ (p : Polynomial ℂ) (d k : ℕ),
        (p * Polynomial.X ^ d).coeff k = if k < d then 0 else p.coeff (k - d) := by
      intro p d; induction d with
      | zero => intro k; simp
      | succ d ih =>
        intro k; rw [pow_succ, ← mul_assoc]
        rcases k with _ | k'
        · simp
        · rw [Polynomial.coeff_mul_X, ih k']
          by_cases h : k' < d
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega), show k' + 1 - (d + 1) = k' - d by omega]
    have hevc : ∀ (ℓ : Fin 6) (k : ℕ), (evT ℓ (monomial s 1)).coeff k =
        match ℓ with
        | 0 => if s 0 = 0 ∧ s 1 = 0 ∧ s 3 = k then 1 else 0
        | 1 => if s 2 = 0 ∧ s 3 = 0 ∧ s 1 = k then 1 else 0
        | 2 => if s 1 + s 3 = k then 1 else 0
        | 3 => if s 1 + s 3 = k then (2 : ℂ) ^ (s 2 + s 3) else 0
        | 4 => (3 : ℂ) ^ s 3 * (if k < s 1 + s 3 then 0 else
                  (Nat.choose (s 2) (k - (s 1 + s 3)) : ℂ) * (3 : ℂ) ^ (s 2 - (k - (s 1 + s 3))))
        | 5 => (5 : ℂ) ^ s 3 * (if k < s 1 + s 3 then 0 else
                  (Nat.choose (s 2) (k - (s 1 + s 3)) : ℂ) * (5 : ℂ) ^ (s 2 - (k - (s 1 +
                    s 3)))) := by
      intro ℓ k
      have hev : evT ℓ (monomial s 1) =
          match ℓ with
          | 0 => 0 ^ s 0 * 0 ^ s 1 * Polynomial.X ^ s 3
          | 1 => Polynomial.X ^ s 1 * 0 ^ s 2 * 0 ^ s 3
          | 2 => Polynomial.X ^ (s 1 + s 3)
          | 3 => Polynomial.C ((2 : ℂ) ^ (s 2 + s 3)) * Polynomial.X ^ (s 1 + s 3)
          | 4 => Polynomial.C ((3 : ℂ) ^ s 3) *
                   ((Polynomial.C 3 + Polynomial.X) ^ s 2 * Polynomial.X ^ (s 1 + s 3))
          | 5 => Polynomial.C ((5 : ℂ) ^ s 3) *
                   ((Polynomial.C 5 + Polynomial.X) ^ s 2 * Polynomial.X ^ (s 1 + s 3)) := by
        rw [hmon]; fin_cases ℓ <;>
          (simp only [evT, AlgHom.comp_apply, evalLine, lineCoord, map_mul, map_pow, map_add,
            map_zero, map_ofNat, aeval_X, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_pow, pow_add]; ring)
      rw [hev]
      fin_cases ℓ
      · dsimp only
        by_cases h01 : s 0 = 0 ∧ s 1 = 0
        · simp [h01.1, h01.2, Polynomial.coeff_X_pow, eq_comm]
        · rcases (show s 0 ≠ 0 ∨ s 1 ≠ 0 by omega) with h | h <;> simp [h, zero_pow h]
      · dsimp only
        by_cases h23 : s 2 = 0 ∧ s 3 = 0
        · simp [h23.1, h23.2, Polynomial.coeff_X_pow, eq_comm]
        · rcases (show s 2 ≠ 0 ∨ s 3 ≠ 0 by omega) with h | h <;> simp [h, zero_pow h]
      · simp [Polynomial.coeff_X_pow, eq_comm]
      · dsimp only; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hk : s 1 + s 3 = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
      · dsimp only; rw [Polynomial.coeff_C_mul, hsh]; split_ifs <;> simp [hbin]
      · dsimp only; rw [Polynomial.coeff_C_mul, hsh]; split_ifs <;> simp [hbin]
    have hpt0 : aeval (ptCoord (0 : ℂ)) (monomial s (1 : ℂ)) =
        (if s 1 = 0 ∧ s 3 = 0 then (4 : ℂ) ^ s 2 else 0) := by
      rw [hmon]; simp only [map_mul, map_pow, aeval_X]
      dsimp only [ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h13 : s 1 = 0 ∧ s 3 = 0
      · simp [h13.1, h13.2]
      · rcases (show s 1 ≠ 0 ∨ s 3 ≠ 0 by omega) with h | h <;> simp [h, zero_pow h]
    simp only [Fin.sum_univ_six, hevc, hpt0]
    rcases (show s 1 + s 3 = 0 ∨ s 1 + s 3 = 1 ∨ 2 ≤ s 1 + s 3 by omega) with h0 | h1 | h2
    · have hs1 : s 1 = 0 := by omega
      have hs3 : s 3 = 0 := by omega
      rcases (show (s 0 = 3 ∧ s 2 = 0) ∨ (s 0 = 2 ∧ s 2 = 1) ∨
          (s 0 = 1 ∧ s 2 = 2) ∨ (s 0 = 0 ∧ s 2 = 3) by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · rw [ha, hs1, hb, hs3]
        fin_cases m <;> (dsimp only [annW, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num [Nat.choose])
    · rcases (show (s 1 = 1 ∧ s 3 = 0) ∨ (s 1 = 0 ∧ s 3 = 1) by omega) with
        ⟨hs1, hs3⟩ | ⟨hs1, hs3⟩ <;>
      (rcases (show (s 0 = 2 ∧ s 2 = 0) ∨ (s 0 = 1 ∧ s 2 = 1) ∨
          (s 0 = 0 ∧ s 2 = 2) by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (rw [ha, hs1, hb, hs3]; fin_cases m <;>
          (dsimp only [annW, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; norm_num [Nat.choose])))
    · have hne0 : s 1 + s 3 ≠ 0 := by omega
      have hne1 : s 1 + s 3 ≠ 1 := by omega
      have hlt0 : 0 < s 1 + s 3 := by omega
      have hlt1 : 1 < s 1 + s 3 := by omega
      have hn13 : ¬ (s 1 = 0 ∧ s 3 = 0) := by omega
      have hn0a : ¬ (s 0 = 0 ∧ s 1 = 0 ∧ s 3 = 0) := by omega
      have hn0b : ¬ (s 0 = 0 ∧ s 1 = 0 ∧ s 3 = 1) := by omega
      have hn1a : ¬ (s 2 = 0 ∧ s 3 = 0 ∧ s 1 = 0) := by omega
      have hn1b : ¬ (s 2 = 0 ∧ s 3 = 0 ∧ s 1 = 1) := by omega
      simp only [if_neg hne0, if_neg hne1, if_pos hlt0, if_pos hlt1, if_neg hn13,
        if_neg hn0a, if_neg hn0b, if_neg hn1a, if_neg hn1b, mul_zero, add_zero]
  have hw23 : ∀ ℓ : Fin 6, (annW m).1 ℓ 2 = 0 ∧ (annW m).1 ℓ 3 = 0 := by
    intro ℓ; fin_cases m <;> fin_cases ℓ <;> exact ⟨rfl, rfl⟩
  dsimp only [annPair]
  have htrim : (∑ ℓ : Fin 6, ∑ b : Fin 4,
      (annW m).1 ℓ b * coeff (Finsupp.equivFunOnFinite.symm ![3 - b.1, b.1]) (evalLine ℂ ℓ F)) =
      ∑ ℓ : Fin 6, ((annW m).1 ℓ 0 * (evT ℓ F).coeff 0 +
                    (annW m).1 ℓ 1 * (evT ℓ F).coeff 1) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hc0 : coeff (Finsupp.equivFunOnFinite.symm ![3 - (0 : Fin 4).1, (0 : Fin 4).1])
        (evalLine ℂ ℓ F) = (evT ℓ F).coeff 0 := hcoeff_evT ℓ 0
    have hc1 : coeff (Finsupp.equivFunOnFinite.symm ![3 - (1 : Fin 4).1, (1 : Fin 4).1])
        (evalLine ℂ ℓ F) = (evT ℓ F).coeff 1 := hcoeff_evT ℓ 1
    rw [Fin.sum_univ_four, (hw23 ℓ).1, (hw23 ℓ).2, zero_mul, zero_mul, add_zero, add_zero,
      hc0, hc1]
  rw [htrim]
  classical
  conv_lhs => rw [F.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  have hpull : (∑ x : Fin 6,
          ((∑ i ∈ F.support, (annW m).1 x 0 * (evT x (monomial i (coeff i F))).coeff 0) +
           (∑ i ∈ F.support, (annW m).1 x 1 * (evT x (monomial i (coeff i F))).coeff 1))) +
        (∑ i ∈ F.support, (annW m).2 * aeval (ptCoord 0) (monomial i (coeff i F))) =
      ∑ s ∈ F.support, ((∑ x : Fin 6,
          ((annW m).1 x 0 * (evT x (monomial s (coeff s F))).coeff 0 +
           (annW m).1 x 1 * (evT x (monomial s (coeff s F))).coeff 1)) +
        (annW m).2 * aeval (ptCoord 0) (monomial s (coeff s F))) := by
    have h6 : (∑ x : Fin 6,
          ((∑ i ∈ F.support, (annW m).1 x 0 * (evT x (monomial i (coeff i F))).coeff 0) +
           (∑ i ∈ F.support, (annW m).1 x 1 * (evT x (monomial i (coeff i F))).coeff 1))) =
        ∑ s ∈ F.support, ∑ x : Fin 6,
          ((annW m).1 x 0 * (evT x (monomial s (coeff s F))).coeff 0 +
           (annW m).1 x 1 * (evT x (monomial s (coeff s F))).coeff 1) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_comm
    rw [h6, ← Finset.sum_add_distrib]
  rw [hpull]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hcm : monomial s (coeff s F) = coeff s F • monomial s (1 : ℂ) := by
    ext t; simp [coeff_monomial]
  simp only [hcm, map_smul, Polynomial.coeff_smul, smul_eq_mul]
  have hfac : (∑ x : Fin 6,
          ((annW m).1 x 0 * (coeff s F * (evT x (monomial s (1 : ℂ))).coeff 0) +
           (annW m).1 x 1 * (coeff s F * (evT x (monomial s (1 : ℂ))).coeff 1))) +
        (annW m).2 * (coeff s F * aeval (ptCoord (0 : ℂ)) (monomial s (1 : ℂ))) =
      coeff s F * ((∑ x : Fin 6,
          ((annW m).1 x 0 * (evT x (monomial s (1 : ℂ))).coeff 0 +
           (annW m).1 x 1 * (evT x (monomial s (1 : ℂ))).coeff 1)) +
        (annW m).2 * aeval (ptCoord (0 : ℂ)) (monomial s (1 : ℂ))) := by
    have hs6 : (∑ x : Fin 6,
          ((annW m).1 x 0 * (coeff s F * (evT x (monomial s (1 : ℂ))).coeff 0) +
           (annW m).1 x 1 * (coeff s F * (evT x (monomial s (1 : ℂ))).coeff 1))) =
        coeff s F * ∑ x : Fin 6,
          ((annW m).1 x 0 * (evT x (monomial s (1 : ℂ))).coeff 0 +
           (annW m).1 x 1 * (evT x (monomial s (1 : ℂ))).coeff 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hs6]; ring
  rw [hfac, hann_lin s (sum_eq_of_hom hFh (mem_support_iff.mp hs)), mul_zero]

lemma sym3_params_rigid (ex : Sec2Exports) (p s r q : Fin 6 → ℂ) (cpt : ℂ)
    (hinv : ∀ (m : Fin 5) (e0 e1 e2 e3 : ℕ), e0 + e1 + e2 + e3 = 3 →
      annPair m (deg1Lin p s r q cpt (deg1Mon e0 e1 e2 e3)) = 0) :
    cpt = 3 * p 0 ∧ ∀ ℓ : Fin 6, p ℓ = p 0 ∧ s ℓ = p 0 ∧ q ℓ = 0 ∧ r ℓ = r 0 := by
  have hdm_ev : ∀ (e0 e1 e2 e3 : ℕ), e0 + e1 + e2 + e3 = 3 → ∀ (ℓ : Fin 6) (a : Fin 4),
      (deg1Mon e0 e1 e2 e3).1 ℓ a =
        ((aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ))
          (evalLine ℂ ℓ (X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3))).coeff a.1 := by
    intro e0 e1 e2 e3 he ℓ a
    have hF : ((X 0 : MvPolynomial (Fin 4) ℂ) ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3).IsHomogeneous
        3 := by
      convert ((((isHomogeneous_X ℂ (0 : Fin 4)).pow e0).mul
        ((isHomogeneous_X ℂ (1 : Fin 4)).pow e1)).mul
        ((isHomogeneous_X ℂ (2 : Fin 4)).pow e2)).mul
        ((isHomogeneous_X ℂ (3 : Fin 4)).pow e3) using 1
      omega
    have hG := ex.evalLine_hom ℓ hF
    set G := evalLine ℂ ℓ (X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3)
    dsimp only [deg1Mon]
    change coeff _ G =
      ((aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)) G).coeff a.1
    classical
    rw [G.as_sum, coeff_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htd := sum_eq_of_hom hG (mem_support_iff.mp ht)
    rw [Fin.sum_univ_two] at htd
    rw [monomial_eq_C_mul_prod', Fin.prod_univ_two, map_mul, algHom_C, Polynomial.algebraMap_eq,
      map_mul, map_pow, map_pow, aeval_X, aeval_X]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      coeff_C_mul, Polynomial.coeff_C_mul, coeff_uv', Polynomial.coeff_X_pow]
    have ha := a.2
    by_cases hta : t 1 = a.1
    · rw [if_pos hta.symm, if_pos ⟨by omega, hta⟩]
    · rw [if_neg (Ne.symm hta), if_neg (fun h => hta h.2)]
  let dC (e0 e1 e2 e3 : ℕ) (ℓ : Fin 6) (k : ℕ) : ℂ :=
    ((aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ))
      (evalLine ℂ ℓ (X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3))).coeff k
  have mk_eq : ∀ (m : Fin 5) (e0 e1 e2 e3 : ℕ), e0 + e1 + e2 + e3 = 3 →
      (∑ ℓ : Fin 6,
        ((annW m).1 ℓ 0 * (3 * p ℓ * dC e0 e1 e2 e3 ℓ 0 + q ℓ * dC e0 e1 e2 e3 ℓ 1) +
         (annW m).1 ℓ 1 * (3 * r ℓ * dC e0 e1 e2 e3 ℓ 0 +
                           (2 * p ℓ + s ℓ) * dC e0 e1 e2 e3 ℓ 1 +
                           2 * q ℓ * dC e0 e1 e2 e3 ℓ 2))) +
      (annW m).2 * (cpt * aeval (ptCoord (0 : ℂ))
        ((X 0 : MvPolynomial (Fin 4) ℂ) ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3)) = 0 := by
    intro m e0 e1 e2 e3 he
    have h := hinv m e0 e1 e2 e3 he
    have hw23 : ∀ ℓ : Fin 6, (annW m).1 ℓ 2 = 0 ∧ (annW m).1 ℓ 3 = 0 := by
      intro ℓ; fin_cases m <;> fin_cases ℓ <;> exact ⟨rfl, rfl⟩
    dsimp only [annPair, deg1Lin, LinearMap.coe_mk, AddHom.coe_mk] at h
    have hdm2 : aeval (ptCoord (0 : ℂ))
        ((X 0 : MvPolynomial (Fin 4) ℂ) ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3) =
        (deg1Mon e0 e1 e2 e3).2 := rfl
    refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ _ => ?_)
      (congrArg (fun z : ℂ => (annW m).2 * (cpt * z)) hdm2)) h
    simp only [Fin.sum_univ_four, (hw23 ℓ).1, (hw23 ℓ).2, sym3Mat,
      hdm_ev e0 e1 e2 e3 he ℓ 0, hdm_ev e0 e1 e2 e3 he ℓ 1, hdm_ev e0 e1 e2 e3 he ℓ 2,
      dC, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have dc_val : ∀ (e0 e1 e2 e3 : ℕ) (ℓ : Fin 6),
      aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℂ)
        (evalLine ℂ ℓ (X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3)) =
      match ℓ with
      | 0 => 0 ^ e0 * 0 ^ e1 * 1 ^ e2 * Polynomial.X ^ e3
      | 1 => 1 ^ e0 * Polynomial.X ^ e1 * 0 ^ e2 * 0 ^ e3
      | 2 => Polynomial.X ^ (e1 + e3)
      | 3 => (2 : Polynomial ℂ) ^ (e2 + e3) * Polynomial.X ^ (e1 + e3)
      | 4 => (3 : Polynomial ℂ) ^ e3 * (3 + Polynomial.X) ^ e2 * Polynomial.X ^ (e1 + e3)
      | 5 => (5 : Polynomial ℂ) ^ e3 * (5 + Polynomial.X) ^ e2 * Polynomial.X ^ (e1 + e3) := by
    intro e0 e1 e2 e3 ℓ
    fin_cases ℓ <;>
      (simp only [evalLine, lineCoord, map_mul, map_pow, map_add, map_zero, map_ofNat,
        aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
        pow_add, mul_pow]; try ring)
  let dCF (e0 e1 e2 e3 : ℕ) (ℓ : Fin 6) (k : ℕ) : ℂ :=
    match ℓ with
    | 0 => if e0 = 0 ∧ e1 = 0 ∧ e3 = k then 1 else 0
    | 1 => if e2 = 0 ∧ e3 = 0 ∧ e1 = k then 1 else 0
    | 2 => if e1 + e3 = k then 1 else 0
    | 3 => if e1 + e3 = k then (2 : ℂ) ^ (e2 + e3) else 0
    | 4 => (3 : ℂ) ^ e3 * (if k < e1 + e3 then 0 else (Nat.choose e2 (k - (e1 + e3)) : ℂ) *
              (3 : ℂ) ^ (e2 - (k - (e1 + e3))))
    | 5 => (5 : ℂ) ^ e3 * (if k < e1 + e3 then 0 else (Nat.choose e2 (k - (e1 + e3)) : ℂ) *
              (5 : ℂ) ^ (e2 - (k - (e1 + e3))))
  have hdC_eq : ∀ (e0 e1 e2 e3 : ℕ) (ℓ : Fin 6) (k : ℕ),
      dC e0 e1 e2 e3 ℓ k = dCF e0 e1 e2 e3 ℓ k := by
    have hbin : ∀ (a : ℂ) (m j : ℕ),
        ((Polynomial.C a + Polynomial.X) ^ m).coeff j =
          (Nat.choose m j : ℂ) * a ^ (m - j) := by
      intro a m j
      rw [add_comm, Polynomial.coeff_X_add_C_pow, mul_comm]
    have hsh : ∀ (p : Polynomial ℂ) (d k : ℕ),
        (p * Polynomial.X ^ d).coeff k = if k < d then 0 else p.coeff (k - d) := by
      intro p d; induction d with
      | zero => intro k; simp
      | succ d ih =>
        intro k; rw [pow_succ, ← mul_assoc]
        rcases k with _ | k'
        · simp
        · rw [Polynomial.coeff_mul_X, ih k']
          by_cases h : k' < d
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega), show k' + 1 - (d + 1) = k' - d by omega]
    intro e0 e1 e2 e3 ℓ k
    dsimp only [dC, dCF]; rw [dc_val]
    fin_cases ℓ
    · dsimp only
      by_cases h01 : e0 = 0 ∧ e1 = 0
      · simp [h01.1, h01.2, Polynomial.coeff_X_pow, eq_comm]
      · rcases (show e0 ≠ 0 ∨ e1 ≠ 0 by omega) with h | h <;> simp [h, zero_pow h]
    · dsimp only
      by_cases h23 : e2 = 0 ∧ e3 = 0
      · simp [h23.1, h23.2, Polynomial.coeff_X_pow, eq_comm]
      · rcases (show e2 ≠ 0 ∨ e3 ≠ 0 by omega) with h | h <;> simp [h, zero_pow h]
    · simp [Polynomial.coeff_X_pow, eq_comm]
    · dsimp only
      rw [show (2 : Polynomial ℂ) ^ (e2 + e3) = Polynomial.C ((2 : ℂ) ^ (e2 + e3)) by
          rw [map_pow, map_ofNat],
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : e1 + e3 = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · dsimp only
      rw [mul_assoc,
        show (3 : Polynomial ℂ) ^ e3 = Polynomial.C ((3 : ℂ) ^ e3) by rw [map_pow, map_ofNat],
        Polynomial.coeff_C_mul, hsh,
        show (3 : Polynomial ℂ) = Polynomial.C 3 from (map_ofNat Polynomial.C 3).symm]
      split_ifs <;> simp [hbin]
    · dsimp only
      rw [mul_assoc,
        show (5 : Polynomial ℂ) ^ e3 = Polynomial.C ((5 : ℂ) ^ e3) by rw [map_pow, map_ofNat],
        Polynomial.coeff_C_mul, hsh,
        show (5 : Polynomial ℂ) = Polynomial.C 5 from (map_ofNat Polynomial.C 5).symm]
      split_ifs <;> simp [hbin]
  have eq00 : 8 * q 2 + (-12) * q 3 = 0 := by
    have h := mk_eq 4 2 0 0 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq01 : 8 * q 2 + (-24) * q 3 = 0 := by
    have h := mk_eq 4 1 0 1 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq02 : 3 * q 2 + (-6) * q 3 + 3 * q 4 = 0 := by
    have h := mk_eq 0 2 0 0 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq03 : 15 * q 2 + (-20) * q 3 + 5 * q 5 = 0 := by
    have h := mk_eq 2 2 0 0 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq04 : (-3) * q 1 + 8 * q 2 + (-6) * q 3 = 0 := by
    have h := mk_eq 4 2 1 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq07 : (-24) * q 0 + 8 * q 2 + (-48) * q 3 = 0 := by
    have h := mk_eq 4 0 0 2 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq05 : 24 * p 2 + (-36) * p 3 + 4 * cpt = 0 := by
    have h := mk_eq 4 2 0 1 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq06 : 24 * p 2 + (-72) * p 3 + 16 * cpt = 0 := by
    have h := mk_eq 4 1 0 2 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq11 : 24 * p 2 + (-144) * p 3 + 64 * cpt + (-72) * p 0 = 0 := by
    have h := mk_eq 4 0 0 3 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq08 : (-3) * p 1 + 9 * p 2 + (-9) * p 3 + 3 * p 4 = 0 := by
    have h := mk_eq 0 3 0 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq09 : 9 * p 2 + (-18) * p 3 + 9 * p 4 + 1 * q 4 = 0 := by
    have h := mk_eq 0 2 0 1 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq10 : (-18) * p 1 + 45 * p 2 + (-30) * p 3 + 3 * p 5 = 0 := by
    have h := mk_eq 2 3 0 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq12 : (-9) * p 1 + 24 * p 2 + (-15) * p 3 + (-6) * r 1 + 18 * r 2 + (-18) * r 3 +
    6 * r 4 = 0 := by
    have h := mk_eq 1 3 0 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq13 : 24 * p 2 + (-30) * p 3 + 4 * p 4 + 2 * s 4 + 18 * r 2 + (-36) * r 3 + 18 * r 4 =
    0 := by
    have h := mk_eq 1 2 0 1 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq14 : (-21) * p 1 + 48 * p 2 + (-27) * p 3 + (-36) * r 1 + 90 * r 2 + (-60) * r 3 +
    6 * r 5 = 0 := by
    have h := mk_eq 3 3 0 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq15 : 48 * p 2 + (-54) * p 3 + 4 * p 5 + 2 * s 5 + 90 * r 2 + (-120) * r 3 + 30 * r 5 =
    0 := by
    have h := mk_eq 3 2 0 1 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq16 : 12 * p 2 + (-24) * p 3 + 12 * p 4 + 6 * s 2 + (-12) * s 3 + 6 * s 4 + 8 * q 2 +
    (-10) * q 3 = 0 := by
    have h := mk_eq 1 2 0 0 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq17 : 24 * p 2 + (-60) * p 3 + 24 * p 4 + 12 * s 4 + 4 * q 4 + 18 * r 2 + (-72) * r 3 +
    54 * r 4 = 0 := by
    have h := mk_eq 1 1 0 2 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq18 : 60 * p 2 + (-80) * p 3 + 20 * p 5 + 30 * s 2 + (-40) * s 3 + 10 * s 5 + 16 * q 2 +
    (-18) * q 3 = 0 := by
    have h := mk_eq 3 2 0 0 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq19 : 48 * p 2 + (-108) * p 3 + 40 * p 5 + 20 * s 5 + 4 * q 5 + 90 * r 2 + (-240) * r 3 +
    150 * r 5 = 0 := by
    have h := mk_eq 3 1 0 2 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq20 : 24 * p 2 + (-120) * p 3 + 108 * p 4 + 54 * s 4 + 36 * q 4 + 18 * r 2 +
    (-144) * r 3 + 162 * r 4 + (-66) * p 0 + (-36) * r 0 = 0 := by
    have h := mk_eq 1 0 0 3 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq21 : (-4) * p 1 + 12 * p 2 + (-12) * p 3 + 4 * p 4 + (-2) * s 1 + (6) * s 2 +
    (-6) * s 3 + 2 * s 4 + (-3) * q 1 + 8 * q 2 + (-5) * q 3 = 0 := by
    have h := mk_eq 1 2 1 0 0 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have eq22 : 12 * p 2 + (-96) * p 3 + 108 * p 4 + (-12) * s 0 + 6 * s 2 + (-48) * s 3 +
    54 * s 4 + (-22) * q 0 + 8 * q 2 + (-40) * q 3 + 72 * q 4 + (-24) * p 0 = 0 := by
    have h := mk_eq 1 0 0 2 1 (by omega)
    simp only [Fin.sum_univ_six, hdC_eq, map_mul, map_pow, aeval_X] at h
    dsimp only [dCF, annW, ptCoord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have hq2 : q 2 = 0 := by linear_combination (1 / 4 : ℂ) * eq00 + (-1 / 8 : ℂ) * eq01
  have hq3 : q 3 = 0 := by linear_combination (1 / 12 : ℂ) * eq00 + (-1 / 12 : ℂ) * eq01
  have hq4 : q 4 = 0 := by linear_combination (1 / 3 : ℂ) * eq02 - hq2 + (2 : ℂ) * hq3
  have hq5 : q 5 = 0 := by
    linear_combination (1 / 5 : ℂ) * eq03 + (-3 : ℂ) * hq2 + (4 : ℂ) * hq3
  have hq1 : q 1 = 0 := by
    linear_combination (-1 / 3 : ℂ) * eq04 + (8 / 3 : ℂ) * hq2 + (-2 : ℂ) * hq3
  have hq0 : q 0 = 0 := by
    linear_combination (-1 / 24 : ℂ) * eq07 + (1 / 3 : ℂ) * hq2 + (-2 : ℂ) * hq3
  have hp2 : p 2 = p 0 := by
    linear_combination (1 / 9 : ℂ) * eq05 + (-1 / 12 : ℂ) * eq06 + (1 / 72 : ℂ) * eq11
  have hp3 : p 3 = p 0 := by
    linear_combination (1 / 18 : ℂ) * eq05 + (-5 / 72 : ℂ) * eq06 + (1 / 72 : ℂ) * eq11
  have hcpt : cpt = 3 * p 0 := by
    linear_combination (1 / 12 : ℂ) * eq05 + (-1 / 8 : ℂ) * eq06 + (1 / 24 : ℂ) * eq11
  have hp4 : p 4 = p 0 := by
    linear_combination (1 / 9 : ℂ) * eq09 - hp2 + (2 : ℂ) * hp3 + (-1 / 9 : ℂ) * hq4
  have hp1 : p 1 = p 0 := by
    linear_combination (-1 / 3 : ℂ) * eq08 + (3 : ℂ) * hp2 + (-3 : ℂ) * hp3 + hp4
  have hp5 : p 5 = p 0 := by
    linear_combination (1 / 3 : ℂ) * eq10 + (6 : ℂ) * hp1 + (-15 : ℂ) * hp2 + (10 : ℂ) * hp3
  have hs4 : s 4 = p 0 := by
    linear_combination hq4 + (-1 / 10 : ℂ) * hq5 + (144 / 5 : ℂ) * hp2 + (-207 / 40 : ℂ) * hp3
      + (-2 : ℂ) * hp4 + (-165 / 8 : ℂ) * hp1 + (-15 / 4 : ℂ) * eq12 + (2 : ℂ) * eq13 +
      (5 / 8 : ℂ) * eq14 + (-1 / 4 : ℂ) * eq15 + (-1 / 4 : ℂ) * eq17 + (1 / 40 : ℂ) * eq19
  have hs5 : s 5 = p 0 := by
    linear_combination (-144 : ℂ) * hp2 + (69 / 2 : ℂ) * hp3 + (20 : ℂ) * hp4 +
      (165 / 2 : ℂ) * hp1 + (-2 : ℂ) * hp5 + (10 : ℂ) * hs4 + (15 : ℂ) * eq12 + (-5 : ℂ) * eq13
      + (-5 / 2 : ℂ) * eq14 + (1 / 2 : ℂ) * eq15
  have hr2 : r 2 = r 0 := by
    linear_combination (-4 / 9 : ℂ) * hq4 + (-4 / 3 : ℂ) * hp2 + (-1 / 3 : ℂ) * hp4 +
      (-1 / 6 : ℂ) * hs4 + (1 / 6 : ℂ) * eq13 + (-5 / 36 : ℂ) * eq17 + (1 / 36 : ℂ) * eq20
  have hr3 : r 3 = r 0 := by
    linear_combination (-1 / 9 : ℂ) * hq4 + (4 / 3 : ℂ) * hp2 + (-5 / 6 : ℂ) * hp3 +
      (-1 / 3 : ℂ) * hp4 + (-1 / 6 : ℂ) * hs4 + hr2 + (-1 / 12 : ℂ) * eq13 + (1 / 36 : ℂ) * eq17
  have hr4 : r 4 = r 0 := by
    linear_combination (-4 / 3 : ℂ) * hp2 + (5 / 3 : ℂ) * hp3 + (-2 / 9 : ℂ) * hp4 +
      (-1 / 9 : ℂ) * hs4 - hr2 + (2 : ℂ) * hr3 + (1 / 18 : ℂ) * eq13
  have hr5 : r 5 = r 0 := by
    linear_combination (16 : ℂ) * hp2 + (-21 / 2 : ℂ) * hp3 + (-11 / 2 : ℂ) * hp1 +
      (3 : ℂ) * hr2 + (-8 : ℂ) * hr3 + (6 : ℂ) * hr4 - eq12 + (1 / 6 : ℂ) * eq14
  have hr1 : r 1 = r 0 := by
    linear_combination (4 : ℂ) * hp2 + (-5 / 2 : ℂ) * hp3 + (-3 / 2 : ℂ) * hp1 + (3 : ℂ) * hr2
      + (-3 : ℂ) * hr3 + hr4 + (-1 / 6 : ℂ) * eq12
  have hs2 : s 2 = p 0 := by
    linear_combination (16 / 15 : ℂ) * hq2 + (-23 / 15 : ℂ) * hq3 + (-2 : ℂ) * hp2 +
      (4 : ℂ) * hp4 + (-2 : ℂ) * hp5 + (2 : ℂ) * hs4 - hs5 + (-1 / 3 : ℂ) * eq16 +
      (1 / 10 : ℂ) * eq18
  have hs3 : s 3 = p 0 := by
    linear_combination (2 / 3 : ℂ) * hq2 + (-5 / 6 : ℂ) * hq3 + hp2 + (-2 : ℂ) * hp3 + hp4 +
      (1 / 2 : ℂ) * hs4 + (1 / 2 : ℂ) * hs2 + (-1 / 12 : ℂ) * eq16
  have hs1 : s 1 = p 0 := by
    linear_combination (4 : ℂ) * hq2 + (-5 / 2 : ℂ) * hq3 + (-3 / 2 : ℂ) * hq1 + (6 : ℂ) * hp2
      + (-6 : ℂ) * hp3 + (2 : ℂ) * hp4 + (-2 : ℂ) * hp1 + hs4 + (3 : ℂ) * hs2 + (-3 : ℂ) * hs3
      + (-1 / 2 : ℂ) * eq21
  have hs0 : s 0 = p 0 := by
    linear_combination (2 / 3 : ℂ) * hq2 + (-10 / 3 : ℂ) * hq3 + (6 : ℂ) * hq4 +
      (-11 / 6 : ℂ) * hq0 + hp2 + (-8 : ℂ) * hp3 + (9 : ℂ) * hp4 + (9 / 2 : ℂ) * hs4 +
      (1 / 2 : ℂ) * hs2 + (-4 : ℂ) * hs3 + (-1 / 12 : ℂ) * eq22
  refine ⟨hcpt, fun ℓ => ?_⟩
  fin_cases ℓ
  · exact ⟨rfl, hs0, hq0, rfl⟩
  · exact ⟨hp1, hs1, hq1, hr1⟩
  · exact ⟨hp2, hs2, hq2, hr2⟩
  · exact ⟨hp3, hs3, hq3, hr3⟩
  · exact ⟨hp4, hs4, hq4, hr4⟩
  · exact ⟨hp5, hs5, hq5, hr5⟩

/-- When `p ℓ = s ℓ = p₀`, `q ℓ = 0`, `r ℓ = r₀`, `cpt = 3 p₀`, `(deg1Lin - 3 p₀ • id)^4 = 0`. -/
lemma deg1Lin_sub_pow4_zero (p₀ r₀ : ℂ) (v : Deg1Space) :
    ((deg1Lin (fun _ => p₀) (fun _ => p₀) (fun _ => r₀) (fun _ => 0) (3 * p₀) -
        (3 * p₀) • (LinearMap.id : Deg1Space →ₗ[ℂ] Deg1Space))^[4] v) = 0 := by
  let N : Deg1Space →ₗ[ℂ] Deg1Space :=
    deg1Lin (fun _ => p₀) (fun _ => p₀) (fun _ => r₀) (fun _ => 0) (3 * p₀) -
      (3 * p₀) • LinearMap.id
  have hstep : ∀ u : Deg1Space,
      N u = (fun ℓ => ![0, 3 * r₀ * u.1 ℓ 0, 2 * r₀ * u.1 ℓ 1, r₀ * u.1 ℓ 2], 0) := by
    intro u
    refine Prod.ext (funext fun ℓ => funext fun b => ?_) ?_
    · change (∑ a : Fin 4, u.1 ℓ a * sym3Mat p₀ p₀ r₀ 0 a b) - 3 * p₀ * u.1 ℓ b =
        (![0, 3 * r₀ * u.1 ℓ 0, 2 * r₀ * u.1 ℓ 1, r₀ * u.1 ℓ 2] : Fin 4 → ℂ) b
      rw [Fin.sum_univ_four]
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by fin_cases b <;> simp) with
        rfl | rfl | rfl | rfl
      · change (u.1 ℓ 0 * (3 * p₀) + u.1 ℓ 1 * 0 + u.1 ℓ 2 * 0 + u.1 ℓ 3 * 0) -
          3 * p₀ * u.1 ℓ 0 = 0; ring
      · change (u.1 ℓ 0 * (3 * r₀) + u.1 ℓ 1 * (2 * p₀ + p₀) +
          u.1 ℓ 2 * (2 * 0) + u.1 ℓ 3 * 0) - 3 * p₀ * u.1 ℓ 1 = 3 * r₀ * u.1 ℓ 0; ring
      · change (u.1 ℓ 0 * 0 + u.1 ℓ 1 * (2 * r₀) +
          u.1 ℓ 2 * (p₀ + 2 * p₀) + u.1 ℓ 3 * (3 * 0)) - 3 * p₀ * u.1 ℓ 2 = 2 * r₀ * u.1 ℓ 1; ring
      · change (u.1 ℓ 0 * 0 + u.1 ℓ 1 * 0 + u.1 ℓ 2 * r₀ + u.1 ℓ 3 * (3 * p₀)) -
          3 * p₀ * u.1 ℓ 3 = r₀ * u.1 ℓ 2; ring
    · simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Prod.snd_sub, Prod.smul_snd, smul_eq_mul, deg1Lin, LinearMap.coe_mk, AddHom.coe_mk]; ring
  change N (N (N (N v))) = 0
  rw [hstep (N (N (N v))), hstep (N (N v)), hstep (N v), hstep v]
  refine Prod.ext (funext fun _ => funext fun b => ?_) rfl
  fin_cases b <;> (dsimp; try ring)

/-- Vandermonde eigenvector projection: if a `ℂ`-vector space `V` is spanned by eigenvectors of a
linear operator `f`, then every `f`-invariant submodule `W` is also spanned by eigenvectors of `f`
lying in `W`! -/
lemma invariant_submodule_spanned_by_eigenvectors {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] V) (hspan : Submodule.span ℂ {v : V | ∃ μ : ℂ, f v = μ • v} = ⊤)
    (W : Submodule ℂ V) (hinv : ∀ w ∈ W, f w ∈ W) :
    ∀ w ∈ W, w ∈ Submodule.span ℂ {u : V | u ∈ W ∧ ∃ μ : ℂ, f u = μ • u} := by
  classical
  -- Every element of `V` is a finite sum `∑ μ ∈ S, u μ` with `f (u μ) = μ • u μ`.
  have hdecomp : ∀ v : V, ∃ (S : Finset ℂ) (u : ℂ → V),
      (∀ μ ∈ S, f (u μ) = μ • u μ) ∧ v = ∑ μ ∈ S, u μ := by
    intro v
    have hmem : v ∈ Submodule.span ℂ {v : V | ∃ μ : ℂ, f v = μ • v} := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨μ, hμ⟩
      exact ⟨{μ}, fun _ => x, fun ν hν => by rw [Finset.mem_singleton.mp hν]; exact hμ, by simp⟩
    · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    · rintro x y _ _ ⟨Sx, ux, hux, rfl⟩ ⟨Sy, uy, huy, rfl⟩
      refine ⟨Sx ∪ Sy, fun μ => (if μ ∈ Sx then ux μ else 0) + (if μ ∈ Sy then uy μ else 0),
        fun μ _ => ?_, ?_⟩
      · rw [map_add, smul_add]; congr 1
        · split_ifs with h; · exact hux μ h
          · simp
        · split_ifs with h; · exact huy μ h
          · simp
      · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
          Finset.filter_mem_eq_inter, Finset.union_inter_cancel_right]
    · rintro c x _ ⟨Sx, ux, hux, rfl⟩
      exact ⟨Sx, fun μ => c • ux μ,
        fun μ hμ => by rw [map_smul, hux μ hμ, smul_comm], by rw [Finset.smul_sum]⟩
  -- Apply `∏ ν ∈ T, (f - ν • id)` to isolate each eigenspace component inside `W`!
  let prodOp : List ℂ → (V →ₗ[ℂ] V) := fun L =>
    List.foldr (fun ν acc => (f - ν • LinearMap.id).comp acc) LinearMap.id L
  have hprod_inv : ∀ (L : List ℂ) {w : V}, w ∈ W → prodOp L w ∈ W := by
    intro L; induction L with
    | nil => intro w hw; exact hw
    | cons ν L ih =>
      intro w hw
      exact W.sub_mem (hinv _ (ih hw)) (W.smul_mem ν (ih hw))
  have hprod_eig : ∀ (L : List ℂ) (μ : ℂ) (u : V), f u = μ • u →
      prodOp L u = (L.map (fun ν => μ - ν)).prod • u := by
    intro L μ u hu; induction L with
    | nil => simp [prodOp]
    | cons ν L ih =>
      simp only [prodOp, List.foldr_cons, LinearMap.comp_apply, ih, map_smul, LinearMap.sub_apply,
        hu,
        LinearMap.smul_apply, LinearMap.id_apply, ← sub_smul, smul_smul, List.map_cons,
        List.prod_cons, mul_comm]
  intro w hw
  rcases hdecomp w with ⟨S, u, hu, rfl⟩
  refine Submodule.sum_mem _ fun μ₀ hμ₀ => ?_
  let L : List ℂ := (S.erase μ₀).toList
  have hin : prodOp L (∑ μ ∈ S, u μ) ∈ W := hprod_inv L hw
  rw [map_sum, Finset.sum_eq_single μ₀
    (fun μ hμ hne => by
      rw [hprod_eig L μ (u μ) (hu μ hμ),
        List.prod_eq_zero (List.mem_map.mpr ⟨μ, Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨hne, hμ⟩), sub_self μ⟩), zero_smul])
    (fun h => absurd hμ₀ h),
    hprod_eig L μ₀ (u μ₀) (hu μ₀ hμ₀)] at hin
  have hcne : (L.map (fun ν => μ₀ - ν)).prod ≠ 0 := by
    refine List.prod_ne_zero fun h0 => ?_
    rcases List.mem_map.mp h0 with ⟨ν, hν, hsub⟩
    exact (Finset.ne_of_mem_erase (Finset.mem_toList.mp hν)).symm (sub_eq_zero.mp hsub)
  have huW : u μ₀ ∈ W := by
    simpa [inv_smul_smul₀ hcne] using W.smul_mem (L.map (fun ν => μ₀ - ν)).prod⁻¹ hin
  exact Submodule.subset_span ⟨huW, μ₀, hu μ₀ hμ₀⟩

/-- Every semisimple (eigenvector-spanning) `ℂ`-derivation of `FibAlg 0` acts as a scalar multiple
`α • id` on `mFib 0 / (mFib 0)^2`! -/
lemma semisimple_derivation_scalar_mod_sq (ex : Sec2Exports)
    (D : Derivation ℂ (FibAlg 0) (FibAlg 0))
    (hspan : Submodule.span ℂ {x : FibAlg 0 | ∃ μ : ℂ, D x = μ • x} = ⊤) :
    ∃ α : ℂ, ∀ x ∈ mFib ex 0, D x - α • x ∈ (mFib ex 0) ^ 2 := by
  obtain ⟨hpres_m, _, p, s, r, q, cpt, hpt, hline⟩ := derivation_deg1_sym3 ex D
  have hD_deg1 : ∀ x ∈ mFib ex 0, deg1Of (D x).1 = deg1Lin p s r q cpt (deg1Of x.1) := fun x hx =>
    Prod.ext (funext fun ℓ => funext fun b => hline x hx ℓ b) (hpt x hx)
  have hinv_ann : ∀ (m : Fin 5) (e0 e1 e2 e3 : ℕ), e0 + e1 + e2 + e3 = 3 →
      annPair m (deg1Lin p s r q cpt (deg1Mon e0 e1 e2 e3)) = 0 := by
    intro m e0 e1 e2 e3 he
    let F : MvPolynomial (Fin 4) ℂ := X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3
    have hF : F.IsHomogeneous 3 := by
      convert ((((isHomogeneous_X ℂ (0 : Fin 4)).pow e0).mul
        ((isHomogeneous_X ℂ (1 : Fin 4)).pow e1)).mul
        ((isHomogeneous_X ℂ (2 : Fin 4)).pow e2)).mul
        ((isHomogeneous_X ℂ (3 : Fin 4)).pow e3) using 1
      omega
    rcases ex.ver3_surj 1 F (by simpa using hF) with ⟨g, hgh, hgv⟩
    let x : FibAlg 0 := ⟨phiFib 0 g, ⟨g, rfl⟩⟩
    have hxm : x ∈ mFib ex 0 := by
      change (phiFib 0 g).2.coeff 0 = 0; rw [ex.phiFib_ver3 0 g 1 hgh]; simp
    have hxeq : deg1Of x.1 = deg1Mon e0 e1 e2 e3 := by
      refine Prod.ext (funext fun ℓ => funext fun b => ?_) ?_
      · change coeff _ ((phiFib 0 g).1 ℓ) = _
        rw [ex.phiFib_ver3 0 g 1 hgh, hgv]; dsimp [deg1Mon, F]
      · change (phiFib 0 g).2.coeff 1 = _
        rw [ex.phiFib_ver3 0 g 1 hgh, hgv, pow_one]
        dsimp only
        rw [Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial, if_pos rfl]; rfl
    rw [← hxeq, ← hD_deg1 x hxm]
    exact annPair_fibAlg0 ex m (D x)
  obtain ⟨hcpt, hparams⟩ := sym3_params_rigid ex p s r q cpt hinv_ann
  have hp_eq : p = fun _ => p 0 := funext fun ℓ => (hparams ℓ).1
  have hs_eq : s = fun _ => p 0 := funext fun ℓ => (hparams ℓ).2.1
  have hq_eq : q = fun _ => 0 := funext fun ℓ => (hparams ℓ).2.2.1
  have hr_eq : r = fun _ => r 0 := funext fun ℓ => (hparams ℓ).2.2.2
  let T : Deg1Space →ₗ[ℂ] Deg1Space :=
    deg1Lin (fun _ => p 0) (fun _ => p 0) (fun _ => r 0) (fun _ => 0) (3 * p 0)
  have hD_T : ∀ x ∈ mFib ex 0, deg1Of (D x).1 = T (deg1Of x.1) := by
    intro x hx; rw [hD_deg1 x hx, hp_eq, hs_eq, hq_eq, hr_eq, hcpt]
  have hnilp : ∀ v : Deg1Space,
      (⇑(T - (3 * p 0) • (LinearMap.id : Deg1Space →ₗ[ℂ] Deg1Space)))^[4] v = 0 :=
    deg1Lin_sub_pow4_zero (p 0) (r 0)
  have hdeg1_lin : ∀ (a : ℂ) (x y : FibAlg 0),
      deg1Of (x + y).1 = deg1Of x.1 + deg1Of y.1 ∧ deg1Of (a • x).1 = a • deg1Of x.1 :=
    fun a x y => ⟨Prod.ext (funext fun _ => funext fun _ => coeff_add _ _ _)
        (Polynomial.coeff_add _ _ _),
      Prod.ext (funext fun _ => funext fun _ => coeff_smul _ _ _)
        (Polynomial.coeff_smul _ _ _)⟩
  -- Every eigenvector `u ∈ mFib 0` of `D` satisfies `deg1Of (D u).1 = (3 * p 0) • deg1Of u.1`!
  have heig_scalar : ∀ (u : FibAlg 0), u ∈ mFib ex 0 → (∃ μ : ℂ, D u = μ • u) →
      deg1Of (D u).1 = (3 * p 0) • deg1Of u.1 := by
    rintro u hum ⟨μ, hμ⟩
    have hTu : T (deg1Of u.1) = μ • deg1Of u.1 := by
      rw [← hD_T u hum, hμ, (hdeg1_lin μ u u).2]
    by_cases hv : deg1Of u.1 = 0
    · rw [hD_T u hum, hv, map_zero, smul_zero]
    · let N0 : Deg1Space →ₗ[ℂ] Deg1Space := T - (3 * p 0) • LinearMap.id
      have hstep : N0 (deg1Of u.1) = (μ - 3 * p 0) • deg1Of u.1 := by
        simp only [N0, LinearMap.sub_apply, hTu, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
      have h4 : (⇑N0)^[4] (deg1Of u.1) = (μ - 3 * p 0) ^ 4 • deg1Of u.1 := by
        change N0 (N0 (N0 (N0 (deg1Of u.1)))) = _
        simp only [hstep, map_smul, smul_smul]
        congr 1; ring
      rw [hnilp] at h4
      have hμeq : μ = 3 * p 0 :=
        sub_eq_zero.mp (IsReduced.eq_zero _ ⟨4, (smul_eq_zero.mp h4.symm).resolve_right hv⟩)
      rw [hD_T u hum, hTu, hμeq]
  -- By Vandermonde projection, `mFib 0` is spanned by such `u`, so `D x - (3 * p 0) • x` has
  -- `deg1Of = 0` (and lies in `mFib 0`), hence lies in `(mFib 0)^2`!
  have hmem_eig := invariant_submodule_spanned_by_eigenvectors D.toLinearMap hspan
    ((mFib ex 0).restrictScalars ℂ) hpres_m
  refine ⟨3 * p 0, fun x hx => ?_⟩
  have hdeg1_eq : deg1Of (D x).1 = (3 * p 0) • deg1Of x.1 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (hmem_eig x hx)
    · rintro u ⟨hum, heig⟩; exact heig_scalar u hum heig
    · simp only [map_zero]; exact (smul_zero (3 * p 0)).symm
    · intro u v _ _ hu hv
      rw [map_add, (hdeg1_lin 1 (D u) (D v)).1, hu, hv, (hdeg1_lin 1 u v).1, smul_add]
    · intro c u _ hu
      rw [D.map_smul, (hdeg1_lin c (D u) (D u)).2, hu, (hdeg1_lin c u u).2, smul_comm]
  set w : FibAlg 0 := D x - (3 * p 0) • x
  have hwm : w ∈ mFib ex 0 :=
    (mFib ex 0).sub_mem (hpres_m x hx) (ideal_c_smul_mem (mFib ex 0) _ hx)
  have hw_deg1 : deg1Of w.1 = 0 := by
    have hweq : w = D x + (-(3 * p 0)) • x := by rw [neg_smul, ← sub_eq_add_neg]
    rw [hweq, (hdeg1_lin 1 _ _).1, (hdeg1_lin (-(3 * p 0)) x x).2, hdeg1_eq, neg_smul,
      add_neg_cancel]
  rw [mem_mFib_sq_iff_bge2]
  refine ⟨fibAlg_le_bAlg ex 0 w.2, fun k hk => ?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ((mem_mFib_iff_bge1 ex 0 w).mp hwm).2 0 (by omega)
  · refine Prod.ext (funext fun ℓ => ?_) ?_
    · dsimp only [targetFibComp]
      ext t; rw [coeff_homogeneousComponent, Prod.fst_zero, Pi.zero_apply, coeff_zero]
      split_ifs with htd; swap; · rfl
      have ht01 : t 0 + t 1 = 3 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
          Fin.sum_univ_two] using htd
      have ht1 : t 1 < 4 := by omega
      have hteq : t = Finsupp.equivFunOnFinite.symm ![3 - t 1, t 1] := by
        ext i; fin_cases i <;> simp; omega
      rw [hteq]
      exact congrFun (congrFun (congrArg Prod.fst hw_deg1) ℓ) ⟨t 1, ht1⟩
    · have hc1 : w.1.2.coeff 1 = 0 := congrArg Prod.snd hw_deg1
      simp [targetFibComp, hc1]

/-- `FibAlg 0` has NO rank-two derivation pair `(E, D)` with `D` semisimple! -/
theorem not_hasRankTwoDerivation_fibAlg0 (ex : Sec2Exports) :
    ¬ HasRankTwoDerivation (FibAlg 0) := by
  rintro ⟨E, D, hspanD, x, y, μ, ν, hx0, hy0, hμν, hEx, hEy, hDx, hDy⟩
  -- `D` acts as `αD • id` mod `(mFib 0)^2` (since `D` is semisimple!).
  obtain ⟨αD, hαD⟩ := semisimple_derivation_scalar_mod_sq ex D hspanD
  -- What about `E`? Note `E` need NOT be assumed semisimple in general! Wait: check `E` on `mFib
  -- 0`!
  -- By `derivation_deg1_sym3` + `sym3_params_rigid`, `E` acts on `deg1Of` via `(3 * pE, rE)`, so
  -- `(T_E - (3 * pE) • id)^4 = 0`! Thus `E` has generalized eigenvalue `αE := 3 * pE` of index 4!
  obtain ⟨hEm, hEmsq, pE, sE, rE, qE, cptE, hEpt, hEline⟩ := derivation_deg1_sym3 ex E
  have hE_deg1 : ∀ z ∈ mFib ex 0, deg1Of (E z).1 = deg1Lin pE sE rE qE cptE (deg1Of z.1) :=
    fun z hz => Prod.ext (funext fun ℓ => funext fun b => hEline z hz ℓ b) (hEpt z hz)
  have hinvE : ∀ (m : Fin 5) (e0 e1 e2 e3 : ℕ), e0 + e1 + e2 + e3 = 3 →
      annPair m (deg1Lin pE sE rE qE cptE (deg1Mon e0 e1 e2 e3)) = 0 := by
    intro m e0 e1 e2 e3 he
    let F : MvPolynomial (Fin 4) ℂ := X 0 ^ e0 * X 1 ^ e1 * X 2 ^ e2 * X 3 ^ e3
    have hF : F.IsHomogeneous 3 := by
      convert ((((isHomogeneous_X ℂ (0 : Fin 4)).pow e0).mul
        ((isHomogeneous_X ℂ (1 : Fin 4)).pow e1)).mul
        ((isHomogeneous_X ℂ (2 : Fin 4)).pow e2)).mul
        ((isHomogeneous_X ℂ (3 : Fin 4)).pow e3) using 1
      omega
    rcases ex.ver3_surj 1 F (by simpa using hF) with ⟨g, hgh, hgv⟩
    let z : FibAlg 0 := ⟨phiFib 0 g, ⟨g, rfl⟩⟩
    have hzm : z ∈ mFib ex 0 := by
      change (phiFib 0 g).2.coeff 0 = 0; rw [ex.phiFib_ver3 0 g 1 hgh]; simp
    have hzeq : deg1Of z.1 = deg1Mon e0 e1 e2 e3 :=
      Prod.ext (funext fun ℓ => funext fun b => by
          change coeff _ ((phiFib 0 g).1 ℓ) = _; rw [ex.phiFib_ver3 0 g 1 hgh,
            hgv]; dsimp [deg1Mon, F])
        (by change (phiFib 0 g).2.coeff 1 = _
            rw [ex.phiFib_ver3 0 g 1 hgh, hgv, pow_one]
            dsimp only
            rw [Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial, if_pos rfl]; rfl)
    rw [← hzeq, ← hE_deg1 z hzm]
    exact annPair_fibAlg0 ex m (E z)
  obtain ⟨hcptE, hpE_all⟩ := sym3_params_rigid ex pE sE rE qE cptE hinvE
  let αE : ℂ := 3 * pE 0
  let TE : Deg1Space →ₗ[ℂ] Deg1Space :=
    deg1Lin (fun _ => pE 0) (fun _ => pE 0) (fun _ => rE 0) (fun _ => 0) αE
  have hE_TE : ∀ z ∈ mFib ex 0, deg1Of (E z).1 = TE (deg1Of z.1) := by
    intro z hz
    rw [hE_deg1 z hz, show pE = fun _ => pE 0 from funext fun ℓ => (hpE_all ℓ).1,
      show sE = fun _ => pE 0 from funext fun ℓ => (hpE_all ℓ).2.1,
      show qE = fun _ => 0 from funext fun ℓ => (hpE_all ℓ).2.2.1,
      show rE = fun _ => rE 0 from funext fun ℓ => (hpE_all ℓ).2.2.2, hcptE]
  -- Even better: for ANY `w ≠ 0` with `E w = w` and `D w = λ • w`, let `k ≥ 1` be the smallest
  -- degree with `w ∈ (mFib 0)^k \ (mFib 0)^(k+1)`! Wait: `(mFib 0)` is generated by `fibGen 0 i`
  -- (`i : Fin 20`), so `(mFib 0)^k / (mFib 0)^(k+1)` is spanned by `k`-fold products of elements
  -- of `mFib 0`! On a `k`-fold product `a₁ ⋯ a_k`:
  -- `(E - k αE)^M (a₁ ⋯ a_k) ∈ (mFib 0)^(k+1)` for `M = 3 k + 1` (since `(E - αE)^4 (a_i) ∈ m^2`)!
  --   AND `(D - k αD) (a₁ ⋯ a_k) ∈ (mFib 0)^(k+1)` (since `(D - αD) (a_i) ∈ m^2`)!
  -- Therefore:
  --   `(1 - k αE)^(3 k + 1) • w = (E - k αE)^(3 k + 1) w ∈ (mFib 0)^(k+1)` ⇒ `1 = k * αE`!
  --   `(λ - k αD) • w = (D - k αD) w ∈ (mFib 0)^(k+1)` ⇒ `λ = k * αD`!
  -- Hence `αE ≠ 0`, `k_x = k_y` (both `= 1 / αE`!), and `μ = k_x * αD = k_y * αD = ν`!!
  have hE_pow4 : ∀ z ∈ mFib ex 0,
      (⇑(E.toLinearMap - αE • (LinearMap.id : FibAlg 0 →ₗ[ℂ] FibAlg 0)))^[4] z ∈
        (mFib ex 0) ^ 2 := by
    intro z hz
    let N : FibAlg 0 →ₗ[ℂ] FibAlg 0 := E.toLinearMap - αE • LinearMap.id
    have hNm : ∀ u ∈ mFib ex 0, N u ∈ mFib ex 0 := fun u hu =>
      (mFib ex 0).sub_mem (hEm u hu) (ideal_c_smul_mem (mFib ex 0) _ hu)
    have hN_deg1 : ∀ u ∈ mFib ex 0, deg1Of (N u).1 =
        (TE - αE • (LinearMap.id : Deg1Space →ₗ[ℂ] Deg1Space)) (deg1Of u.1) := by
      intro u hu
      refine Prod.ext (funext fun ℓ => funext fun b => ?_) ?_
      · change coeff _ ((E u).1.1 ℓ - αE • u.1.1 ℓ) = _
        rw [coeff_sub, coeff_smul, show coeff _ ((E u).1.1 ℓ) = (deg1Of (E u).1).1 ℓ b from rfl,
          hE_TE u hu]; rfl
      · change ((E u).1.2 - αE • u.1.2).coeff 1 = _
        rw [Polynomial.coeff_sub, Polynomial.coeff_smul,
          show ((E u).1.2).coeff 1 = (deg1Of (E u).1).2 from rfl, hE_TE u hu]; rfl
    set u4 : FibAlg 0 := N (N (N (N z)))
    have hu4m : u4 ∈ mFib ex 0 := hNm _ (hNm _ (hNm _ (hNm _ hz)))
    have hu4_d1 : deg1Of u4.1 = 0 := by
      dsimp only [u4]
      rw [hN_deg1 _ (hNm _ (hNm _ (hNm _ hz))), hN_deg1 _ (hNm _ (hNm _ hz)),
        hN_deg1 _ (hNm _ hz), hN_deg1 _ hz]
      exact deg1Lin_sub_pow4_zero (pE 0) (rE 0) (deg1Of z.1)
    change u4 ∈ (mFib ex 0) ^ 2
    rw [mem_mFib_sq_iff_bge2]
    refine ⟨fibAlg_le_bAlg ex 0 u4.2, fun k hk => ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ((mem_mFib_iff_bge1 ex 0 u4).mp hu4m).2 0 (by omega)
    · refine Prod.ext (funext fun ℓ => ?_)
        (by simp [targetFibComp, show u4.1.2.coeff 1 = 0 from congrArg Prod.snd hu4_d1])
      dsimp only [targetFibComp]
      ext t; rw [coeff_homogeneousComponent, Prod.fst_zero, Pi.zero_apply, coeff_zero]
      split_ifs with htd; swap; · rfl
      have ht01 : t 0 + t 1 = 3 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
          Fin.sum_univ_two] using htd
      have ht1 : t 1 < 4 := by omega
      rw [show t = Finsupp.equivFunOnFinite.symm ![3 - t 1, t 1] by
        ext i; fin_cases i <;> simp; omega]
      exact congrFun (congrFun (congrArg Prod.fst hu4_d1) ℓ) ⟨t 1, ht1⟩
  -- Shifted Leibniz rule: `(E - (α + β))(a * b) = ((E - α) a) * b + a * ((E - β) b)`!
  let shE (β : ℂ) : FibAlg 0 →ₗ[ℂ] FibAlg 0 := E.toLinearMap - β • LinearMap.id
  have hshE_leib : ∀ (β₁ β₂ : ℂ) (a b : FibAlg 0),
      shE (β₁ + β₂) (a * b) = shE β₁ a * b + a * shE β₂ b := by
    intro β₁ β₂ a b
    simp only [shE, LinearMap.sub_apply, Derivation.coeFn_coe, Derivation.leibniz,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]; ring
  have hshE_m : ∀ (β : ℂ) {K : ℕ} {u : FibAlg 0}, u ∈ (mFib ex 0) ^ K →
      shE β u ∈ (mFib ex 0) ^ K := by
    have haux : ∀ (K : ℕ) (β : ℂ) {u : FibAlg 0}, u ∈ (mFib ex 0) ^ K →
        shE β u ∈ (mFib ex 0) ^ K := by
      intro K; induction K with
      | zero => intro _ _ _; simp
      | succ K ih =>
        intro β u hu; rw [pow_succ'] at hu ⊢
        refine Submodule.mul_induction_on hu (fun a ha b hb => ?_)
          (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        have h := hshE_leib β 0 a b
        rw [add_zero] at h; rw [h]
        exact Submodule.add_mem _
          (Ideal.mul_mem_mul ((mFib ex 0).sub_mem (hEm a ha) (ideal_c_smul_mem (mFib ex 0) β ha))
            hb)
          (Ideal.mul_mem_mul ha (ih 0 hb))
    exact fun β {K _} hu => haux K β hu
  have hit_add : ∀ (L : FibAlg 0 →ₗ[ℂ] FibAlg 0) (m : ℕ) (u v : FibAlg 0),
      (⇑L)^[m] (u + v) = (⇑L)^[m] u + (⇑L)^[m] v := by
    intro L m; induction m with
    | zero => simp
    | succ m ihm =>
      intro u v
      rw [Function.iterate_succ', Function.comp_apply, ihm, map_add]
      simp only [Function.comp_apply]
  -- By binomial Leibniz induction, `(shE (β₁ + β₂))^(p + q - 1) (a * b)` is in `m^(K₁ + K₂ + 1)`
  -- whenever `(shE β₁)^p a ∈ m^(K₁ + 1)` and `(shE β₂)^q b ∈ m^(K₂ + 1)`:
  have hshE_prod : ∀ (n : ℕ) {p q K₁ K₂ : ℕ} {β₁ β₂ : ℂ} {a b : FibAlg 0},
      p + q = n → a ∈ (mFib ex 0) ^ K₁ → b ∈ (mFib ex 0) ^ K₂ →
      ((shE β₁)^[p] a) ∈ (mFib ex 0) ^ (K₁ + 1) →
      ((shE β₂)^[q] b) ∈ (mFib ex 0) ^ (K₂ + 1) →
      ((shE (β₁ + β₂))^[n] (a * b)) ∈ (mFib ex 0) ^ (K₁ + K₂ + 1) := by
    intro n; induction n with
    | zero =>
      intro p q K₁ K₂ β₁ β₂ a b hpq _ hb ha _
      have hp0 : p = 0 := by omega
      subst hp0; simp only [Function.iterate_zero, id_eq] at ha ⊢
      rw [show K₁ + K₂ + 1 = (K₁ + 1) + K₂ by omega, pow_add]
      exact Ideal.mul_mem_mul ha hb
    | succ n ih =>
      intro p q K₁ K₂ β₁ β₂ a b hpq ha hb hap hbq
      by_cases hp0 : p = 0
      · subst hp0; simp only [Function.iterate_zero, id_eq] at hap
        have hmem : a * b ∈ (mFib ex 0) ^ (K₁ + K₂ + 1) := by
          rw [show K₁ + K₂ + 1 = (K₁ + 1) + K₂ by omega, pow_add]
          exact Ideal.mul_mem_mul hap hb
        have hiter : ∀ m : ℕ, ∀ u ∈ (mFib ex 0) ^ (K₁ + K₂ + 1),
            ((shE (β₁ + β₂))^[m] u) ∈ (mFib ex 0) ^ (K₁ + K₂ + 1) := by
          intro m; induction m with
          | zero => intro u hu; exact hu
          | succ m ihm =>
            intro u hu; rw [Function.iterate_succ', Function.comp_apply]; exact hshE_m _ (ihm u hu)
        exact hiter (n + 1) _ hmem
      · by_cases hq0 : q = 0
        · subst hq0; simp only [Function.iterate_zero, id_eq] at hbq
          have hmem : a * b ∈ (mFib ex 0) ^ (K₁ + K₂ + 1) := by
            rw [show K₁ + K₂ + 1 = K₁ + (K₂ + 1) by omega, pow_add]
            exact Ideal.mul_mem_mul ha hbq
          have hiter : ∀ m : ℕ, ∀ u ∈ (mFib ex 0) ^ (K₁ + K₂ + 1),
              ((shE (β₁ + β₂))^[m] u) ∈ (mFib ex 0) ^ (K₁ + K₂ + 1) := by
            intro m; induction m with
            | zero => intro u hu; exact hu
            | succ m ihm =>
              intro u hu; rw [Function.iterate_succ',
                Function.comp_apply]; exact hshE_m _ (ihm u hu)
          exact hiter (n + 1) _ hmem
        · rw [Function.iterate_succ, Function.comp_apply, hshE_leib, hit_add]
          refine Submodule.add_mem _ ?_ ?_
          · refine ih (p := p - 1) (q := q) (by omega) (hshE_m β₁ ha) hb ?_ hbq
            have hp1 : (p - 1).succ = p := by omega
            rwa [← Function.comp_apply (f := (⇑(shE β₁))^[p - 1]), ← Function.iterate_succ, hp1]
          · refine ih (p := p) (q := q - 1) (by omega) ha (hshE_m β₂ hb) hap ?_
            have hq1 : (q - 1).succ = q := by omega
            rwa [← Function.comp_apply (f := (⇑(shE β₂))^[q - 1]), ← Function.iterate_succ, hq1]
  have hshE_powK : ∀ (K : ℕ), 1 ≤ K → ∀ u ∈ (mFib ex 0) ^ K,
      ((shE ((K : ℂ) * αE))^[4 * K] u) ∈ (mFib ex 0) ^ (K + 1) := by
    intro K; induction K with
    | zero => intro h; omega
    | succ K ih =>
      rcases K with _ | K'
      · intro _ u hu; simpa [shE] using hE_pow4 u (by simpa using hu)
      · intro _ u hu
        have hsp : (mFib ex 0) ^ (K' + 2) = mFib ex 0 * (mFib ex 0) ^ (K' + 1) := pow_succ' _ _
        rw [hsp] at hu
        refine Submodule.mul_induction_on hu (fun a ha b hb => ?_)
          (fun a b ha hb => by rw [hit_add]; exact Submodule.add_mem _ ha hb)
        have hβ : ((K' + 2 : ℕ) : ℂ) * αE = αE + ((K' + 1 : ℕ) : ℂ) * αE := by
          push_cast; ring
        have ha1 : a ∈ (mFib ex 0) ^ 1 := by rwa [pow_one]
        have hmem := hshE_prod (4 * (K' + 2)) (p := 4) (q := 4 * (K' + 1))
          (K₁ := 1) (K₂ := K' + 1) (by omega) ha1 hb (hE_pow4 a ha) (ih (by omega) b hb)
        rwa [← hβ, show 1 + (K' + 1) + 1 = K' + 3 by omega] at hmem
  have hD_powK : ∀ (K : ℕ), 1 ≤ K → ∀ u ∈ (mFib ex 0) ^ K,
      D u - ((K : ℂ) * αD) • u ∈ (mFib ex 0) ^ (K + 1) := by
    intro K; induction K with
    | zero => intro h; omega
    | succ K ih =>
      rcases K with _ | K'
      · intro _ u hu; simpa using hαD u (by simpa using hu)
      · intro _ u hu
        rw [show (mFib ex 0) ^ (K' + 2) = mFib ex 0 * (mFib ex 0) ^ (K' + 1) from pow_succ' _ _]
          at hu
        refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun a b ha hb => by
          have hlin : D (a + b) - (((K' + 1 + 1 : ℕ) : ℂ) * αD) • (a + b) =
              (D a - (((K' + 1 + 1 : ℕ) : ℂ) * αD) • a) +
              (D b - (((K' + 1 + 1 : ℕ) : ℂ) * αD) • b) := by
            rw [map_add, smul_add]; abel
          rw [hlin]; exact Submodule.add_mem _ ha hb)
        have hid : D (a * b) - (((K' + 2 : ℕ) : ℂ) * αD) • (a * b) =
            (D a - αD • a) * b + a * (D b - (((K' + 1 : ℕ) : ℂ) * αD) • b) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          simp only [Algebra.smul_def, map_mul, map_natCast]; push_cast; ring
        rw [hid]
        refine Submodule.add_mem _ ?_ ?_
        · rw [show K' + 2 + 1 = 2 + (K' + 1) by omega, pow_add]
          exact Ideal.mul_mem_mul (hαD a ha) hb
        · rw [pow_succ']
          exact Ideal.mul_mem_mul ha (ih (by omega) b hb)
  -- For any `w ≠ 0` with `E w = w` and `D w = γ • w`, extract the exact valuation `K ≥ 1` with
  -- `1 = K * αE` and `γ = K * αD`!
  have heigen_rel : ∀ (w : FibAlg 0) (γ : ℂ), w ≠ 0 → E w = w → D w = γ • w →
      ∃ K : ℕ, 1 ≤ K ∧ (K : ℂ) * αE = 1 ∧ (K : ℂ) * αD = γ := by
    intro w γ hw0 hEw hDw
    have hwm : w ∈ mFib ex 0 := by
      let c0 : ℂ := w.1.2.coeff 0
      let z : FibAlg 0 := w - algebraMap ℂ (FibAlg 0) c0
      have hzm : z ∈ mFib ex 0 := by change (w.1.2 - Polynomial.C c0).coeff 0 = 0; simp [c0]
      have hEz : E w = E z := by simp [z, map_sub, Derivation.map_algebraMap]
      rw [← hEw, hEz]; exact hEm z hzm
    have hnot_all : ¬ ∀ K : ℕ, 1 ≤ K → w ∈ (mFib ex 0) ^ K := by
      intro hall; apply hw0; apply Subtype.ext
      rcases bAlg_eq_sum w.1 (fibAlg_le_bAlg ex 0 w.2) with ⟨N, hN⟩
      change w.1 = 0; rw [hN]
      exact Finset.sum_eq_zero fun k _ =>
        (mFib_pow_le_bge ex 0 (k + 1) (hall (k + 1) (by omega))).2 k (by omega)
    classical
    push Not at hnot_all
    let Kmin : ℕ := Nat.find hnot_all
    obtain ⟨hKmin1, hw_not⟩ := Nat.find_spec hnot_all
    have hKmin2 : 2 ≤ Kmin := by
      by_contra hlt
      have h1 : Nat.find hnot_all = 1 := by omega
      exact hw_not (by rw [h1, pow_one]; exact hwm)
    let K : ℕ := Kmin - 1
    have hK1 : 1 ≤ K := by omega
    have hwK : w ∈ (mFib ex 0) ^ K := by
      by_contra hnot
      exact Nat.find_min hnot_all (show K < Kmin by omega) ⟨hK1, hnot⟩
    have hwK1 : w ∉ (mFib ex 0) ^ (K + 1) := by
      rwa [show K + 1 = Kmin by omega]
    refine ⟨K, hK1, ?_, ?_⟩
    · have hmem := hshE_powK K hK1 w hwK
      have hstep : ∀ (m : ℕ), ((shE ((K : ℂ) * αE))^[m] w) = (1 - (K : ℂ) * αE) ^ m • w := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ', Function.comp_apply, ihm, map_smul,
            show shE ((K : ℂ) * αE) w = (1 - (K : ℂ) * αE) • w by
              simp only [shE, LinearMap.sub_apply, Derivation.coeFn_coe, hEw,
                LinearMap.smul_apply, LinearMap.id_apply]; rw [sub_smul, one_smul],
            smul_smul, pow_succ]
      rw [hstep] at hmem
      by_contra hne
      have hc : (1 - (K : ℂ) * αE) ^ (4 * K) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hne))
      have hm' := ideal_c_smul_mem ((mFib ex 0) ^ (K + 1)) ((1 - (K : ℂ) * αE) ^ (4 * K))⁻¹ hmem
      rw [inv_smul_smul₀ hc] at hm'; exact hwK1 hm'
    · have hmem := hD_powK K hK1 w hwK
      rw [hDw, ← sub_smul] at hmem
      by_contra hne
      have hc : γ - (K : ℂ) * αD ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hm' := ideal_c_smul_mem ((mFib ex 0) ^ (K + 1)) (γ - (K : ℂ) * αD)⁻¹ hmem
      rw [inv_smul_smul₀ hc] at hm'; exact hwK1 hm'
  obtain ⟨Kx, _, hKxE, hKxD⟩ := heigen_rel x μ hx0 hEx hDx
  obtain ⟨Ky, _, hKyE, hKyD⟩ := heigen_rel y ν hy0 hEy hDy
  have hαE0 : αE ≠ 0 := fun h => by rw [h, mul_zero] at hKxE; exact zero_ne_one hKxE
  have hKeq : (Kx : ℂ) = (Ky : ℂ) := mul_right_cancel₀ hαE0 (hKxE.trans hKyE.symm)
  exact hμν (by rw [← hKxD, ← hKyD, hKeq])

end

end Mo353119Sec3

namespace Mo353119Glue

open scoped BigOperators
open MvPolynomial OMA.S_mo_353119

private lemma evalT_fromPolyRing (c : ℂ) (g : MvPolynomial (Fin 20) (Polynomial ℂ)) :
    evalT c (Mo353119Sec2.fromPolyRing g) = MvPolynomial.map (Polynomial.evalRingHom c) g := by
  have heq : (evalT c).toRingHom.comp Mo353119Sec2.fromPolyRing =
      MvPolynomial.map (Polynomial.evalRingHom c) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, Mo353119Sec2.fromPolyRing, eval₂Hom_C, map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_evalRingHom]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval_add]
      | monomial k a =>
        simp only [tEmbed, Polynomial.aeval_monomial, map_mul, map_pow, algebraMap_eq,
          evalT, aeval_C, aeval_X, Polynomial.eval_monomial]
    · intro i
      simp [Mo353119Sec2.fromPolyRing, evalT]
  exact RingHom.congr_fun heq g

private lemma phiFib_surj_ge2 {k : ℕ} (hk : 2 ≤ k) (c : ℂ) (z : Mo353119Sec2.TargetFib)
    (hzl : ∀ ℓ : Fin 6, (z.1 ℓ).IsHomogeneous (3 * k))
    (hzp : ∃ a : ℂ, z.2 = Polynomial.monomial k a) :
    ∃ g : BaseRing 20, g.IsHomogeneous k ∧ Mo353119Sec2.phiFib c g = z := by
  rcases hzp with ⟨a, ha⟩
  let z' : Mo353119Sec2.TargetFam :=
    (fun ℓ => MvPolynomial.map Polynomial.C (z.1 ℓ), Polynomial.monomial k (Polynomial.C a))
  have hzl' : ∀ ℓ : Fin 6, (z'.1 ℓ).IsHomogeneous (3 * k) := by
    intro ℓ s hs
    dsimp only [z'] at hs
    rw [coeff_map] at hs
    exact hzl ℓ (fun h0 => hs (by rw [h0, map_zero]))
  obtain ⟨g', hg'h, hg'eq⟩ := Mo353119Sec2.phiFam_surj_deg hk z' hzl' ⟨Polynomial.C a, rfl⟩
  refine ⟨evalT c (Mo353119Sec2.fromPolyRing g'), ?_, ?_⟩
  · rw [evalT_fromPolyRing]
    intro s hs
    rw [coeff_map] at hs
    exact hg'h (fun h0 => hs (by rw [h0, map_zero]))
  · rw [← Mo353119Sec2.specTarget_phiFam, Mo353119Sec2.phiFam_fromPolyRing, hg'eq]
    refine Prod.ext (funext fun ℓ => ?_) ?_
    · change MvPolynomial.map (Polynomial.evalRingHom c) (MvPolynomial.map Polynomial.C (z.1 ℓ)) =
        z.1 ℓ
      rw [MvPolynomial.map_map]
      have hid : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by
        ext r; simp
      rw [hid, MvPolynomial.map_id]
    · change Polynomial.map (Polynomial.evalRingHom c) (Polynomial.monomial k (Polynomial.C a)) =
        z.2
      rw [ha, Polynomial.map_monomial]; simp

private lemma sec2Exports : Mo353119Sec3.Sec2Exports where
  phiFib_ver3 := Mo353119Sec2.phiFib_eq_ver3
  ver3_surj := Mo353119Sec2.ver3Map_surj_deg
  evalLine_hom := Mo353119Sec2.evalLine_isHomogeneous
  cubPoly_hom := Mo353119Sec2.cubPoly_isHomogeneous ℂ
  surj_ge2 := phiFib_surj_ge2

private noncomputable def fiberEquivFibAlg (c : ℂ) :
    (BaseRing 20 ⧸ fiberIdeal Mo353119Sec2.witnessIdeal c) ≃ₐ[ℂ] Mo353119Sec3.FibAlg c := by
  let f : BaseRing 20 →ₐ[ℂ] Mo353119Sec3.FibAlg c := (Mo353119Sec2.phiFib c).rangeRestrict
  have hf_surj : Function.Surjective f := fun y => by
    obtain ⟨g, hg⟩ := y.2
    exact ⟨g, Subtype.ext hg⟩
  have hker : fiberIdeal Mo353119Sec2.witnessIdeal c = RingHom.ker f.toRingHom := by
    rw [Mo353119Sec2.fiberIdeal_witnessIdeal c]
    ext g
    exact ⟨fun hg => Subtype.ext hg, fun hg => congrArg Subtype.val hg⟩
  exact (Ideal.quotientEquivAlgOfEq ℂ hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective hf_surj)

theorem witnessIdeal_not_groebner :
    ¬ ∃ (m : ℕ) (J : Ideal (FamRing m)),
      IsGroebnerFamily m J ∧ IsFiberwiseIsomorphic Mo353119Sec2.witnessIdeal J := by
  rintro ⟨m, J, ⟨_, hJ1_hom, _, hJ_init⟩, hfib⟩
  obtain ⟨e1⟩ := hfib 1
  obtain ⟨e0⟩ := hfib 0
  have hnoniso : IsEmpty (Mo353119Sec3.FibAlg 0 ≃ₐ[ℂ] Mo353119Sec3.FibAlg 1) :=
    Mo353119Sec3.isEmpty_fibAlg0_equiv_fibAlg1 sec2Exports
  obtain ⟨E, D, _, hspanD, x, y, μ, ν, hx, hy, hEx, hEy, hDx, hDy, hμν⟩ :=
    Mo353119Sec1.hasRankTwoDerivation_of_initialIdeal hnoniso
      (fiberIdeal J 1) (fiberIdeal J 0) hJ1_hom hJ_init
      ((fiberEquivFibAlg 1).symm.trans e1) ((fiberEquivFibAlg 0).symm.trans e0)
  exact Mo353119Sec3.not_hasRankTwoDerivation_fibAlg0 sec2Exports
    ⟨E, D, eq_top_iff.mpr fun a _ => hspanD a, x, y, μ, ν, hx, hy, hμν, hEx, hEy, hDx, hDy⟩

end Mo353119Glue

theorem OMA.solution : type_of% @OMA.S_mo_353119.main :=
  ⟨20, Mo353119Sec2.witnessIdeal, Mo353119Sec2.witnessIdeal_isFlatFamily,
   Mo353119Glue.witnessIdeal_not_groebner⟩
