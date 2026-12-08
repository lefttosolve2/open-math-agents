import OMAStatements.S_mo_429848
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.CompactOpen

namespace MO429848Proof

open OMA.S_mo_429848 Filter Topology Set MvPolynomial

lemma mkProj_eq_iff {N : ℕ} (u v : NonzeroVec N) :
    mkProj u = mkProj v ↔ ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1 :=
  Quotient.eq (r := projSetoid N)

lemma isHomogeneous_eval_smul {ι : Type*} {P : MvPolynomial ι ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : ℂ) (v : ι → ℂ) :
    eval (c • v) P = c ^ d * eval v P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial]
  have hd : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (Finsupp.mem_support_iff.mp hm)
  have hprod : (∏ i ∈ m.support, (c * v i) ^ m i) =
      c ^ d * ∏ i ∈ m.support, v i ^ m i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul]
  rw [hprod]; ring

lemma weight_one_le_totalDegree {ι : Type*} {P : MvPolynomial ι ℂ} {m : ι →₀ ℕ}
    (hm : m ∈ P.support) : m.degree ≤ P.totalDegree := by
  exact le_totalDegree hm

lemma mem_coneIdeal {N : ℕ} {V : Set (ProjSpace N)} {P : MvPolynomial (Fin (N + 1)) ℂ} :
    P ∈ coneIdeal V ↔ ∀ v ∈ affineCone V, eval v P = 0 :=
  Iff.rfl

lemma mvpoly_eq_zero_of_eval_zero : ∀ {m : ℕ} {P : MvPolynomial (Fin m) ℂ},
    (∀ v : Fin m → ℂ, eval v P = 0) → P = 0
  | 0, P, h => by
    have hP : P = C (coeff 0 P) := by
      ext d
      have hd : d = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hd; simp [coeff_C]
    have h0 := h 0
    rw [hP, eval_C] at h0
    rw [hP, h0, map_zero]
  | m + 1, P, h => by
    let Q : Polynomial (MvPolynomial (Fin m) ℂ) := finSuccEquiv ℂ m P
    have hQ : Q = 0 := Polynomial.ext fun k => by
      rw [Polynomial.coeff_zero]
      refine mvpoly_eq_zero_of_eval_zero fun w => ?_
      let q : Polynomial ℂ := Q.map (eval w)
      have hq : q = 0 := Polynomial.funext fun t => by
        rw [Polynomial.eval_zero, Polynomial.eval_map]
        have ht := h (Fin.cons t w)
        have hfe : eval (Fin.cons t w) P =
          Polynomial.eval t ((finSuccEquiv ℂ m P).map (eval w)) := by
          let lhsHom : MvPolynomial (Fin (m + 1)) ℂ →+* ℂ := eval (Fin.cons t w)
          let rhsHom : MvPolynomial (Fin (m + 1)) ℂ →+* ℂ :=
            (Polynomial.evalRingHom t).comp
              ((Polynomial.mapRingHom (eval w)).comp (finSuccEquiv ℂ m).toRingEquiv.toRingHom)
          change lhsHom P = rhsHom P
          refine RingHom.congr_fun (ringHom_ext (fun a => ?_) (fun j => ?_)) P
          · dsimp only [lhsHom, rhsHom, RingHom.comp_apply]
            rw [eval_C, show (finSuccEquiv ℂ m).toRingEquiv.toRingHom (C a) = Polynomial.C (C a) by
                simp [finSuccEquiv_apply]]; simp
          · cases j using Fin.cases with
            | zero => simp [lhsHom, rhsHom, finSuccEquiv_X_zero]
            | succ j => simp [lhsHom, rhsHom, finSuccEquiv_X_succ]
        rw [← Polynomial.eval_map]; exact hfe.symm.trans ht
      simpa [q, Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff k) hq
    exact (finSuccEquiv ℂ m).injective (by simpa [Q] using hQ)

lemma mem_radical_of_eval_zero {m : ℕ} {I : Ideal (MvPolynomial (Fin m) ℂ)}
    {P : MvPolynomial (Fin m) ℂ}
    (h : ∀ u : Fin m → ℂ, (∀ R ∈ I, eval u R = 0) → eval u P = 0) :
    P ∈ I.radical := by
  have hmem : P ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
    change ∀ u ∈ MvPolynomial.zeroLocus ℂ I, aeval u P = 0
    intro u hu
    have hu' : ∀ R ∈ I, eval u R = 0 := fun R hR => by
      have := hu R hR
      simpa [aeval_def, Algebra.algebraMap_eq_smul_one, eval_eq, eval₂_eq] using this
    simpa [aeval_def, Algebra.algebraMap_eq_smul_one, eval_eq, eval₂_eq] using h u hu'
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem

lemma coneIdeal_eq_radical_of_iff {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    {V : Set (ProjSpace N)}
    (hV : ∀ v : Fin (N + 1) → ℂ, v ∈ affineCone V ↔ ∀ R ∈ I, eval v R = 0) :
    coneIdeal V = I.radical := by
  refine le_antisymm (fun P hP => mem_radical_of_eval_zero fun v hv => hP v ((hV v).mpr hv)) ?_
  intro P hP v hv
  rcases hP with ⟨k, hk⟩
  have h0 : eval v (P ^ k) = 0 := (hV v).mp hv (P ^ k) hk
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

lemma isHomogeneous_component_of_ne {ι : Type*} {P : MvPolynomial ι ℂ} {d m : ℕ}
    (hP : P.IsHomogeneous d) (hm : m ≠ d) :
    homogeneousComponent m P = 0 := by
  ext a
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with ha
  · by_contra hne
    have h1 : (Finsupp.weight 1) a = m := by
      rw [← ha, Finsupp.weight_apply, Finsupp.degree, Finsupp.sum]
      exact Finset.sum_congr rfl fun _ _ => mul_one _
    exact hm (h1.symm.trans (hP hne))
  · rfl

lemma isHomogeneous_zero_eq_C {ι : Type*} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous 0) : ∃ a : ℂ, P = C a := by
  classical
  refine ⟨coeff 0 P, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst hd; simp [coeff_C]
  · rw [coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have h0 : ∑ x ∈ d.support, d x = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hP hne
    rcases Finsupp.support_nonempty_iff.mpr hd with ⟨i, hi⟩
    have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : d i ≤ ∑ x ∈ d.support, d x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    omega

lemma homogeneousComponent_mul' {ι : Type*} (k : ℕ) (P Q : MvPolynomial ι ℂ) :
    homogeneousComponent k (P * Q) =
      ∑ x ∈ Finset.antidiagonal k, homogeneousComponent x.1 P * homogeneousComponent x.2 Q := by
  classical
  ext d
  simp only [coeff_homogeneousComponent, coeff_sum, coeff_mul]
  split_ifs with hd
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at huv
    have hdeg_add : ∀ a b : ι →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b => by
      let U := a.support ∪ b.support
      have ha : a.degree = ∑ x ∈ U, a x :=
        Finset.sum_subset Finset.subset_union_left fun _ _ h => Finsupp.notMem_support_iff.mp h
      have hb : b.degree = ∑ x ∈ U, b x :=
        Finset.sum_subset Finset.subset_union_right fun _ _ h => Finsupp.notMem_support_iff.mp h
      have hab' : (a + b).degree = ∑ x ∈ U, (a x + b x) :=
        Finset.sum_subset Finsupp.support_add fun _ _ h => Finsupp.notMem_support_iff.mp h
      rw [hab', ha, hb, Finset.sum_add_distrib]
    have hsum : uv.1.degree + uv.2.degree = k := by rw [← hdeg_add, huv, hd]
    rw [Finset.sum_eq_single (uv.1.degree, uv.2.degree)]
    · simp
    · intro ab _ hne
      by_cases h1 : uv.1.degree = ab.1
      · have h2 : ¬ uv.2.degree = ab.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
        simp [h1, h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr hsum) h
  · symm
    refine Finset.sum_eq_zero fun ab hab => Finset.sum_eq_zero fun uv huv => ?_
    rw [Finset.mem_antidiagonal] at hab huv
    by_cases h1 : uv.1.degree = ab.1
    · by_cases h2 : uv.2.degree = ab.2
      · exfalso; apply hd; have hda : (uv.1 + uv.2).degree = uv.1.degree + uv.2.degree := by
          let U := uv.1.support ∪ uv.2.support
          have ha : uv.1.degree = ∑ x ∈ U,
            uv.1 x :=
              Finset.sum_subset Finset.subset_union_left fun _ _ h =>
                Finsupp.notMem_support_iff.mp h
          have hb : uv.2.degree = ∑ x ∈ U,
            uv.2 x :=
              Finset.sum_subset Finset.subset_union_right fun _ _ h =>
                Finsupp.notMem_support_iff.mp h
          have hc : (uv.1 + uv.2).degree = ∑ x ∈ U,
            (uv.1 x + uv.2 x) :=
              Finset.sum_subset Finsupp.support_add fun _ _ h => Finsupp.notMem_support_iff.mp h
          rw [hc, ha, hb, Finset.sum_add_distrib]
        rw [← huv, hda, h1, h2, hab]
      · simp [h1, h2]
    · simp [h1]

lemma continuous_eval_mv {ι : Type*} (P : MvPolynomial ι ℂ) :
    Continuous (fun v : ι → ℂ => eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : (fun v : ι → ℂ => eval v (C a)) = fun _ => a := funext fun _ => eval_C a
    rw [this]; exact continuous_const
  | add f g hp hq =>
    have : (fun v : ι → ℂ => eval v (f + g)) = fun v => eval v f + eval v g :=
      funext fun v => map_add (eval v) f g
    rw [this]; exact hp.add hq
  | mul_X f i hp =>
    have : (fun v : ι → ℂ => eval v (f * X i)) = fun v => eval v f * v i :=
      funext fun v => by rw [map_mul, eval_X]
    rw [this]; exact hp.mul (continuous_apply i)

lemma finite_poly_roots {P : Polynomial ℂ} (hP : P ≠ 0) :
    {z : ℂ | P.eval z = 0}.Finite :=
  P.roots.toFinset.finite_toSet.subset fun _ hz =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz)

lemma ringKrullDim_mvPolynomial_fin (m : ℕ) :
    ringKrullDim (MvPolynomial (Fin m) ℂ) = (m : WithBot ℕ∞) := by
  induction m with
  | zero =>
    have hf : IsField (MvPolynomial (Fin 0) ℂ) :=
      (isEmptyRingEquiv ℂ (Fin 0)).toMulEquiv.isField (Field.toIsField ℂ)
    let _ : Field (MvPolynomial (Fin 0) ℂ) := hf.toField
    have : Subsingleton (PrimeSpectrum (MvPolynomial (Fin 0) ℂ)) :=
      ⟨fun p q => PrimeSpectrum.ext (by
        have hp : p.asIdeal = ⊥ := eq_bot_iff.mpr fun x hx => by
          by_contra hx0
          exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hx (isUnit_iff_ne_zero.mpr
            hx0))
        have hq : q.asIdeal = ⊥ := eq_bot_iff.mpr fun x hx => by
          by_contra hx0
          exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hx (isUnit_iff_ne_zero.mpr
            hx0))
        rw [hp, hq])⟩
    have : Nonempty (PrimeSpectrum (MvPolynomial (Fin 0) ℂ)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
    simp [ringKrullDim, Order.krullDim_eq_zero_of_unique]
  | succ m ih =>
    have heq : ringKrullDim (MvPolynomial (Fin (m + 1)) ℂ) =
        ringKrullDim (Polynomial (MvPolynomial (Fin m) ℂ)) :=
      ringKrullDim_eq_of_ringEquiv (finSuccEquiv ℂ m).toRingEquiv
    rw [heq, Polynomial.ringKrullDim_of_isNoetherianRing, ih]
    push_cast; rfl

lemma isProjZariskiClosed_empty (N : ℕ) : IsProjZariskiClosed (∅ : Set (ProjSpace N)) := by
  refine ⟨{(1 : MvPolynomial (Fin (N + 1)) ℂ)}, ?_, ?_⟩
  · intro P hP; rw [mem_singleton_iff.mp hP]; exact ⟨0, isHomogeneous_one (Fin (N + 1)) ℂ⟩
  · ext p; simp only [mem_empty_iff_false, false_iff]
    intro hp
    induction p using Quotient.inductionOn with
    | h v =>
      have := hp 1 (mem_singleton 1) v rfl
      rw [map_one] at this
      exact one_ne_zero this

lemma isProjZariskiClosed_univ (N : ℕ) : IsProjZariskiClosed (univ : Set (ProjSpace N)) :=
  ⟨∅, fun _ h => False.elim h, by ext p; simp [projZeroLocus]⟩

lemma isProjZariskiOpen_univ (N : ℕ) : IsProjZariskiOpen (univ : Set (ProjSpace N)) := by
  unfold IsProjZariskiOpen; rw [compl_univ]; exact isProjZariskiClosed_empty N

def stdE0Vec (N : ℕ) : NonzeroVec N :=
  ⟨Pi.single 0 (1 : ℂ), fun h =>
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin (N + 1)))⟩

lemma isProjZariskiClosed_singleton_e0 (N : ℕ) :
    IsProjZariskiClosed ({mkProj (stdE0Vec N)} : Set (ProjSpace N)) := by
  let e0 : NonzeroVec N := stdE0Vec N
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {P | ∃ i : Fin (N + 1), i ≠ 0 ∧ P = X i}
  refine ⟨S, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩; exact ⟨1, isHomogeneous_X ℂ i⟩
  · ext p
    induction p using Quotient.inductionOn with
    | h v =>
      change mkProj v = mkProj e0 ↔ ∀ P ∈ S, ∀ u : NonzeroVec N,
        mkProj u = mkProj v → eval u.1 P = 0
      constructor
      · intro h P hP u hu
        rcases hP with ⟨i, hi, rfl⟩
        rcases (mkProj_eq_iff u e0).mp (hu.trans h) with ⟨c, _, huc⟩
        simp [huc, e0, stdE0Vec, Pi.single_eq_of_ne hi]
      · intro h
        have hvi : ∀ i : Fin (N + 1), i ≠ 0 → v.1 i = 0 := fun i hi => by
          simpa using h (X i) ⟨i, hi, rfl⟩ v rfl
        have hv0 : v.1 0 ≠ 0 := fun h0 => v.2 (funext fun i => by
          by_cases hi : i = 0
          · subst hi; exact h0
          · exact hvi i hi)
        refine (mkProj_eq_iff v e0).mpr ⟨v.1 0, hv0, funext fun i => ?_⟩
        by_cases hi : i = 0
        · subst hi; simp [e0, stdE0Vec]
        · simp [e0, stdE0Vec, hvi i hi, Pi.single_eq_of_ne hi]

lemma isSubvarietyOf_singleton {N : ℕ} {W : Set (ProjSpace N)} {p : ProjSpace N}
    (hp : p ∈ W) (hcl : IsProjZariskiClosed ({p} : Set (ProjSpace N))) :
    IsSubvarietyOf W {p} :=
  ⟨singleton_subset_iff.mpr hp,
    ⟨singleton_nonempty p, fun _ _ _ _ hsub => by
      rcases hsub (mem_singleton p) with h1 | h2
      · exact Or.inl (singleton_subset_iff.mpr h1)
      · exact Or.inr (singleton_subset_iff.mpr h2)⟩,
    {p}, hcl, by ext q; simp only [mem_singleton_iff, mem_inter_iff]; exact
      ⟨fun h => ⟨h ▸ hp, h⟩, fun h => h.2⟩⟩

lemma hasKrullDim_singleton {N : ℕ} {p : ProjSpace N}
    (hcl : IsProjZariskiClosed ({p} : Set (ProjSpace N))) :
    HasKrullDim ({p} : Set (ProjSpace N)) 0 := by
  refine ⟨⟨fun _ => {p}, fun _ => isSubvarietyOf_singleton (mem_singleton p) hcl,
    fun i j hij => by omega⟩, fun k ⟨ch, hsub, hlt⟩ => ?_⟩
  by_contra hk
  have h01 : (⟨0, by omega⟩ : Fin (k + 1)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hs := hlt _ _ h01
  rcases (hsub ⟨0, by omega⟩).2.1.1 with ⟨q, hq⟩
  have hqp : q = p := mem_singleton_iff.mp ((hsub ⟨0, by omega⟩).1 hq)
  subst hqp
  exact hs.2 fun x hx => (mem_singleton_iff.mp ((hsub ⟨1, by omega⟩).1 hx)).symm ▸ hq

lemma coneIdeal_mem_homogeneous_component {N : ℕ} {V : Set (ProjSpace N)}
    {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P ∈ coneIdeal V) (m : ℕ) :
    homogeneousComponent m P ∈ coneIdeal V := by
  rw [mem_coneIdeal] at hP ⊢
  intro v hv
  have hcone : ∀ c : ℂ, c • v ∈ affineCone V := fun c => by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    · rcases hv with rfl | ⟨hv0, hmv⟩
      · exact Or.inl (by simp)
      · refine Or.inr ⟨smul_ne_zero hc hv0, ?_⟩
        have heq : mkProj ⟨c • v, smul_ne_zero hc hv0⟩ = mkProj ⟨v, hv0⟩ :=
          (mkProj_eq_iff _ _).mpr ⟨c, hc, rfl⟩
        rwa [heq]
  let q : Polynomial ℂ :=
    ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.C (eval v (homogeneousComponent i P)) * Polynomial.X ^ i
  have hq_eval : ∀ c : ℂ, q.eval c = 0 := fun c => by
    have hsum := sum_homogeneousComponent P
    have he := hP (c • v) (hcone c)
    conv_lhs at he => rw [← hsum]
    simp only [map_sum] at he
    have hrew : ∀ i ∈ Finset.range (P.totalDegree + 1),
        eval (c • v) (homogeneousComponent i P) =
          eval v (homogeneousComponent i P) * c ^ i := fun i _ => by
      rw [isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous i P) c v, mul_comm]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.sum_congr rfl hrew]; exact he
  have hq0 : q = 0 := Polynomial.funext fun c => by simpa using hq_eval c
  by_cases hm : m < P.totalDegree + 1
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff m) hq0
    simpa [q, Polynomial.finsetSum_coeff, Finset.mem_range.mpr hm] using hc
  · rw [homogeneousComponent_eq_zero' m P fun d hd => by
      have h1 := weight_one_le_totalDegree hd; omega]; simp

lemma coneIdeal_isPrime_of_irred {N : ℕ} {V : Set (ProjSpace N)} (hV : IsProjIrreducible V) :
    (coneIdeal V).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h1 => ?_, fun {A B} hAB => ?_⟩
  · have h1m : (1 : MvPolynomial (Fin (N + 1)) ℂ) ∈ coneIdeal V := h1 ▸ Submodule.mem_top
    have := (mem_coneIdeal.mp h1m) 0 (Or.inl rfl); norm_num at this
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA, hB⟩
    have hexA : ∃ r : ℕ, homogeneousComponent r A ∉ coneIdeal V := by
      by_contra hall; push Not at hall; apply hA
      rw [← sum_homogeneousComponent A]; exact Ideal.sum_mem _ fun r _ => hall r
    have hexB : ∃ s : ℕ, homogeneousComponent s B ∉ coneIdeal V := by
      by_contra hall; push Not at hall; apply hB
      rw [← sum_homogeneousComponent B]; exact Ideal.sum_mem _ fun s _ => hall s
    classical
    let r₀ := Nat.find hexA
    let s₀ := Nat.find hexB
    have hr₀ : homogeneousComponent r₀ A ∉ coneIdeal V := Nat.find_spec hexA
    have hs₀ : homogeneousComponent s₀ B ∉ coneIdeal V := Nat.find_spec hexB
    have hr_lt : ∀ r < r₀, homogeneousComponent r A ∈ coneIdeal V :=
      fun r hr => of_not_not (Nat.find_min hexA hr)
    have hs_lt : ∀ s < s₀, homogeneousComponent s B ∈ coneIdeal V :=
      fun s hs => of_not_not (Nat.find_min hexB hs)
    have hcomp : homogeneousComponent (r₀ + s₀) (A * B) ∈ coneIdeal V :=
      coneIdeal_mem_homogeneous_component hAB (r₀ + s₀)
    have hprod_mem : homogeneousComponent r₀ A * homogeneousComponent s₀ B ∈ coneIdeal V := by
      rw [homogeneousComponent_mul'] at hcomp
      let term : ℕ × ℕ → MvPolynomial (Fin (N + 1)) ℂ := fun ij =>
        homogeneousComponent ij.1 A * homogeneousComponent ij.2 B
      have hmem0 : ((r₀, s₀) : ℕ × ℕ) ∈ Finset.antidiagonal (r₀ + s₀) :=
        Finset.mem_antidiagonal.mpr rfl
      have hsplit : ∑ ij ∈ Finset.antidiagonal (r₀ + s₀), term ij =
          term (r₀, s₀) + ∑ ij ∈ (Finset.antidiagonal (r₀ + s₀)).erase (r₀, s₀), term ij :=
        (Finset.add_sum_erase _ term hmem0).symm
      rw [hsplit] at hcomp
      have hrest : ∑ ij ∈ (Finset.antidiagonal (r₀ + s₀)).erase (r₀, s₀),
          homogeneousComponent ij.1 A * homogeneousComponent ij.2 B ∈ coneIdeal V := by
        refine Ideal.sum_mem _ fun ij hij => ?_
        have hne : ij ≠ (r₀, s₀) := Finset.ne_of_mem_erase hij
        have hsum : ij.1 + ij.2 = r₀ + s₀ :=
          Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
        by_cases h1 : ij.1 < r₀
        · exact Ideal.mul_mem_right _ _ (hr_lt ij.1 h1)
        · have h2 : ij.2 < s₀ := by
            rcases Nat.eq_or_lt_of_not_lt h1 with he1 | hgt1
            · apply lt_of_le_of_ne (by omega)
              intro he2; exact hne (Prod.ext he1 he2)
            · omega
          exact Ideal.mul_mem_left _ _ (hs_lt ij.2 h2)
      simpa [term] using (coneIdeal V).sub_mem hcomp hrest
    let PA := homogeneousComponent r₀ A
    let PB := homogeneousComponent s₀ B
    have hcov : V ⊆ projZeroLocus {PA} ∪ projZeroLocus {PB} := by
      intro p hp
      induction p using Quotient.inductionOn with
      | h v =>
        have h0 : eval v.1 PA * eval v.1 PB = 0 := by
          rw [← map_mul]; exact mem_coneIdeal.mp hprod_mem v.1 (Or.inr ⟨v.2, hp⟩)
        rcases mul_eq_zero.mp h0 with ha | hb
        · refine Or.inl fun P hP u hu => ?_
          rw [mem_singleton_iff.mp hP]
          rcases (mkProj_eq_iff u v).mp hu with ⟨c, _, huc⟩
          rw [huc, isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous r₀ A), ha, mul_zero]
        · refine Or.inr fun P hP u hu => ?_
          rw [mem_singleton_iff.mp hP]
          rcases (mkProj_eq_iff u v).mp hu with ⟨c, _, huc⟩
          rw [huc, isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous s₀ B), hb, mul_zero]
    have hclA : IsProjZariskiClosed (projZeroLocus {PA}) :=
      ⟨{PA}, fun _ h => h ▸ ⟨r₀, homogeneousComponent_isHomogeneous r₀ A⟩, rfl⟩
    have hclB : IsProjZariskiClosed (projZeroLocus {PB}) :=
      ⟨{PB}, fun _ h => h ▸ ⟨s₀, homogeneousComponent_isHomogeneous s₀ B⟩, rfl⟩
    have hto_cone : ∀ {d : ℕ} {Q : MvPolynomial (Fin (N + 1)) ℂ},
        Q.IsHomogeneous d → V ⊆ projZeroLocus {Q} → Q ∈ coneIdeal V := by
      intro d Q hQ hsub
      rw [mem_coneIdeal]
      rintro v (rfl | ⟨hv0, hmv⟩)
      · rcases hV.1 with ⟨p, hp⟩
        induction p using Quotient.inductionOn with
        | h w =>
          have hw : eval w.1 Q = 0 := hsub hp Q (mem_singleton Q) w rfl
          have h0w : (0 : Fin (N + 1) → ℂ) = (0 : ℂ) • w.1 := by simp
          rw [h0w, isHomogeneous_eval_smul hQ, hw, mul_zero]
      · exact hsub hmv Q (mem_singleton Q) ⟨v, hv0⟩ rfl
    rcases hV.2 _ _ hclA hclB hcov with hsA | hsB
    · exact hr₀ (hto_cone (homogeneousComponent_isHomogeneous r₀ A) hsA)
    · exact hs₀ (hto_cone (homogeneousComponent_isHomogeneous s₀ B) hsB)

lemma coneIdeal_strictAnti {N : ℕ} {V₁ V₂ : Set (ProjSpace N)}
    (hcl₁ : IsProjZariskiClosed V₁) (hne₁ : V₁.Nonempty) (hlt : V₁ ⊂ V₂) :
    coneIdeal V₂ < coneIdeal V₁ := by
  refine lt_of_le_of_ne (fun P hP => mem_coneIdeal.mpr fun v hv =>
    mem_coneIdeal.mp hP v (by
      rcases hv with rfl | ⟨hv0, hm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv0, hlt.1 hm⟩)) fun heq => ?_
  rcases Set.exists_of_ssubset hlt with ⟨q, hq₂, hq₁⟩
  rcases hcl₁ with ⟨S, hShom, rfl⟩
  simp only [projZeroLocus, mem_ofPred] at hq₁
  push Not at hq₁
  rcases hq₁ with ⟨Q, hQS, vq, rfl, hQne⟩
  rcases hShom Q hQS with ⟨d, hQd⟩
  have hQ1 : Q ∈ coneIdeal (projZeroLocus S) := by
    rw [mem_coneIdeal]
    rintro v (rfl | ⟨hv0, hmv⟩)
    · rcases hne₁ with ⟨p, hp⟩
      induction p using Quotient.inductionOn with
      | h w =>
        have hw : eval w.1 Q = 0 := hp Q hQS w rfl
        rw [show (0 : Fin (N + 1) → ℂ) = (0 : ℂ) • w.1 by simp,
          isHomogeneous_eval_smul hQd, hw, mul_zero]
    · exact hmv Q hQS ⟨v, hv0⟩ rfl
  rw [← heq] at hQ1
  exact hQne (mem_coneIdeal.mp hQ1 vq.1 (Or.inr ⟨vq.2, hq₂⟩))

lemma krullDim_le_of_closed_and_proper {N : ℕ} {Y : Set (ProjSpace N)}
    (hYcl : IsProjZariskiClosed Y) {P : MvPolynomial (Fin (N + 1)) ℂ}
    (hPne : P ≠ 0) (hPY : P ∈ coneIdeal Y) {k : ℕ} (hk : HasKrullDimGe Y k) :
    k + 1 ≤ N := by
  rcases hk with ⟨ch, hsub, hlt⟩
  have hch_cl : ∀ i : Fin (k + 1), IsProjZariskiClosed (ch i) := fun i => by
    rcases (hsub i).2.2 with ⟨Z, hZcl, hZeq⟩
    rw [hZeq]
    rcases hYcl with ⟨S₁, hS₁, rfl⟩
    rcases hZcl with ⟨S₂, hS₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun Q hQ => hQ.elim (hS₁ Q) (hS₂ Q), ?_⟩
    ext p; simp only [mem_inter_iff, projZeroLocus, mem_union, mem_ofPred]
    exact ⟨fun ⟨h1, h2⟩ Q hQ v hv => hQ.elim (fun h => h1 Q h v hv) (fun h => h2 Q h v hv),
      fun h => ⟨fun Q hQ v hv => h Q (Or.inl hQ) v hv, fun Q hQ v hv => h Q (Or.inr hQ) v hv⟩⟩
  let Mplus : Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
    RingHom.ker (eval (0 : Fin (N + 1) → ℂ))
  have hMp_prime : Mplus.IsPrime := RingHom.ker_isPrime _
  let pChain : Fin (k + 3) → PrimeSpectrum (MvPolynomial (Fin (N + 1)) ℂ) := fun j =>
    if hj0 : j.1 = 0 then ⟨⊥, Ideal.isPrime_bot⟩
    else if hjk : j.1 ≤ k + 1 then
      let idx : Fin (k + 1) := ⟨k + 1 - j.1, by omega⟩
      ⟨coneIdeal (ch idx), coneIdeal_isPrime_of_irred (hsub idx).2.1⟩
    else ⟨Mplus, hMp_prime⟩
  have hstrict : StrictMono pChain := by
    intro a b hab
    change (pChain a).asIdeal < (pChain b).asIdeal
    have hab' : a.1 < b.1 := hab
    have hbot_lt : ∀ idx : Fin (k + 1), (⊥ : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) <
        coneIdeal (ch idx) := fun idx =>
      lt_of_le_of_ne bot_le fun heq => hPne (Ideal.mem_bot.mp (heq ▸
        mem_coneIdeal.mpr fun v hv => mem_coneIdeal.mp hPY v (by
          rcases hv with rfl | ⟨hv0, hm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hv0, (hsub idx).1 hm⟩)))
    have hlt_Mp : ∀ idx : Fin (k + 1), coneIdeal (ch idx) < Mplus := fun idx => by
      refine lt_of_le_of_ne (fun Q hQ => mem_coneIdeal.mp hQ 0 (Or.inl rfl)) fun heq => ?_
      rcases (hsub idx).2.1.1 with ⟨p, hp⟩
      induction p using Quotient.inductionOn with
      | h v =>
        have hex : ∃ r : Fin (N + 1), v.1 r ≠ 0 := Function.ne_iff.mp v.2
        rcases hex with ⟨r, hr⟩
        have hXr : (X r : MvPolynomial (Fin (N + 1)) ℂ) ∈ Mplus := by
          change eval 0 (X r) = 0; simp
        rw [← heq] at hXr
        exact hr (by simpa using mem_coneIdeal.mp hXr v.1 (Or.inr ⟨v.2, hp⟩))
    have hidx_lt : ∀ idx1 idx2 : Fin (k + 1), idx2 < idx1 →
        coneIdeal (ch idx1) < coneIdeal (ch idx2) := fun idx1 idx2 hi =>
      coneIdeal_strictAnti (hch_cl idx2) (hsub idx2).2.1.1 (hlt idx2 idx1 hi)
    dsimp only [pChain]
    split_ifs with ha0 hak hb0 hbk hb0' hbk' hb0'' hbk''
    · omega
    · exact hbot_lt _
    · exact (hbot_lt ⟨0, by omega⟩).trans (hlt_Mp _)
    · omega
    · exact hidx_lt ⟨k + 1 - a.1, by omega⟩ ⟨k + 1 - b.1, by omega⟩ (by simp [Fin.lt_def]; omega)
    · exact hlt_Mp _
    · omega
    · omega
    · omega
  have hchain_le : ((k + 2 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin (N + 1)) ℂ) := by
    rw [ringKrullDim, Order.krullDim]
    exact le_iSup_of_le
      { length := k + 2
        toFun := pChain
        step := fun i => hstrict i.castSucc_lt_succ } le_rfl
  rw [ringKrullDim_mvPolynomial_fin (N + 1)] at hchain_le
  have hnat : k + 2 ≤ N + 1 := by exact_mod_cast hchain_le
  omega

lemma coneTangentSubmodule {N : ℕ} (V : Set (ProjSpace N)) (v : Fin (N + 1) → ℂ) :
    ∃ T : Submodule ℂ (Fin (N + 1) → ℂ),
      (T : Set (Fin (N + 1) → ℂ)) = coneTangentSpace V v := by
  refine ⟨
    { carrier := coneTangentSpace V v
      zero_mem' := fun P _ => by simp
      add_mem' := fun {a b} ha hb P hP => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha P hP, hb P hP, add_zero]
      smul_mem' := fun c {a} ha P hP => by
        have : ∑ i : Fin (N + 1), eval v (pderiv i P) * (c * a i) =
            c * ∑ i : Fin (N + 1), eval v (pderiv i P) * a i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [Pi.smul_apply, smul_eq_mul, this, ha P hP, mul_zero] }, rfl⟩

def p1Pt (s t : ℂ) (h : (![s, t] : Fin 2 → ℂ) ≠ 0) : ProjSpace 1 :=
  mkProj ⟨![s, t], h⟩

lemma p1_e0_ne : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin 2))

lemma p1_e1_ne : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (1 : Fin 2))

lemma p1_1z_ne (z : ℂ) : (![(1 : ℂ), z] : Fin 2 → ℂ) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin 2))

lemma p1_w1_ne (w : ℂ) : (![w, (1 : ℂ)] : Fin 2 → ℂ) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (1 : Fin 2))

noncomputable def dehomP1 (P : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X) P

lemma dehomP1_eval (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (dehomP1 P).eval z = eval ![(1 : ℂ), z] P := by
  unfold dehomP1
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i ih =>
    fin_cases i <;> simp [map_mul, ih]

lemma isHomogeneous_p1_eq_zero_of_dehom {P : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) (hd : dehomP1 P = 0) : P = 0 := by
  have heval : ∀ v : Fin 2 → ℂ, eval v P = 0 := fun v => by
    by_cases hv0 : v 0 = 0
    · have hlim : Filter.Tendsto (fun n : ℕ => eval ![(((n : ℝ) + 1)⁻¹ : ℂ), v 1] P)
          Filter.atTop (nhds (eval ![0, v 1] P)) := by
        have hc : Continuous (fun w : ℂ => eval ![w, v 1] P) :=
          (continuous_eval_mv P).comp
            (continuous_pi fun i => by fin_cases i <;> fun_prop)
        have ht : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
          have hr : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x :=
            0)).tendsto.comp hr
        exact hc.continuousAt.tendsto.comp ht
      have hzero : ∀ n : ℕ, eval ![(((n : ℝ) + 1)⁻¹ : ℂ), v 1] P = 0 := fun n => by
        let c : ℂ := (((n : ℝ) + 1)⁻¹ : ℂ)
        have hc0 : c ≠ 0 := inv_ne_zero (by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity))
        have hsm : (![c, v 1] : Fin 2 → ℂ) = c • ![1, c⁻¹ * v 1] := by
          ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hc0]
        rw [hsm, isHomogeneous_eval_smul hP, ← dehomP1_eval, hd, Polynomial.eval_zero, mul_zero]
      have hv_eq : v = ![0, v 1] := by ext i; fin_cases i <;> simp [hv0]
      rw [hv_eq]
      exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)
    · have hsm : v = v 0 • ![1, (v 0)⁻¹ * v 1] := by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hv0]
      rw [hsm, isHomogeneous_eval_smul hP, ← dehomP1_eval, hd, Polynomial.eval_zero, mul_zero]
  exact mvpoly_eq_zero_of_eval_zero heval

lemma p1_proper_closed_finite {Z : Set (ProjSpace 1)} (hZ : IsProjZariskiClosed Z)
    (hproper : Z ≠ univ) : Z.Finite := by
  rcases hZ with ⟨S, hShom, rfl⟩
  have hex : ∃ P ∈ S, P ≠ 0 := by
    by_contra hall; push Not at hall; apply hproper
    ext p; simp only [mem_univ, iff_true, projZeroLocus, mem_ofPred]
    intro P hP v _; rw [hall P hP, map_zero]
  rcases hex with ⟨P, hPS, hPne⟩
  rcases hShom P hPS with ⟨d, hPd⟩
  have hqne : dehomP1 P ≠ 0 := fun h0 => hPne (isHomogeneous_p1_eq_zero_of_dehom hPd h0)
  let finSet : Set (ProjSpace 1) :=
    {p1Pt 0 1 p1_e1_ne} ∪ (fun z : ℂ => p1Pt 1 z (p1_1z_ne z)) '' {z : ℂ | (dehomP1 P).eval z = 0}
  have hfin : finSet.Finite :=
    Set.Finite.union (finite_singleton (p1Pt 0 1 p1_e1_ne)) ((finite_poly_roots hqne).image fun z :
      ℂ => p1Pt 1 z (p1_1z_ne z))
  refine hfin.subset fun p hp => ?_
  induction p using Quotient.inductionOn with
  | h v =>
    by_cases hv0 : v.1 0 = 0
    · refine Or.inl ?_
      have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (funext fun i => by fin_cases i <;> assumption)
      exact (mkProj_eq_iff v _).mpr ⟨v.1 1, hv1, funext fun i => by fin_cases i <;> simp [hv0]⟩
    · refine Or.inr ⟨(v.1 0)⁻¹ * v.1 1, ?_, ?_⟩
      · change (dehomP1 P).eval ((v.1 0)⁻¹ * v.1 1) = 0; rw [dehomP1_eval]
        have hsm : (![(1 : ℂ), (v.1 0)⁻¹ * v.1 1] : Fin 2 → ℂ) = (v.1 0)⁻¹ • v.1 := by
          ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv0]
        rw [hsm, isHomogeneous_eval_smul hPd, hp P hPS v rfl, mul_zero]
      · exact (mkProj_eq_iff _ v).mpr ⟨(v.1 0)⁻¹, inv_ne_zero hv0,
          funext fun i => by fin_cases i <;> simp [inv_mul_cancel₀ hv0]⟩

lemma p1_isIrreducible : IsProjIrreducible (univ : Set (ProjSpace 1)) := by
  refine ⟨⟨p1Pt 1 0 p1_e0_ne, trivial⟩, fun Z₁ Z₂ h₁ h₂ hcov => ?_⟩
  by_contra hnot;   push Not at hnot
  have hfin : (Z₁ ∪ Z₂).Finite :=
    (p1_proper_closed_finite h₁ fun he => hnot.1 (he ▸ subset_rfl)).union
      (p1_proper_closed_finite h₂ fun he => hnot.2 (he ▸ subset_rfl))
  have hinf : (univ : Set (ProjSpace 1)).Infinite := by
    refine Set.infinite_univ_iff.mpr (Infinite.of_injective
      (fun n : ℕ => p1Pt 1 (n : ℂ) (p1_1z_ne (n : ℂ))) fun a b hab => ?_)
    rcases (mkProj_eq_iff _ _).mp hab with ⟨c, _, hc⟩
    have hc1 : c = 1 := by simpa using (congrFun hc 0).symm
    have h2 : (a : ℂ) = (b : ℂ) := by simpa [hc1] using congrFun hc 1
    exact Nat.cast_injective h2
  exact hinf (hfin.subset hcov)

lemma p1_isProjectiveVariety : IsProjectiveVariety (univ : Set (ProjSpace 1)) :=
  ⟨isProjZariskiClosed_univ 1, p1_isIrreducible⟩

lemma p1_isQuasiProjective : IsQuasiProjectiveVariety (univ : Set (ProjSpace 1)) :=
  ⟨p1_isIrreducible, univ, univ, isProjZariskiClosed_univ 1, isProjZariskiOpen_univ 1,
    (inter_self univ).symm⟩

lemma p1_e0_closed : IsProjZariskiClosed ({p1Pt 1 0 p1_e0_ne} : Set (ProjSpace 1)) := by
  have heq : p1Pt 1 0 p1_e0_ne = mkProj (stdE0Vec 1) :=
    (mkProj_eq_iff _ _).mpr ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp [stdE0Vec]⟩
  rw [heq]; exact isProjZariskiClosed_singleton_e0 1

lemma p1_hasKrullDim_one : HasKrullDim (univ : Set (ProjSpace 1)) 1 := by
  let ch : Fin 2 → Set (ProjSpace 1) := ![{p1Pt 1 0 p1_e0_ne}, univ]
  have hge : HasKrullDimGe (univ : Set (ProjSpace 1)) 1 := by
    refine ⟨ch, fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact isSubvarietyOf_singleton trivial p1_e0_closed
      · exact ⟨subset_rfl, p1_isIrreducible, univ, isProjZariskiClosed_univ 1,
          (inter_self univ).symm⟩
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · dsimp only [ch, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => ?_⟩
        have hm : p1Pt 0 1 p1_e1_ne ∈ ({p1Pt 1 0 p1_e0_ne} : Set (ProjSpace 1)) := by
          exact h.symm.subset (mem_univ _)
        rcases (mkProj_eq_iff _ _).mp (mem_singleton_iff.mp hm) with ⟨c, _, hc⟩
        have h0 : (0 : ℂ) = c := by simpa using congrFun hc (0 : Fin 2)
        have h1 : (1 : ℂ) = 0 := by simpa [← h0] using congrFun hc (1 : Fin 2)
        exact one_ne_zero h1
      · exact absurd hij (not_lt_of_ge (by simp))
      · exact absurd hij (lt_irrefl _)
  refine ⟨hge, fun k ⟨c, hsub, hlt⟩ => ?_⟩
  by_contra hk
  have hk2 : 2 ≤ k := by omega
  have h01 : c ⟨0, by omega⟩ ⊂ c ⟨1, by omega⟩ := hlt _ _ (by simp [Fin.lt_def])
  have h12 : c ⟨1, by omega⟩ ⊂ c ⟨2, by omega⟩ := hlt _ _ (by simp [Fin.lt_def])
  have hne_univ : c ⟨1, by omega⟩ ≠ univ := fun hu =>
    h12.2 (hu.symm ▸ subset_univ _)
  rcases (hsub ⟨1, by omega⟩).2.2 with ⟨Z₁, hZ₁cl, hZ₁eq⟩
  rw [univ_inter] at hZ₁eq
  have hfin1 : (c ⟨1, by omega⟩).Finite := hZ₁eq ▸ p1_proper_closed_finite hZ₁cl (hZ₁eq ▸ hne_univ)
  have hsing : ∀ p : ProjSpace 1, IsProjZariskiClosed ({p} : Set (ProjSpace 1)) := fun p => by
    induction p using Quotient.inductionOn with
    | h v =>
      let P : MvPolynomial (Fin 2) ℂ := C (v.1 1) * X 0 - C (v.1 0) * X 1
      refine ⟨{P}, fun _ h => h ▸ ⟨1, ?_⟩, ?_⟩
      · exact ((isHomogeneous_C _ _).mul (isHomogeneous_X _ 0)).sub
          ((isHomogeneous_C _ _).mul (isHomogeneous_X _ 1))
      · ext q
        induction q using Quotient.inductionOn with
        | h u =>
          simp only [mem_singleton_iff, projZeroLocus, forall_eq, mem_ofPred]
          constructor
          · intro hqu w hw
            rcases (mkProj_eq_iff w v).mp (hw.trans hqu) with ⟨a, _, haw⟩
            simp [P, haw]; ring
          · intro h0
            have hdet : v.1 1 * u.1 0 - v.1 0 * u.1 1 = 0 := by simpa [P] using h0 u rfl
            by_cases hv0 : v.1 0 = 0
            · have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (funext fun i => by fin_cases i <;> assumption)
              have hu0 : u.1 0 = 0 := by
                rw [hv0, zero_mul, sub_zero] at hdet; exact (mul_eq_zero.mp hdet).resolve_left hv1
              have hu1 : u.1 1 ≠ 0 := fun h1 => u.2 (funext fun i => by fin_cases i <;> assumption)
              exact (mkProj_eq_iff u v).mpr ⟨u.1 1 * (v.1 1)⁻¹,
                mul_ne_zero hu1 (inv_ne_zero hv1),
                funext fun i => by
                  fin_cases i
                  · simp [hv0, hu0]
                  · change u.1 1 = u.1 1 * (v.1 1)⁻¹ * v.1 1
                    rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]⟩
            · have hu1 : u.1 1 = u.1 0 * (v.1 0)⁻¹ * v.1 1 := by
                apply (mul_left_inj' hv0).mp
                have h1 : v.1 1 * u.1 0 = v.1 0 * u.1 1 := sub_eq_zero.mp hdet
                have h2 : u.1 0 * (v.1 0 * (v.1 0)⁻¹) * v.1 1 = v.1 1 * u.1 0 := by
                  rw [mul_inv_cancel₀ hv0]; ring
                linear_combination -h1 - h2
              have hu0 : u.1 0 ≠ 0 := fun h0' => u.2 (funext fun i => by
                fin_cases i <;> simp [h0', hu1])
              exact (mkProj_eq_iff u v).mpr ⟨u.1 0 * (v.1 0)⁻¹,
                mul_ne_zero hu0 (inv_ne_zero hv0),
                funext fun i => by
                  fin_cases i
                  · change u.1 0 = u.1 0 * (v.1 0)⁻¹ * v.1 0
                    rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
                  · change u.1 1 = u.1 0 * (v.1 0)⁻¹ * v.1 1
                    exact hu1⟩
  have hfin_cl : ∀ S : Set (ProjSpace 1), S.Finite → IsProjZariskiClosed S := fun S hSf => by
    refine Set.Finite.induction_on S hSf (isProjZariskiClosed_empty 1) fun {a s} _ _ ih => ?_
    rcases hsing a with ⟨S₁, hS₁, he₁⟩
    rcases ih with ⟨S₂, hS₂, he₂⟩
    let Sprod : Set (MvPolynomial (Fin 2) ℂ) := {R | ∃ P ∈ S₁, ∃ Q ∈ S₂, R = P * Q}
    refine ⟨Sprod, ?_, ?_⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      rcases hS₁ P hP with ⟨d₁, hd₁⟩; rcases hS₂ Q hQ with ⟨d₂, hd₂⟩
      exact ⟨d₁ + d₂, hd₁.mul hd₂⟩
    · ext q
      change (q = a ∨ q ∈ s) ↔ q ∈ projZeroLocus Sprod
      rw [show q = a ↔ q ∈ projZeroLocus S₁ by rw [← he₁, mem_singleton_iff], he₂]
      constructor
      · rintro (h1 | h2) _ ⟨P, hP, Q, hQ, rfl⟩ w hw
        · rw [map_mul, h1 P hP w hw, zero_mul]
        · rw [map_mul, h2 Q hQ w hw, mul_zero]
      · intro h
        by_cases h1 : q ∈ projZeroLocus S₁
        · exact Or.inl h1
        · refine Or.inr fun Q hQ w hw => ?_
          simp only [projZeroLocus, mem_ofPred] at h1; push Not at h1
          rcases h1 with ⟨P, hP, w', hw', hPne⟩
          rcases hS₁ P hP with ⟨d₁, hd₁⟩
          rcases (mkProj_eq_iff w' w).mp (hw'.trans hw.symm) with ⟨c, hc, hcw⟩
          have hPw : eval w.1 P ≠ 0 := fun h0 => hPne (by
            rw [hcw, isHomogeneous_eval_smul hd₁, h0, mul_zero])
          have hmul := h (P * Q) ⟨P, hP, Q, hQ, rfl⟩ w hw
          rw [map_mul] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left hPw
  rcases (hsub ⟨0, by omega⟩).2.1.1 with ⟨p₀, hp₀⟩
  rcases Set.exists_of_ssubset h01 with ⟨p₁, hp₁, hp₁not⟩
  have hne01 : p₁ ≠ p₀ := fun he => hp₁not (he ▸ hp₀)
  let rest : Set (ProjSpace 1) := c ⟨1, by omega⟩ \ {p₀}
  have hcov1 : c ⟨1, by omega⟩ ⊆ {p₀} ∪ rest := fun x hx => by
    by_cases h : x = p₀
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  rcases (hsub ⟨1, by omega⟩).2.1.2 _ _ (hsing p₀) (hfin_cl rest (hfin1.sdiff)) hcov1
    with hs1 | hs2
  · exact hne01 (mem_singleton_iff.mp (hs1 hp₁))
  · exact (hs2 (h01.1 hp₀)).2 rfl

lemma p1_isSmooth : IsSmoothVariety (univ : Set (ProjSpace 1)) 1 := by
  intro p _
  refine ⟨trivial, fun v _ => ?_⟩
  have hideal : coneIdeal (univ : Set (ProjSpace 1)) = ⊥ :=
    eq_bot_iff.mpr fun P hP => Ideal.mem_bot.mpr (mvpoly_eq_zero_of_eval_zero fun w =>
      hP w ((em (w = 0)).imp_right fun hw => ⟨hw, trivial⟩))
  refine ⟨⊤, ?_, by rw [finrank_top, Module.finrank_pi, Fintype.card_fin]⟩
  ext u; simp [coneTangentSpace, hideal]

lemma p1_no_codim_two {W : Set (ProjSpace 1)} (hne : W.Nonempty) :
    ¬ HasCodimAtLeast 1 W 2 := by
  rintro (hempty | ⟨dW, _, hle⟩)
  · exact hne.ne_empty hempty
  · omega

lemma p1_projClosure_id :
    IsProjectiveClosure (X := (univ : Set (ProjSpace 1))) (Xbar :=
      (univ : Set (ProjSpace 1))) id := by
  refine ⟨p1_isProjectiveVariety, ?_, Function.injective_id, ?_,
    univ, by ext q; simp, isProjZariskiOpen_univ 1, fun q => ⟨q.1, trivial⟩, ?_, fun _ => rfl⟩
  · intro x
    refine ⟨univ, 1, fun j => X j, isProjZariskiOpen_univ 1, trivial,
      fun j => isHomogeneous_X ℂ j, fun x' v _ hv => ?_⟩
    have hev : (fun j : Fin 2 => eval v.1 (X j)) = v.1 := by ext j; simp
    exact ⟨hev.symm ▸ v.2, by simp only [id, hev]; exact hv.symm⟩
  · ext q
    simp only [range_id, image_univ, Subtype.range_coe_subtype, mem_univ, ofPred_true,
      projZariskiClosure, mem_sInter, mem_ofPred, and_imp, iff_true]
    exact fun Z _ hZ => hZ trivial
  · intro x
    refine ⟨univ, 1, fun j => X j, isProjZariskiOpen_univ 1, trivial,
      fun j => isHomogeneous_X ℂ j, fun x' v _ hv => ?_⟩
    have hev : (fun j : Fin 2 => eval v.1 (X j)) = v.1 := by ext j; simp
    exact ⟨hev.symm ▸ v.2, by simp only [hev]; exact hv.symm⟩

noncomputable def cCoeff (n : ℕ) (k : Fin n) : ℝ :=
  if k.1 = 0 then ((4 * (n : ℝ)) ^ (2 * n - 1))⁻¹
  else if k.1 = n - 1 then ((8 * (n : ℝ)) ^ (2 * n - 1))⁻¹
  else 1

lemma cCoeff_pos {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : 0 < cCoeff n k := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold cCoeff; split_ifs <;> positivity

lemma cCoeff_ne_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : (cCoeff n k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (cCoeff_pos hn k))

lemma cCoeff_le_one {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : cCoeff n k ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  unfold cCoeff; split_ifs
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · exact le_rfl

def xIdx (n : ℕ) (k : Fin n) : Fin (n + 2) := ⟨k.1 + 2, by omega⟩

noncomputable def polyFn (n : ℕ) : MvPolynomial (Fin (n + 2)) ℂ :=
  ∑ k : Fin n,
    (X (0 : Fin (n + 2)) ^ (2 * n - 2 - 2 * k.1) *
        X (1 : Fin (n + 2)) ^ (2 * k.1 + 1) * X (xIdx n k) +
      C (cCoeff n k : ℂ) * X (xIdx n k) ^ (2 * n))

noncomputable def polyFnTrunc (n r : ℕ) (hr : r ≤ n) : MvPolynomial (Fin (r + 2)) ℂ :=
  ∑ k : Fin r,
    (X (0 : Fin (r + 2)) ^ (2 * n - 2 - 2 * k.1) *
        X (1 : Fin (r + 2)) ^ (2 * k.1 + 1) * X (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) +
      C (cCoeff n ⟨k.1, by omega⟩ : ℂ) * X (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ^ (2 * n))

lemma polyFnTrunc_isHomogeneous {n r : ℕ} (_hn : 3 ≤ n) (hr : r ≤ n) :
    (polyFnTrunc n r hr).IsHomogeneous (2 * n) := by
  refine Finset.sum_induction _ (fun Q : MvPolynomial (Fin (r + 2)) ℂ =>
    Q.IsHomogeneous (2 * n)) (fun _ _ =>
      IsHomogeneous.add) (isHomogeneous_zero (Fin (r + 2)) ℂ (2 * n)) fun k _ =>
        IsHomogeneous.add ?_ ?_
  · have h1 : ((X (0 : Fin (r + 2)) : MvPolynomial (Fin (r +
      2)) ℂ) ^ (2 * n - 2 - 2 * k.1)).IsHomogeneous
        (2 * n - 2 - 2 * k.1) := by
          simpa using (isHomogeneous_X ℂ (0 : Fin (r + 2))).pow (2 * n - 2 - 2 * k.1)
    have h2 : ((X (1 : Fin (r + 2)) : MvPolynomial (Fin (r + 2)) ℂ) ^ (2 * k.1 + 1)).IsHomogeneous
        (2 * k.1 + 1) := by simpa using (isHomogeneous_X ℂ (1 : Fin (r + 2))).pow (2 * k.1 + 1)
    have h3 := (h1.mul h2).mul (isHomogeneous_X ℂ (⟨k.1 + 2, by omega⟩ : Fin (r + 2)))
    have hdeg : (2 * n - 2 - 2 * k.1) + (2 * k.1 + 1) + 1 = 2 * n := by omega
    rwa [hdeg] at h3
  · have h1 := (isHomogeneous_C (Fin (r + 2)) (cCoeff n ⟨k.1, by omega⟩ : ℂ)).mul
      ((isHomogeneous_X ℂ (⟨k.1 + 2, by omega⟩ : Fin (r + 2))).pow (2 * n))
    simpa using h1

lemma polyFn_isHomogeneous {n : ℕ} (hn : 3 ≤ n) : (polyFn n).IsHomogeneous (2 * n) :=
  polyFnTrunc_isHomogeneous hn le_rfl

lemma polyFnTrunc_eval {n r : ℕ} (hr : r ≤ n) (v : Fin (r + 2) → ℂ) :
    eval v (polyFnTrunc n r hr) =
      ∑ k : Fin r,
        (v 0 ^ (2 * n - 2 - 2 * k.1) * v 1 ^ (2 * k.1 + 1) * v ⟨k.1 + 2, by omega⟩ +
          (cCoeff n ⟨k.1, by omega⟩ : ℂ) * v ⟨k.1 + 2, by omega⟩ ^ (2 * n)) := by
  simp [polyFnTrunc]

lemma polyFn_eval (n : ℕ) (v : Fin (n + 2) → ℂ) :
    eval v (polyFn n) =
      ∑ k : Fin n,
        (v 0 ^ (2 * n - 2 - 2 * k.1) * v 1 ^ (2 * k.1 + 1) * v (xIdx n k) +
          (cCoeff n k : ℂ) * v (xIdx n k) ^ (2 * n)) := by
  simp [polyFn]

lemma homogeneous_factors_of_mul {ι : Type*} {F G H : MvPolynomial ι ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hmul : F = G * H) :
    ∃ p q : ℕ, p + q = d ∧ G.IsHomogeneous p ∧ H.IsHomogeneous q := by
  have hG0 : G ≠ 0 := fun h => hF0 (by simp [hmul, h])
  have hH0 : H ≠ 0 := fun h => hF0 (by simp [hmul, h])
  classical
  have hexG : ∃ r : ℕ, homogeneousComponent r G ≠ 0 := by
    by_contra hall; push Not at hall; apply hG0
    rw [← sum_homogeneousComponent G]; exact Finset.sum_eq_zero fun r _ => hall r
  have hexH : ∃ s : ℕ, homogeneousComponent s H ≠ 0 := by
    by_contra hall; push Not at hall; apply hH0
    rw [← sum_homogeneousComponent H]; exact Finset.sum_eq_zero fun s _ => hall s
  let pmin := Nat.find hexG
  let qmin := Nat.find hexH
  have hpmin : homogeneousComponent pmin G ≠ 0 := Nat.find_spec hexG
  have hqmin : homogeneousComponent qmin H ≠ 0 := Nat.find_spec hexH
  have hGlt : ∀ r < pmin, homogeneousComponent r G = 0 :=
    fun r hr => of_not_not (Nat.find_min hexG hr)
  have hHlt : ∀ s < qmin, homogeneousComponent s H = 0 :=
    fun s hs => of_not_not (Nat.find_min hexH hs)
  let sG := (Finset.range (G.totalDegree + 1)).filter fun r => homogeneousComponent r G ≠ 0
  let sH := (Finset.range (H.totalDegree + 1)).filter fun s => homogeneousComponent s H ≠ 0
  have hsGne : sG.Nonempty := ⟨pmin, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    by_contra hge
    exact hpmin (homogeneousComponent_eq_zero' pmin G fun m hm => by
      have := weight_one_le_totalDegree hm; omega)), hpmin⟩⟩
  have hsHne : sH.Nonempty := ⟨qmin, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    by_contra hge
    exact hqmin (homogeneousComponent_eq_zero' qmin H fun m hm => by
      have := weight_one_le_totalDegree hm; omega)), hqmin⟩⟩
  let pmax := sG.max' hsGne
  let qmax := sH.max' hsHne
  have hpmax : homogeneousComponent pmax G ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem sG hsGne)).2
  have hqmax : homogeneousComponent qmax H ≠ 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem sH hsHne)).2
  have hGgt : ∀ r > pmax, homogeneousComponent r G = 0 := fun r hr => by
    by_contra hne
    have hlt_td : r < G.totalDegree + 1 := by
      by_contra hge
      exact hne (homogeneousComponent_eq_zero' r G fun m hm => by
        have := weight_one_le_totalDegree hm; omega)
    have hle := Finset.le_max' sG r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_td, hne⟩)
    omega
  have hHgt : ∀ s > qmax, homogeneousComponent s H = 0 := fun s hs => by
    by_contra hne
    have hlt_td : s < H.totalDegree + 1 := by
      by_contra hge
      exact hne (homogeneousComponent_eq_zero' s H fun m hm => by
        have := weight_one_le_totalDegree hm; omega)
    have hle := Finset.le_max' sH s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_td, hne⟩)
    omega
  have hcomp_min : homogeneousComponent (pmin + qmin) F ≠ 0 := by
    rw [hmul, homogeneousComponent_mul', Finset.sum_eq_single ((pmin, qmin) : ℕ × ℕ)]
    · exact mul_ne_zero hpmin hqmin
    · intro ij hij hne
      have hs := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 < pmin
      · simp [hGlt ij.1 h1]
      · have h2 : ij.2 < qmin := by
          rcases Nat.eq_or_lt_of_not_lt h1 with he1 | _
          · exact lt_of_le_of_ne (by omega) fun he2 => hne (Prod.ext he1 he2)
          · omega
        simp [hHlt ij.2 h2]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hcomp_max : homogeneousComponent (pmax + qmax) F ≠ 0 := by
    rw [hmul, homogeneousComponent_mul', Finset.sum_eq_single ((pmax, qmax) : ℕ × ℕ)]
    · exact mul_ne_zero hpmax hqmax
    · intro ij hij hne
      have hs := Finset.mem_antidiagonal.mp hij
      by_cases h1 : ij.1 > pmax
      · simp [hGgt ij.1 h1]
      · have h2 : ij.2 > qmax := by
          rcases Nat.eq_or_lt_of_not_lt h1 with he1 | _
          · exact lt_of_le_of_ne (by omega) fun he2 => hne (Prod.ext he1 he2).symm
          · omega
        simp [hHgt ij.2 h2]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hd_min : pmin + qmin = d := by
    by_contra hne; rw [isHomogeneous_component_of_ne hF hne] at hcomp_min; exact hcomp_min rfl
  have hd_max : pmax + qmax = d := by
    by_contra hne; rw [isHomogeneous_component_of_ne hF hne] at hcomp_max; exact hcomp_max rfl
  have hple : pmin ≤ pmax := Nat.find_min' hexG (Finset.mem_filter.mp (sG.max'_mem hsGne)).2
  have hqle : qmin ≤ qmax := Nat.find_min' hexH (Finset.mem_filter.mp (sH.max'_mem hsHne)).2
  have hpeq : pmin = pmax := by omega
  have hqeq : qmin = qmax := by omega
  have hGeq : G = homogeneousComponent pmin G := by
    conv_lhs => rw [← sum_homogeneousComponent G]
    refine Finset.sum_eq_single pmin (fun r _ hr => ?_) fun h => False.elim (hpmin ?_)
    · rcases lt_or_gt_of_ne hr with hlt | hgt
      · exact hGlt r hlt
      · exact hGgt r (hpeq ▸ hgt)
    · exact homogeneousComponent_eq_zero' pmin G fun m hm => by
        have := Finset.mem_range.not.mp h; have := weight_one_le_totalDegree hm; omega
  have hHeq : H = homogeneousComponent qmin H := by
    conv_lhs => rw [← sum_homogeneousComponent H]
    refine Finset.sum_eq_single qmin (fun s _ hs => ?_) fun h => False.elim (hqmin ?_)
    · rcases lt_or_gt_of_ne hs with hlt | hgt
      · exact hHlt s hlt
      · exact hHgt s (hqeq ▸ hgt)
    · exact homogeneousComponent_eq_zero' qmin H fun m hm => by
        have := Finset.mem_range.not.mp h; have := weight_one_le_totalDegree hm; omega
  exact ⟨pmin, qmin, hd_min, hGeq.symm ▸ homogeneousComponent_isHomogeneous pmin G,
    hHeq.symm ▸ homogeneousComponent_isHomogeneous qmin H⟩

lemma bivariate_TX_irred {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : c ≠ 0) :
    Irreducible
      (Polynomial.C (Polynomial.C c) * Polynomial.X ^ m + Polynomial.C Polynomial.X :
        Polynomial (Polynomial ℂ)) := by
  let Q : Polynomial (Polynomial ℂ) :=
    Polynomial.C (Polynomial.C c) * Polynomial.X ^ m + Polynomial.C Polynomial.X
  have hQnu : ¬ IsUnit Q := fun hu => by
    rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
    have hc1 := congrArg (fun p : Polynomial (Polynomial ℂ) => p.coeff m) hr
    rw [Polynomial.coeff_C, if_neg (show m ≠ 0 by omega)] at hc1
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ↓reduceIte, mul_one, Polynomial.coeff_C, if_neg (show m ≠ 0 by omega), add_zero] at hc1
    exact hc (by simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) hc1.symm)
  refine ⟨hQnu, fun A B hAB => ?_⟩
  let swapHom : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
      (Polynomial.C Polynomial.X)
  have hswQ : swapHom Q = Polynomial.X + Polynomial.C (Polynomial.C c * Polynomial.X ^ m) := by
    simp only [Q, swapHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow,
      RingHom.coe_comp, Function.comp_apply, ← map_pow, ← map_mul]
    ring
  have hdeg1 : (swapHom Q).natDegree = 1 := by
    rw [hswQ]; compute_degree!
  have hswAB : swapHom Q = swapHom A * swapHom B := by dsimp only [Q]; rw [hAB, map_mul]
  have hA0 : swapHom A ≠ 0 := fun h0 => by rw [h0, zero_mul] at hswAB; simp [hswAB] at hdeg1
  have hB0 : swapHom B ≠ 0 := fun h0 => by rw [h0, mul_zero] at hswAB; simp [hswAB] at hdeg1
  have hdsum : (swapHom A).natDegree + (swapHom B).natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hA0 hB0, ← hswAB, hdeg1]
  have hunit_of_deg0 : ∀ R : Polynomial (Polynomial ℂ),
      (swapHom R).natDegree = 0 → swapHom R ∣ swapHom Q → IsUnit R := by
    intro R hd0 ⟨S, hRS⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hRS
    have hR0 : (swapHom R).coeff 0 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at hRS
      have := congrArg (fun p => p.natDegree) hRS; simp [hdeg1] at this
    have hlc := congrArg (fun p : Polynomial (Polynomial ℂ) => p.coeff 1) hRS
    rw [hswQ] at hlc
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
      Polynomial.coeff_C_mul] at hlc
    have hu0 : IsUnit ((swapHom R).coeff 0) := IsUnit.of_mul_eq_one _ hlc.symm
    rcases Polynomial.isUnit_iff.mp hu0 with ⟨z, hzu, hz⟩
    have hinj : Function.Injective swapHom := by
      have hinv : ∀ P : Polynomial (Polynomial ℂ), swapHom (swapHom P) = P := fun P => by
        induction P using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | monomial k a =>
          induction a using Polynomial.induction_on' with
          | add f g hf hg =>
            rw [map_add (Polynomial.monomial k), map_add, map_add, hf, hg]
          | monomial l b =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
            dsimp only [swapHom]
            simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
              Polynomial.eval₂_X_pow, ← map_pow]
            rw [RingHom.coe_comp, Function.comp_apply, Polynomial.eval₂_C,
              Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.coe_comp,
              Function.comp_apply, ← map_mul]
      exact Function.LeftInverse.injective hinv
    have hReq : R = Polynomial.C (Polynomial.C z) := hinj (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hz]; simp [swapHom])
    rw [hReq]; exact (hzu.map Polynomial.C).map Polynomial.C
  rcases (show (swapHom A).natDegree = 0 ∨ (swapHom B).natDegree = 0 by omega) with h0 | h0
  · exact Or.inl (hunit_of_deg0 A h0 ⟨swapHom B, hswAB⟩)
  · exact Or.inr (hunit_of_deg0 B h0 ⟨swapHom A, by rw [mul_comm]; exact hswAB⟩)

lemma polyFnTrunc_ne_zero {n r : ℕ} (hn : 3 ≤ n) (hr2 : 2 ≤ r) (hr : r ≤ n) :
    polyFnTrunc n r hr ≠ 0 := fun h0 => by
  let v : Fin (r + 2) → ℂ := Pi.single ⟨2, by omega⟩ 1
  have he := congrArg (eval v) h0
  simp only [map_zero, polyFnTrunc_eval] at he
  rw [Finset.sum_eq_single ⟨0, by omega⟩] at he
  · simp [v, show (0 : Fin (r + 2)) ≠ ⟨2, by omega⟩ from fun h => by
      have hv := congrArg Fin.val h
      dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega,
      show (1 : Fin (r + 2)) ≠ ⟨2, by omega⟩ from fun h => by
        have hv := congrArg Fin.val h
        dsimp only [Fin.val_zero, Fin.val_one] at hv
        omega,
      cCoeff_ne_zero hn ⟨0, by omega⟩] at he
  · intro k _ hk
    have hne : (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ ⟨2, by omega⟩ := fun h =>
      hk (Fin.ext (Nat.add_right_cancel (m := 2) (congrArg Fin.val h)))
    simp [v, hne, show 2 * n ≠ 0 by omega]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma polyFnTrunc_irreducible {n r : ℕ} (hn : 3 ≤ n) (hr2 : 2 ≤ r) (hr : r ≤ n) :
    Irreducible (polyFnTrunc n r hr) := by
  let F := polyFnTrunc n r hr
  have hFhom := polyFnTrunc_isHomogeneous hn hr
  have hF0 := polyFnTrunc_ne_zero hn hr2 hr
  have hFnu : ¬ IsUnit F := fun hu => by
    have h0 : eval (0 : Fin (r + 2) → ℂ) F = 0 := by
      rw [show (0 : Fin (r + 2) → ℂ) = (0 : ℂ) • (0 : Fin (r + 2) → ℂ) by simp,
        isHomogeneous_eval_smul hFhom, zero_pow (by omega), zero_mul]
    exact (hu.map (eval 0)).ne_zero h0
  refine ⟨hFnu, fun G H hGH => ?_⟩
  rcases homogeneous_factors_of_mul hFhom hF0 hGH with ⟨p, q, hpq, hGp, hHq⟩
  by_cases hp0 : p = 0
  · subst hp0
    rcases (isHomogeneous_zero_eq_C hGp) with ⟨a, rfl⟩
    have ha : a ≠ 0 := fun h => hF0 (by simp [hGH, h])
    exact Or.inl ((Ne.isUnit ha).map C)
  · by_cases hq0 : q = 0
    · subst hq0
      rcases (isHomogeneous_zero_eq_C hHq) with ⟨b, rfl⟩
      have hb : b ≠ 0 := fun h => hF0 (by simp [hGH, h])
      exact Or.inr ((Ne.isUnit hb).map C)
    · exfalso
      have haxis : ∀ (k : Fin r),
          ∃ a b : ℂ, a * b = (cCoeff n ⟨k.1, by omega⟩ : ℂ) ∧
            eval (Pi.single (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) 1) G = a ∧
            eval (Pi.single (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) 1) H = b := fun k => by
        let ek : Fin (r + 2) → ℂ := Pi.single ⟨k.1 + 2, by omega⟩ 1
        have he := congrArg (eval ek) hGH
        rw [map_mul, polyFnTrunc_eval, Finset.sum_eq_single k] at he
        · simp only [ek, Pi.single_eq_same, one_pow, mul_one,
            Pi.single_eq_of_ne (show (1 : Fin (r + 2)) ≠ ⟨k.1 + 2, by omega⟩ from fun h => by
              have hv := congrArg Fin.val h
              dsimp only [Fin.val_zero, Fin.val_one] at hv
              omega),
            zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add] at he
          exact ⟨_, _, he.symm, rfl, rfl⟩
        · intro j _ hjk
          have hne : (⟨j.1 + 2, by omega⟩ : Fin (r + 2)) ≠ ⟨k.1 + 2, by omega⟩ := fun h =>
            hjk (Fin.ext (by have : j.1 + 2 = k.1 + 2 := congrArg Fin.val h; omega))
          simp [ek, Pi.single_eq_of_ne hne, zero_pow (show 2 * n ≠ 0 by omega)]
        · intro h; exact absurd (Finset.mem_univ k) h
      let spec : MvPolynomial (Fin (r + 2)) ℂ →+* Polynomial (Polynomial ℂ) :=
        eval₂Hom (Polynomial.C.comp Polynomial.C) fun i : Fin (r + 2) =>
          if i.1 = 0 then 1
          else if i.1 = 1 then Polynomial.C Polynomial.X
          else if i.1 = 2 then Polynomial.X
          else 0
      let c0 : ℂ := (cCoeff n ⟨0, by omega⟩ : ℂ)
      have hc0 : c0 ≠ 0 := cCoeff_ne_zero hn ⟨0, by omega⟩
      let Q : Polynomial (Polynomial ℂ) :=
        Polynomial.C (Polynomial.C c0) * Polynomial.X ^ (2 * n - 1) + Polynomial.C Polynomial.X
      have hspF : spec F = Polynomial.X * Q := by
        dsimp only [F, polyFnTrunc, spec]
        simp only [map_sum, map_add, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X']
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · change (1 : Polynomial (Polynomial ℂ)) ^ (2 * n - 2 - 2 * 0) *
              (Polynomial.C Polynomial.X) ^ (2 * 0 + 1) * Polynomial.X +
              Polynomial.C (Polynomial.C c0) * Polynomial.X ^ (2 * n) = Polynomial.X * Q
          dsimp only [Q]
          have hm : 2 * n = (2 * n - 1) + 1 := by omega
          rw [one_pow, one_mul, show 2 * 0 + 1 = 1 from rfl, pow_one]
          conv_lhs => rw [hm, pow_succ]
          ring
        · intro k _ hk
          have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
          have hif : (if k.1 + 2 = 0 then (1 : Polynomial (Polynomial ℂ))
              else if k.1 + 2 = 1 then Polynomial.C Polynomial.X
              else if k.1 + 2 = 2 then Polynomial.X else 0) = 0 := by
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          change _ * _ + _ * (_ ^ (2 * n)) = 0
          simp only [hif, mul_zero, zero_pow (show 2 * n ≠ 0 by omega), add_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlead : ∀ {R : MvPolynomial (Fin (r + 2)) ℂ} {m : ℕ}, R.IsHomogeneous m →
          (spec R).coeff m =
            Polynomial.C (eval (Pi.single (⟨2, by omega⟩ : Fin (r + 2)) 1) R) ∧
          ∀ l > m, (spec R).coeff l = 0 := by
        intro R m hRm
        have hsupp : ∀ d ∈ R.support, d = Finsupp.single (⟨2, by omega⟩ : Fin (r + 2)) m ∨
            d ⟨2, by omega⟩ < m := fun d hd => by
          have hsum : ∑ i : Fin (r + 2), d i = m := by
            simpa [Finsupp.weight_apply,
              Finsupp.sum_fintype] using hRm (Finsupp.mem_support_iff.mp hd)
          have hle : d ⟨2, by omega⟩ ≤ m :=
            hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          rcases eq_or_lt_of_le hle with he | hlt
          · refine Or.inl (Finsupp.ext fun j => ?_)
            by_cases hj : j = ⟨2, by omega⟩
            · subst hj; simp [he]
            · rw [Finsupp.single_eq_of_ne hj]
              by_contra hne
              have h2 : d ⟨2, by omega⟩ + d j ≤ m := by
                rw [← hsum]
                exact Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  (Finset.mem_univ _) (Ne.symm hj)
              omega
          · exact Or.inr hlt
        have hmon : ∀ d : Fin (r + 2) →₀ ℕ,
            (spec (monomial d (R.coeff d))).natDegree ≤ d ⟨2, by omega⟩ := fun d => by
          dsimp only [spec]; rw [eval₂Hom_monomial, Finsupp.prod]
          by_cases hrc : R.coeff d = 0
          · simp [hrc]
          · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            refine (Polynomial.natDegree_prod_le d.support _).trans
              ((Finset.sum_le_sum (g := fun x : Fin (r + 2) =>
                if x = ⟨2, by omega⟩ then d x else 0) fun x _ => ?_).trans ?_)
            · by_cases hx0 : x.1 = 0
              · simp [hx0, show x ≠ ⟨2, by omega⟩ from fun h => by rw [h] at hx0; norm_num at hx0]
              · by_cases hx1 : x.1 = 1
                · simp [hx1, show x ≠ ⟨2, by omega⟩ from fun h => by rw [h] at hx1; norm_num at hx1]
                · by_cases hx2 : x.1 = 2
                  · have hxe : x = ⟨2, by omega⟩ := Fin.ext hx2
                    simp [hxe]
                  · simp [hx0, hx1, hx2, show x ≠ ⟨2, by omega⟩ from
                      fun h => hx2 (congrArg Fin.val h)]
            · by_cases hm2 : (⟨2, by omega⟩ : Fin (r + 2)) ∈ d.support
              · simp [hm2]
              · rw [Finset.sum_eq_zero fun x hx => if_neg fun he => hm2 (by rwa [← he])]
                exact Nat.zero_le _
        have hRsum : R = ∑ d ∈ R.support, monomial d (R.coeff d) := R.as_sum
        refine ⟨?_, fun l hl => ?_⟩
        · conv_lhs => rw [hRsum, map_sum, Polynomial.finsetSum_coeff]
          let d0 : Fin (r + 2) →₀ ℕ := Finsupp.single ⟨2, by omega⟩ m
          have heval_e2 : eval (Pi.single (⟨2, by omega⟩ : Fin (r + 2)) 1) R = R.coeff d0 := by
            conv_lhs => rw [hRsum, map_sum]
            by_cases hd0s : d0 ∈ R.support
            · rw [Finset.sum_eq_single d0]
              · simp [d0, eval_monomial]
              · intro d hd hne
                rcases hsupp d hd with rfl | hlt
                · exact absurd rfl hne
                · have hexj : ∃ j : Fin (r + 2), j ≠ ⟨2, by omega⟩ ∧ d j ≠ 0 := by
                    by_contra hall; push Not at hall
                    have hsum : ∑ i : Fin (r + 2), d i = m := by
                      simpa [Finsupp.weight_apply,
                        Finsupp.sum_fintype] using hRm (Finsupp.mem_support_iff.mp hd)
                    rw [Finset.sum_eq_single ⟨2, by omega⟩
                      (fun j _ hj => hall j hj) (fun h => absurd (Finset.mem_univ _) h)] at hsum
                    omega
                  rcases hexj with ⟨j, hj, hdj⟩
                  simp only [eval_monomial, Finsupp.prod]
                  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
                    (Finsupp.mem_support_iff.mpr hdj) ?_)
                  rw [Pi.single_eq_of_ne hj, zero_pow hdj]
              · intro h; exact absurd hd0s h
            · rw [show coeff d0 R = 0 from Finsupp.notMem_support_iff.mp hd0s]
              refine Finset.sum_eq_zero fun d hd => ?_
              have hlt := (hsupp d hd).resolve_left fun he => hd0s (by rwa [he] at hd)
              have hexj : ∃ j : Fin (r + 2), j ≠ ⟨2, by omega⟩ ∧ d j ≠ 0 := by
                by_contra hall; push Not at hall
                have hsum : ∑ i : Fin (r + 2), d i = m := by
                  simpa [Finsupp.weight_apply,
                    Finsupp.sum_fintype] using hRm (Finsupp.mem_support_iff.mp hd)
                rw [Finset.sum_eq_single ⟨2, by omega⟩
                  (fun j _ hj => hall j hj) (fun h => absurd (Finset.mem_univ _) h)] at hsum
                omega
              rcases hexj with ⟨j, hj, hdj⟩
              simp only [eval_monomial, Finsupp.prod]
              refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
                (Finsupp.mem_support_iff.mpr hdj) ?_)
              rw [Pi.single_eq_of_ne hj, zero_pow hdj]
          rw [heval_e2]
          by_cases hd0s : d0 ∈ R.support
          · rw [Finset.sum_eq_single d0]
            · simp [d0, spec, eval₂Hom_monomial]
            · intro d hd hne
              exact Polynomial.coeff_eq_zero_of_natDegree_lt
                ((hmon d).trans_lt ((hsupp d hd).resolve_left hne))
            · intro h; exact absurd hd0s h
          · rw [show coeff d0 R = 0 from Finsupp.notMem_support_iff.mp hd0s, map_zero]
            exact Finset.sum_eq_zero fun d hd =>
              Polynomial.coeff_eq_zero_of_natDegree_lt
                ((hmon d).trans_lt ((hsupp d hd).resolve_left fun he => hd0s (by rwa [he] at hd)))
        · rw [hRsum, map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun d hd =>
            Polynomial.coeff_eq_zero_of_natDegree_lt ((hmon d).trans_lt ?_)
          rcases hsupp d hd with rfl | hlt
          · simp [hl]
          · exact hlt.trans hl
      rcases haxis ⟨0, by omega⟩ with ⟨a0, b0, hab0, ha0e, hb0e⟩
      have ha0 : a0 ≠ 0 := left_ne_zero_of_mul (by rwa [hab0])
      have hb0 : b0 ≠ 0 := right_ne_zero_of_mul (by rwa [hab0])
      have hdegG : (spec G).natDegree = p :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hlead hGp).2)
          (by rw [(hlead hGp).1, ha0e]; exact Polynomial.C_ne_zero.mpr ha0)
      have hdegH : (spec H).natDegree = q :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hlead hHq).2)
          (by rw [(hlead hHq).1, hb0e]; exact Polynomial.C_ne_zero.mpr hb0)
      have hQirr : Irreducible Q := bivariate_TX_irred (by omega) hc0
      have hQprime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
      have hspGH : Polynomial.X * Q = spec G * spec H :=
        hspF.symm.trans (by rw [show F = G * H from hGH, map_mul])
      have hdvd : Q ∣ spec G * spec H := ⟨Polynomial.X, hspGH.symm.trans (mul_comm _ _)⟩
      have hlin_kill : ∀ {L M : MvPolynomial (Fin (r + 2)) ℂ},
          L.IsHomogeneous 1 → F = L * M →
          eval (Pi.single (⟨2, by omega⟩ : Fin (r + 2)) 1) L ≠ 0 →
          eval (Pi.single (⟨(r - 1) + 2, by omega⟩ : Fin (r + 2)) 1) L ≠ 0 →
          (spec L).coeff 0 = 0 → False := by
        intro L M hL1 hFL hL2 hLr hLc0
        have hLin_eval : ∀ v : Fin (r + 2) → ℂ,
            eval v L = ∑ i : Fin (r + 2), v i * eval (Pi.single i (1 : ℂ)) L := fun v => by
          have hLsum : L = ∑ i : Fin (r + 2), C (L.coeff (Finsupp.single i 1)) * X i := by
            conv_lhs => rw [L.as_sum]
            have hsub : L.support ⊆ Finset.univ.image (fun i : Fin (r + 2) =>
              Finsupp.single i 1) := by
              intro d hd
              have hsum : ∑ i : Fin (r + 2), d i = 1 := by
                simpa [Finsupp.weight_apply,
                  Finsupp.sum_fintype] using hL1 (Finsupp.mem_support_iff.mp hd)
              rcases Finset.card_eq_one.mp (by
                have : ∑ i ∈ Finset.univ.filter (fun i => d i ≠ 0), 1 ≤
                    ∑ i ∈ Finset.univ.filter (fun i => d i ≠ 0), d i :=
                  Finset.sum_le_sum fun i hi =>
                    Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
                have h2 : ∑ i ∈ Finset.univ.filter (fun i => d i ≠ 0), d i = 1 := by
                  rw [← hsum]
                  exact Finset.sum_filter_ne_zero (s := Finset.univ) (f := fun i => d i)
                have hne : (Finset.univ.filter (fun i => d i ≠ 0)).Nonempty := by
                  by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at h2
                  omega
                rcases hne with ⟨i0, hi0⟩
                simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
                exact le_antisymm (by omega) (Finset.one_le_card.mpr ⟨i0, hi0⟩)) with ⟨i0, hi0⟩
              refine Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, Finsupp.ext fun j => ?_⟩
              by_cases hj : j = i0
              · subst hj; simp only [Finsupp.single_eq_same]
                rw [← hsum, Finset.sum_eq_single j]
                · intro i _ hij; by_contra hdi
                  have : i ∈ ({j} : Finset (Fin (r + 2))) :=
                    hi0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
                  exact hij (Finset.mem_singleton.mp this)
                · intro h; exact absurd (Finset.mem_univ j) h
              · rw [Finsupp.single_eq_of_ne hj]
                by_contra hdj
                have hjmem : j ∈ Finset.univ.filter (fun i => d i ≠ 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => hdj (by simp [h0])⟩
                rw [hi0] at hjmem
                exact hj (Finset.mem_singleton.mp hjmem)
            rw [Finset.sum_subset hsub (fun d _ hd => by
              rw [show coeff d L = 0 from Finsupp.notMem_support_iff.mp hd, map_zero]),
              Finset.sum_image fun i _ j _ hij => by
                by_contra hne
                have h1 := Finsupp.ext_iff.mp hij i
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
                exact one_ne_zero h1]
            exact Finset.sum_congr rfl fun i _ => by simp [monomial_eq]
          have hci : ∀ i : Fin (r + 2),
            eval (Pi.single i (1 : ℂ)) L = L.coeff (Finsupp.single i 1) :=
            fun i => by
              conv_lhs => rw [hLsum]; simp [Pi.single_apply, mul_comm]
          conv_lhs => rw [hLsum]
          simp [hci, mul_comm]
        have hsp_c0 : (spec L).coeff 0 =
            Polynomial.C (eval (Pi.single (0 : Fin (r + 2)) (1 : ℂ)) L) +
            Polynomial.C (eval (Pi.single (1 : Fin (r + 2)) (1 : ℂ)) L) * Polynomial.X := by
          have hLsum : L = ∑ i : Fin (r + 2), C (eval (Pi.single i (1 : ℂ)) L) * X i :=
            sub_eq_zero.mp (mvpoly_eq_zero_of_eval_zero fun v => by
              rw [map_sub, hLin_eval, map_sum, sub_eq_zero]
              exact Finset.sum_congr rfl fun i _ => by simp [mul_comm])
          conv_lhs => rw [hLsum, map_sum, Polynomial.finsetSum_coeff]
          have h01 : (∑ i : Fin (r + 2), (spec (C (eval (Pi.single i (1 : ℂ)) L) * X i)).coeff 0) =
              (spec (C (eval (Pi.single (0 : Fin (r + 2)) (1 : ℂ)) L) * X 0)).coeff 0 +
              (spec (C (eval (Pi.single (1 : Fin (r + 2)) (1 : ℂ)) L) * X 1)).coeff 0 := by
            rw [← Finset.sum_subset (s₁ := {0, 1}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega)]
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              have hi0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
              have hi1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
              dsimp only [spec]
              rw [map_mul, eval₂Hom_C, eval₂Hom_X']
              by_cases hi2 : i.1 = 2
              · rw [if_neg hi0, if_neg hi1, if_pos hi2]; simp
              · rw [if_neg hi0, if_neg hi1, if_neg hi2]; simp
          rw [h01]; dsimp only [spec]
          simp only [map_mul, eval₂Hom_C, eval₂Hom_X', RingHom.coe_comp, Function.comp_apply]
          change (Polynomial.C (Polynomial.C _) * 1).coeff 0 +
            (Polynomial.C (Polynomial.C _) * Polynomial.C Polynomial.X).coeff 0 = _
          rw [mul_one, ← Polynomial.C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero]
        rw [hsp_c0] at hLc0
        have hL0 : eval (Pi.single (0 : Fin (r + 2)) (1 : ℂ)) L = 0 := by
          simpa using congrArg (fun p : Polynomial ℂ => p.coeff 0) hLc0
        have hL1' : eval (Pi.single (1 : Fin (r + 2)) (1 : ℂ)) L = 0 := by
          simpa using congrArg (fun p : Polynomial ℂ => p.coeff 1) hLc0
        let i2 : Fin (r + 2) := ⟨2, by omega⟩
        let ir : Fin (r + 2) := ⟨(r - 1) + 2, by omega⟩
        have h2r : i2 ≠ ir := by simp [i2, ir, Fin.ext_iff]; omega
        let x0 : ℂ := -(eval (Pi.single ir (1 : ℂ)) L) * (eval (Pi.single i2 (1 : ℂ)) L)⁻¹
        have hx0_ne : x0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hLr) (inv_ne_zero hL2)
        let vFn : ℂ → Fin (r + 2) → ℂ := fun t j =>
          if j = 0 then 1
          else if j = 1 then t
          else if j = i2 then x0
          else if j = ir then 1
          else 0
        have hLv : ∀ t : ℂ, eval (vFn t) L = 0 := fun t => by
          rw [hLin_eval]
          have hsub : (∑ i : Fin (r + 2), vFn t i * eval (Pi.single i (1 : ℂ)) L) =
              x0 * eval (Pi.single i2 (1 : ℂ)) L + 1 * eval (Pi.single ir (1 : ℂ)) L := by
            have hs : ∀ i : Fin (r + 2), i ∉ ({i2, ir} : Finset (Fin (r + 2))) →
                vFn t i * eval (Pi.single i (1 : ℂ)) L = 0 := fun i hi => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              by_cases h0 : i = 0
              · subst h0; simp [hL0]
              · by_cases h1 : i = 1
                · subst h1; simp [hL1']
                · simp [vFn, h0, h1, hi.1, hi.2]
            rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hs i hi),
              Finset.sum_pair h2r]
            simp [vFn, show ir ≠ i2 from h2r.symm, show i2 ≠ 0 by simp [i2, Fin.ext_iff],
              show i2 ≠ 1 by simp [i2, Fin.ext_iff],
              show ir ≠ 0 by simp [ir, Fin.ext_iff],
              show ir ≠ 1 by simp [ir, Fin.ext_iff]]
          rw [hsub]; dsimp only [x0]
          rw [one_mul, mul_assoc, inv_mul_cancel₀ hL2, mul_one, neg_add_cancel]
        have hFv : ∀ t : ℂ, eval (vFn t) F = 0 := fun t => by
          rw [hFL, map_mul, hLv t, zero_mul]
        have hdiff : ∀ t : ℂ, eval (vFn t) F - eval (vFn (-t)) F =
            2 * (t * x0 + t ^ (2 * (r - 1) + 1)) := fun t => by
          simp only [F, polyFnTrunc_eval, ← Finset.sum_sub_distrib]
          have hterm : ∀ k : Fin r,
              (vFn t 0 ^ (2 * n - 2 - 2 * k.1) * vFn t 1 ^ (2 * k.1 + 1) *
                  vFn t ⟨k.1 + 2, by omega⟩ +
                (cCoeff n ⟨k.1, by omega⟩ : ℂ) * vFn t ⟨k.1 + 2, by omega⟩ ^ (2 * n)) -
              (vFn (-t) 0 ^ (2 * n - 2 - 2 * k.1) * vFn (-t) 1 ^ (2 * k.1 + 1) *
                  vFn (-t) ⟨k.1 + 2, by omega⟩ +
                (cCoeff n ⟨k.1, by omega⟩ : ℂ) * vFn (-t) ⟨k.1 + 2, by omega⟩ ^ (2 * n)) =
              2 * t ^ (2 * k.1 + 1) * vFn 0 ⟨k.1 + 2, by omega⟩ := fun k => by
            have hv0 : vFn t 0 = 1 ∧ vFn (-t) 0 = 1 := ⟨rfl, rfl⟩
            have hv1 : vFn t 1 = t ∧ vFn (-t) 1 = -t := by simp [vFn]
            have hvk : vFn t ⟨k.1 + 2, by omega⟩ = vFn 0 ⟨k.1 + 2, by omega⟩ ∧
                vFn (-t) ⟨k.1 + 2, by omega⟩ = vFn 0 ⟨k.1 + 2, by omega⟩ := by
              simp [vFn, show (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ 0 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega,
                show (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ 1 from fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [Fin.val_zero, Fin.val_one] at hv
                  omega]
            have hodd : (-t) ^ (2 * k.1 + 1) = -(t ^ (2 * k.1 + 1)) :=
              Odd.neg_pow ⟨k.1, rfl⟩ t
            rw [hv0.1, hv0.2, hv1.1, hv1.2, hvk.1, hvk.2, one_pow, hodd]; ring
          simp_rw [hterm]
          let k0 : Fin r := ⟨0, by omega⟩
          let kr : Fin r := ⟨r - 1, by omega⟩
          have hkr : k0 ≠ kr := by simp [k0, kr, Fin.ext_iff]; omega
          rw [← Finset.sum_subset (s₁ := {k0, kr}) (Finset.subset_univ _), Finset.sum_pair hkr]
          · simp [k0, kr, vFn, i2, ir, show (⟨r - 1 + 2, by omega⟩ : Fin (r + 2)) ≠ ⟨2,
              by omega⟩ from h2r.symm,
              show (⟨2, by omega⟩ : Fin (r + 2)) ≠ 0 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega,
              show (⟨2, by omega⟩ : Fin (r + 2)) ≠ 1 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega,
              show (⟨r - 1 + 2, by omega⟩ : Fin (r + 2)) ≠ 0 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega,
              show (⟨r - 1 + 2, by omega⟩ : Fin (r + 2)) ≠ 1 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega]
            ring
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have h1 : (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ i2 := fun h =>
              hk.1 (Fin.ext (Nat.add_right_cancel (m := 2) (congrArg Fin.val h)))
            have h2 : (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ ir := fun h =>
              hk.2 (Fin.ext (Nat.add_right_cancel (m := 2) (congrArg Fin.val h)))
            simp [vFn, h1, h2,
              show (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ 0 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega,
              show (⟨k.1 + 2, by omega⟩ : Fin (r + 2)) ≠ 1 from fun h => by
                have hv := congrArg Fin.val h
                dsimp only [Fin.val_zero, Fin.val_one] at hv
                omega]
        have he1 : x0 + 1 = 0 := by
          have := hdiff 1; rw [hFv, hFv, sub_self, one_pow, one_mul] at this
          exact (mul_eq_zero.mp this.symm).resolve_left two_ne_zero
        have he2 : (2 : ℂ) * x0 + (2 : ℂ) ^ (2 * (r - 1) + 1) = 0 := by
          have := hdiff 2; rw [hFv, hFv, sub_self] at this
          exact (mul_eq_zero.mp this.symm).resolve_left two_ne_zero
        have hpow : (2 : ℂ) ^ (2 * (r - 1) + 1) = (2 : ℂ) := by linear_combination he2 - 2 * he1
        have hreal : (2 : ℝ) ^ (2 * (r - 1) + 1) = (2 : ℝ) := by exact_mod_cast hpow
        have hgt : (2 : ℝ) ^ 1 < (2 : ℝ) ^ (2 * (r - 1) + 1) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      have hdegQ : Q.natDegree = 2 * n - 1 := by
        dsimp [Q]; compute_degree!
        rw [if_neg (show 2 * n - 1 ≠ 0 by omega), add_zero]; exact Polynomial.C_ne_zero.mpr hc0
      rcases haxis ⟨r - 1, by omega⟩ with ⟨ar, br, habr, hare, hbre⟩
      have hcr : (cCoeff n ⟨r - 1, by omega⟩ : ℂ) ≠ 0 := cCoeff_ne_zero hn ⟨r - 1, by omega⟩
      have har : ar ≠ 0 := left_ne_zero_of_mul (by rwa [habr])
      have hbr : br ≠ 0 := right_ne_zero_of_mul (by rwa [habr])
      have hQc0 : Q.coeff 0 ≠ 0 := by
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (show (0 : ℕ) ≠ 2 * n - 1 by omega), mul_zero, zero_add, Polynomial.coeff_C_zero]
        exact Polynomial.X_ne_zero
      rcases hQprime.dvd_or_dvd hdvd with hdG | hdH
      · have hge : 2 * n - 1 ≤ p := by
          rw [← hdegQ, ← hdegG]
          exact Polynomial.natDegree_le_of_dvd hdG (by
            intro h0; rw [h0] at hdegG; exact hp0 hdegG.symm)
        have hq1 : q = 1 := by omega
        have hHc0 : (spec H).coeff 0 = 0 := by
          have hc0eq := congrArg (fun u : Polynomial (Polynomial ℂ) => u.coeff 0) hspGH
          simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul] at hc0eq
          rcases hdG with ⟨U, hU⟩
          have hGc0 : (spec G).coeff 0 ≠ 0 := by
            have hdegU : U.natDegree = 0 := by
              have hU0 : U ≠ 0 := fun h => by
                rw [h, mul_zero] at hU; rw [hU, Polynomial.natDegree_zero] at hdegG; omega
              have := Polynomial.natDegree_mul hQprime.ne_zero hU0
              rw [← hU, hdegG, hdegQ] at this; omega
            rw [hU, Polynomial.eq_C_of_natDegree_eq_zero hdegU, Polynomial.mul_coeff_zero,
              Polynomial.coeff_C_zero]
            refine mul_ne_zero hQc0 fun h0 => ?_
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdegU, h0, map_zero, mul_zero] at hU
            rw [hU, Polynomial.natDegree_zero] at hdegG; omega
          exact (mul_eq_zero.mp hc0eq.symm).resolve_left hGc0
        exact hlin_kill (hq1 ▸ hHq) (by rw [mul_comm]; exact hGH) (hb0e.symm ▸ hb0)
          (hbre.symm ▸ hbr) hHc0
      · have hge : 2 * n - 1 ≤ q := by
          rw [← hdegQ, ← hdegH]
          exact Polynomial.natDegree_le_of_dvd hdH (by
            intro h0; rw [h0] at hdegH; exact hq0 hdegH.symm)
        have hp1 : p = 1 := by omega
        have hGc0 : (spec G).coeff 0 = 0 := by
          have hc0eq := congrArg (fun u : Polynomial (Polynomial ℂ) => u.coeff 0) hspGH
          simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul] at hc0eq
          rcases hdH with ⟨U, hU⟩
          have hHc0 : (spec H).coeff 0 ≠ 0 := by
            have hdegU : U.natDegree = 0 := by
              have hU0 : U ≠ 0 := fun h => by
                rw [h, mul_zero] at hU; rw [hU, Polynomial.natDegree_zero] at hdegH; omega
              have := Polynomial.natDegree_mul hQprime.ne_zero hU0
              rw [← hU, hdegH, hdegQ] at this; omega
            rw [hU, Polynomial.eq_C_of_natDegree_eq_zero hdegU, Polynomial.mul_coeff_zero,
              Polynomial.coeff_C_zero]
            refine mul_ne_zero hQc0 fun h0 => ?_
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdegU, h0, map_zero, mul_zero] at hU
            rw [hU, Polynomial.natDegree_zero] at hdegH; omega
          exact (mul_eq_zero.mp hc0eq.symm).resolve_right hHc0
        exact hlin_kill (hp1 ▸ hGp) hGH (ha0e.symm ▸ ha0) (hare.symm ▸ har) hGc0

lemma polyFn_irreducible {n : ℕ} (hn : 3 ≤ n) : Irreducible (polyFn n) :=
  polyFnTrunc_irreducible hn (by omega) le_rfl

def yVar (n : ℕ) : Set (ProjSpace (n + 1)) := projZeroLocus {polyFn n}

def z0Vec (n : ℕ) : NonzeroVec (n + 1) :=
  ⟨Pi.single (0 : Fin (n + 2)) (1 : ℂ),
    fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (0 : Fin (n + 2)))⟩

def z0Pt (n : ℕ) : ProjSpace (n + 1) := mkProj (z0Vec n)

lemma yVar_closed {n : ℕ} (hn : 3 ≤ n) : IsProjZariskiClosed (yVar n) :=
  ⟨{polyFn n}, fun _ h => h ▸ ⟨2 * n, polyFn_isHomogeneous hn⟩, rfl⟩

lemma z0_mem_yVar {n : ℕ} (hn : 3 ≤ n) : z0Pt n ∈ yVar n := by
  intro P hP v hv
  rw [mem_singleton_iff.mp hP]
  rcases (mkProj_eq_iff v (z0Vec n)).mp hv with ⟨c, _, hvc⟩
  rw [hvc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), polyFn_eval]
  have hz : ∀ k : Fin n, (z0Vec n).1 (xIdx n k) = 0 := fun k => by
    change (if xIdx n k = 0 then (1 : ℂ) else 0) = 0
    exact if_neg fun h => by have : k.1 + 2 = 0 := congrArg Fin.val h; omega
  simp [hz, zero_pow (show 2 * n ≠ 0 by omega)]

lemma affineCone_yVar {n : ℕ} (hn : 3 ≤ n) (v : Fin (n + 2) → ℂ) :
    v ∈ affineCone (yVar n) ↔ eval v (polyFn n) = 0 := by
  simp only [affineCone, mem_ofPred]
  constructor
  · rintro (rfl | ⟨hv0, hmv⟩)
    · rw [show (0 : Fin (n + 2) → ℂ) = (0 : ℂ) • (0 : Fin (n + 2) → ℂ) by simp,
        isHomogeneous_eval_smul (polyFn_isHomogeneous hn), zero_pow (by omega), zero_mul]
    · exact hmv (polyFn n) (mem_singleton _) ⟨v, hv0⟩ rfl
  · intro hev
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    · refine Or.inr ⟨hv0, fun P hP u hu => ?_⟩
      rw [mem_singleton_iff.mp hP]
      rcases (mkProj_eq_iff u ⟨v, hv0⟩).mp hu with ⟨c, _, huc⟩
      rw [huc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), hev, mul_zero]

lemma coneIdeal_yVar {n : ℕ} (hn : 3 ≤ n) :
    coneIdeal (yVar n) = Ideal.span {polyFn n} := by
  rw [coneIdeal_eq_radical_of_iff (Ideal.span {polyFn n}) fun v =>
    (affineCone_yVar hn v).trans ⟨fun h R hR => by
      rcases Ideal.mem_span_singleton.mp hR with ⟨U, rfl⟩
      rw [map_mul, h, zero_mul],
      fun h => h (polyFn n) (Ideal.subset_span (mem_singleton _))⟩]
  have hp : Prime (polyFn n) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (polyFn_irreducible hn)
  exact ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).radical

lemma irred_of_prime_coneIdeal {N : ℕ} {V : Set (ProjSpace N)}
    (hne : V.Nonempty) (hp : (coneIdeal V).IsPrime) : IsProjIrreducible V := by
  refine ⟨hne, fun Z₁ Z₂ ⟨S₁, hS₁, he₁⟩ ⟨S₂, hS₂, he₂⟩ hcov => ?_⟩
  subst he₁; subst he₂
  by_contra hnot;   push Not at hnot
  have hex1 : ∃ P ∈ S₁, P ∉ coneIdeal V := by
    by_contra hall; push Not at hall; apply hnot.1
    intro p hVp P hP v hv
    exact mem_coneIdeal.mp (hall P hP) v.1 (Or.inr ⟨v.2, hv ▸ hVp⟩)
  have hex2 : ∃ Q ∈ S₂, Q ∉ coneIdeal V := by
    by_contra hall; push Not at hall; apply hnot.2
    intro p hVp Q hQ v hv
    exact mem_coneIdeal.mp (hall Q hQ) v.1 (Or.inr ⟨v.2, hv ▸ hVp⟩)
  rcases hex1 with ⟨P, hPS, hPni⟩
  rcases hex2 with ⟨Q, hQS, hQni⟩
  rcases hS₁ P hPS with ⟨d₁, hd₁⟩
  rcases hS₂ Q hQS with ⟨d₂, hd₂⟩
  have hPQ : P * Q ∈ coneIdeal V := by
    rw [mem_coneIdeal]
    rintro v (rfl | ⟨hv0, hmv⟩)
    · rw [map_mul]
      by_cases hd : d₁ = 0
      · subst hd; rcases (isHomogeneous_zero_eq_C hd₁) with ⟨a, rfl⟩
        by_cases ha : a = 0
        · simp [ha]
        · have hV2 : V ⊆ projZeroLocus S₂ := fun q hq =>
            (hcov hq).resolve_left fun h1 => by
              induction q using Quotient.inductionOn with
              | h w => exact ha (by simpa using h1 (C a) hPS w rfl)
          exact False.elim (hnot.2 hV2)
      · rw [show (0 : Fin (N + 1) → ℂ) = (0 : ℂ) • (0 : Fin (N + 1) → ℂ) by simp,
          isHomogeneous_eval_smul hd₁, zero_pow hd, zero_mul, zero_mul]
    · rw [map_mul]
      rcases hcov hmv with h1 | h2
      · rw [h1 P hPS ⟨v, hv0⟩ rfl, zero_mul]
      · rw [h2 Q hQS ⟨v, hv0⟩ rfl, mul_zero]
  exact (hp.mem_or_mem hPQ).elim hPni hQni

lemma yVar_isProjectiveVariety {n : ℕ} (hn : 3 ≤ n) : IsProjectiveVariety (yVar n) := by
  refine ⟨yVar_closed hn, irred_of_prime_coneIdeal ⟨z0Pt n, z0_mem_yVar hn⟩ ?_⟩
  rw [coneIdeal_yVar hn]
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp (polyFn_irreducible hn)
  exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp

def flagBound (r : ℕ) : ℕ := if r = 1 then 0 else r

def flagSet (n : ℕ) (r : ℕ) : Set (ProjSpace (n + 1)) :=
  if r = 0 then {z0Pt n}
  else yVar n ∩ projZeroLocus {P | ∃ k : Fin n, flagBound r ≤ k.1 ∧ P = X (xIdx n k)}

lemma yVar_hasKrullDim {n : ℕ} (hn : 3 ≤ n) : HasKrullDim (yVar n) n := by
  have hle : ∀ k : ℕ, HasKrullDimGe (yVar n) k → k ≤ n := fun k hk => by
    have := krullDim_le_of_closed_and_proper (yVar_closed hn)
      (polyFnTrunc_ne_zero hn (by omega) le_rfl)
      (by rw [coneIdeal_yVar hn]; exact Ideal.subset_span (mem_singleton _)) hk
    omega
  refine ⟨⟨fun i : Fin (n + 1) => flagSet n i.1, fun i => ?_, ?_⟩, hle⟩
  · by_cases hi0 : i.1 = 0
    · simp only [flagSet, hi0, ↓reduceIte]
      exact isSubvarietyOf_singleton (z0_mem_yVar hn) (by
        simpa [z0Pt, z0Vec, stdE0Vec] using isProjZariskiClosed_singleton_e0 (n + 1))
    · by_cases hi1 : i.1 = 1
      · simp only [flagSet, flagBound, hi1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        refine ⟨inter_subset_left, ?_,
          projZeroLocus {P : MvPolynomial (Fin (n + 2)) ℂ | ∃ k : Fin n,
            0 ≤ k.1 ∧ P = X (xIdx n k)}, ⟨{P | ∃ k : Fin n, 0 ≤ k.1 ∧ P = X (xIdx n k)}, fun _ ⟨k,
              _, he⟩ => by rw [he]; exact ⟨1, isHomogeneous_X ℂ (xIdx n k)⟩, rfl⟩, rfl⟩
        let L := yVar n ∩ projZeroLocus
          {P : MvPolynomial (Fin (n + 2)) ℂ | ∃ k : Fin n, 0 ≤ k.1 ∧ P = X (xIdx n k)}
        have hmem_z0 : z0Pt n ∈ L := ⟨z0_mem_yVar hn, fun _ ⟨k, _, he⟩ v hv => by
          rw [he]
          rcases (mkProj_eq_iff v (z0Vec n)).mp hv with ⟨c, _, hvc⟩
          have h0 : (z0Vec n).1 (xIdx n k) = 0 := by
            change (if xIdx n k = 0 then (1 : ℂ) else 0) = 0; exact if_neg fun h => by
              have : k.1 + 2 = 0 := congrArg Fin.val h; omega
          simp [hvc, h0]⟩
        have hproj : RingHom.ker
            (eval₂Hom C (fun j : Fin (n + 2) =>
              if hj : j.1 < 2 then (X ⟨j.1, hj⟩ : MvPolynomial (Fin 2) ℂ) else 0)) =
            coneIdeal L := by
          let φ : MvPolynomial (Fin (n + 2)) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            eval₂Hom C (fun j : Fin (n + 2) => if hj : j.1 < 2 then X ⟨j.1, hj⟩ else 0)
          apply le_antisymm
          · intro Q hQ
            rw [mem_coneIdeal]
            rintro v (rfl | ⟨hv0, hmv⟩)
            · have h0 : eval (0 : Fin 2 → ℂ) (φ Q) = eval 0 Q := by
                clear hQ; induction Q using MvPolynomial.induction_on with
                | C a => simp [φ]
                | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
                | mul_X p j ih =>
                  simp only [map_mul, ih]
                  have hφX : φ (X j) = if hj : j.1 < 2 then X ⟨j.1, hj⟩ else 0 :=
                    eval₂Hom_X' _ _ j
                  rw [hφX]; by_cases hj : j.1 < 2
                  · rw [dif_pos hj, eval_X, eval_X]; simp only [Pi.zero_apply]
                  · rw [dif_neg hj, map_zero, mul_zero, eval_X, Pi.zero_apply, mul_zero]
              rw [← h0, show φ Q = 0 from hQ, map_zero]
            · have hv_eq : v = fun j : Fin (n + 2) => if hj : j.1 < 2 then v j else 0 := by
                ext j
                by_cases hj : j.1 < 2
                · simp [hj]
                · simp only [hj, ↓reduceDIte]
                  let k : Fin n := ⟨j.1 - 2, by omega⟩
                  have hjk : j = xIdx n k := Fin.ext (by dsimp [xIdx, k]; omega)
                  rw [hjk]
                  simpa using hmv.2 (X (xIdx n k)) ⟨k, Nat.zero_le _, rfl⟩ ⟨v, hv0⟩ rfl
              have hev : eval (fun a : Fin 2 => v ⟨a.1, by omega⟩) (φ Q) = eval v Q := by
                conv_rhs => rw [hv_eq]
                clear hQ; induction Q using MvPolynomial.induction_on with
                | C a => simp [φ]
                | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
                | mul_X p j ih =>
                  simp only [map_mul, ih]
                  have hφX : φ (X j) = if hj : j.1 < 2 then X ⟨j.1, hj⟩ else 0 :=
                    eval₂Hom_X' _ _ j
                  rw [hφX]; by_cases hj : j.1 < 2
                  · rw [dif_pos hj, eval_X, eval_X]; simp only [dif_pos hj]
                  · rw [dif_neg hj, map_zero, mul_zero, eval_X]; simp only [dif_neg hj, mul_zero]
              rw [← hev, show φ Q = 0 from hQ, map_zero]
          · intro Q hQ
            change φ Q = 0
            have hev0 : ∀ u : Fin 2 → ℂ, eval u (φ Q) = 0 := fun u => by
              let v : Fin (n + 2) → ℂ := fun j => if hj : j.1 < 2 then u ⟨j.1, hj⟩ else 0
              have hev : eval u (φ Q) = eval v Q := by
                clear hQ; induction Q using MvPolynomial.induction_on with
                | C a => simp [φ]
                | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
                | mul_X p j ih =>
                  simp only [map_mul, ih]
                  have hφX : φ (X j) = if hj : j.1 < 2 then X ⟨j.1, hj⟩ else 0 :=
                    eval₂Hom_X' _ _ j
                  rw [hφX]; by_cases hj : j.1 < 2
                  · rw [dif_pos hj, eval_X, eval_X]; simp only [v, dif_pos hj]
                  · rw [dif_neg hj, map_zero, mul_zero, eval_X]; simp only [v, dif_neg hj, mul_zero]
              rw [hev]
              refine mem_coneIdeal.mp hQ v ?_
              by_cases hv0 : v = 0
              · exact Or.inl hv0
              · refine Or.inr ⟨hv0, fun P hP w hw => ?_, fun P ⟨k, _, hP⟩ w hw => ?_⟩
                · rw [mem_singleton_iff.mp hP]
                  rcases (mkProj_eq_iff w ⟨v, hv0⟩).mp hw with ⟨c, _, hwc⟩
                  rw [hwc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), polyFn_eval]
                  have hvk : ∀ k : Fin n, v (xIdx n k) = 0 := fun k => by simp [v, xIdx]
                  simp [hvk, zero_pow (show 2 * n ≠ 0 by omega)]
                · rw [hP]
                  rcases (mkProj_eq_iff w ⟨v, hv0⟩).mp hw with ⟨c, _, hwc⟩
                  simp [hwc, v, xIdx]
            exact mvpoly_eq_zero_of_eval_zero hev0
        exact irred_of_prime_coneIdeal ⟨z0Pt n, hmem_z0⟩ (hproj ▸ RingHom.ker_isPrime _)
      · let r : ℕ := i.1
        have hr2 : 2 ≤ r := by omega
        have hrn : r ≤ n := by omega
        simp only [flagSet, flagBound, if_neg hi0, if_neg hi1]
        refine ⟨inter_subset_left, ?_,
          projZeroLocus {P : MvPolynomial (Fin (n + 2)) ℂ | ∃ k : Fin n,
            r ≤ k.1 ∧ P = X (xIdx n k)}, ⟨{P | ∃ k : Fin n, r ≤ k.1 ∧ P = X (xIdx n k)}, fun _ ⟨k,
              _, he⟩ => by rw [he]; exact ⟨1, isHomogeneous_X ℂ (xIdx n k)⟩, rfl⟩, rfl⟩
        let Vr := yVar n ∩ projZeroLocus
          {P : MvPolynomial (Fin (n + 2)) ℂ | ∃ k : Fin n, r ≤ k.1 ∧ P = X (xIdx n k)}
        have hmem_z0 : z0Pt n ∈ Vr := ⟨z0_mem_yVar hn, fun _ ⟨k, _, he⟩ v hv => by
          rw [he]
          rcases (mkProj_eq_iff v (z0Vec n)).mp hv with ⟨c, _, hvc⟩
          have h0 : (z0Vec n).1 (xIdx n k) = 0 := by
            change (if xIdx n k = 0 then (1 : ℂ) else 0) = 0; exact if_neg fun h => by
              have : k.1 + 2 = 0 := congrArg Fin.val h; omega
          simp [hvc, h0]⟩
        let Fr := polyFnTrunc n r hrn
        have hFr_prime : Prime Fr :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp (polyFnTrunc_irreducible hn hr2 hrn)
        let Ir : Ideal (MvPolynomial (Fin (r + 2)) ℂ) := Ideal.span {Fr}
        have hIr_prime : Ir.IsPrime := (Ideal.span_singleton_prime hFr_prime.ne_zero).mpr hFr_prime
        let ψ : MvPolynomial (Fin (n + 2)) ℂ →+* MvPolynomial (Fin (r + 2)) ℂ :=
          eval₂Hom C (fun j : Fin (n + 2) => if hj : j.1 < r + 2 then X ⟨j.1, hj⟩ else 0)
        let π : MvPolynomial (Fin (n + 2)) ℂ →+* (MvPolynomial (Fin (r + 2)) ℂ ⧸ Ir) :=
          (Ideal.Quotient.mk Ir).comp ψ
        have : IsDomain (MvPolynomial (Fin (r + 2)) ℂ ⧸ Ir) :=
          (Ideal.Quotient.isDomain_iff_prime Ir).mpr hIr_prime
        have hψ_eval : ∀ (Q : MvPolynomial (Fin (n + 2)) ℂ) (u : Fin (r + 2) → ℂ),
            eval u (ψ Q) = eval (fun j : Fin (n + 2) => if hj : j.1 < r + 2 then u ⟨j.1,
              hj⟩ else 0) Q := by
          intro Q u
          induction Q using MvPolynomial.induction_on with
          | C a => simp [ψ]
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
          | mul_X p j ih =>
            rw [map_mul, map_mul, map_mul, ih]; dsimp only [ψ]; rw [eval₂Hom_X']
            by_cases hj : j.1 < r + 2 <;> simp [hj]
        have hker : RingHom.ker π = coneIdeal Vr := by
          apply le_antisymm
          · intro Q hQ
            have hψQ : ψ Q ∈ Ir := Ideal.Quotient.eq_zero_iff_mem.mp hQ
            rcases Ideal.mem_span_singleton.mp hψQ with ⟨U, hU⟩
            rw [mem_coneIdeal]
            rintro v (rfl | ⟨hv0, hmv⟩)
            · have := hψ_eval Q 0
              have h0z : (fun j : Fin (n + 2) =>
                if hj : j.1 < r + 2 then (0 : Fin (r + 2) → ℂ) ⟨j.1, hj⟩ else 0) = 0 := by
                  ext j; split_ifs <;> rfl
              rw [h0z] at this
              rw [← this, hU, map_mul,
                show (0 : Fin (r + 2) → ℂ) = (0 : ℂ) • (0 : Fin (r + 2) → ℂ) by simp,
                isHomogeneous_eval_smul (polyFnTrunc_isHomogeneous hn hrn),
                zero_pow (by omega), zero_mul, zero_mul]
            · let u : Fin (r + 2) → ℂ := fun a => v ⟨a.1, by omega⟩
              have hv_ext : (fun j : Fin (n + 2) => if hj : j.1 < r + 2 then u ⟨j.1,
                hj⟩ else 0) = v := by
                ext j
                by_cases hj : j.1 < r + 2
                · simp [u, hj]
                · simp only [hj, ↓reduceDIte]
                  let k : Fin n := ⟨j.1 - 2, by omega⟩
                  have hjk : j = xIdx n k := Fin.ext (by dsimp [xIdx, k]; omega)
                  rw [hjk]
                  have hvk0 : v (xIdx n k) = 0 := by
                    simpa using hmv.2 (X (xIdx n k)) ⟨k, (by dsimp [k]; omega), rfl⟩ ⟨v, hv0⟩ rfl
                  exact hvk0.symm
              have hFr_u : eval u Fr = 0 := by
                have hFv : eval v (polyFn n) = 0 := hmv.1 (polyFn n) (mem_singleton _) ⟨v, hv0⟩ rfl
                rw [← hv_ext, polyFn_eval] at hFv
                rw [show Fr = polyFnTrunc n r hrn from rfl, polyFnTrunc_eval, ← hFv]
                let fTerm : Fin n → ℂ := fun k =>
                  (if hj : (0 : Fin (n + 2)).1 < r + 2 then u ⟨0,
                    hj⟩ else 0) ^ (2 * n - 2 - 2 * k.1) *
                    (if hj : (1 : Fin (n + 2)).1 < r + 2 then u ⟨1, hj⟩ else 0) ^ (2 * k.1 + 1) *
                    (if hj : (xIdx n k).1 < r + 2 then u ⟨(xIdx n k).1, hj⟩ else 0) +
                  (cCoeff n k : ℂ) *
                    (if hj : (xIdx n k).1 < r + 2 then u ⟨(xIdx n k).1, hj⟩ else 0) ^ (2 * n)
                have hsub : (∑ k : Fin n, fTerm k) =
                    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r), fTerm k := by
                  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                  have hge : ¬ (xIdx n k).1 < r + 2 := by dsimp [xIdx]; omega
                  dsimp only [fTerm]
                  simp [hge, zero_pow (show 2 * n ≠ 0 by omega)]
                change _ = ∑ k : Fin n, fTerm k
                rw [hsub]
                dsimp only [fTerm]
                refine Finset.sum_bij (fun (a : Fin r) _ => (⟨a.1, by omega⟩ : Fin n))
                  (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
                  (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
                  (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
                  fun a _ => ?_
                have ha2 : a.1 + 2 < r + 2 := by omega
                simp [xIdx, ha2]
              rw [← hv_ext, ← hψ_eval, hU, map_mul, hFr_u, zero_mul]
          · intro Q hQ
            change Ideal.Quotient.mk Ir (ψ Q) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
            have hvan : ψ Q ∈ Ir.radical := by
              refine mem_radical_of_eval_zero fun u hu => ?_
              rw [hψ_eval]
              let v : Fin (n + 2) → ℂ := fun j => if hj : j.1 < r + 2 then u ⟨j.1, hj⟩ else 0
              have hFr_u : eval u Fr = 0 := hu Fr (Ideal.subset_span (mem_singleton Fr))
              refine mem_coneIdeal.mp hQ v ?_
              by_cases hv0 : v = 0
              · exact Or.inl hv0
              · refine Or.inr ⟨hv0, fun P hP w hw => ?_, fun P ⟨k, hkr, hP⟩ w hw => ?_⟩
                · rw [mem_singleton_iff.mp hP]
                  rcases (mkProj_eq_iff w ⟨v, hv0⟩).mp hw with ⟨c, _, hwc⟩
                  rw [hwc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn)]
                  have hFv : eval v (polyFn n) = eval u Fr := by
                    rw [polyFn_eval, show Fr = polyFnTrunc n r hrn from rfl, polyFnTrunc_eval]
                    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin n => k.1 < r))
                      (Finset.subset_univ _)]
                    · refine Finset.sum_bij (fun (b : Fin n) hb =>
                          (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin r))
                        (fun _ _ => Finset.mem_univ _)
                        (fun b₁ _ b₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                        (fun a _ => ⟨⟨a.1, by omega⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
                        fun b hb => ?_
                      have hlt : b.1 + 2 < r + 2 := by have := (Finset.mem_filter.mp hb).2; omega
                      simp [v, xIdx, hlt]
                    · intro k _ hk
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                      have hge : ¬ k.1 + 2 < r + 2 := by omega
                      simp [v, xIdx, hge, zero_pow (show 2 * n ≠ 0 by omega)]
                  rw [hFv, hFr_u, mul_zero]
                · rw [hP]
                  rcases (mkProj_eq_iff w ⟨v, hv0⟩).mp hw with ⟨c, _, hwc⟩
                  have hge : ¬ k.1 + 2 < r + 2 := by omega
                  simp [hwc, v, xIdx, hge]
            rwa [hIr_prime.radical] at hvan
        exact irred_of_prime_coneIdeal ⟨z0Pt n, hmem_z0⟩ (hker ▸ RingHom.ker_isPrime π)
  · have hstep : ∀ m < n, flagSet n m ⊂ flagSet n (m + 1) := by
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        simp only [flagSet, flagBound, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
        have hsub : ({z0Pt n} : Set (ProjSpace (n + 1))) ⊆
            yVar n ∩ projZeroLocus {P | ∃ k : Fin n, 0 ≤ k.1 ∧ P = X (xIdx n k)} :=
          singleton_subset_iff.mpr ⟨z0_mem_yVar hn, fun _ ⟨k, _, hP⟩ v hv => by
            rw [hP]
            rcases (mkProj_eq_iff v (z0Vec n)).mp hv with ⟨c, _, hvc⟩
            have h0 : (z0Vec n).1 (xIdx n k) = 0 := by
              change (if xIdx n k = 0 then (1 : ℂ) else 0) = 0; exact if_neg fun h => by
                have : k.1 + 2 = 0 := congrArg Fin.val h; omega
            simp [hvc, h0]⟩
        refine ssubset_of_subset_not_subset hsub fun hrev => ?_
        let e1 : NonzeroVec (n + 1) :=
          ⟨Pi.single (1 : Fin (n + 2)) (1 : ℂ),
            fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h (1 : Fin (n + 2)))⟩
        have he1_in : mkProj e1 ∈
            yVar n ∩ projZeroLocus {P | ∃ k : Fin n, 0 ≤ k.1 ∧ P = X (xIdx n k)} := by
          refine ⟨fun P hP v hv => ?_, fun P ⟨k, _, hP⟩ v hv => ?_⟩
          · rw [mem_singleton_iff.mp hP]
            rcases (mkProj_eq_iff v e1).mp hv with ⟨c, _, hvc⟩
            rw [hvc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), polyFn_eval]
            have h0 : ∀ k : Fin n, e1.1 (xIdx n k) = 0 := fun k => by
              change (if xIdx n k = 1 then (1 : ℂ) else 0) = 0
              exact if_neg fun h => by have : k.1 + 2 = 1 := congrArg Fin.val h; omega
            simp [h0, zero_pow (show 2 * n ≠ 0 by omega)]
          · rw [hP]
            rcases (mkProj_eq_iff v e1).mp hv with ⟨c, _, hvc⟩
            have h0 : e1.1 (xIdx n k) = 0 := by
              change (if xIdx n k = 1 then (1 : ℂ) else 0) = 0; exact if_neg fun h => by
                have : k.1 + 2 = 1 := congrArg Fin.val h; omega
            simp [hvc, h0]
        have heq := mem_singleton_iff.mp (hrev he1_in)
        rcases (mkProj_eq_iff e1 (z0Vec n)).mp heq with ⟨c, _, hc⟩
        have hc0 : (0 : ℂ) = c := by
          simpa [e1, z0Vec, Pi.single_eq_of_ne (show (0 : Fin (n + 2)) ≠ 1 by
            intro h; have hv := congrArg Fin.val h
            dsimp only [Fin.val_zero, Fin.val_one] at hv; omega)] using congrFun hc 0
        have h10 : (1 : ℂ) = 0 := by
          simpa [e1, z0Vec, ← hc0, Pi.single_eq_of_ne (show (1 : Fin (n + 2)) ≠ 0 by
            intro h; have hv := congrArg Fin.val h
            dsimp only [Fin.val_zero, Fin.val_one] at hv; omega)] using congrFun hc 1
        exact one_ne_zero h10
      · simp only [flagSet, if_neg hm0, if_neg (Nat.succ_ne_zero m)]
        have hfb : flagBound m ≤ m ∧ m < flagBound (m + 1) := by
          unfold flagBound; split_ifs <;> omega
        have hsub : yVar n ∩ projZeroLocus {P | ∃ k : Fin n, flagBound m ≤ k.1 ∧ P = X (xIdx n k)} ⊆
            yVar n ∩ projZeroLocus {P | ∃ k : Fin n, flagBound (m + 1) ≤ k.1 ∧ P = X (xIdx n k)} :=
          fun p ⟨h1, h2⟩ => ⟨h1, fun P ⟨k, hk, hP⟩ => h2 P ⟨k, by omega, hP⟩⟩
        refine ssubset_of_subset_not_subset hsub fun hrev => ?_
        let km : Fin n := ⟨m, hm⟩
        let α0 : ℂ := -((cCoeff n km : ℂ)⁻¹)
        have hα0_ne : α0 ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (cCoeff_ne_zero hn km))
        let ζ : ℂ := Complex.exp (Complex.log α0 / ((2 * n - 1 : ℕ) : ℂ))
        have hζ_pow : ζ ^ (2 * n - 1) = α0 := by
          have hd0 : ((2 * n - 1 : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (show 2 * n - 1 ≠ 0 by omega)
          rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_log hα0_ne]
        have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
        let w : Fin (n + 2) → ℂ := fun j =>
          if j = 0 then 1 else if j = 1 then 1 else if j = xIdx n km then ζ else 0
        have hw0 : w 0 = 1 := by simp [w]
        have hw1 : w 1 = 1 := by simp [w]
        have hwkm : w (xIdx n km) = ζ := by
          have h0 : xIdx n km ≠ 0 := fun h => by
            have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_zero] at hv; omega
          have h1 : xIdx n km ≠ 1 := fun h => by
            have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_one] at hv; omega
          simp [w, h0, h1]
        have hwk_other : ∀ k : Fin n, k ≠ km → w (xIdx n k) = 0 := fun k hk => by
          have h0 : xIdx n k ≠ 0 := fun h => by
            have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_zero] at hv; omega
          have h1 : xIdx n k ≠ 1 := fun h => by
            have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_one] at hv; omega
          have h2 : xIdx n k ≠ xIdx n km := fun h => hk (Fin.ext (by
              have : k.1 + 2 = km.1 + 2 := congrArg Fin.val h; omega))
          simp [w, h0, h1, h2]
        have hw_ne : w ≠ 0 := fun h => one_ne_zero (hw0.symm.trans (congrFun h 0))
        have hw_in : mkProj ⟨w, hw_ne⟩ ∈
            yVar n ∩ projZeroLocus {P | ∃ k : Fin n,
              flagBound (m + 1) ≤ k.1 ∧ P = X (xIdx n k)} := by
          refine ⟨?_, ?_⟩
          · intro P hP u hu
            rcases (mkProj_eq_iff u ⟨w, hw_ne⟩).mp hu with ⟨c, _, huc⟩
            rw [mem_singleton_iff.mp hP, huc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn)]
            suffices eval w (polyFn n) = 0 by rw [this, mul_zero]
            rw [polyFn_eval, hw0, hw1,
              Finset.sum_eq_single km
                (fun k _ hk => by
                  rw [hwk_other k hk, mul_zero, zero_pow (by omega), mul_zero, add_zero])
                (fun h => absurd (Finset.mem_univ km) h),
              hwkm, one_pow, one_pow, one_mul, one_mul,
              show 2 * n = (2 * n - 1) + 1 by omega, pow_succ, hζ_pow]
            have hc := cCoeff_ne_zero hn km
            dsimp [α0]
            have hmul : (cCoeff n km : ℂ) * (α0 * ζ) = -ζ := by
              dsimp only [α0]; field_simp [hc]
            rw [hmul]; ring
          · rintro P ⟨k, hk, rfl⟩ u hu
            rcases (mkProj_eq_iff u ⟨w, hw_ne⟩).mp hu with ⟨c, _, huc⟩
            have hkne : k ≠ km := fun h => by
              have : k.1 = m := congrArg Fin.val h
              omega
            simp [huc, hwk_other k hkne]
        have hw_mem := (hrev hw_in).2 (X (xIdx n km)) ⟨km, hfb.1, rfl⟩ ⟨w, hw_ne⟩ rfl
        simp only [eval_X, hwkm] at hw_mem
        exact hζ_ne hw_mem
    intro i j hij
    have hind : ∀ a b : ℕ, a < b → b ≤ n → flagSet n a ⊂ flagSet n b := by
      intro a b hab hbn
      induction b with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hstep a (by omega)
        · exact (ih hlt (by omega)).trans (hstep b (by omega))
    exact hind i.1 j.1 hij (Nat.le_of_lt_succ j.2)

lemma polyFn_grad_zero_iff {n : ℕ} (hn : 3 ≤ n) (v : NonzeroVec (n + 1)) :
    (∀ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n)) = 0) ↔ mkProj v = z0Pt n := by
  have hpderiv_x : ∀ k : Fin n,
      eval v.1 (pderiv (xIdx n k) (polyFn n)) =
        v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) +
        (2 * (n : ℂ)) * (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n - 1) := fun k => by
    simp only [polyFn, map_sum, map_add]
    rw [Finset.sum_eq_single k]
    · have h0k : (0 : Fin (n + 2)) ≠ xIdx n k := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
        omega
      have h1k : (1 : Fin (n + 2)) ≠ xIdx n k := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
        omega
      simp [pderiv_X, h0k, h1k]
      ring
    · intro j _ hjk
      have hne : xIdx n j ≠ xIdx n k := fun h =>
        hjk (Fin.ext (by have hv := congrArg Fin.val h; simp only [xIdx] at hv; omega))
      have h0k : (0 : Fin (n + 2)) ≠ xIdx n k := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
        omega
      have h1k : (1 : Fin (n + 2)) ≠ xIdx n k := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
        omega
      simp [pderiv_X, hne, h0k, h1k]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hpderiv_0 : v.1 0 * eval v.1 (pderiv 0 (polyFn n)) =
      ∑ k : Fin n, ((2 * n - 2 - 2 * k.1 : ℕ) : ℂ) *
        (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k)) := by
    simp only [polyFn, map_sum, map_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk0 : xIdx n k ≠ 0 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_zero] at hv; omega
    have h10 : (1 : Fin (n + 2)) ≠ 0 := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega
    by_cases hkn : k.1 = n - 1
    · have hexp : 2 * n - 2 - 2 * k.1 = 0 := by omega
      simp [hexp, pderiv_X, hk0, h10]
    · have hexp : 1 ≤ 2 * n - 2 - 2 * k.1 := by omega
      simp [pderiv_X, hk0, h10]
      have hp : v.1 0 * v.1 0 ^ (2 * n - 2 - 2 * k.1 - 1) = v.1 0 ^ (2 * n - 2 - 2 * k.1) := by
        rw [← pow_succ', Nat.sub_add_cancel hexp]
      trans ((2 * n - 2 - 2 * k.1 : ℕ) : ℂ) * ((v.1 0 * v.1 0 ^ (2 * n - 2 - 2 * k.1 -
        1)) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k))
      · ring
      · rw [hp]
  have hpderiv_1 : eval v.1 (pderiv 1 (polyFn n)) =
      ∑ k : Fin n, ((2 * k.1 + 1 : ℕ) : ℂ) *
        (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1 - 1) * v.1 (xIdx n k)) := by
    simp only [polyFn, map_sum, map_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : xIdx n k ≠ 1 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [xIdx, Fin.val_one] at hv; omega
    have h01 : (0 : Fin (n + 2)) ≠ 1 := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega
    simp [pderiv_X, hk1, h01]; ring
  constructor
  · intro hall
    have hterm : ∀ k : Fin n,
        v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) =
          -((2 * (n : ℂ)) * (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n - 1)) := fun k =>
      eq_neg_of_add_eq_zero_left ((hpderiv_x k).symm.trans (hall (xIdx n k)))
    have hterm_mul : ∀ k : Fin n,
        v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k) =
          -(2 * (n : ℂ)) * ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)) := fun k => by
      rw [hterm k]
      have hp : v.1 (xIdx n k) ^ (2 * n - 1) * v.1 (xIdx n k) = v.1 (xIdx n k) ^ (2 * n) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc -(2 * (n : ℂ) * (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n - 1)) * v.1 (xIdx n k)
          = -(2 * (n : ℂ)) * ((cCoeff n k : ℂ) * (v.1 (xIdx n k) ^ (2 * n -
            1) * v.1 (xIdx n k))) := by ring
        _ = _ := by rw [hp]
    by_cases hv1 : v.1 1 = 0
    · have hxk : ∀ k : Fin n, v.1 (xIdx n k) = 0 := fun k => by
        have h := hterm k
        rw [hv1, zero_pow (Nat.succ_ne_zero _), mul_zero] at h
        have h2n : (2 * (n : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left
          (mul_ne_zero h2n (cCoeff_ne_zero hn k)))
      have hv_all : ∀ i : Fin (n + 2), i ≠ 0 → v.1 i = 0 := fun i hi => by
        by_cases hi1 : i = 1
        · subst hi1; exact hv1
        · have hi2 : 2 ≤ i.1 := by
            have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            have h1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
            omega
          simpa [xIdx, show i.1 - 2 + 2 = i.1 by omega] using hxk ⟨i.1 - 2, by omega⟩
      have hv0 : v.1 0 ≠ 0 := fun h0 => v.2 (funext fun i =>
        if hi : i = 0 then hi ▸ h0 else hv_all i hi)
      refine (mkProj_eq_iff v (z0Vec n)).mpr ⟨v.1 0, hv0, funext fun i => ?_⟩
      by_cases hi : i = 0
      · subst hi; simp [z0Vec]
      · simp [z0Vec, hv_all i hi, Pi.single_eq_of_ne hi]
    · exfalso
      have hn0C : (2 * (n : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (by exact_mod_cast (show n ≠ 0 by omega))
      have heuler : (2 * (n : ℂ)) * eval v.1 (polyFn n) = 0 := by
        have h1 : v.1 1 * eval v.1 (pderiv 1 (polyFn n)) =
            ∑ k : Fin n, ((2 * k.1 + 1 : ℕ) : ℂ) *
              (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k)) := by
          rw [hpderiv_1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Nat.add_sub_cancel]
          rw [pow_succ]; ring
        have hxsum : (∑ k : Fin n, v.1 (xIdx n k) * eval v.1 (pderiv (xIdx n k) (polyFn n))) =
            ∑ k : Fin n, (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k) +
              (2 * (n : ℂ)) * ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hpderiv_x k]
          have hp : v.1 (xIdx n k) * v.1 (xIdx n k) ^ (2 * n - 1) = v.1 (xIdx n k) ^ (2 * n) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          calc v.1 (xIdx n k) * (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) +
                2 * (n : ℂ) * (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n - 1))
              = v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k) +
                2 * (n : ℂ) * ((cCoeff n k : ℂ) * (v.1 (xIdx n k) * v.1 (xIdx n k) ^ (2 * n -
                  1))) := by ring
            _ = _ := by rw [hp]
        have htot : v.1 0 * eval v.1 (pderiv 0 (polyFn n)) +
            v.1 1 * eval v.1 (pderiv 1 (polyFn n)) +
            ∑ k : Fin n, v.1 (xIdx n k) * eval v.1 (pderiv (xIdx n k) (polyFn n)) =
            (2 * (n : ℂ)) * eval v.1 (polyFn n) := by
          rw [hpderiv_0, h1, hxsum, polyFn_eval, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hdeg : ((2 * n - 2 - 2 * k.1 : ℕ) : ℂ) + ((2 * k.1 + 1 : ℕ) : ℂ) + 1 =
              2 * (n : ℂ) := by
            have : (2 * n - 2 - 2 * k.1) + (2 * k.1 + 1) + 1 = 2 * n := by omega
            exact_mod_cast this
          linear_combination
            (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k)) * hdeg
        rw [← htot]; simp [hall]
      have hF0 : eval v.1 (polyFn n) = 0 := (mul_eq_zero.mp heuler).resolve_left hn0C
      have hsum1 : ∑ k : Fin n, (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n) = 0 := by
        rw [polyFn_eval] at hF0
        have : (∑ k : Fin n, (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) *
              v.1 (xIdx n k) + (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n))) =
            (1 - 2 * (n : ℂ)) * ∑ k : Fin n, (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hterm_mul k]; ring
        rw [this] at hF0
        refine (mul_eq_zero.mp hF0).resolve_left fun h1 => ?_
        have hre := congrArg Complex.re h1; simp at hre
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hsum2 : ∑ k : Fin n, ((n - 1 - k.1 : ℕ) : ℂ) *
          ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)) = 0 := by
        have h0 := hpderiv_0; rw [hall 0, mul_zero] at h0
        have hrew : (∑ k : Fin n, ((2 * n - 2 - 2 * k.1 : ℕ) : ℂ) *
              (v.1 0 ^ (2 * n - 2 - 2 * k.1) * v.1 1 ^ (2 * k.1 + 1) * v.1 (xIdx n k))) =
            (-(4 * (n : ℂ))) * ∑ k : Fin n, ((n - 1 - k.1 : ℕ) : ℂ) *
              ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [hterm_mul k]
          have h2 : ((2 * n - 2 - 2 * k.1 : ℕ) : ℂ) = 2 * ((n - 1 - k.1 : ℕ) : ℂ) := by
            have : 2 * n - 2 - 2 * k.1 = 2 * (n - 1 - k.1) := by omega
            exact_mod_cast this
          rw [h2]; ring
        rw [hrew] at h0
        refine (mul_eq_zero.mp h0.symm).resolve_left (neg_ne_zero.mpr ?_)
        exact mul_ne_zero (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))
      by_cases hv0 : v.1 0 = 0
      · have hxk0 : ∀ k : Fin n, k.1 ≠ n - 1 → v.1 (xIdx n k) = 0 := fun k hkn => by
          have h := hterm k
          rw [hv0, zero_pow (by omega), zero_mul] at h
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left
            (mul_ne_zero hn0C (cCoeff_ne_zero hn k)))
        let kl : Fin n := ⟨n - 1, by omega⟩
        rw [Finset.sum_eq_single kl
          (fun k _ hkl => by
            rw [hxk0 k fun h => hkl (Fin.ext h), zero_pow (by omega), mul_zero])
          (fun h => absurd (Finset.mem_univ kl) h)] at hsum1
        have hxlast : v.1 (xIdx n kl) = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsum1).resolve_left (cCoeff_ne_zero hn kl))
        have htl := hterm kl
        simp only [kl, show 2 * n - 2 - 2 * (n - 1) = 0 by omega, pow_zero, one_mul,
          hxlast, zero_pow (show 2 * n - 1 ≠ 0 by omega), mul_zero, neg_zero] at htl
        exact hv1 (eq_zero_of_pow_eq_zero htl)
      · have hv0p : 0 < ‖v.1 0‖ := norm_pos_iff.mpr hv0
        have hv1p : 0 < ‖v.1 1‖ := norm_pos_iff.mpr hv1
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        let r : ℝ := ‖v.1 1‖ / ‖v.1 0‖
        have hrp : 0 < r := div_pos hv1p hv0p
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        let p : ℝ := (2 * (n : ℝ) - 1)⁻¹
        have hpp : 0 < p := inv_pos.mpr (by linarith)
        let S : ℝ := (2 * (n : ℝ)) ^ (-(2 * (n : ℝ)) * p) * ‖v.1 0‖ ^ (2 * n)
        have hSp : 0 < S := by positivity
        have hmag : ∀ k : Fin n,
            ‖(cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)‖ =
              S * (cCoeff n k) ^ (-p) * r ^ ((2 * (n : ℝ)) * ((2 * (k.1 : ℝ) + 1) * p)) := by
          intro k
          have hcp := cCoeff_pos hn k
          have hnm := congrArg norm (hterm k)
          simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hcp, Complex.norm_ofNat, Complex.norm_natCast] at hnm
          have hx_pow : ‖v.1 (xIdx n k)‖ =
              ((2 * (n : ℝ)) * cCoeff n k)⁻¹ ^ p *
              (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1)) ^ p := by
            have h1 : (‖v.1 (xIdx n k)‖ ^ (2 * n - 1)) ^ p = ‖v.1 (xIdx n k)‖ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                show ((2 * n - 1 : ℕ) : ℝ) * p = 1 by
                  dsimp [p]; rw [Nat.cast_sub (by omega)]; push_cast
                  exact mul_inv_cancel₀ (by linarith),
                Real.rpow_one]
            have h2 : ‖v.1 (xIdx n k)‖ ^ (2 * n - 1) =
                ((2 * (n : ℝ)) * cCoeff n k)⁻¹ *
                (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1)) := by
              have hcp' : 2 * (n : ℝ) * cCoeff n k ≠ 0 := by positivity
              rw [inv_mul_eq_div, eq_div_iff hcp']; linarith [hnm]
            rw [← h1, h2, Real.mul_rpow (by positivity) (by positivity)]
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp, hx_pow,
            ← Real.rpow_natCast _ (2 * n), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          have hc_part : cCoeff n k * (((2 * (n : ℝ)) * cCoeff n k)⁻¹) ^
              (p * ((2 * n : ℕ) : ℝ)) =
              (2 * (n : ℝ)) ^ (-(2 * (n : ℝ)) * p) * (cCoeff n k) ^ (-p) := by
            rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
              ← Real.rpow_neg (by positivity), ← Real.rpow_neg hcp.le]
            conv_lhs => arg 1; rw [← Real.rpow_one (cCoeff n k)]
            rw [mul_left_comm, ← Real.rpow_add hcp]
            have he1 : -(p * ((2 * n : ℕ) : ℝ)) = -(2 * (n : ℝ)) * p := by push_cast; ring
            have he2 : (1 : ℝ) + -(p * ((2 * n : ℕ) : ℝ)) = -p := by
              have hp1 : (2 * (n : ℝ) - 1) * p = 1 := mul_inv_cancel₀ (by linarith)
              push_cast; linear_combination -hp1
            rw [show (1 : ℝ) + -(p * ((2 * n : ℕ) : ℝ)) = -p from he2, he1, mul_comm]
          have hv1_eq : ‖v.1 1‖ = r * ‖v.1 0‖ := by dsimp [r]; field_simp [ne_of_gt hv0p]
          have hv_part : (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1)) ^
              (p * ((2 * n : ℕ) : ℝ)) =
              ‖v.1 0‖ ^ (2 * n) * r ^ ((2 * (n : ℝ)) * ((2 * (k.1 : ℝ) + 1) * p)) := by
            have hprod : ‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1) =
                ‖v.1 0‖ ^ (2 * n - 1) * r ^ (2 * k.1 + 1) := by
              rw [hv1_eq, mul_pow]
              have hexp : (2 * n - 2 - 2 * k.1) + (2 * k.1 + 1) = 2 * n - 1 := by omega
              calc ‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * (r ^ (2 * k.1 + 1) * ‖v.1 0‖ ^ (2 * k.1 + 1))
                  = (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 0‖ ^ (2 * k.1 + 1)) *
                    r ^ (2 * k.1 + 1) := by ring
                _ = _ := by rw [← pow_add, hexp]
            rw [hprod, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ‖v.1 0‖ (2 * n - 1), ← Real.rpow_mul hv0p.le,
              ← Real.rpow_natCast r (2 * k.1 + 1), ← Real.rpow_mul hrp.le]
            have he0 : ((2 * n - 1 : ℕ) : ℝ) * (p * ((2 * n : ℕ) : ℝ)) = ((2 * n : ℕ) : ℝ) := by
              have hp1 : (2 * (n : ℝ) - 1) * p = 1 := mul_inv_cancel₀ (by linarith)
              rw [Nat.cast_sub (by omega)]; push_cast; linear_combination (2 * (n : ℝ)) * hp1
            rw [he0, Real.rpow_natCast]
            congr 2; push_cast; ring
          calc cCoeff n k * ((((2 * (n : ℝ)) * cCoeff n k)⁻¹) ^ (p * ((2 * n : ℕ) : ℝ)) *
                (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1)) ^
                  (p * ((2 * n : ℕ) : ℝ)))
              = (cCoeff n k * (((2 * (n : ℝ)) * cCoeff n k)⁻¹) ^ (p * ((2 * n : ℕ) : ℝ))) *
                (‖v.1 0‖ ^ (2 * n - 2 - 2 * k.1) * ‖v.1 1‖ ^ (2 * k.1 + 1)) ^
                  (p * ((2 * n : ℕ) : ℝ)) := by ring
            _ = _ := by rw [hc_part, hv_part]; dsimp [S]; ring
        let k0 : Fin n := ⟨0, by omega⟩
        let kl : Fin n := ⟨n - 1, by omega⟩
        have hc0_p : (cCoeff n k0) ^ (-p) = 4 * (n : ℝ) := by
          have hbase : 0 < 4 * (n : ℝ) := by positivity
          have he : ((2 * n - 1 : ℕ) : ℝ) * p = 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast
            exact mul_inv_cancel₀ (by linarith)
          dsimp only [cCoeff, k0]
          rw [if_pos rfl, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            neg_neg, ← Real.rpow_natCast _ (2 * n - 1), ← Real.rpow_mul hbase.le, he,
            Real.rpow_one]
        have hcl_p : (cCoeff n kl) ^ (-p) = 8 * (n : ℝ) := by
          have hbase : 0 < 8 * (n : ℝ) := by positivity
          have he : ((2 * n - 1 : ℕ) : ℝ) * p = 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast
            exact mul_inv_cancel₀ (by linarith)
          dsimp only [cCoeff, kl]
          rw [if_neg (by omega), if_pos rfl, Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast _ (2 * n - 1),
            ← Real.rpow_mul hbase.le, he, Real.rpow_one]
        have hcm_p : ∀ k ∈ (Finset.univ.erase kl).erase k0, (cCoeff n k) ^ (-p) = 1 :=
          fun k hk => by
            have hk0 : k.1 ≠ 0 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
            have hkl : k.1 ≠ n - 1 := fun h =>
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Fin.ext h)
            simp [cCoeff, hk0, hkl]
        by_cases hr1 : 1 ≤ r
        · have heq_l : (cCoeff n kl : ℂ) * v.1 (xIdx n kl) ^ (2 * n) =
              -(∑ k ∈ Finset.univ.erase kl, (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)) :=
            eq_neg_of_add_eq_zero_left (by
                rw [Finset.add_sum_erase Finset.univ (fun k : Fin n =>
                  (cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)) (Finset.mem_univ kl)]; exact hsum1)
          have hle_l : ‖(cCoeff n kl : ℂ) * v.1 (xIdx n kl) ^ (2 * n)‖ ≤
              ∑ k ∈ Finset.univ.erase kl, ‖(cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)‖ := by
            rw [heq_l, norm_neg]; exact norm_sum_le _ _
          have hk0_mem : k0 ∈ Finset.univ.erase kl :=
            Finset.mem_erase.mpr ⟨by simp [k0, kl, Fin.ext_iff]; omega, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hk0_mem] at hle_l
          simp only [hmag, hcl_p, hc0_p] at hle_l
          have hexp_le : ∀ k : Fin n,
              r ^ ((2 * (n : ℝ)) * ((2 * (k.1 : ℝ) + 1) * p)) ≤ r ^ (2 * (n : ℝ)) := fun k => by
            have h1 : (2 * (k.1 : ℝ) + 1) * p ≤ 1 := by
              dsimp [p]; rw [mul_inv_le_iff₀ (by linarith)]
              have : (k.1 : ℝ) ≤ (n : ℝ) - 1 := by
                have : k.1 + 1 ≤ n := k.2
                have : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
                linarith
              linarith
            exact Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)
          have hexp_kl : (2 * (n : ℝ)) * ((2 * (kl.1 : ℝ) + 1) * p) = 2 * (n : ℝ) := by
            have : (kl.1 : ℝ) = (n : ℝ) - 1 := by dsimp [kl]; rw [Nat.cast_sub (by omega)]; simp
            rw [this, show 2 * ((n : ℝ) - 1) + 1 = 2 * (n : ℝ) - 1 by ring]
            dsimp [p]; rw [mul_inv_cancel₀ (by linarith), mul_one]
          rw [hexp_kl] at hle_l
          have hmid_le : (∑ k ∈ (Finset.univ.erase kl).erase k0,
              S * (cCoeff n k) ^ (-p) * r ^ ((2 * (n : ℝ)) * ((2 * (k.1 : ℝ) + 1) * p))) ≤
              (n : ℝ) * (S * r ^ (2 * (n : ℝ))) := by
            calc _ ≤ ∑ _k ∈ (Finset.univ.erase kl).erase k0, S * r ^ (2 * (n : ℝ)) :=
                  Finset.sum_le_sum fun k hk => by
                    rw [hcm_p k hk, mul_one]
                    exact mul_le_mul_of_nonneg_left (hexp_le k) hSp.le
              _ ≤ ∑ _k : Fin n, S * r ^ (2 * (n : ℝ)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
              _ = (n : ℝ) * (S * r ^ (2 * (n : ℝ))) := by simp [nsmul_eq_mul]
          have h0_le : S * (4 * (n : ℝ)) * r ^ ((2 * (n : ℝ)) * ((2 * (k0.1 : ℝ) + 1) * p)) ≤
              (4 * (n : ℝ)) * (S * r ^ (2 * (n : ℝ))) := by
            have := mul_le_mul_of_nonneg_left (hexp_le k0) (show 0 ≤ S * (4 *
              (n : ℝ)) by positivity)
            linarith
          have hSr : 0 < S * r ^ (2 * (n : ℝ)) := by positivity
          nlinarith
        · have hrlt : r < 1 := lt_of_not_ge hr1
          have heq_0 : ((n - 1 - k0.1 : ℕ) : ℂ) *
              ((cCoeff n k0 : ℂ) * v.1 (xIdx n k0) ^ (2 * n)) =
              -(∑ k ∈ Finset.univ.erase k0, ((n - 1 - k.1 : ℕ) : ℂ) *
                ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n))) :=
            eq_neg_of_add_eq_zero_left (by
                rw [Finset.add_sum_erase Finset.univ (fun k : Fin n =>
                  ((n - 1 -
                    k.1 : ℕ) : ℂ) * ((cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 *
                      n))) (Finset.mem_univ k0)]; exact hsum2)
          have hkl_mem : kl ∈ Finset.univ.erase k0 :=
            Finset.mem_erase.mpr ⟨by simp [k0, kl, Fin.ext_iff]; omega, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hkl_mem,
            show n - 1 - kl.1 = 0 by dsimp [kl]; omega, Nat.cast_zero, zero_mul, zero_add] at heq_0
          have hle_0 : ((n - 1 : ℕ) : ℝ) * ‖(cCoeff n k0 : ℂ) * v.1 (xIdx n k0) ^ (2 * n)‖ ≤
              ∑ k ∈ (Finset.univ.erase k0).erase kl,
                ((n - 1 : ℕ) : ℝ) * ‖(cCoeff n k : ℂ) * v.1 (xIdx n k) ^ (2 * n)‖ := by
            have h1 := congrArg norm heq_0
            simp only [k0, tsub_zero, norm_mul, Complex.norm_natCast, norm_neg] at h1
            rw [← norm_mul ((cCoeff n k0 : ℂ)) (v.1 (xIdx n k0) ^ (2 * n))] at h1
            rw [h1]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n - 1) k.1)
              (norm_nonneg _)
          rw [← Finset.mul_sum] at hle_0
          have hn1p : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hle_0' := le_of_mul_le_mul_left hle_0 hn1p
          simp only [hmag, hc0_p, k0, Nat.cast_zero, mul_zero, zero_add, one_mul] at hle_0'
          have hmid_le : (∑ k ∈ (Finset.univ.erase k0).erase kl,
              S * (cCoeff n k) ^ (-p) * r ^ ((2 * (n : ℝ)) * ((2 * (k.1 : ℝ) + 1) * p))) ≤
              (n : ℝ) * (S * r ^ ((2 * (n : ℝ)) * p)) := by
            calc _ ≤ ∑ _k ∈ (Finset.univ.erase k0).erase kl, S * r ^ ((2 * (n : ℝ)) * p) :=
                  Finset.sum_le_sum fun k hk => by
                    have hk' : k ∈ (Finset.univ.erase kl).erase k0 := by
                      simp only [Finset.mem_erase] at hk ⊢
                      exact ⟨hk.2.1, hk.1, Finset.mem_univ _⟩
                    rw [hcm_p k hk', mul_one]
                    exact mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_ge hrp hrlt.le
                        (by rw [show 2 * (n : ℝ) * p = 2 * (n : ℝ) * (1 * p) by
                            ring]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
                                have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
                                linarith) hpp.le) (by positivity)))
                      hSp.le
              _ ≤ ∑ _k : Fin n, S * r ^ ((2 * (n : ℝ)) * p) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
              _ = (n : ℝ) * (S * r ^ ((2 * (n : ℝ)) * p)) := by simp [nsmul_eq_mul]
          have hSr : 0 < S * r ^ ((2 * (n : ℝ)) * p) := by positivity
          nlinarith
  · intro hv i
    rcases (mkProj_eq_iff v (z0Vec n)).mp hv with ⟨c, _, hvc⟩
    have hphom : (pderiv i (polyFn n)).IsHomogeneous (2 * n - 1) := by
      intro d hd
      have hne : coeff (d + Finsupp.single i 1) (polyFn n) ≠ 0 := by
        rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
      have htot := polyFn_isHomogeneous hn hne
      have hs : (Finsupp.weight 1) (Finsupp.single i (1 : ℕ)) = 1 := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [map_add, hs] at htot; omega
    rw [hvc, isHomogeneous_eval_smul hphom]
    suffices h0 : eval (z0Vec n).1 (pderiv i (polyFn n)) = 0 by rw [h0, mul_zero]
    have hzk : ∀ k : Fin n, (z0Vec n).1 (xIdx n k) = 0 := fun k => by
      change (if xIdx n k = 0 then (1 : ℂ) else 0) = 0
      exact if_neg fun h => by have : k.1 + 2 = 0 := congrArg Fin.val h; omega
    have hz1 : (z0Vec n).1 1 = 0 := by
      change (if (1 : Fin (n + 2)) = 0 then (1 : ℂ) else 0) = 0
      exact if_neg (fun h => by
        have hv := congrArg Fin.val h
        simp only [Fin.val_one, Fin.val_zero] at hv
        omega)
    by_cases hi0 : i = 0
    · subst hi0
      rw [polyFn, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_add, map_add, pderiv_mul, map_add, map_mul, eval_X (xIdx n k), hzk k, mul_zero,
        zero_add, map_mul, pderiv_X_of_ne (fun h : xIdx n k = 0 => by
          have : k.1 + 2 = 0 := congrArg Fin.val h; omega),
        map_zero, mul_zero, zero_add, pderiv_C_mul, map_mul, pderiv_pow, map_mul, map_mul, map_pow,
        eval_X (xIdx n k), hzk k, zero_pow (show 2 * n - 1 ≠ 0 by omega), mul_zero, zero_mul,
          mul_zero]
    · by_cases hi1 : i = 1
      · subst hi1
        rw [polyFn, map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_add, map_add, pderiv_mul, map_add, map_mul, eval_X (xIdx n k), hzk k, mul_zero,
          zero_add, map_mul, pderiv_X_of_ne (fun h : xIdx n k = 1 => by
            have : k.1 + 2 = 1 := congrArg Fin.val h; omega),
          map_zero, mul_zero, zero_add, pderiv_C_mul, map_mul, pderiv_pow, map_mul, map_mul,
            map_pow,
          eval_X (xIdx n k), hzk k, zero_pow (show 2 * n - 1 ≠ 0 by omega), mul_zero, zero_mul,
            mul_zero]
      · have hi2 : 2 ≤ i.1 := by
          have a0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have a1 : i.1 ≠ 1 := fun h => hi1 (Fin.ext h)
          omega
        let ki : Fin n := ⟨i.1 - 2, by omega⟩
        have hik : i = xIdx n ki := Fin.ext (by dsimp [xIdx, ki]; omega)
        rw [hik, polyFn, map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h0k : (0 : Fin (n + 2)) ≠ xIdx n ki := fun h => by
          have hv := congrArg Fin.val h
          dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
          omega
        have h1k : (1 : Fin (n + 2)) ≠ xIdx n ki := fun h => by
          have hv := congrArg Fin.val h
          dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
          omega
        by_cases hkk : k = ki
        · subst hkk; simp [pderiv_X, h0k, h1k, hz1, hzk ki, zero_pow (show 2 * n - 1 ≠ 0 by omega)]
        · have hne : xIdx n k ≠ xIdx n ki := fun h => hkk (Fin.ext (Nat.add_right_cancel (m :=
            2) (congrArg Fin.val h)))
          simp [pderiv_X, h0k, h1k, hne]

lemma coneTangentSpace_yVar {n : ℕ} (hn : 3 ≤ n) (v : NonzeroVec (n + 1)) (hv : mkProj v ∈ yVar n) :
    coneTangentSpace (yVar n) v.1 =
      {u : Fin (n + 2) → ℂ | ∑ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n)) * u i = 0} := by
  have hFv : eval v.1 (polyFn n) = 0 := hv (polyFn n) (mem_singleton _) v rfl
  ext u
  change (∀ P ∈ coneIdeal (yVar n), _) ↔ _; simp only [coneIdeal_yVar hn, Ideal.mem_span_singleton]
  refine ⟨fun h => h (polyFn n) ⟨1, (mul_one _).symm⟩, ?_⟩
  rintro h P ⟨Q, rfl⟩
  have hterm : ∀ i : Fin (n + 2),
      eval v.1 (pderiv i (polyFn n * Q)) = eval v.1 Q * eval v.1 (pderiv i (polyFn n)) :=
        fun i => by
    simp [hFv]
  calc ∑ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n * Q)) * u i
      = eval v.1 Q * ∑ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n)) * u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hterm i]; ring
    _ = 0 := by rw [h, mul_zero]

lemma singLocus_yVar {n : ℕ} (hn : 3 ≤ n) :
    singLocus (yVar n) n = {z0Pt n} := by
  ext p
  simp only [singLocus, IsSmoothAt, mem_singleton_iff, mem_ofPred]
  constructor
  · rintro ⟨hpY, hns⟩
    by_contra hne
    apply hns
    refine ⟨hpY, fun v hv => ?_⟩
    have hng : ¬ ∀ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n)) = 0 :=
      fun hall => hne (hv.symm.trans ((polyFn_grad_zero_iff hn v).mp hall))
    push Not at hng
    rcases hng with ⟨i0, hi0⟩
    let φ : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun u => ∑ i : Fin (n + 2), eval v.1 (pderiv i (polyFn n)) * u i
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
    have hsurj : Function.Surjective φ := fun c =>
      ⟨Pi.single i0 ((eval v.1 (pderiv i0 (polyFn n)))⁻¹ * c), by
        simp [φ, Pi.single_apply, mul_inv_cancel_left₀ hi0]⟩
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    have hpi : Module.finrank ℂ (Fin (n + 2) → ℂ) = n + 2 := Module.finrank_fin_fun ℂ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hpi] at hdim
    have hker : Module.finrank ℂ (LinearMap.ker φ) = n + 1 := by omega
    exact ⟨LinearMap.ker φ, (by ext u; simp [φ, coneTangentSpace_yVar hn v (hv ▸ hpY)]), hker⟩
  · rintro rfl
    refine ⟨z0_mem_yVar hn, fun ⟨_, hall⟩ => ?_⟩
    rcases hall (z0Vec n) rfl with ⟨T, hTset, hTdim⟩
    have hzero := (polyFn_grad_zero_iff hn (z0Vec n)).mpr rfl
    have hTtop : T = ⊤ := by
      ext u
      change u ∈ (T : Set (Fin (n + 2) → ℂ)) ↔ True
      rw [hTset, coneTangentSpace_yVar hn (z0Vec n) (z0_mem_yVar hn)]
      simp [hzero]
    rw [hTtop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hTdim
    omega

lemma singLocus_yVar_codim {n C1 : ℕ} (hn : 3 ≤ n) (hC : C1 ≤ n) :
    HasCodimAtLeast n (singLocus (yVar n) n) C1 := by
  rw [singLocus_yVar hn]
  exact Or.inr ⟨0, hasKrullDim_singleton (by simpa [z0Pt, z0Vec,
    stdE0Vec] using isProjZariskiClosed_singleton_e0 (n + 1)), by omega⟩

def embedVec (n : ℕ) (v : Fin 2 → ℂ) : Fin (n + 2) → ℂ :=
  fun i => if i.1 = 0 then v 0 else if i.1 = 1 then v 1 else 0

lemma embedVec_ne (n : ℕ) (v : NonzeroVec 1) : embedVec n v.1 ≠ 0 := fun h =>
  v.2 (funext fun j => by
    fin_cases j
    · simpa [embedVec] using congrFun h 0
    · simpa [embedVec] using congrFun h 1)

lemma embedVec_mem_yVar {n : ℕ} (hn : 3 ≤ n) (v : NonzeroVec 1) :
    mkProj ⟨embedVec n v.1, embedVec_ne n v⟩ ∈ yVar n := by
  intro P hP u hu
  rw [mem_singleton_iff.mp hP]
  rcases (mkProj_eq_iff u _).mp hu with ⟨c, _, huc⟩
  rw [huc, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), polyFn_eval]
  have hxk : ∀ k : Fin n, embedVec n v.1 (xIdx n k) = 0 := fun k => by simp [embedVec, xIdx]
  simp [hxk, zero_pow (show 2 * n ≠ 0 by omega)]

def lineMorph {n : ℕ} (hn : 3 ≤ n) :
    ↥(univ : Set (ProjSpace 1)) → ↥(yVar n) := fun x =>
  ⟨Quotient.liftOn x.1 (fun v => mkProj ⟨embedVec n v.1, embedVec_ne n v⟩)
    (fun u v ⟨c, hc, h⟩ => (mkProj_eq_iff _ _).mpr ⟨c, hc, funext fun i => by
      dsimp [embedVec]; split_ifs <;> simp [h]⟩),
   Quotient.inductionOn x.1 fun v => embedVec_mem_yVar hn v⟩

lemma lineMorph_isMorphism {n : ℕ} (hn : 3 ≤ n) : IsVarietyMorphism (lineMorph hn) := by
  intro _
  let Q : Fin (n + 2) → MvPolynomial (Fin 2) ℂ := fun j =>
    if j.1 = 0 then X 0 else if j.1 = 1 then X 1 else 0
  refine ⟨univ, 1, Q, isProjZariskiOpen_univ 1, trivial, fun j => ?_, fun x' v _ hv => ?_⟩
  · dsimp [Q]; split_ifs
    · exact isHomogeneous_X ℂ 0
    · exact isHomogeneous_X ℂ 1
    · exact isHomogeneous_zero (Fin 2) ℂ 1
  · have hev : (fun j : Fin (n + 2) => eval v.1 (Q j)) = embedVec n v.1 := by
      ext j; dsimp [Q, embedVec]; split_ifs <;> simp
    refine ⟨hev.symm ▸ embedVec_ne n v, ?_⟩
    have hx' : x'.1 = mkProj v := hv.symm
    simp only [lineMorph, hx', hev]; rfl

lemma lineMorph_preimage {n : ℕ} (hn : 3 ≤ n) :
    morphPreimage (lineMorph hn) (singLocus (yVar n) n) = {p1Pt 1 0 p1_e0_ne} := by
  rw [singLocus_yVar hn]
  ext p
  induction p using Quotient.inductionOn with
  | h v =>
    simp only [morphPreimage, mem_univ, true_and, exists_const, mem_singleton_iff, lineMorph]
    change mkProj ⟨embedVec n v.1, embedVec_ne n v⟩ = z0Pt n ↔
      mkProj v = mkProj ⟨![(1 : ℂ), 0], p1_e0_ne⟩
    simp only [z0Pt, mkProj_eq_iff]
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, funext fun j => ?_⟩
      fin_cases j
      · simpa [embedVec, z0Vec] using congrFun h 0
      · simpa [embedVec, z0Vec] using congrFun h 1
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, funext fun i => ?_⟩
      dsimp [embedVec, z0Vec]
      by_cases hi0 : i.1 = 0
      · have hie : i = 0 := Fin.ext hi0
        subst hie; simpa using congrFun h 0
      · by_cases hi1 : i.1 = 1
        · have hie : i = 1 := Fin.ext hi1
          subst hie; simpa [show (1 : Fin (n + 2)) ≠ 0 from fun h => by
            have hv := congrArg Fin.val h
            dsimp only [Fin.val_zero, Fin.val_one] at hv
            omega] using congrFun h 1
        · simp [hi0, hi1, Pi.single_eq_of_ne (show i ≠ 0 from fun he => hi0 (congrArg Fin.val he))]

lemma lineMorph_preimage_codim1 {n : ℕ} (hn : 3 ≤ n) :
    IsCodimOneSubvariety (univ : Set (ProjSpace 1)) 1
      (morphPreimage (lineMorph hn) (singLocus (yVar n) n)) := by
  rw [lineMorph_preimage hn]
  exact ⟨isSubvarietyOf_singleton trivial p1_e0_closed, 0, hasKrullDim_singleton p1_e0_closed, rfl⟩

lemma projSpace_isOpen_iff {N : ℕ} (W : Set (ProjSpace N)) :
    IsOpen W ↔ IsOpen {v : NonzeroVec N | mkProj v ∈ W} :=
  Iff.rfl

lemma isOpen_proj_of_eq {N : ℕ} {P : ProjSpace N → Prop} {S : Set (NonzeroVec N)}
    (heq : {v : NonzeroVec N | P (mkProj v)} = S) (hS : IsOpen S) :
    IsOpen {p : ProjSpace N | P p} :=
  isOpen_coinduced.mpr (by convert hS using 1; rw [← heq]; rfl)

lemma isOpen_chart0 {N : ℕ} :
    IsOpen {p : ProjSpace N | ∀ v : NonzeroVec N, mkProj v = p → v.1 0 ≠ 0} := by
  rw [projSpace_isOpen_iff]
  have heq : {v : NonzeroVec N | ∀ u : NonzeroVec N, mkProj u = mkProj v → u.1 0 ≠ 0} =
      {v : NonzeroVec N | v.1 0 ≠ 0} := by
    ext v; simp only [mem_ofPred]
    refine ⟨fun h => h v rfl, fun h u hu => ?_⟩
    rcases (mkProj_eq_iff u v).mp hu with ⟨c, hc, huc⟩
    simp [huc, mul_ne_zero hc h]
  refine isOpen_proj_of_eq heq ?_
  exact isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)

lemma isOpen_chart1 {N : ℕ} :
    IsOpen {p : ProjSpace N | ∀ v : NonzeroVec N, mkProj v = p → v.1 1 ≠ 0} := by
  rw [projSpace_isOpen_iff]
  have heq : {v : NonzeroVec N | ∀ u : NonzeroVec N, mkProj u = mkProj v → u.1 1 ≠ 0} =
      {v : NonzeroVec N | v.1 1 ≠ 0} := by
    ext v; simp only [mem_ofPred]
    refine ⟨fun h => h v rfl, fun h u hu => ?_⟩
    rcases (mkProj_eq_iff u v).mp hu with ⟨c, hc, huc⟩
    simp [huc, mul_ne_zero hc h]
  refine isOpen_proj_of_eq heq ?_
  exact isOpen_ne.preimage ((continuous_apply 1).comp continuous_subtype_val)

lemma isOpen_chart0_ratio_ball {N : ℕ} (j : Fin (N + 1)) (c₀ : ℂ) (ε : ℝ) :
    IsOpen {p : ProjSpace N | ∀ v : NonzeroVec N, mkProj v = p →
      v.1 0 ≠ 0 ∧ ‖v.1 j * (v.1 0)⁻¹ - c₀‖ < ε} := by
  rw [projSpace_isOpen_iff]
  have heq : {v : NonzeroVec N | ∀ u : NonzeroVec N, mkProj u = mkProj v →
      u.1 0 ≠ 0 ∧ ‖u.1 j * (u.1 0)⁻¹ - c₀‖ < ε} =
      {v : NonzeroVec N | v.1 0 ≠ 0 ∧ ‖v.1 j * (v.1 0)⁻¹ - c₀‖ < ε} := by
    ext v; simp only [mem_ofPred]
    refine ⟨fun h => h v rfl, fun ⟨hv0, hlt⟩ u hu => ?_⟩
    rcases (mkProj_eq_iff u v).mp hu with ⟨c, hc, huc⟩
    refine ⟨by simp [huc, mul_ne_zero hc hv0], ?_⟩
    have hrat : u.1 j * (u.1 0)⁻¹ = v.1 j * (v.1 0)⁻¹ := by
      simp only [huc, Pi.smul_apply, smul_eq_mul]; field_simp [hc, hv0]
    rwa [hrat]
  refine isOpen_proj_of_eq heq (isOpen_iff_mem_nhds.mpr ?_)
  rintro v ⟨hv0, hlt⟩
  have hc0 : ContinuousAt (fun u : NonzeroVec N => u.1 0) v :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt
  have hcj : ContinuousAt (fun u : NonzeroVec N => u.1 j) v :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt
  have hcr : ContinuousAt (fun u : NonzeroVec N => ‖u.1 j * (u.1 0)⁻¹ - c₀‖) v :=
    ((hcj.mul (hc0.inv₀ hv0)).sub continuousAt_const).norm
  filter_upwards [hc0.eventually (isOpen_ne.mem_nhds hv0),
    hcr.eventually (gt_mem_nhds hlt)] with u hu1 hu2
  exact ⟨hu1, hu2⟩

lemma isOpen_chart1_ratio_ball {N : ℕ} (j : Fin (N + 1)) (c₀ : ℂ) (ε : ℝ) :
    IsOpen {p : ProjSpace N | ∀ v : NonzeroVec N, mkProj v = p →
      v.1 1 ≠ 0 ∧ ‖v.1 j * (v.1 1)⁻¹ - c₀‖ < ε} := by
  rw [projSpace_isOpen_iff]
  have heq : {v : NonzeroVec N | ∀ u : NonzeroVec N, mkProj u = mkProj v →
      u.1 1 ≠ 0 ∧ ‖u.1 j * (u.1 1)⁻¹ - c₀‖ < ε} =
      {v : NonzeroVec N | v.1 1 ≠ 0 ∧ ‖v.1 j * (v.1 1)⁻¹ - c₀‖ < ε} := by
    ext v; simp only [mem_ofPred]
    refine ⟨fun h => h v rfl, fun ⟨hv1, hlt⟩ u hu => ?_⟩
    rcases (mkProj_eq_iff u v).mp hu with ⟨c, hc, huc⟩
    refine ⟨by simp [huc, mul_ne_zero hc hv1], ?_⟩
    have hrat : u.1 j * (u.1 1)⁻¹ = v.1 j * (v.1 1)⁻¹ := by
      simp only [huc, Pi.smul_apply, smul_eq_mul]; field_simp [hc, hv1]
    rwa [hrat]
  refine isOpen_proj_of_eq heq (isOpen_iff_mem_nhds.mpr ?_)
  rintro v ⟨hv1, hlt⟩
  have hc1 : ContinuousAt (fun u : NonzeroVec N => u.1 1) v :=
    ((continuous_apply 1).comp continuous_subtype_val).continuousAt
  have hcj : ContinuousAt (fun u : NonzeroVec N => u.1 j) v :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt
  have hcr : ContinuousAt (fun u : NonzeroVec N => ‖u.1 j * (u.1 1)⁻¹ - c₀‖) v :=
    ((hcj.mul (hc1.inv₀ hv1)).sub continuousAt_const).norm
  filter_upwards [hc1.eventually (isOpen_ne.mem_nhds hv1),
    hcr.eventually (gt_mem_nhds hlt)] with u hu1 hu2
  exact ⟨hu1, hu2⟩

lemma projSpace_t2 (N : ℕ) : T2Space (ProjSpace N) := by
  refine ⟨fun p q hpq => ?_⟩
  induction p using Quotient.inductionOn with
  | h u =>
    induction q using Quotient.inductionOn with
    | h v =>
      have hnot : ∀ c : ℂ, u.1 ≠ c • v.1 := fun c h => by
        by_cases hc : c = 0
        · exact u.2 (by simpa [hc] using h)
        · exact hpq ((mkProj_eq_iff u v).mpr ⟨c, hc, h⟩)
      have hex_i : ∃ i : Fin (N + 1), v.1 i ≠ 0 := Function.ne_iff.mp v.2
      rcases hex_i with ⟨i, hvi⟩
      let r : Fin (N + 1) → ℂ := u.1 - (u.1 i * (v.1 i)⁻¹) • v.1
      have hr0 : r ≠ 0 := fun h => hnot _ (sub_eq_zero.mp h)
      rcases Function.ne_iff.mp hr0 with ⟨j, hrj⟩
      by_cases hui : u.1 i = 0
      · have huj : u.1 j ≠ 0 := by simpa [r, hui] using hrj
        let U : Set (ProjSpace N) := {x | ∀ w : NonzeroVec N, mkProj w = x →
          w.1 j ≠ 0 ∧ ‖w.1 i * (w.1 j)⁻¹‖ < (1 + ‖v.1 j * (v.1 i)⁻¹‖)⁻¹}
        let V : Set (ProjSpace N) := {x | ∀ w : NonzeroVec N, mkProj w = x →
          w.1 i ≠ 0 ∧ ‖w.1 j * (w.1 i)⁻¹‖ < 1 + ‖v.1 j * (v.1 i)⁻¹‖}
        have hopen_gen : ∀ (a b : Fin (N + 1)) (c₀ : ℂ) (ε : ℝ),
            IsOpen {x : ProjSpace N | ∀ w : NonzeroVec N, mkProj w = x →
              w.1 a ≠ 0 ∧ ‖w.1 b * (w.1 a)⁻¹ - c₀‖ < ε} := fun a b c₀ ε => by
          rw [projSpace_isOpen_iff]
          have heq : {w : NonzeroVec N | ∀ w' : NonzeroVec N, mkProj w' = mkProj w →
              w'.1 a ≠ 0 ∧ ‖w'.1 b * (w'.1 a)⁻¹ - c₀‖ < ε} =
              {w : NonzeroVec N | w.1 a ≠ 0 ∧ ‖w.1 b * (w.1 a)⁻¹ - c₀‖ < ε} := by
            ext w; refine ⟨fun h => h w rfl, fun ⟨ha, hl⟩ w' hw' => ?_⟩
            rcases (mkProj_eq_iff w' w).mp hw' with ⟨c, hc, hcw⟩
            refine ⟨by simp [hcw, mul_ne_zero hc ha], ?_⟩
            have : w'.1 b * (w'.1 a)⁻¹ = w.1 b * (w.1 a)⁻¹ := by
              simp only [hcw, Pi.smul_apply, smul_eq_mul]; field_simp [hc, ha]
            rwa [this]
          refine isOpen_proj_of_eq heq (isOpen_iff_mem_nhds.mpr ?_)
          rintro w ⟨ha, hl⟩
          have ca := ((continuous_apply a).comp continuous_subtype_val).continuousAt (x := w)
          have cb := ((continuous_apply b).comp continuous_subtype_val).continuousAt (x := w)
          filter_upwards [ca.eventually (isOpen_ne.mem_nhds ha),
            (((cb.mul (ca.inv₀ ha)).sub continuousAt_const).norm).eventually (gt_mem_nhds hl)]
            with w' h1 h2
          exact ⟨h1, h2⟩
        refine ⟨U, V, by simpa [U] using hopen_gen j i 0 (1 + ‖v.1 j * (v.1 i)⁻¹‖)⁻¹,
          by simpa [V] using hopen_gen i j 0 (1 + ‖v.1 j * (v.1 i)⁻¹‖), ?_, ?_,
          Set.disjoint_left.mpr fun x hxU hxV => ?_⟩
        · intro w hw
          rcases (mkProj_eq_iff w u).mp hw with ⟨c, hc, hcw⟩
          exact ⟨by simp [hcw, mul_ne_zero hc huj], by simp [hcw, hui]; positivity⟩
        · intro w hw
          rcases (mkProj_eq_iff w v).mp hw with ⟨c, hc, hcw⟩
          refine ⟨by simp [hcw, mul_ne_zero hc hvi], ?_⟩
          have : w.1 j * (w.1 i)⁻¹ = v.1 j * (v.1 i)⁻¹ := by
            simp only [hcw, Pi.smul_apply, smul_eq_mul]; field_simp [hc, hvi]
          rw [this]; linarith
        · induction x using Quotient.inductionOn with
          | h w =>
            rcases hxU w rfl with ⟨hwj, h1⟩
            rcases hxV w rfl with ⟨hwi, h2⟩
            have hprod : ‖w.1 i * (w.1 j)⁻¹‖ * ‖w.1 j * (w.1 i)⁻¹‖ = 1 := by
              rw [← norm_mul]; field_simp [hwi, hwj]; simp
            have hlt := mul_lt_mul'' h1 h2 (norm_nonneg _) (norm_nonneg _)
            rw [hprod, inv_mul_cancel₀ (by positivity)] at hlt
            exact lt_irrefl _ hlt
      · let c₁ := u.1 j * (u.1 i)⁻¹
        let c₂ := v.1 j * (v.1 i)⁻¹
        have hcne : c₁ ≠ c₂ := fun h => hrj (by
          dsimp [r]
          dsimp [c₁, c₂] at h
          have : u.1 j = u.1 i * (v.1 i)⁻¹ * v.1 j := by
            calc u.1 j = (u.1 j * (u.1 i)⁻¹) * u.1 i := by field_simp [hui]
              _ = (v.1 j * (v.1 i)⁻¹) * u.1 i := by rw [h]
              _ = u.1 i * (v.1 i)⁻¹ * v.1 j := by ring
          rw [this, sub_self])
        let δ : ℝ := ‖c₁ - c₂‖ / 2
        have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcne))
        have hopen_gen : ∀ (c₀ : ℂ),
            IsOpen {x : ProjSpace N | ∀ w : NonzeroVec N, mkProj w = x →
              w.1 i ≠ 0 ∧ ‖w.1 j * (w.1 i)⁻¹ - c₀‖ < δ} := fun c₀ => by
          rw [projSpace_isOpen_iff]
          have heq : {w : NonzeroVec N | ∀ w' : NonzeroVec N, mkProj w' = mkProj w →
              w'.1 i ≠ 0 ∧ ‖w'.1 j * (w'.1 i)⁻¹ - c₀‖ < δ} =
              {w : NonzeroVec N | w.1 i ≠ 0 ∧ ‖w.1 j * (w.1 i)⁻¹ - c₀‖ < δ} := by
            ext w; refine ⟨fun h => h w rfl, fun ⟨ha, hl⟩ w' hw' => ?_⟩
            rcases (mkProj_eq_iff w' w).mp hw' with ⟨c, hc, hcw⟩
            refine ⟨by simp [hcw, mul_ne_zero hc ha], ?_⟩
            have : w'.1 j * (w'.1 i)⁻¹ = w.1 j * (w.1 i)⁻¹ := by
              simp only [hcw, Pi.smul_apply, smul_eq_mul]; field_simp [hc, ha]
            rwa [this]
          refine isOpen_proj_of_eq heq (isOpen_iff_mem_nhds.mpr ?_)
          rintro w ⟨ha, hl⟩
          have ca := ((continuous_apply i).comp continuous_subtype_val).continuousAt (x := w)
          have cb := ((continuous_apply j).comp continuous_subtype_val).continuousAt (x := w)
          filter_upwards [ca.eventually (isOpen_ne.mem_nhds ha),
            (((cb.mul (ca.inv₀ ha)).sub continuousAt_const).norm).eventually (gt_mem_nhds hl)]
            with w' h1 h2
          exact ⟨h1, h2⟩
        refine ⟨_, _, hopen_gen c₁, hopen_gen c₂, ?_, ?_,
          Set.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
        · intro w hw
          rcases (mkProj_eq_iff w u).mp hw with ⟨c, hc, hcw⟩
          refine ⟨by simp [hcw, mul_ne_zero hc hui], ?_⟩
          have : w.1 j * (w.1 i)⁻¹ = c₁ := by
            dsimp [c₁]; simp only [hcw, Pi.smul_apply, smul_eq_mul]; field_simp [hc, hui]
          simp [this, hδ]
        · intro w hw
          rcases (mkProj_eq_iff w v).mp hw with ⟨c, hc, hcw⟩
          refine ⟨by simp [hcw, mul_ne_zero hc hvi], ?_⟩
          have : w.1 j * (w.1 i)⁻¹ = c₂ := by
            dsimp [c₂]; simp only [hcw, Pi.smul_apply, smul_eq_mul]; field_simp [hc, hvi]
          simp [this, hδ]
        · induction x using Quotient.inductionOn with
          | h w =>
            have h1 := (hx1 w rfl).2
            have h2 := (hx2 w rfl).2
            have htri : ‖c₁ - c₂‖ ≤ ‖c₁ - w.1 j * (w.1 i)⁻¹‖ + ‖w.1 j * (w.1 i)⁻¹ - c₂‖ := by
              simpa [show (c₁ - w.1 j * (w.1 i)⁻¹) + (w.1 j * (w.1 i)⁻¹ - c₂) = c₁ - c₂ by ring]
                using norm_add_le (c₁ - w.1 j * (w.1 i)⁻¹) (w.1 j * (w.1 i)⁻¹ - c₂)
            rw [norm_sub_rev (w.1 j * (w.1 i)⁻¹)] at h1; dsimp [δ] at h1 h2; linarith

lemma continuous_mkProj (N : ℕ) : Continuous (mkProj : NonzeroVec N → ProjSpace N) :=
  continuous_quot_mk

lemma continuous_p1_chart0 : Continuous (fun z : ℂ => p1Pt 1 z (p1_1z_ne z)) :=
  (continuous_mkProj 1).comp (Continuous.subtype_mk
    (continuous_pi fun i => by fin_cases i <;> fun_prop) p1_1z_ne)

lemma continuous_p1_chart1 : Continuous (fun w : ℂ => p1Pt w 1 (p1_w1_ne w)) :=
  (continuous_mkProj 1).comp (Continuous.subtype_mk
    (continuous_pi fun i => by fin_cases i <;> fun_prop) p1_w1_ne)

lemma global_poly_of_p1_morphism {N : ℕ} {Y : Set (ProjSpace N)}
    {g : ↥(univ : Set (ProjSpace 1)) → ↥Y} (hgm : IsVarietyMorphism g) (hgc : Continuous g) :
    ∃ (d : ℕ) (q : Fin (N + 1) → Polynomial ℂ),
      (∀ j : Fin (N + 1), (q j).natDegree ≤ d) ∧
      (∃ j : Fin (N + 1), (q j).coeff d ≠ 0) ∧
      (∀ z : ℂ, ∃ j : Fin (N + 1), (q j).eval z ≠ 0) ∧
      (∀ z : ℂ, ∀ h : (fun j : Fin (N + 1) => (q j).eval z) ≠ 0,
        (g ⟨p1Pt 1 z (p1_1z_ne z), trivial⟩).1 =
          mkProj ⟨fun j => (q j).eval z, h⟩) ∧
      (∀ w : ℂ, ∀ h : (fun j : Fin (N + 1) =>
          ∑ l ∈ Finset.range (d + 1), (q j).coeff l * w ^ (d - l)) ≠ 0,
        (g ⟨p1Pt w 1 (p1_w1_ne w), trivial⟩).1 =
          mkProj ⟨fun j => ∑ l ∈ Finset.range (d + 1), (q j).coeff l * w ^ (d - l), h⟩) := by
  classical
  rcases hgm ⟨p1Pt 1 0 p1_e0_ne, trivial⟩ with ⟨U, e, Q, hUop, h0U, hQhom, hQrep⟩
  let q0 : Fin (N + 1) → Polynomial ℂ := fun j => dehomP1 (Q j)
  have hq0_ne : ∃ j : Fin (N + 1), q0 j ≠ 0 := by
    rcases hQrep ⟨p1Pt 1 0 p1_e0_ne, trivial⟩ ⟨![(1 : ℂ), 0], p1_e0_ne⟩ h0U rfl with ⟨hne, _⟩
    rcases Function.ne_iff.mp hne with ⟨j, hj⟩
    exact ⟨j, fun h0 => hj (by
        have := congrArg (Polynomial.eval 0) h0; simpa [q0, dehomP1_eval] using this)⟩
  let D : Polynomial ℂ := Finset.univ.gcd q0
  have hD_ne : D ≠ 0 := by
    rcases hq0_ne with ⟨j, hj⟩
    intro h0
    have hdvd : D ∣ q0 j := Finset.gcd_dvd (Finset.mem_univ j)
    rw [h0, zero_dvd_iff] at hdvd; exact hj hdvd
  have hq_div : ∀ j : Fin (N + 1), ∃ r : Polynomial ℂ, q0 j = D * r :=
    fun j => Finset.gcd_dvd (Finset.mem_univ j)
  choose q hq using hq_div
  have hq_ne : ∃ j : Fin (N + 1), q j ≠ 0 := by
    rcases hq0_ne with ⟨j, hj⟩
    exact ⟨j, fun h0 => hj (by rw [hq j, h0, mul_zero])⟩
  have hq_noroot : ∀ z : ℂ, ∃ j : Fin (N + 1), (q j).eval z ≠ 0 := fun z => by
    by_contra hall; push Not at hall
    have hdvd_all : ∀ j : Fin (N + 1), D * (Polynomial.X - Polynomial.C z) ∣ q0 j := fun j => by
      rw [hq j]
      exact mul_dvd_mul_left D (Polynomial.dvd_iff_isRoot.mpr (hall j))
    have hdvd_D : D * (Polynomial.X - Polynomial.C z) ∣ D :=
      Finset.dvd_gcd fun j _ => hdvd_all j
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd_D hD_ne
    rw [Polynomial.natDegree_mul hD_ne (Polynomial.X_sub_C_ne_zero z),
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  let d : ℕ := Finset.univ.sup fun j : Fin (N + 1) => (q j).natDegree
  have hq_deg : ∀ j : Fin (N + 1), (q j).natDegree ≤ d :=
    fun j => Finset.le_sup (f := fun i : Fin (N + 1) => (q i).natDegree) (Finset.mem_univ j)
  have hq_lead : ∃ j : Fin (N + 1), (q j).coeff d ≠ 0 := by
    rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j : Fin (N + 1) => (q j).natDegree) with ⟨j, _, hjd⟩
    by_cases hd0 : d = 0
    · rcases hq_ne with ⟨i, hi⟩
      have hi0 : (q i).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hq_deg i)
      refine ⟨i, fun hc => hi ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero hi0, ← hd0, hc, map_zero]
    · have hjd' : d = (q j).natDegree := hjd
      have hqj : q j ≠ 0 := fun h0 => hd0 (by rw [hjd', h0, Polynomial.natDegree_zero])
      exact ⟨j, by rw [hjd']; exact Polynomial.leadingCoeff_ne_zero.mpr hqj⟩
  let Pfn : Fin (N + 1) → (Fin 2 → ℂ) → ℂ := fun j v =>
    ∑ l ∈ Finset.range (d + 1), (q j).coeff l * v 0 ^ (d - l) * v 1 ^ l
  have hPfn_1z : ∀ j z, Pfn j ![(1 : ℂ), z] = (q j).eval z := fun j z => by
    simp only [Pfn, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg j))]
  have hPfn_w1 : ∀ j w, Pfn j ![w, (1 : ℂ)] =
      ∑ l ∈ Finset.range (d + 1), (q j).coeff l * w ^ (d - l) := fun j w => by
    simp [Pfn]
  have hPfn_smul : ∀ j (c : ℂ) v, Pfn j (c • v) = c ^ d * Pfn j v := fun j c v => by
    simp only [Pfn, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle : l ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hcp : c ^ (d - l) * c ^ l = c ^ d := by rw [← pow_add, Nat.sub_add_cancel hle]
    calc (q j).coeff l * (c ^ (d - l) * v 0 ^ (d - l)) * (c ^ l * v 1 ^ l)
        = (c ^ (d - l) * c ^ l) * ((q j).coeff l * v 0 ^ (d - l) * v 1 ^ l) := by ring
      _ = _ := by rw [hcp]
  have hPfn_ne : ∀ v : NonzeroVec 1, (fun j => Pfn j v.1) ≠ 0 := fun v h0 => by
    by_cases hv0 : v.1 0 = 0
    · have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (funext fun i => by fin_cases i <;> assumption)
      rcases hq_lead with ⟨j, hjd⟩
      have hj0 := congrFun h0 j
      simp only [Pfn, Pi.zero_apply] at hj0
      rw [Finset.sum_eq_single d
        (fun l hl hld => by
          have hlt : l < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hld
          rw [hv0, zero_pow (by omega), mul_zero, zero_mul])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)] at hj0
      simp only [tsub_self, pow_zero, mul_one] at hj0
      exact mul_ne_zero hjd (pow_ne_zero d hv1) hj0
    · have hsm : v.1 = v.1 0 • ![1, (v.1 0)⁻¹ * v.1 1] := by
        ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ hv0]
      rcases hq_noroot ((v.1 0)⁻¹ * v.1 1) with ⟨j, hj⟩
      have hj0 := congrFun h0 j
      rw [Pi.zero_apply, hsm, hPfn_smul, hPfn_1z] at hj0
      exact mul_ne_zero (pow_ne_zero d hv0) hj hj0
  let Gmap : ProjSpace 1 → ProjSpace N := fun p =>
    Quotient.liftOn p (fun v => mkProj ⟨fun j => Pfn j v.1, hPfn_ne v⟩)
      (fun u v ⟨c, hc, huv⟩ => (mkProj_eq_iff _ _).mpr ⟨c ^ d, pow_ne_zero d hc,
        funext fun j => by simp [huv, hPfn_smul]⟩)
  have hGcont : Continuous Gmap := by
    refine Continuous.quotient_lift ((continuous_mkProj N).comp
      (Continuous.subtype_mk (continuous_pi fun j => ?_) hPfn_ne)) _
    refine continuous_finsetSum _ fun l _ =>
      Continuous.mul (Continuous.mul continuous_const (Continuous.pow ((continuous_apply 0).comp
        continuous_subtype_val) _)) (Continuous.pow ((continuous_apply 1).comp
          continuous_subtype_val) _)
  have hgcont : Continuous (fun p : ProjSpace 1 => (g ⟨p, trivial⟩).1) :=
    continuous_subtype_val.comp (hgc.comp (Continuous.subtype_mk continuous_id fun _ => trivial))
  have hfin_bad : (Uᶜ ∪ (fun z : ℂ => p1Pt 1 z (p1_1z_ne z)) '' {z : ℂ | D.eval z = 0}).Finite :=
    (p1_proper_closed_finite hUop fun hu => by
      have : p1Pt 1 0 p1_e0_ne ∈ Uᶜ := hu.symm ▸ trivial; exact this h0U).union
      ((finite_poly_roots hD_ne).image fun z : ℂ => p1Pt 1 z (p1_1z_ne z))
  have heq_good : ∀ z : ℂ, p1Pt 1 z (p1_1z_ne z) ∈ U → D.eval z ≠ 0 →
      (g ⟨p1Pt 1 z (p1_1z_ne z), trivial⟩).1 = Gmap (p1Pt 1 z (p1_1z_ne z)) := by
    intro z hzU hDz
    rcases hQrep ⟨p1Pt 1 z (p1_1z_ne z), trivial⟩ ⟨![(1 : ℂ), z], p1_1z_ne z⟩ hzU rfl with ⟨hne,
      hrep⟩
    rw [hrep]; change mkProj _ = mkProj _
    refine (mkProj_eq_iff _ _).mpr ⟨D.eval z, hDz, funext fun j => ?_⟩
    dsimp only [Pi.smul_apply, smul_eq_mul]; rw [← dehomP1_eval, hPfn_1z]
    have hq0e : (q0 j).eval z = (D * q j).eval z := congrArg (Polynomial.eval z) (hq j)
    simpa only [q0, Polynomial.eval_mul] using hq0e
  have heq_1z : ∀ z : ℂ,
      (g ⟨p1Pt 1 z (p1_1z_ne z), trivial⟩).1 = Gmap (p1Pt 1 z (p1_1z_ne z)) := by
    intro z
    have hbad_z : {u : ℂ | p1Pt 1 u (p1_1z_ne u) ∉ U ∨ D.eval u = 0}.Finite := by
      have hinj : Set.InjOn (fun u : ℂ => p1Pt 1 u (p1_1z_ne u))
          univ := fun a _ b _ hab => by
        rcases (mkProj_eq_iff _ _).mp hab with ⟨c, _, hc⟩
        have hc1 : (1 : ℂ) = c := by simpa using congrFun hc (0 : Fin 2)
        simpa [← hc1] using congrFun hc (1 : Fin 2)
      refine (hfin_bad.preimage (hinj.mono (subset_univ _))).subset fun u hu => ?_
      rcases hu with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (show p1Pt 1 u (p1_1z_ne u) ∈ (fun z : ℂ =>
          p1Pt 1 z (p1_1z_ne z)) '' {z : ℂ | D.eval z = 0} from ⟨u, h2, rfl⟩)

    have hex_seq : ∀ k : ℕ, ∃ u : ℂ, ‖u - z‖ < ((k : ℝ) + 1)⁻¹ ∧
        p1Pt 1 u (p1_1z_ne u) ∈ U ∧ D.eval u ≠ 0 := fun k => by
      let seqM : ℕ → ℂ := fun m => z + (((((k : ℝ) + 1) * ((m : ℝ) + 2))⁻¹ : ℝ) : ℂ)
      have hinjM : Function.Injective seqM := fun a b hab => by
        have h1 : (((k : ℝ) + 1) * ((a : ℝ) + 2))⁻¹ = (((k : ℝ) + 1) * ((b : ℝ) + 2))⁻¹ :=
          Complex.ofReal_injective (add_left_cancel hab)
        have h2 := inv_injective h1
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact Nat.cast_injective (show (a : ℝ) = (b : ℝ) by nlinarith)
      have hmemM : ∀ m : ℕ, seqM m ∈ Metric.ball z (((k : ℝ) + 1)⁻¹) := fun m => by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [seqM]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact inv_strictAnti₀ (by positivity) (by nlinarith)
      have hinf : (Metric.ball z (((k : ℝ) + 1)⁻¹)).Infinite :=
        (Set.infinite_range_of_injective hinjM).mono (by rintro _ ⟨m, rfl⟩; exact hmemM m)
      have hsub_inf : (Metric.ball z (((k : ℝ) + 1)⁻¹) \
          {u : ℂ | p1Pt 1 u (p1_1z_ne u) ∉ U ∨ D.eval u = 0}).Infinite :=
        hinf.sdiff hbad_z
      rcases hsub_inf.nonempty with ⟨u, hub, hnot⟩
      exact ⟨u, by simpa [Metric.mem_ball, dist_eq_norm] using hub,
        Classical.not_not.mp (not_or.mp hnot).1, (not_or.mp hnot).2⟩
    choose useq hdist huU huD using hex_seq
    have hutend : Filter.Tendsto useq Filter.atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_eq_norm]
      refine (hdist k).trans (lt_of_le_of_lt ?_ (inv_lt_of_inv_lt₀ hε hK))
      have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hKk : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have hKp : (0 : ℝ) < (K : ℝ) := (inv_pos.mpr hε).trans hK
      exact inv_anti₀ hKp (by
        have hKk : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith)
    have : T2Space (ProjSpace N) := projSpace_t2 N
    have hl1 := (hgcont.comp continuous_p1_chart0).continuousAt.tendsto.comp hutend
    have hl2 := (hGcont.comp continuous_p1_chart0).continuousAt.tendsto.comp hutend
    have hfeq : ((fun p => (g ⟨p, trivial⟩).1) ∘ (fun u => p1Pt 1 u (p1_1z_ne u))) ∘ useq =
        (Gmap ∘ (fun u => p1Pt 1 u (p1_1z_ne u))) ∘ useq :=
      funext fun k => heq_good (useq k) (huU k) (huD k)
    rw [hfeq] at hl1
    exact tendsto_nhds_unique hl1 hl2
  have heq_all : ∀ p : ProjSpace 1, (g ⟨p, trivial⟩).1 = Gmap p := by
    intro p
    induction p using Quotient.inductionOn with
    | h v =>
      by_cases hv0 : v.1 0 = 0
      · have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (funext fun i => by fin_cases i <;> assumption)
        have hpeq : mkProj v = p1Pt 0 1 p1_e1_ne :=
          (mkProj_eq_iff v _).mpr ⟨v.1 1, hv1, funext fun i => by fin_cases i <;> simp [hv0]⟩
        change (g ⟨mkProj v, trivial⟩).1 = Gmap (mkProj v)
        rw [hpeq]
        let wseq : ℕ → ℂ := fun k => (((k : ℝ) + 1)⁻¹ : ℂ)
        have hwt : Filter.Tendsto wseq Filter.atTop (nhds 0) := by
          have hr : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp
              (Filter.tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
          simpa [wseq,
            Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x :=
              0)).tendsto.comp hr
        have hweq : ∀ k : ℕ, p1Pt (wseq k) 1 (p1_w1_ne (wseq k)) =
            p1Pt 1 (wseq k)⁻¹ (p1_1z_ne (wseq k)⁻¹) := fun k => by
          have hne : wseq k ≠ 0 :=
            inv_ne_zero (by exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity))
          exact (mkProj_eq_iff _ _).mpr ⟨wseq k, hne,
            funext fun i => by fin_cases i <;> simp [mul_inv_cancel₀ hne]⟩
        have : T2Space (ProjSpace N) := projSpace_t2 N
        have hl1 := (hgcont.comp continuous_p1_chart1).continuousAt.tendsto.comp hwt
        have hl2 := (hGcont.comp continuous_p1_chart1).continuousAt.tendsto.comp hwt
        have hfeq : ((fun q => (g ⟨q, trivial⟩).1) ∘ (fun w => p1Pt w 1 (p1_w1_ne w))) ∘ wseq =
            (Gmap ∘ (fun w => p1Pt w 1 (p1_w1_ne w))) ∘ wseq :=
          funext fun k => by simp only [Function.comp_apply, hweq k]; exact heq_1z _
        rw [hfeq] at hl1
        exact tendsto_nhds_unique hl1 hl2
      · have hpeq : mkProj v = p1Pt 1 ((v.1 0)⁻¹ * v.1 1) (p1_1z_ne _) :=
          (mkProj_eq_iff v _).mpr ⟨v.1 0, hv0,
            funext fun i => by fin_cases i <;> simp [mul_inv_cancel_left₀ hv0]⟩
        change (g ⟨mkProj v, trivial⟩).1 = Gmap (mkProj v)
        rw [hpeq]; exact heq_1z _
  refine ⟨d, q, hq_deg, hq_lead, hq_noroot, fun z h => ?_, fun w h => ?_⟩
  · rw [heq_all]; change mkProj _ = mkProj _
    exact (mkProj_eq_iff _ _).mpr ⟨1, one_ne_zero, funext fun j => by simp [hPfn_1z]⟩
  · rw [heq_all]; change mkProj _ = mkProj _
    exact (mkProj_eq_iff _ _).mpr ⟨1, one_ne_zero, funext fun j => by simp [hPfn_w1]⟩

lemma poly_logDeriv_circleIntegral {P : Polynomial ℂ} (hP : P ≠ 0)
    (hno_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, P.eval z ≠ 0) :
    (∮ z in C(0, 1), deriv (fun u => P.eval u) z / P.eval z) =
      (((P.roots.filter fun ζ => ‖ζ‖ < 1).card : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I) := by
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hfac : P = Polynomial.C P.leadingCoeff * (P.roots.map fun ζ =>
    Polynomial.X - Polynomial.C ζ).prod :=
    hsplits.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hlog : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      deriv (fun u => P.eval u) z / P.eval z =
        (P.roots.map fun ζ : ℂ => (z - ζ)⁻¹).sum := by
    intro z hz
    have hnoroot : ∀ ζ ∈ P.roots, z - ζ ≠ 0 := fun ζ hζ h0 =>
      hno_sphere z hz (by
        have hr := (Polynomial.mem_roots hP).mp hζ
        rwa [sub_eq_zero.mp h0])
    have hev_fn : (fun u => P.eval u) =
        fun u => P.leadingCoeff * (P.roots.map fun ζ => u - ζ).prod := by
      ext u; conv_lhs => rw [hfac]
      simp [Polynomial.eval_multiset_prod]
    rw [hev_fn]
    have haux : ∀ (L : Multiset ℂ), (∀ ζ ∈ L, z - ζ ≠ 0) →
        HasDerivAt (fun u : ℂ => (L.map fun ζ => u - ζ).prod)
          (((L.map fun ζ => z - ζ).prod *
            (L.map fun ζ => (z - ζ)⁻¹).sum)) z := by
      intro L; refine Multiset.induction_on L ?_ ?_
      · intro _; simpa using hasDerivAt_const z (1 : ℂ)
      · intro a s ih hns
        have ha : z - a ≠ 0 := hns a (Multiset.mem_cons_self a s)
        have hs : ∀ ζ ∈ s, z - ζ ≠ 0 := fun ζ hζ => hns ζ (Multiset.mem_cons_of_mem hζ)
        have hda : HasDerivAt (fun u : ℂ => u - a) 1 z := by
          simpa using (hasDerivAt_id z).sub_const a
        have hmul := hda.mul (ih hs)
        have hfn : (fun u : ℂ => ((a ::ₘ s).map fun ζ => u - ζ).prod) =
            fun u => (u - a) * (s.map fun ζ => u - ζ).prod := by ext u; simp
        rw [hfn]
        refine hmul.congr_deriv ?_
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, mul_add, one_mul]
        field_simp [ha]
    have hd := (haux P.roots hnoroot).const_mul P.leadingCoeff
    have hpne : (P.roots.map fun ζ => z - ζ).prod ≠ 0 := fun h0 => by
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨ζ, hζ, hze⟩
      exact hnoroot ζ hζ hze
    rw [hd.deriv,
      show P.eval z = P.leadingCoeff * (P.roots.map fun ζ => z - ζ).prod from congrFun hev_fn z,
        mul_div_mul_left _ _ hlc, mul_div_cancel_left₀ _ hpne]
  have hsingle : ∀ ζ ∈ P.roots,
      (∮ z in C(0, 1), (z - ζ)⁻¹) =
        if ‖ζ‖ < 1 then 2 * Real.pi * Complex.I else 0 := by
    intro ζ hζ
    have hne1 : ‖ζ‖ ≠ 1 := fun h1 =>
      hno_sphere ζ (by simpa [mem_sphere_zero_iff_norm] using h1)
        ((Polynomial.mem_roots hP).mp hζ)
    by_cases hlt : ‖ζ‖ < 1
    · rw [if_pos hlt]
      exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball_zero_iff] using hlt)
    · rw [if_neg hlt]
      have hgt : 1 < ‖ζ‖ := lt_of_le_of_ne (not_lt.mp hlt) hne1.symm
      exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
        Set.countable_empty
        (fun z hz => ((((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const ζ)).inv
          (sub_ne_zero.mpr fun he => by
            subst he; rw [Metric.mem_closedBall, dist_zero_right] at hz
            exact (not_lt_of_ge hz hgt).elim)).continuousAt).continuousWithinAt)
        (fun z ⟨hz, _⟩ => ((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const ζ)).inv
          (sub_ne_zero.mpr fun he => by
            subst he; rw [mem_ball_zero_iff] at hz; exact (not_lt_of_ge hgt.le hz).elim))
  have hint_single : ∀ ζ ∈ P.roots, CircleIntegrable (fun z : ℂ => (z - ζ)⁻¹) 0 1 := by
    intro ζ hζ
    refine ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr fun he =>
        ?_)).continuousWithinAt
    subst he; exact hno_sphere z hz ((Polynomial.mem_roots hP).mp hζ)
  have hsum_int : ∀ (L : Multiset ℂ), (∀ ζ ∈ L, ζ ∈ P.roots) →
      (∮ z in C(0, 1), (L.map fun ζ : ℂ => (z - ζ)⁻¹).sum) =
        (((L.filter fun ζ => ‖ζ‖ < 1).card : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    intro L; refine Multiset.induction_on L ?_ ?_
    · intro _; simp [circleIntegral]
    · intro a s ih hmem
      have ha : a ∈ P.roots := hmem a (Multiset.mem_cons_self a s)
      have hs : ∀ ζ ∈ s, ζ ∈ P.roots := fun ζ hζ => hmem ζ (Multiset.mem_cons_of_mem hζ)
      have hint_s : CircleIntegrable (fun z : ℂ => (s.map fun ζ => (z - ζ)⁻¹).sum) 0 1 := by
        clear ih ha hmem
        induction s using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          have hb := hint_single b (hs b (Multiset.mem_cons_self b t))
          have ht := iht fun ζ hζ => hs ζ (Multiset.mem_cons_of_mem hζ)
          exact (hb.add ht).congr fun z _ => by simp
      have hfn : (fun z : ℂ => ((a ::ₘ s).map fun ζ => (z - ζ)⁻¹).sum) =
          fun z => (z - a)⁻¹ + (s.map fun ζ => (z - ζ)⁻¹).sum := by ext z; simp
      rw [hfn, circleIntegral.integral_add (hint_single a ha) hint_s,
        hsingle a ha, ih hs, Multiset.filter_cons]
      by_cases hlt : ‖a‖ < 1 <;> simp [hlt, add_mul, one_mul, add_comm]
  rw [circleIntegral.integral_congr zero_le_one hlog]
  exact hsum_int P.roots fun _ h => h

lemma rouche_degree_one {d : ℕ} {q0 q1 : Polynomial ℂ}
    (hq1_deg : q1.natDegree ≤ d)
    (hq0_disk : ∀ z : ℂ, ‖z‖ ≤ 1 → q0.eval z ≠ 0)
    (hq1_ext : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ∑ l ∈ Finset.range (d + 1), q1.coeff l * w ^ (d - l) ≠ 0)
    (hclose : ∀ z : ℂ, ‖z‖ = 1 → ‖q1.eval z * (q0.eval z)⁻¹ - z‖ < 1 / 2) :
    d = 1 := by
  have hq0_ne : q0 ≠ 0 := fun h => hq0_disk 0 (by simp) (by simp [h])
  have hq1_cd : q1.coeff d ≠ 0 := by
    have h0 := hq1_ext 0 (by simp)
    rw [Finset.sum_eq_single d
      (fun l hl hld => by
        have hlt : l < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hld
        rw [zero_pow (by omega), mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h)] at h0
    simpa using h0
  have hq1_ne : q1 ≠ 0 := fun h => hq1_cd (by simp [h])
  have hq1_ndeg : q1.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hq1_deg hq1_cd
  have hq1_roots_lt : ∀ ζ ∈ q1.roots, ‖ζ‖ < 1 := fun ζ hζ => by
    by_contra hge
    have h1le : 1 ≤ ‖ζ‖ := not_lt.mp hge
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1le)
    have hwi : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1le
    have hsum : (∑ l ∈ Finset.range (d + 1), q1.coeff l * (ζ⁻¹) ^ (d - l)) =
        (ζ⁻¹) ^ d * q1.eval ζ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq1_deg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hle : l ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have hp : (ζ⁻¹) ^ d * ζ ^ l = (ζ⁻¹) ^ (d - l) := by
        have : (ζ⁻¹) ^ d = (ζ⁻¹) ^ (d - l) * (ζ⁻¹) ^ l := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [this, mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, mul_one]
      have h1 : (ζ⁻¹) ^ d * (q1.coeff l * ζ ^ l) = q1.coeff l * ((ζ⁻¹) ^ d * ζ ^ l) := by ring
      rw [h1, hp]
    rw [(Polynomial.mem_roots hq1_ne).mp hζ, mul_zero] at hsum
    exact hq1_ext ζ⁻¹ hwi hsum
  have hq1_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q1.eval z ≠ 0 := fun z hz h0 => by
    have hlt := hq1_roots_lt z ((Polynomial.mem_roots hq1_ne).mpr h0)
    rw [mem_sphere_zero_iff_norm.mp hz] at hlt; exact lt_irrefl _ hlt
  have hq0_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, q0.eval z ≠ 0 := fun z hz =>
    hq0_disk z (mem_sphere_zero_iff_norm.mp hz).le
  have hq1_filt : (q1.roots.filter fun ζ => ‖ζ‖ < 1).card = d := by
    rw [Multiset.filter_eq_self.mpr hq1_roots_lt,
      (IsAlgClosed.splits q1).natDegree_eq_card_roots.symm, hq1_ndeg]
  have hq0_filt : (q0.roots.filter fun η => ‖η‖ < 1).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro η hη hlt
    exact hq0_disk η hlt.le ((Polynomial.mem_roots hq0_ne).mp hη)
  have hi1 := poly_logDeriv_circleIntegral hq1_ne hq1_sphere
  have hi0 := poly_logDeriv_circleIntegral hq0_ne hq0_sphere
  rw [hq1_filt] at hi1
  rw [hq0_filt, Nat.cast_zero, zero_mul] at hi0
  have hiz : (∮ z in C(0, 1), z⁻¹) = 2 * Real.pi * Complex.I := by
    simpa using circleIntegral.integral_sub_inv_of_mem_ball
      (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by simp)
  let F : ℂ → ℂ := fun z => Complex.log (q1.eval z * (q0.eval z)⁻¹ * z⁻¹)
  have hF_deriv : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      HasDerivAt F (deriv (fun u => q1.eval u) z / q1.eval z -
        deriv (fun u => q0.eval u) z / q0.eval z - z⁻¹) z := by
    intro z hz
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hzn ▸ zero_lt_one)
    have h0z := hq0_sphere z hz
    have h1z := hq1_sphere z hz
    have hslit : q1.eval z * (q0.eval z)⁻¹ * z⁻¹ ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hn : ‖q1.eval z * (q0.eval z)⁻¹ * z⁻¹ - 1‖ < 1 / 2 := by
        rw [show q1.eval z * (q0.eval z)⁻¹ * z⁻¹ - 1 =
          (q1.eval z * (q0.eval z)⁻¹ - z) * z⁻¹ by field_simp [hz0],
          norm_mul, norm_inv, hzn, inv_one, mul_one]
        exact hclose z hzn
      have hre : |(q1.eval z * (q0.eval z)⁻¹ * z⁻¹ - 1).re| ≤
          ‖q1.eval z * (q0.eval z)⁻¹ * z⁻¹ - 1‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.one_re] at hre
      linarith [(abs_le.mp hre).1]
    have hd1 : HasDerivAt (fun u => q1.eval u) (deriv (fun u => q1.eval u) z) z :=
      q1.differentiableAt.hasDerivAt
    have hd0 : HasDerivAt (fun u => q0.eval u) (deriv (fun u => q0.eval u) z) z :=
      q0.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun u => q1.eval u * (q0.eval u)⁻¹ * u⁻¹) _ z :=
      (hd1.mul (hd0.inv h0z)).mul (hasDerivAt_inv hz0)
    refine (hprod.clog hslit).congr_deriv ?_
    have hq02 : q0.eval z ^ 2 ≠ 0 := pow_ne_zero 2 h0z
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    dsimp only [Pi.mul_apply, Pi.inv_apply]; field_simp [h0z, h1z, hz0, hq02, hz2]; ring
  have hint1 : CircleIntegrable (fun z => deriv (fun u => q1.eval u) z / q1.eval z) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      ((show Continuous fun u => deriv (fun w => q1.eval w) u by
          have : (fun u => deriv (fun w => q1.eval w) u) = fun u => q1.derivative.eval u := by
            ext u; exact q1.deriv
          rw [this]; exact q1.derivative.continuous).continuousAt.div
        q1.continuous.continuousAt (hq1_sphere z hz)).continuousWithinAt
  have hint0 : CircleIntegrable (fun z => deriv (fun u => q0.eval u) z / q0.eval z) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      ((show Continuous fun u => deriv (fun w => q0.eval w) u by
          have : (fun u => deriv (fun w => q0.eval w) u) = fun u => q0.derivative.eval u := by
            ext u; exact q0.deriv
          rw [this]; exact q0.derivative.continuous).continuousAt.div
        q0.continuous.continuousAt (hq0_sphere z hz)).continuousWithinAt
  have hintz : CircleIntegrable (fun z : ℂ => z⁻¹) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz =>
      (continuousAt_inv₀ (norm_pos_iff.mp
        ((mem_sphere_zero_iff_norm.mp hz) ▸ zero_lt_one))).continuousWithinAt
  have hftc : (∮ z in C(0, 1), (deriv (fun u => q1.eval u) z / q1.eval z -
      deriv (fun u => q0.eval u) z / q0.eval z - z⁻¹)) = 0 := by
    rw [circleIntegral]
    have hderiv_θ : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => F (circleMap 0 1 t))
          (deriv (circleMap 0 1) θ •
            (deriv (fun u => q1.eval u) (circleMap 0 1 θ) / q1.eval (circleMap 0 1 θ) -
              deriv (fun u => q0.eval u) (circleMap 0 1 θ) / q0.eval (circleMap 0 1 θ) -
              (circleMap 0 1 θ)⁻¹)) θ := fun θ _ => by
      have hm : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1 :=
        circleMap_mem_sphere 0 zero_le_one θ
      have hd := (hF_deriv _ hm).scomp θ (hasDerivAt_circleMap 0 1 θ)
      simpa only [deriv_circleMap, Function.comp_def] using hd
    have hint_θ : IntervalIntegrable
        (fun θ : ℝ => deriv (circleMap 0 1) θ •
          (deriv (fun u => q1.eval u) (circleMap 0 1 θ) / q1.eval (circleMap 0 1 θ) -
            deriv (fun u => q0.eval u) (circleMap 0 1 θ) / q0.eval (circleMap 0 1 θ) -
            (circleMap 0 1 θ)⁻¹)) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hint1.sub hint0).sub hintz).out
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ hint_θ,
      show circleMap (0 : ℂ) 1 (2 * Real.pi) = circleMap (0 : ℂ) 1 0 by simp [circleMap,
        Complex.exp_two_pi_mul_I], sub_self]
  have hs1 : (∮ z in C((0 : ℂ), 1),
      (deriv (fun u => q1.eval u) z / q1.eval z -
        deriv (fun u => q0.eval u) z / q0.eval z - z⁻¹)) =
      (∮ z in C((0 : ℂ), 1),
        (deriv (fun u => q1.eval u) z / q1.eval z -
          deriv (fun u => q0.eval u) z / q0.eval z)) -
      (∮ z in C((0 : ℂ), 1), z⁻¹) :=
    circleIntegral.integral_sub (hint1.sub hint0) hintz
  have hs2 : (∮ z in C((0 : ℂ), 1),
      (deriv (fun u => q1.eval u) z / q1.eval z -
        deriv (fun u => q0.eval u) z / q0.eval z)) =
      (∮ z in C((0 : ℂ), 1), deriv (fun u => q1.eval u) z / q1.eval z) -
      (∮ z in C((0 : ℂ), 1), deriv (fun u => q0.eval u) z / q0.eval z) :=
    circleIntegral.integral_sub hint1 hint0
  rw [hs1, hs2, hi1, hi0, hiz, sub_zero] at hftc
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hd1C : (d : ℂ) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show ((d : ℂ) - 1) * (2 * Real.pi * Complex.I) = 0 by
      linear_combination hftc)).resolve_right h2pi_ne)
  exact_mod_cast hd1C

lemma rigid_line_in_yVar {n : ℕ} (hn : 3 ≤ n) (a b : Fin n → ℂ)
    (hsmall : ∀ k : Fin n, ‖a k‖ + ‖b k‖ < (2 * (n : ℝ))⁻¹)
    (hvan : ∀ u v : ℂ,
      ∑ k : Fin n,
        (u ^ (2 * n - 2 - 2 * k.1) * v ^ (2 * k.1 + 1) * (a k * u + b k * v) +
          (cCoeff n k : ℂ) * (a k * u + b k * v) ^ (2 * n)) = 0) :
    ∀ k : Fin n, a k = 0 ∧ b k = 0 := by
  let P : Polynomial ℂ :=
    ∑ k : Fin n,
      (Polynomial.X ^ (2 * k.1 + 1) * (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) +
        Polynomial.C (cCoeff n k : ℂ) *
          (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) ^ (2 * n))
  have hP0 : P = 0 := by
    refine Polynomial.funext fun t => ?_
    simp only [P, Polynomial.eval_zero, Polynomial.eval_finsetSum, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    simpa [one_pow, one_mul, mul_one] using hvan 1 t
  have hlin_coeff : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (_hr2 : r ≤ 2 * n),
      (∑ k : Fin n, (Polynomial.X ^ (2 * k.1 + 1) *
        (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X)).coeff r) =
      if hodd : r % 2 = 1 then a ⟨(r - 1) / 2, by omega⟩
      else b ⟨(r - 2) / 2, by omega⟩ := by
    intro r hr1 hr2
    have hterm : ∀ k : Fin n,
        (Polynomial.X ^ (2 * k.1 + 1) *
          (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X)).coeff r =
        (if 2 * k.1 + 1 = r then a k else 0) + (if 2 * k.1 + 2 = r then b k else 0) :=
      fun k => by
        rw [mul_add, Polynomial.coeff_add,
          show Polynomial.X ^ (2 * k.1 + 1) * Polynomial.C (a k) =
            Polynomial.C (a k) * Polynomial.X ^ (2 * k.1 + 1) by ring,
          show Polynomial.X ^ (2 * k.1 + 1) * (Polynomial.C (b k) * Polynomial.X) =
            Polynomial.C (b k) * Polynomial.X ^ (2 * k.1 + 2) by
            rw [← mul_left_comm, ← pow_succ],
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_pow]
        simp only [mul_ite, mul_one, mul_zero]
        congr 1 <;> (split_ifs <;> first | rfl | (exfalso; omega))
    simp_rw [hterm]
    by_cases hodd : r % 2 = 1
    · rw [dif_pos hodd]
      let k0 : Fin n := ⟨(r - 1) / 2, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp [k0, show 2 * ((r - 1) / 2) + 1 = r by omega,
          show 2 * ((r - 1) / 2) + 2 ≠ r by omega]
      · intro k _ hk
        have h1 : 2 * k.1 + 1 ≠ r := fun h => hk (Fin.ext (by dsimp [k0]; omega))
        have h2 : 2 * k.1 + 2 ≠ r := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ k0) h
    · rw [dif_neg hodd]
      let k0 : Fin n := ⟨(r - 2) / 2, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp [k0, show 2 * ((r - 2) / 2) + 1 ≠ r by omega,
          show 2 * ((r - 2) / 2) + 2 = r by omega]
      · intro k _ hk
        have h1 : 2 * k.1 + 1 ≠ r := by omega
        have h2 : 2 * k.1 + 2 ≠ r := fun h => hk (Fin.ext (by dsimp [k0]; omega))
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ k0) h
  have hpow_coeff_le : ∀ (α β : ℂ) (r : ℕ),
      ‖((Polynomial.C α + Polynomial.C β * Polynomial.X) ^ (2 * n)).coeff r‖ ≤
        (‖α‖ + ‖β‖) ^ (2 * n) := by
    intro α β r
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    by_cases hr : r < 2 * n + 1
    · rw [Finset.sum_eq_single r]
      · have hbin : (Polynomial.C β * Polynomial.X) ^ r * Polynomial.C α ^ (2 * n - r) *
            ((Nat.choose (2 * n) r : ℕ) : Polynomial ℂ) =
            Polynomial.C (((Nat.choose (2 * n) r : ℕ) : ℂ) * β ^ r * α ^ (2 * n - r)) *
              Polynomial.X ^ r := by
          simp only [mul_pow, map_mul, map_pow, map_natCast]; ring
        rw [hbin, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
          norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
        have hterm : ((Nat.choose (2 * n) r : ℕ) : ℝ) * ‖β‖ ^ r * ‖α‖ ^ (2 * n - r) ≤
            (‖β‖ + ‖α‖) ^ (2 * n) := by
          rw [add_pow]
          have : ‖β‖ ^ r * ‖α‖ ^ (2 * n - r) * ((Nat.choose (2 * n) r : ℕ) : ℝ) ≤
              ∑ m ∈ Finset.range (2 * n + 1),
                ‖β‖ ^ m * ‖α‖ ^ (2 * n - m) * ((Nat.choose (2 * n) m : ℕ) : ℝ) :=
            Finset.single_le_sum (f :=
              fun m : ℕ =>
                ‖β‖ ^ m * ‖α‖ ^ (2 * n - m) * ((Nat.choose (2 * n) m : ℕ) : ℝ)) (fun _ _ => by
                  positivity) (Finset.mem_range.mpr hr)
          linarith
        rwa [add_comm ‖α‖ ‖β‖]
      · intro m hm hmr
        have hbin : (Polynomial.C β * Polynomial.X) ^ m * Polynomial.C α ^ (2 * n - m) *
            ((Nat.choose (2 * n) m : ℕ) : Polynomial ℂ) =
            Polynomial.C (((Nat.choose (2 * n) m : ℕ) : ℂ) * β ^ m * α ^ (2 * n - m)) *
              Polynomial.X ^ m := by
          simp only [mul_pow, map_mul, map_pow, map_natCast]; ring
        rw [hbin, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hmr.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hr) h
    · rw [Finset.sum_eq_zero fun m hm => ?_, norm_zero]; positivity
      have hmr : r ≠ m := by have := Finset.mem_range.mp hm; omega
      have hbin : (Polynomial.C β * Polynomial.X) ^ m * Polynomial.C α ^ (2 * n - m) *
          ((Nat.choose (2 * n) m : ℕ) : Polynomial ℂ) =
          Polynomial.C (((Nat.choose (2 * n) m : ℕ) : ℂ) * β ^ m * α ^ (2 * n - m)) *
            Polynomial.X ^ m := by
        simp only [mul_pow, map_mul, map_pow, map_natCast]; ring
      rw [hbin, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hmr, mul_zero]
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne_fin fun k : Fin n => ‖a k‖ + ‖b k‖
  have hM_nn : 0 ≤ M := le_trans (by positivity)
    (Finset.le_sup' (fun k : Fin n => ‖a k‖ + ‖b k‖) (Finset.mem_univ ⟨0, by omega⟩))
  have hM_lt : M < (2 * (n : ℝ))⁻¹ :=
    (Finset.sup'_lt_iff hne_fin).mpr fun k _ => hsmall k
  have hrem_bd : ∀ r : ℕ,
      ‖∑ k : Fin n, (Polynomial.C (cCoeff n k : ℂ) *
        (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) ^ (2 * n)).coeff r‖ ≤
      (n : ℝ) * M ^ (2 * n) := fun r => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : Fin n, _ ≤ ∑ _k : Fin n, M ^ (2 * n) := Finset.sum_le_sum fun k _ => by
          rw [Polynomial.coeff_C_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (cCoeff_pos hn k)]
          calc cCoeff n k * ‖((Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X) ^
                  (2 * n)).coeff r‖
              ≤ 1 * (‖a k‖ + ‖b k‖) ^ (2 * n) :=
                mul_le_mul (cCoeff_le_one hn k) (hpow_coeff_le (a k) (b k) r)
                  (norm_nonneg _) zero_le_one
            _ ≤ M ^ (2 * n) := by
                rw [one_mul]
                exact pow_le_pow_left₀ (by positivity)
                  (Finset.le_sup' (fun j : Fin n => ‖a j‖ + ‖b j‖) (Finset.mem_univ k)) _
      _ = (n : ℝ) * M ^ (2 * n) := by simp [nsmul_eq_mul]
  have hab_bd : ∀ k : Fin n, ‖a k‖ + ‖b k‖ ≤ 2 * (n : ℝ) * M ^ (2 * n) := fun k => by
    have ha : ‖a k‖ ≤ (n : ℝ) * M ^ (2 * n) := by
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k.1 + 1)) hP0
      simp only [P, Polynomial.coeff_zero, Finset.sum_add_distrib, Polynomial.coeff_add,
        Polynomial.finsetSum_coeff] at hc
      rw [hlin_coeff (2 * k.1 + 1) (by omega) (by omega), dif_pos (by omega)] at hc
      have hkeq : (⟨(2 * k.1 + 1 - 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hkeq] at hc
      rw [eq_neg_of_add_eq_zero_left hc, norm_neg]
      exact hrem_bd (2 * k.1 + 1)
    have hb : ‖b k‖ ≤ (n : ℝ) * M ^ (2 * n) := by
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k.1 + 2)) hP0
      simp only [P, Polynomial.coeff_zero, Finset.sum_add_distrib, Polynomial.coeff_add,
        Polynomial.finsetSum_coeff] at hc
      rw [hlin_coeff (2 * k.1 + 2) (by omega) (by omega), dif_neg (by omega)] at hc
      have hkeq : (⟨(2 * k.1 + 2 - 2) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hkeq] at hc
      rw [eq_neg_of_add_eq_zero_left hc, norm_neg]
      exact hrem_bd (2 * k.1 + 2)
    linarith
  have hM_le : M ≤ 2 * (n : ℝ) * M ^ (2 * n) :=
    Finset.sup'_le hne_fin _ fun k _ => hab_bd k
  have hM0 : M = 0 := by
    by_contra hne
    have hMp : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hne)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1 : M < 1 := hM_lt.trans (inv_lt_one_of_one_lt₀ (by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith))
    have hpow_le : M ^ (2 * n - 1) ≤ M := by
      calc M ^ (2 * n - 1) = M * M ^ (2 * n - 2) := by
            rw [← pow_succ', show 2 * n - 2 + 1 = 2 * n - 1 by omega]
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hMp.le hM1.le) hMp.le
        _ = M := mul_one M
    have h2nM : 2 * (n : ℝ) * M < 1 := by
      simpa only [mul_inv_cancel₀ (show (2 * (n : ℝ)) ≠ 0 by linarith)] using
        mul_lt_mul_of_pos_left hM_lt (show (0 : ℝ) < 2 * (n : ℝ) by linarith)
    have h1le : 1 ≤ 2 * (n : ℝ) * M ^ (2 * n - 1) := by
      have : M * 1 ≤ M * (2 * (n : ℝ) * M ^ (2 * n - 1)) := by
        rw [mul_one, show M * (2 * (n : ℝ) * M ^ (2 * n - 1)) = 2 * (n : ℝ) * M ^ (2 * n) by
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]]
        exact hM_le
      exact le_of_mul_le_mul_left this hMp
    have : 2 * (n : ℝ) * M ^ (2 * n - 1) ≤ 2 * (n : ℝ) * M :=
      mul_le_mul_of_nonneg_left hpow_le (by linarith)
    linarith
  intro k
  have hk0 : ‖a k‖ + ‖b k‖ ≤ 0 :=
    hM0 ▸ Finset.le_sup' (fun j : Fin n => ‖a j‖ + ‖b j‖) (Finset.mem_univ k)
  exact ⟨norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (b k)]) (norm_nonneg _)),
    norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (a k)]) (norm_nonneg _))⟩

theorem disproof_main : ¬ (
    ∃ C : ℕ → ℕ,
      ∀ {M N dX dY : ℕ} (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (f : X → Y),
        IsQuasiProjectiveVariety X →
        HasKrullDim X dX →
        IsSmoothVariety X dX →
        IsProjectiveVariety Y →
        HasKrullDim Y dY →
        HasCodimAtLeast dY (singLocus Y dY) (C dX) →
        IsVarietyMorphism f →
        IsCodimOneSubvariety X dX (morphPreimage f (singLocus Y dY)) →
        ∃ fseq : ℕ → X → Y,
          (∀ α : ℕ, IsVarietyMorphism (fseq α)) ∧
          (∀ α : ℕ,
            let W := morphPreimage (fseq α) (singLocus Y dY)
            W = ∅ ∨ (IsSubvarietyOf X W ∧ HasCodimAtLeast dX W 2)) ∧
          ConvergesCompactOpen fseq f ∧
          ∃ (M' : ℕ) (Xbar : Set (ProjSpace M')) (ι : X → Xbar) (B : ℕ),
            IsProjectiveClosure ι ∧
            ∀ α : ℕ, HasProjDegreeAtMost (graphClosure ι (fseq α)) dX B) := by
  rintro ⟨C, hC⟩
  let n : ℕ := max 3 (C 1)
  have hn : 3 ≤ n := le_max_left 3 (C 1)
  have hCn : C 1 ≤ n := le_max_right 3 (C 1)
  let X : Set (ProjSpace 1) := univ
  let Y : Set (ProjSpace (n + 1)) := yVar n
  let f : X → Y := lineMorph hn
  rcases hC X Y f p1_isQuasiProjective p1_hasKrullDim_one p1_isSmooth
    (yVar_isProjectiveVariety hn) (yVar_hasKrullDim hn) (singLocus_yVar_codim hn hCn)
    (lineMorph_isMorphism hn) (lineMorph_preimage_codim1 hn)
    with ⟨fseq, hfm, hnavoid, ⟨hfc, hfsc, htend⟩, _⟩
  let F0 : ContinuousMap X Y := ⟨f, hfc⟩
  let Fseq : ℕ → ContinuousMap X Y := fun α => ⟨fseq α, hfsc α⟩
  have hco_ev : ∀ (K : Set X) (V : Set (ProjSpace (n + 1))),
      IsCompact K → IsOpen V → (∀ x ∈ K, (f x).1 ∈ V) →
      ∀ᶠ α in Filter.atTop, ∀ x ∈ K, (fseq α x).1 ∈ V := by
    intro K V hK hV hsub
    have hop : IsOpen {g : ContinuousMap X Y | Set.MapsTo g K (Subtype.val ⁻¹' V)} :=
      ContinuousMap.isOpen_setOfPred_mapsTo hK (hV.preimage continuous_subtype_val)
    exact htend.eventually (hop.mem_nhds fun x hx => hsub x hx)
  let c0Map : ℂ → X := fun z => ⟨p1Pt 1 z (p1_1z_ne z), trivial⟩
  let c1Map : ℂ → X := fun w => ⟨p1Pt w 1 (p1_w1_ne w), trivial⟩
  have hc0_cont : Continuous c0Map := Continuous.subtype_mk continuous_p1_chart0 fun _ => trivial
  have hc1_cont : Continuous c1Map := Continuous.subtype_mk continuous_p1_chart1 fun _ => trivial
  have hf_c0 : ∀ z : ℂ, ∀ v : NonzeroVec (n + 1), mkProj v = (f (c0Map z)).1 →
      v.1 0 ≠ 0 ∧ v.1 1 * (v.1 0)⁻¹ = z ∧ ∀ k : Fin n, v.1 (xIdx n k) * (v.1 0)⁻¹ = 0 := by
    intro z v hv
    rcases (mkProj_eq_iff v ⟨embedVec n ![(1 : ℂ), z], embedVec_ne n ⟨![(1 : ℂ), z],
      p1_1z_ne z⟩⟩).mp hv
      with ⟨c, hc, hvc⟩
    have hv0 : v.1 0 = c := by simpa [embedVec] using congrFun hvc 0
    have hv1 : v.1 1 = c * z := by simpa [embedVec] using congrFun hvc 1
    refine ⟨hv0 ▸ hc, by rw [hv0, hv1]; field_simp [hc], fun k => ?_⟩
    have hvk : v.1 (xIdx n k) = 0 := by simpa [embedVec, xIdx] using congrFun hvc (xIdx n k)
    simp [hvk]
  have hf_c1 : ∀ w : ℂ, ∀ v : NonzeroVec (n + 1), mkProj v = (f (c1Map w)).1 →
      v.1 1 ≠ 0 ∧ v.1 0 * (v.1 1)⁻¹ = w ∧ ∀ k : Fin n, v.1 (xIdx n k) * (v.1 1)⁻¹ = 0 := by
    intro w v hv
    rcases (mkProj_eq_iff v ⟨embedVec n ![w, (1 : ℂ)], embedVec_ne n ⟨![w, (1 : ℂ)],
      p1_w1_ne w⟩⟩).mp hv
      with ⟨c, hc, hvc⟩
    have hv0 : v.1 0 = c * w := by simpa [embedVec] using congrFun hvc 0
    have hv1 : v.1 1 = c := by simpa [embedVec] using congrFun hvc 1
    refine ⟨hv1 ▸ hc, by rw [hv0, hv1]; field_simp [hc], fun k => ?_⟩
    have hvk : v.1 (xIdx n k) = 0 := by simpa [embedVec, xIdx] using congrFun hvc (xIdx n k)
    simp [hvk]

  have hev1 : ∀ᶠ α in Filter.atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c0Map z)).1 → v.1 0 ≠ 0 := by
    have := hco_ev (c0Map '' Metric.closedBall 0 1) _
      ((isCompact_closedBall 0 1).image hc0_cont) isOpen_chart0
      (by rintro _ ⟨z, _, rfl⟩ v hv; exact (hf_c0 z v hv).1)
    exact this.mono fun α h z hz => h (c0Map z) ⟨z, hz, rfl⟩

  have hev2 : ∀ᶠ α in Filter.atTop, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c1Map w)).1 → v.1 1 ≠ 0 := by
    have := hco_ev (c1Map '' Metric.closedBall 0 1) _
      ((isCompact_closedBall 0 1).image hc1_cont) isOpen_chart1
      (by rintro _ ⟨w, _, rfl⟩ v hv; exact (hf_c1 w v hv).1)
    exact this.mono fun α h w hw => h (c1Map w) ⟨w, hw, rfl⟩

  have hev3 : ∀ᶠ α in Filter.atTop, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c0Map z)).1 →
        v.1 0 ≠ 0 ∧ ‖v.1 1 * (v.1 0)⁻¹ - z‖ < 1 / 2 := by
    rcases (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
      (fun u : ℂ => Metric.ball u (1 / 5)) (fun _ => Metric.isOpen_ball)
      (fun u _ => Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by norm_num)⟩)
      with ⟨T, hTcov⟩
    have hball : ∀ u ∈ T, ∀ᶠ α in Filter.atTop, ∀ z ∈ Metric.closedBall u (1 / 5),
        ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c0Map z)).1 →
          v.1 0 ≠ 0 ∧ ‖v.1 1 * (v.1 0)⁻¹ - u‖ < 1 / 4 := fun u _ => by
      have := hco_ev (c0Map '' Metric.closedBall u (1 / 5)) _
        ((isCompact_closedBall u (1 / 5)).image hc0_cont)
        (isOpen_chart0_ratio_ball 1 u (1 / 4))
        (by rintro _ ⟨z, hz, rfl⟩ v hv
            rcases hf_c0 z v hv with ⟨h0, h1, _⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hz
            exact ⟨h0, by rw [h1]; linarith⟩)
      exact this.mono fun α h z hz => h (c0Map z) ⟨z, hz, rfl⟩
    refine ((Filter.eventually_all_finset T).mpr hball).mono fun α hα z hz v hv => ?_
    have hm := hTcov hz; simp only [mem_iUnion, Metric.mem_ball] at hm
    rcases hm with ⟨u, huT, hzu⟩
    rcases hα u huT z (Metric.mem_closedBall.mpr hzu.le) v hv with ⟨hv0, hvu⟩
    rw [dist_eq_norm] at hzu
    refine ⟨hv0, ?_⟩
    have htri : ‖v.1 1 * (v.1 0)⁻¹ - z‖ ≤ ‖v.1 1 * (v.1 0)⁻¹ - u‖ + ‖u - z‖ := by
      simpa [show (v.1 1 * (v.1 0)⁻¹ - u) + (u - z) = v.1 1 * (v.1 0)⁻¹ - z by ring]
        using norm_add_le (v.1 1 * (v.1 0)⁻¹ - u) (u - z)
    rw [norm_sub_rev u z] at htri; linarith

  let δ : ℝ := (32 * (n : ℝ))⁻¹
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδpos : 0 < δ := by positivity
  have hδ_small : δ ≤ 1 / 96 := by
    dsimp [δ]; rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpt0 : ∀ j : Fin (n + 2), j ≠ 0 →
      ∀ᶠ α in Filter.atTop, ∀ v : NonzeroVec (n + 1),
        mkProj v = (fseq α (c0Map 0)).1 → v.1 0 ≠ 0 ∧ ‖v.1 j * (v.1 0)⁻¹‖ < δ := fun j hj => by
    have := hco_ev {c0Map 0} _ isCompact_singleton (isOpen_chart0_ratio_ball j 0 δ)
      (by intro x hx v hv; rw [mem_singleton_iff.mp hx] at hv
          rcases hf_c0 0 v hv with ⟨h0, h1, hk⟩
          refine ⟨h0, ?_⟩
          rw [sub_zero]
          by_cases hj1 : j = 1
          · subst hj1; simp [h1, hδpos]
          · have hj2 : 2 ≤ j.1 := by
              have a0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
              have a1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
              omega
            have hje : j = xIdx n ⟨j.1 - 2, by omega⟩ := Fin.ext (by dsimp [xIdx]; omega)
            rw [hje, hk]; simp [hδpos])
    exact this.mono fun α h v hv => by simpa using h (c0Map 0) rfl v hv
  have hpt1 : ∀ j : Fin (n + 2), j ≠ 1 →
      ∀ᶠ α in Filter.atTop, ∀ v : NonzeroVec (n + 1),
        mkProj v = (fseq α (c1Map 0)).1 → v.1 1 ≠ 0 ∧ ‖v.1 j * (v.1 1)⁻¹‖ < δ := fun j hj => by
    have := hco_ev {c1Map 0} _ isCompact_singleton (isOpen_chart1_ratio_ball j 0 δ)
      (by intro x hx v hv; rw [mem_singleton_iff.mp hx] at hv
          rcases hf_c1 0 v hv with ⟨h1, h0, hk⟩
          refine ⟨h1, ?_⟩
          rw [sub_zero]
          by_cases hj0 : j = 0
          · subst hj0; simp [h0, hδpos]
          · have hj2 : 2 ≤ j.1 := by
              have a0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have a1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
              omega
            have hje : j = xIdx n ⟨j.1 - 2, by omega⟩ := Fin.ext (by dsimp [xIdx]; omega)
            rw [hje, hk]; simp [hδpos])
    exact this.mono fun α h v hv => by simpa using h (c1Map 0) rfl v hv
  have hpt11 : ∀ᶠ α in Filter.atTop, ∀ v : NonzeroVec (n + 1),
      mkProj v = (fseq α (c0Map 1)).1 → v.1 0 ≠ 0 ∧ ‖v.1 1 * (v.1 0)⁻¹ - 1‖ < 1 / 8 := by
    have := hco_ev {c0Map 1} _ isCompact_singleton (isOpen_chart0_ratio_ball 1 1 (1 / 8))
      (by intro x hx v hv; rw [mem_singleton_iff.mp hx] at hv
          rcases hf_c0 1 v hv with ⟨h0, h1, _⟩
          exact ⟨h0, by rw [h1, sub_self, norm_zero]; norm_num⟩)
    exact this.mono fun α h v hv => h (c0Map 1) rfl v hv
  have hall_pt0 : ∀ᶠ α in Filter.atTop, ∀ j : Fin (n + 2), j ≠ 0 →
      ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c0Map 0)).1 →
        v.1 0 ≠ 0 ∧ ‖v.1 j * (v.1 0)⁻¹‖ < δ :=
    Filter.eventually_all.mpr fun j =>
      if hj : j = 0 then Filter.Eventually.of_forall fun _ h => False.elim (h hj)
      else (hpt0 j hj).mono fun _ h _ => h
  have hall_pt1 : ∀ᶠ α in Filter.atTop, ∀ j : Fin (n + 2), j ≠ 1 →
      ∀ v : NonzeroVec (n + 1), mkProj v = (fseq α (c1Map 0)).1 →
        v.1 1 ≠ 0 ∧ ‖v.1 j * (v.1 1)⁻¹‖ < δ :=
    Filter.eventually_all.mpr fun j =>
      if hj : j = 1 then Filter.Eventually.of_forall fun _ h => False.elim (h hj)
      else (hpt1 j hj).mono fun _ h _ => h
  rcases (hev1.and (hev2.and (hev3.and (hall_pt0.and (hall_pt1.and hpt11))))).exists
    with ⟨α, h1, h2, h3, hp0, hp1, hp11⟩
  rcases global_poly_of_p1_morphism (hfm α) (hfsc α)
    with ⟨d, q, hq_deg, hq_lead, hq_noroot, hrep0, hrep1⟩
  have hvec0_ne : ∀ z : ℂ, (fun j : Fin (n + 2) => (q j).eval z) ≠ 0 := fun z h => by
    rcases hq_noroot z with ⟨j, hj⟩; exact hj (congrFun h j)
  have hvec1_ne : ∀ w : ℂ,
      (fun j : Fin (n + 2) => ∑ l ∈ Finset.range (d + 1), (q j).coeff l * w ^ (d - l)) ≠ 0 := by
    intro w h
    by_cases hw0 : w = 0
    · subst hw0
      rcases hq_lead with ⟨j, hjd⟩
      have hj := congrFun h j
      simp only [Pi.zero_apply] at hj
      rw [Finset.sum_eq_single d
        (fun l hl hld => by
          have : l < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hld
          rw [zero_pow (by omega), mul_zero])
        (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hm)] at hj
      simp only [tsub_self, pow_zero, mul_one] at hj
      exact hjd hj
    · rcases hq_noroot w⁻¹ with ⟨j, hj⟩
      have hj0 := congrFun h j; simp only [Pi.zero_apply] at hj0
      have hsum : (∑ l ∈ Finset.range (d + 1), (q j).coeff l * w ^ (d - l)) =
          w ^ d * (q j).eval w⁻¹ := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hq_deg j)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        have hp : w ^ d * (w⁻¹) ^ l = w ^ (d - l) := by
          rw [show w ^ d = w ^ (d - l) * w ^ l by rw [← pow_add, Nat.sub_add_cancel hle],
            mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, mul_one]
        have h1 : w ^ d * ((q j).coeff l * (w⁻¹) ^ l) = (q j).coeff l * (w ^ d * (w⁻¹) ^ l) := by
          ring
        rw [h1, hp]
      rw [hsum] at hj0
      exact mul_ne_zero (pow_ne_zero d hw0) hj hj0
  have hd1 : d = 1 := rouche_degree_one (hq_deg 1)
    (fun z hz => h1 z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      ⟨_, hvec0_ne z⟩ (hrep0 z (hvec0_ne z)).symm)
    (fun w hw => h2 w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
      ⟨_, hvec1_ne w⟩ (hrep1 w (hvec1_ne w)).symm)
    (fun z hz => (h3 z (by simpa [mem_sphere_zero_iff_norm] using hz)
      ⟨_, hvec0_ne z⟩ (hrep0 z (hvec0_ne z)).symm).2)
  let c0 : Fin (n + 2) → ℂ := fun j => (q j).coeff 0
  let c1 : Fin (n + 2) → ℂ := fun j => (q j).coeff 1
  have hq_lin : ∀ j z, (q j).eval z = c0 j + c1 j * z := fun j z => by
    rw [Polynomial.eval_eq_sum_range' (show (q j).natDegree < 2 by have := hq_deg j; omega)]
    simp [Finset.sum_range_succ, c0, c1]
  have hq_w0 : ∀ j, (∑ l ∈ Finset.range (d + 1), (q j).coeff l * (0 : ℂ) ^ (d - l)) = c1 j :=
    fun j => by subst hd1; simp [Finset.sum_range_succ, c1]
  have hc00 : c0 0 ≠ 0 := by
    have := (hp0 1 (fun h => by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec0_ne 0⟩ (hrep0 0 (hvec0_ne 0)).symm).1
    simpa [hq_lin] using this
  have hc11 : c1 1 ≠ 0 := by
    have := (hp1 0 (fun h => by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec1_ne 0⟩ (hrep1 0 (hvec1_ne 0)).symm).1
    simpa [hq_w0] using this
  let p10 : ℂ := c0 1 * (c0 0)⁻¹
  let p01 : ℂ := c1 0 * (c0 0)⁻¹
  let p11 : ℂ := c1 1 * (c0 0)⁻¹
  let qk0 : Fin n → ℂ := fun k => c0 (xIdx n k) * (c0 0)⁻¹
  let qk1 : Fin n → ℂ := fun k => c1 (xIdx n k) * (c0 0)⁻¹
  have hp10_lt : ‖p10‖ < δ := by
    have := (hp0 1 (fun h => by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec0_ne 0⟩ (hrep0 0 (hvec0_ne 0)).symm).2
    simpa [hq_lin, p10] using this
  have hqk0_lt : ∀ k : Fin n, ‖qk0 k‖ < δ := fun k => by
    have := (hp0 (xIdx n k) (fun h => by
      have hv := congrArg Fin.val h
      dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec0_ne 0⟩
      (hrep0 0 (hvec0_ne 0)).symm).2
    simpa [hq_lin, qk0] using this
  have hr01_lt : ‖c1 0 * (c1 1)⁻¹‖ < δ := by
    have := (hp1 0 (fun h => by
      have hv := congrArg Fin.val h; dsimp only [Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec1_ne 0⟩ (hrep1 0 (hvec1_ne 0)).symm).2
    simpa [hq_w0] using this
  have hrk1_lt : ∀ k : Fin n, ‖c1 (xIdx n k) * (c1 1)⁻¹‖ < δ := fun k => by
    have := (hp1 (xIdx n k) (fun h => by
      have hv := congrArg Fin.val h
      dsimp only [xIdx, Fin.val_zero, Fin.val_one] at hv
      omega) ⟨_, hvec1_ne 0⟩
      (hrep1 0 (hvec1_ne 0)).symm).2
    simpa [hq_w0] using this
  have hp11_bd : ‖p11‖ < 2 := by
    rcases hp11 ⟨_, hvec0_ne 1⟩ (hrep0 1 (hvec0_ne 1)).symm with ⟨h10ne, h11lt⟩
    simp only [hq_lin, mul_one] at h10ne h11lt
    have hrat : (c0 1 + c1 1) * (c0 0 + c1 0)⁻¹ = (p10 + p11) * (1 + p01)⁻¹ := by
      dsimp [p10, p11, p01]
      have h1p : 1 + c1 0 * (c0 0)⁻¹ ≠ 0 := fun h => h10ne (by
        have ht := congrArg (· * c0 0) h
        rw [zero_mul, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc00, mul_one] at ht; exact ht)
      field_simp [hc00, h10ne, h1p]
    rw [hrat] at h11lt
    have hp01_eq : p01 = (c1 0 * (c1 1)⁻¹) * p11 := by dsimp [p01, p11]; field_simp [hc11]
    have h1p01 : 1 + p01 ≠ 0 := fun h => h10ne (by
      have := congrArg (· * c0 0) h
      dsimp only [p01] at this
      rw [zero_mul, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc00, mul_one] at this; exact this)
    have hmul : ‖p10 + p11‖ ≤ (9 / 8 : ℝ) * ‖1 + p01‖ := by
      have h1 : ‖(p10 + p11) * (1 + p01)⁻¹‖ ≤ 9 / 8 := by
        have := norm_add_le ((p10 + p11) * (1 + p01)⁻¹ - 1) 1
        simp only [sub_add_cancel, norm_one] at this; linarith
      rw [norm_mul, norm_inv] at h1
      exact (mul_inv_le_iff₀ (norm_pos_iff.mpr h1p01)).mp h1
    have hlo : ‖p11‖ - ‖p10‖ ≤ ‖p10 + p11‖ := by
      have := norm_add_le (p10 + p11) (-p10)
      rw [show p10 + p11 + -p10 = p11 by ring, norm_neg] at this; linarith
    have hhi : ‖1 + p01‖ ≤ 1 + δ * ‖p11‖ :=
      (norm_add_le 1 p01).trans (by
        rw [norm_one, hp01_eq, norm_mul]
        linarith [mul_le_mul_of_nonneg_right hr01_lt.le (norm_nonneg p11)])
    nlinarith [norm_nonneg p11]
  have hp11_lo : (1 / 2 : ℝ) < ‖p11‖ := by
    rcases hp11 ⟨_, hvec0_ne 1⟩ (hrep0 1 (hvec0_ne 1)).symm with ⟨h10ne, h11lt⟩
    simp only [hq_lin, mul_one] at h10ne h11lt
    have h1p01 : 1 + p01 ≠ 0 := fun h => h10ne (by
      have := congrArg (· * c0 0) h
      dsimp only [p01] at this
      rw [zero_mul, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hc00, mul_one] at this; exact this)
    have hrat : (c0 1 + c1 1) * (c0 0 + c1 0)⁻¹ = (p10 + p11) * (1 + p01)⁻¹ := by
      dsimp [p10, p11, p01]; field_simp [hc00, h10ne, h1p01]
    rw [hrat] at h11lt
    have hp01_lt : ‖p01‖ < 2 * δ := by
      have : p01 = (c1 0 * (c1 1)⁻¹) * p11 := by dsimp [p01, p11]; field_simp [hc11]
      rw [this, norm_mul]; nlinarith [norm_nonneg (c1 0 * (c1 1)⁻¹), norm_nonneg p11]
    have h1 : (7 / 8 : ℝ) ≤ ‖(p10 + p11) * (1 + p01)⁻¹‖ := by
      have := norm_add_le (1 - (p10 + p11) * (1 + p01)⁻¹) ((p10 + p11) * (1 + p01)⁻¹)
      rw [sub_add_cancel, norm_one, norm_sub_rev] at this; linarith
    rw [norm_mul, norm_inv] at h1
    have h2 : (7 / 8 : ℝ) * ‖1 + p01‖ ≤ ‖p10 + p11‖ :=
      (le_mul_inv_iff₀ (norm_pos_iff.mpr h1p01)).mp h1
    have h3 : 1 - ‖p01‖ ≤ ‖1 + p01‖ := by
      have := norm_add_le (1 + p01) (-p01)
      simp only [add_neg_cancel_right, norm_one, norm_neg] at this; linarith
    have h4 := norm_add_le p10 p11
    linarith
  have hp01_lt : ‖p01‖ < 2 * δ := by
    have : p01 = (c1 0 * (c1 1)⁻¹) * p11 := by dsimp [p01, p11]; field_simp [hc11]
    rw [this, norm_mul]; nlinarith [norm_nonneg (c1 0 * (c1 1)⁻¹), norm_nonneg p11]
  have hqk1_lt : ∀ k : Fin n, ‖qk1 k‖ < 2 * δ := fun k => by
    have : qk1 k = (c1 (xIdx n k) * (c1 1)⁻¹) * p11 := by dsimp [qk1, p11]; field_simp [hc11]
    rw [this, norm_mul]
    have := hrk1_lt k
    nlinarith [norm_nonneg (c1 (xIdx n k) * (c1 1)⁻¹), norm_nonneg p11]
  let Δ : ℂ := p11 - p01 * p10
  have hΔ_lo : (1 / 3 : ℝ) < ‖Δ‖ := by
    have h1 := norm_add_le (p11 - p01 * p10) (p01 * p10)
    simp only [sub_add_cancel, norm_mul] at h1
    have h2 : ‖p01‖ * ‖p10‖ < 2 * δ * δ :=
      mul_lt_mul'' hp01_lt hp10_lt (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hΔ_ne : Δ ≠ 0 := norm_pos_iff.mp (by linarith)
  let a : Fin n → ℂ := fun k => (qk0 k * p11 - qk1 k * p10) * Δ⁻¹
  let b : Fin n → ℂ := fun k => (-qk0 k * p01 + qk1 k) * Δ⁻¹
  have hab_small : ∀ k : Fin n, ‖a k‖ + ‖b k‖ < (2 * (n : ℝ))⁻¹ := fun k => by
    have hΔi : ‖Δ⁻¹‖ < 3 := by
      rw [norm_inv]; rw [show (3 : ℝ) = (1 / 3 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hΔ_lo
    have hna : ‖a k‖ < 7 * δ := by
      dsimp [a]; rw [norm_mul]
      have hnum : ‖qk0 k * p11 - qk1 k * p10‖ < (7 / 3 : ℝ) * δ := by
        have ht : ‖qk0 k * p11 - qk1 k * p10‖ ≤ ‖qk0 k‖ * ‖p11‖ + ‖qk1 k‖ * ‖p10‖ :=
          by simpa only [norm_mul] using norm_sub_le (qk0 k * p11) (qk1 k * p10)
        have h1 : ‖qk0 k‖ * ‖p11‖ ≤ 2 * δ := by
          nlinarith [hqk0_lt k, norm_nonneg (qk0 k), norm_nonneg p11]
        have h2 : ‖qk1 k‖ * ‖p10‖ ≤ 2 * δ * δ := by
          nlinarith [hqk1_lt k, norm_nonneg (qk1 k), norm_nonneg p10]
        nlinarith
      nlinarith [norm_nonneg (qk0 k * p11 - qk1 k * p10), norm_nonneg Δ⁻¹]
    have hnb : ‖b k‖ < 7 * δ := by
      dsimp [b]; rw [norm_mul]
      have hnum : ‖-qk0 k * p01 + qk1 k‖ < (7 / 3 : ℝ) * δ := by
        have ht := (norm_add_le (-qk0 k * p01) (qk1 k)).trans
          (by simp only [norm_mul, norm_neg]; exact le_rfl)
        have h1 : ‖qk0 k‖ * ‖p01‖ ≤ 2 * δ * δ := by
          nlinarith [hqk0_lt k, norm_nonneg (qk0 k), norm_nonneg p01]
        have := hqk1_lt k
        nlinarith
      nlinarith [norm_nonneg (-qk0 k * p01 + qk1 k), norm_nonneg Δ⁻¹]
    have h14 : 14 * δ < (2 * (n : ℝ))⁻¹ := by
      dsimp [δ]
      rw [show (14 : ℝ) * (32 * (n : ℝ))⁻¹ = (7 / 16 : ℝ) * (n : ℝ)⁻¹ by rw [mul_inv]; ring,
        show (2 * (n : ℝ))⁻¹ = (1 / 2 : ℝ) * (n : ℝ)⁻¹ by rw [mul_inv]; ring]
      exact mul_lt_mul_of_pos_right (by norm_num) (inv_pos.mpr hnpos)
    linarith
  have hlin_in_Y : ∀ s t : ℂ,
      eval (fun j : Fin (n + 2) =>
        if j = 0 then s + p01 * t
        else if j = 1 then p10 * s + p11 * t
        else c0 j * (c0 0)⁻¹ * s + c1 j * (c0 0)⁻¹ * t) (polyFn n) = 0 := by
    intro s t
    by_cases hs : s = 0
    · subst hs
      by_cases ht : t = 0
      · subst ht
        have hz : (fun j : Fin (n + 2) =>
            if j = 0 then (0 : ℂ) + p01 * 0
            else if j = 1 then p10 * 0 + p11 * 0
            else c0 j * (c0 0)⁻¹ * 0 + c1 j * (c0 0)⁻¹ * 0) = (0 : ℂ) • 0 := by ext j; simp
        rw [hz, isHomogeneous_eval_smul (polyFn_isHomogeneous hn), zero_pow (by omega), zero_mul]
      · have hsm : (fun j : Fin (n + 2) =>
            if j = 0 then (0 : ℂ) + p01 * t
            else if j = 1 then p10 * 0 + p11 * t
            else c0 j * (c0 0)⁻¹ * 0 + c1 j * (c0 0)⁻¹ * t) =
            (t * (c0 0)⁻¹) • (fun j => ∑ l ∈ Finset.range (d + 1),
              (q j).coeff l * (0 : ℂ) ^ (d - l)) := by
          ext j; simp only [hq_w0, Pi.smul_apply, smul_eq_mul, zero_add, mul_zero]
          by_cases hj0 : j = 0
          · subst hj0; dsimp [p01]; ring
          · by_cases hj1 : j = 1
            · subst hj1; simp [hj0, p11]; ring
            · simp [hj0, hj1]; ring
        rw [hsm, isHomogeneous_eval_smul (polyFn_isHomogeneous hn)]
        have hY : (fseq α (c1Map 0)).1 ∈ yVar n := (fseq α (c1Map 0)).2
        rw [hY (polyFn n) (mem_singleton _) ⟨_, hvec1_ne 0⟩ (hrep1 0 (hvec1_ne 0)).symm, mul_zero]
    · let z : ℂ := s⁻¹ * t
      have hsm : (fun j : Fin (n + 2) =>
          if j = 0 then s + p01 * t
          else if j = 1 then p10 * s + p11 * t
          else c0 j * (c0 0)⁻¹ * s + c1 j * (c0 0)⁻¹ * t) =
          (s * (c0 0)⁻¹) • (fun j => (q j).eval z) := by
        ext j
        simp only [hq_lin, Pi.smul_apply, smul_eq_mul]
        have hsz : s * z = t := mul_inv_cancel_left₀ hs t
        by_cases hj0 : j = 0
        · subst hj0; dsimp [p01]
          calc s + c1 0 * (c0 0)⁻¹ * t
              = c0 0 * (c0 0)⁻¹ * s + c1 0 * (c0 0)⁻¹ * (s * z) := by
                rw [mul_inv_cancel₀ hc00, one_mul, hsz]
            _ = s * (c0 0)⁻¹ * (c0 0 + c1 0 * z) := by ring
        · by_cases hj1 : j = 1
          · subst hj1; simp only [hj0, ↓reduceIte, p10, p11]
            rw [← hsz]; ring
          · simp only [hj0, hj1, ↓reduceIte]
            rw [← hsz]; ring
      rw [hsm, isHomogeneous_eval_smul (polyFn_isHomogeneous hn)]
      have hY : (fseq α (c0Map z)).1 ∈ yVar n := (fseq α (c0Map z)).2
      rw [hY (polyFn n) (mem_singleton _) ⟨_, hvec0_ne z⟩ (hrep0 z (hvec0_ne z)).symm, mul_zero]
  have hab_zero : ∀ k : Fin n, a k = 0 ∧ b k = 0 := by
    refine rigid_line_in_yVar hn a b hab_small fun u v => ?_
    let s : ℂ := (p11 * u - p01 * v) * Δ⁻¹
    let t : ℂ := (-p10 * u + v) * Δ⁻¹
    have hev := hlin_in_Y s t
    rw [polyFn_eval] at hev
    have hs0 : s + p01 * t = u := by dsimp only [s, t]; field_simp [hΔ_ne]; dsimp only [Δ]; ring
    have hs1 : p10 * s + p11 * t = v := by
      dsimp only [s, t]; field_simp [hΔ_ne]; dsimp only [Δ]; ring
    have hsk : ∀ k : Fin n, qk0 k * s + qk1 k * t = a k * u + b k * v := fun k => by
      dsimp [s, t, a, b]; field_simp [hΔ_ne]; ring
    simpa [hs0, hs1, hsk, qk0, qk1,
      show ∀ k : Fin n, xIdx n k ≠ 0 from fun k h => by
        have hv : k.1 + 2 = 0 := congrArg Fin.val h
        omega,
      show ∀ k : Fin n, xIdx n k ≠ 1 from fun k h => by
        have hv : k.1 + 2 = 1 := congrArg Fin.val h
        omega] using hev

  have hp11_ne : p11 ≠ 0 := norm_pos_iff.mp (by linarith)
  let zstar : ℂ := -p10 * p11⁻¹
  have hhit : (fseq α (c0Map zstar)).1 = z0Pt n := by
    rw [hrep0 zstar (hvec0_ne zstar)]
    refine (mkProj_eq_iff _ (z0Vec n)).mpr ⟨c0 0 * (1 + p01 * zstar), ?_, funext fun j => ?_⟩
    · refine mul_ne_zero hc00 ?_
      have heq : 1 + p01 * zstar = Δ * p11⁻¹ := by dsimp [zstar, Δ]; field_simp [hp11_ne]; ring
      rw [heq]; exact mul_ne_zero hΔ_ne (inv_ne_zero hp11_ne)
    · simp only [hq_lin, Pi.smul_apply, smul_eq_mul, z0Vec]
      by_cases hj0 : j = 0
      · subst hj0; simp only [Pi.single_eq_same, mul_one, p01]
        field_simp [hc00]
      · simp only [Pi.single_eq_of_ne hj0, mul_zero]
        by_cases hj1 : j = 1
        · subst hj1
          have h1 : c0 1 + c1 1 * zstar = c0 0 * (p10 + p11 * zstar) := by
            dsimp only [p10, p11]; field_simp [hc00]
          rw [h1]; dsimp only [zstar]
          have h2 : p10 + p11 * (-p10 * p11⁻¹) = 0 := by field_simp [hp11_ne]; ring
          rw [h2, mul_zero]
        · have hj2 : 2 ≤ j.1 := by
            have a0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            have a1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
            omega
          let k : Fin n := ⟨j.1 - 2, by omega⟩
          have hjk : j = xIdx n k := Fin.ext (by dsimp [xIdx, k]; omega)
          rw [hjk]
          have haka : qk0 k * p11 - qk1 k * p10 = 0 :=
            (mul_eq_zero.mp (hab_zero k).1).resolve_right (inv_ne_zero hΔ_ne)
          calc c0 (xIdx n k) + c1 (xIdx n k) * zstar
              = c0 0 * (qk0 k + qk1 k * (-p10 * p11⁻¹)) := by
                dsimp [qk0, qk1, zstar]
                field_simp [hc00]
            _ = c0 0 * ((qk0 k * p11 - qk1 k * p10) * p11⁻¹) := by field_simp [hp11_ne]; ring
            _ = 0 := by rw [haka, zero_mul, mul_zero]
  have hmem_W : (c0Map zstar).1 ∈ morphPreimage (fseq α) (singLocus Y n) :=
    ⟨trivial, trivial, by rw [singLocus_yVar hn, mem_singleton_iff]; exact hhit⟩
  have hWne : (morphPreimage (fseq α) (singLocus Y n)).Nonempty := ⟨_, hmem_W⟩
  rcases hnavoid α with hempty | ⟨_, hcod⟩
  · exact hWne.ne_empty hempty
  · exact p1_no_codim_two hWne hcod

end MO429848Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429848.main) :=
  MO429848Proof.disproof_main
