import OMAStatements.S_mo_324516

namespace OMA.P_mo_324516

open OMA.S_mo_324516

/-!
Proof of Question 1 of MO 324516:
`mapA k α β n : SubdivAlg k α β n →ₐ[k] (LRing k n)` is injective for every commutative ring `k`,
every `α β : k`, and every `n : ℕ`.
-/

/-- A monomial `m : Pair n →₀ ℕ` is forkless if for every `i < j < l`, at least one of
`x_{i,j}` or `x_{i,l}` does not appear in `m`. -/
def IsForkless (n : ℕ) (m : Pair n →₀ ℕ) : Prop :=
  ∀ (i j l : Fin n) (hij : i < j) (hjl : j < l),
    m ⟨(i, j), hij⟩ = 0 ∨ m ⟨(i, l), lt_trans hij hjl⟩ = 0

/-- Weight function on monomials: `∑ p, m p * (n + 1 - p.1.1.val)`. -/
def monWeight (n : ℕ) (m : Pair n →₀ ℕ) : ℕ :=
  m.sum fun p e => e * (n + 1 - p.1.1.val)

lemma monWeight_add (n : ℕ) (m₁ m₂ : Pair n →₀ ℕ) :
    monWeight n (m₁ + m₂) = monWeight n m₁ + monWeight n m₂ := by
  classical
  simp only [monWeight]
  rw [Finsupp.sum_add_index'] <;> intro <;> simp [add_mul]

lemma monWeight_single (n : ℕ) (p : Pair n) (e : ℕ) :
    monWeight n (Finsupp.single p e) = e * (n + 1 - p.1.1.val) := by
  classical
  simp [monWeight]

lemma subdiv_rewrite (k : Type*) [CommRing k] (α β : k) (n : ℕ)
    (i j l : Fin n) (hij : i < j) (hjl : j < l) :
    xVar k n i j hij * xVar k n i l (lt_trans hij hjl) -
      (xVar k n i j hij * xVar k n j l hjl - xVar k n i l (lt_trans hij hjl) * xVar k n j l hjl -
        MvPolynomial.C β * xVar k n i l (lt_trans hij hjl) - MvPolynomial.C α) ∈
      subdivIdeal k α β n := by
  have hmem : subdivRel k α β n i j l hij hjl ∈ subdivIdeal k α β n :=
    Ideal.subset_span ⟨i, j, l, hij, hjl, rfl⟩
  have hneg := (subdivIdeal k α β n).neg_mem hmem
  convert hneg using 1
  simp only [subdivRel]
  ring

lemma monomial_reduce_forkless (k : Type*) [CommRing k] (α β : k) (n : ℕ) :
    ∀ (w : ℕ) (m : Pair n →₀ ℕ), monWeight n m ≤ w →
      ∃ g : XRing k n, (∀ m' ∈ g.support, IsForkless n m') ∧
        MvPolynomial.monomial m (1 : k) - g ∈ subdivIdeal k α β n := by
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro m hm
    by_cases hf : IsForkless n m
    · refine ⟨MvPolynomial.monomial m 1, ?_, ?_⟩
      · intro m' hm'
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
        subst this
        exact hf
      · simp
    · simp only [IsForkless, not_forall, not_or] at hf
      rcases hf with ⟨i, j, l, hij, hjl, hmij, hmil⟩
      let p_ij : Pair n := ⟨(i, j), hij⟩
      let p_il : Pair n := ⟨(i, l), lt_trans hij hjl⟩
      let p_jl : Pair n := ⟨(j, l), hjl⟩
      have hij_pos : 1 ≤ m p_ij := Nat.pos_of_ne_zero hmij
      have hil_pos : 1 ≤ m p_il := Nat.pos_of_ne_zero hmil
      have hp_ne : p_ij ≠ p_il := by
        intro h
        have : j = l := congrArg (fun p : Pair n => p.1.2) h
        exact ne_of_lt hjl this
      let m₀ : Pair n →₀ ℕ := m - (Finsupp.single p_ij 1 + Finsupp.single p_il 1)
      have hm_eq : m = Finsupp.single p_ij 1 + Finsupp.single p_il 1 + m₀ := by
        ext p
        simp only [m₀, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases h1 : p_ij = p
        · subst h1
          have hne' : p_il ≠ p_ij := hp_ne.symm
          simp only [↓reduceIte, hne', add_zero]
          omega
        · by_cases h2 : p_il = p
          · subst h2
            simp only [h1, ↓reduceIte, zero_add]
            omega
          · simp [h1, h2]
      have hX_mul : MvPolynomial.monomial m (1 : k) =
          xVar k n i j hij * xVar k n i l (lt_trans hij hjl) * MvPolynomial.monomial m₀ 1 := by
        conv_lhs => rw [hm_eq]
        dsimp only [p_ij, p_il]
        simp only [xVar, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      let m₁ := Finsupp.single p_ij 1 + Finsupp.single p_jl 1 + m₀
      let m₂ := Finsupp.single p_il 1 + Finsupp.single p_jl 1 + m₀
      let m₃ := Finsupp.single p_il 1 + m₀
      let m₄ := m₀
      have hX1 : xVar k n i j hij * xVar k n j l hjl * MvPolynomial.monomial m₀ 1 =
          MvPolynomial.monomial m₁ (1 : k) := by
        dsimp only [m₁, p_ij, p_jl]
        simp [xVar, MvPolynomial.X, MvPolynomial.monomial_mul]
      have hX2 : xVar k n i l (lt_trans hij hjl) * xVar k n j l hjl * MvPolynomial.monomial m₀ 1 =
          MvPolynomial.monomial m₂ (1 : k) := by
        dsimp only [m₂, p_il, p_jl]
        simp [xVar, MvPolynomial.X, MvPolynomial.monomial_mul]
      have hX3 : xVar k n i l (lt_trans hij hjl) * MvPolynomial.monomial m₀ 1 =
          MvPolynomial.monomial m₃ (1 : k) := by
        dsimp only [m₃, p_il]
        simp [xVar, MvPolynomial.X, MvPolynomial.monomial_mul]
      have hw_m : monWeight n m = (n + 1 - i.val) + (n + 1 - i.val) + monWeight n m₀ := by
        conv_lhs => rw [hm_eq]
        simp only [monWeight_add, monWeight_single, one_mul]
        rfl
      have hw_dec : n + 1 - j.val < n + 1 - i.val := by
        have : i.val < j.val := hij
        have : j.val < n := j.isLt
        omega
      have hw_pos : 0 < n + 1 - i.val := by
        have : i.val < n := i.isLt
        omega
      have hw1 : monWeight n m₁ < w := by
        have : monWeight n m₁ = (n + 1 - i.val) + (n + 1 - j.val) + monWeight n m₀ := by
          simp only [m₁, monWeight_add, monWeight_single, one_mul]; rfl
        omega
      have hw2 : monWeight n m₂ < w := by
        have : monWeight n m₂ = (n + 1 - i.val) + (n + 1 - j.val) + monWeight n m₀ := by
          simp only [m₂, monWeight_add, monWeight_single, one_mul]; rfl
        omega
      have hw3 : monWeight n m₃ < w := by
        have : monWeight n m₃ = (n + 1 - i.val) + monWeight n m₀ := by
          simp only [m₃, monWeight_add, monWeight_single, one_mul]; rfl
        omega
      have hw4 : monWeight n m₄ < w := by
        simp only [m₄]
        omega
      obtain ⟨g₁, hg₁f, hg₁d⟩ := ih (monWeight n m₁) hw1 m₁ le_rfl
      obtain ⟨g₂, hg₂f, hg₂d⟩ := ih (monWeight n m₂) hw2 m₂ le_rfl
      obtain ⟨g₃, hg₃f, hg₃d⟩ := ih (monWeight n m₃) hw3 m₃ le_rfl
      obtain ⟨g₄, hg₄f, hg₄d⟩ := ih (monWeight n m₄) hw4 m₄ le_rfl
      refine ⟨g₁ - g₂ - MvPolynomial.C β * g₃ - MvPolynomial.C α * g₄, ?_, ?_⟩
      · intro m' hm'
        by_contra hnf
        have h1 : MvPolynomial.coeff m' g₁ = 0 :=
          MvPolynomial.notMem_support_iff.mp (fun h => hnf (hg₁f m' h))
        have h2 : MvPolynomial.coeff m' g₂ = 0 :=
          MvPolynomial.notMem_support_iff.mp (fun h => hnf (hg₂f m' h))
        have h3 : MvPolynomial.coeff m' g₃ = 0 :=
          MvPolynomial.notMem_support_iff.mp (fun h => hnf (hg₃f m' h))
        have h4 : MvPolynomial.coeff m' g₄ = 0 :=
          MvPolynomial.notMem_support_iff.mp (fun h => hnf (hg₄f m' h))
        apply MvPolynomial.mem_support_iff.mp hm'
        simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, h1, h2, h3, h4]
      · have hrw := (subdivIdeal k α β n).mul_mem_right (MvPolynomial.monomial m₀ (1 : k))
          (subdiv_rewrite k α β n i j l hij hjl)
        have hrw' : MvPolynomial.monomial m (1 : k) -
            (MvPolynomial.monomial m₁ (1 : k) - MvPolynomial.monomial m₂ (1 : k) -
              MvPolynomial.C β * MvPolynomial.monomial m₃ (1 : k) -
              MvPolynomial.C α * MvPolynomial.monomial m₄ (1 : k)) ∈ subdivIdeal k α β n := by
          convert hrw using 1
          rw [hX_mul, ← hX1, ← hX2, ← hX3]
          simp only [m₄]
          ring
        have hcomb : (MvPolynomial.monomial m₁ (1 : k) - g₁) -
            (MvPolynomial.monomial m₂ (1 : k) - g₂) -
            MvPolynomial.C β * (MvPolynomial.monomial m₃ (1 : k) - g₃) -
            MvPolynomial.C α * (MvPolynomial.monomial m₄ (1 : k) - g₄) ∈
            subdivIdeal k α β n := by
          refine (subdivIdeal k α β n).sub_mem ((subdivIdeal k α β n).sub_mem
            ((subdivIdeal k α β n).sub_mem hg₁d hg₂d)
            ((subdivIdeal k α β n).mul_mem_left _ hg₃d))
            ((subdivIdeal k α β n).mul_mem_left _ hg₄d)
        have hsum := (subdivIdeal k α β n).add_mem hrw' hcomb
        convert hsum using 1
        ring

lemma exists_forkless_equiv (k : Type*) [CommRing k] (α β : k) (n : ℕ) (f : XRing k n) :
    ∃ g : XRing k n, (∀ m ∈ g.support, IsForkless n m) ∧ f - g ∈ subdivIdeal k α β n := by
  classical
  have hchoice : ∀ m : Pair n →₀ ℕ, ∃ g : XRing k n,
      (∀ m' ∈ g.support, IsForkless n m') ∧
      MvPolynomial.monomial m (1 : k) - g ∈ subdivIdeal k α β n :=
    fun m => monomial_reduce_forkless k α β n (monWeight n m) m le_rfl
  choose G hGf hGd using hchoice
  refine ⟨∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * G m, ?_, ?_⟩
  · intro m' hm'
    by_contra hnf
    apply MvPolynomial.mem_support_iff.mp hm'
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero ?_
    intro m _
    rw [MvPolynomial.coeff_C_mul]
    have hm0 : MvPolynomial.coeff m' (G m) = 0 :=
      MvPolynomial.notMem_support_iff.mp (fun h => hnf (hGf m m' h))
    simp [hm0]
  · have hsum_f : f = ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m 1 := by
      conv_lhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have hdiff_eq : f - ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * G m =
        ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * (MvPolynomial.monomial m 1 - G m) := by
      nth_rw 1 [hsum_f]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_sub]
    rw [hdiff_eq]
    refine (subdivIdeal k α β n).sum_mem ?_
    intro m _
    exact (subdivIdeal k α β n).mul_mem_left _ (hGd m)

/-! Regularity helpers for monic polynomials and localizations. -/

lemma monic_mul_eq_zero {R : Type*} [CommRing R] {q : Polynomial R} (hq : q.Monic)
    {p : Polynomial R} (hp : q * p = 0) : p = 0 := by
  by_contra hp0
  have hne : q.leadingCoeff * p.leadingCoeff ≠ 0 := by
    rw [hq.leadingCoeff, one_mul]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hlc : (q * p).leadingCoeff = q.leadingCoeff * p.leadingCoeff :=
    Polynomial.leadingCoeff_mul' hne
  rw [hp, Polynomial.leadingCoeff_zero] at hlc
  exact hne hlc.symm

lemma submonoid_monic_mul_eq_zero {R : Type*} [CommRing R] {S : Submonoid (Polynomial R)}
    (hS : ∀ d ∈ S, d.Monic) {u : Polynomial R} (hu : u ∈ S) {p : Polynomial R}
    (hup : u * p = 0) : p = 0 :=
  monic_mul_eq_zero (hS u hu) hup

lemma localization_regular_of_regular {R : Type*} [CommRing R] (S : Submonoid R)
    {q : R} (hq : ∀ r : R, q * r = 0 → r = 0) {x : Localization S}
    (hx : algebraMap R (Localization S) q * x = 0) : x = 0 := by
  induction x using Localization.induction_on with
  | H data =>
    rcases data with ⟨r, s⟩
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul,
      ← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hx
    rcases hx with ⟨t, ht⟩
    simp only [OneMemClass.coe_one, mul_zero] at ht
    have htr : (t : R) * r = 0 := hq ((t : R) * r) (by simpa [mul_assoc, mul_left_comm] using ht)
    rw [← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨t, ?_⟩
    simp [htr]

lemma quad_regular_in_PRing (k : Type*) [CommRing k] (α β : k) (n : ℕ) (j : Fin n) :
    ∀ r : PRing k n,
      (sVar k n j ^ 2 + MvPolynomial.C β * sVar k n j + MvPolynomial.C α) * r = 0 → r = 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    intro r hr
    by_cases hnt : Nontrivial k
    · let e : PRing k (m + 1) ≃ₐ[k] Polynomial (PRing k m) :=
        (MvPolynomial.renameEquiv k (Equiv.swap 0 j)).trans (MvPolynomial.finSuccEquiv k m)
      have hq_img : e (sVar k (m + 1) j ^ 2 + MvPolynomial.C β * sVar k (m + 1) j + MvPolynomial.C α) =
          Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C β) * Polynomial.X +
            Polynomial.C (MvPolynomial.C α) := by
        have hC : ∀ c : k, e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          intro c
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
            IsScalarTower.algebraMap_apply k (PRing k m) (Polynomial (PRing k m)),
            Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
        simp only [e, map_add, map_pow, map_mul]
        rw [hC β, hC α]
        simp only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, sVar, MvPolynomial.rename_X,
          Equiv.swap_apply_right, MvPolynomial.finSuccEquiv_X_zero]
      have hmon : (Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C β) * Polynomial.X +
          Polynomial.C (MvPolynomial.C α) : Polynomial (PRing k m)).Monic := by
        have hdeg : (Polynomial.C (MvPolynomial.C β) * Polynomial.X +
            Polynomial.C (MvPolynomial.C α) : Polynomial (PRing k m)).degree <
            (Polynomial.X ^ 2 : Polynomial (PRing k m)).degree := by
          have h1 : (Polynomial.C (MvPolynomial.C β) * Polynomial.X +
              Polynomial.C (MvPolynomial.C α) : Polynomial (PRing k m)).natDegree ≤ 1 := by
            compute_degree!
          calc (Polynomial.C (MvPolynomial.C β) * Polynomial.X +
                Polynomial.C (MvPolynomial.C α) : Polynomial (PRing k m)).degree
              ≤ 1 := Polynomial.degree_le_of_natDegree_le h1
            _ < 2 := by norm_num
            _ = (Polynomial.X ^ 2 : Polynomial (PRing k m)).degree := by
                rw [Polynomial.degree_X_pow]; norm_num
        rw [add_assoc, Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' hdeg]
        exact Polynomial.monic_X_pow 2
      have her : e (sVar k (m + 1) j ^ 2 + MvPolynomial.C β * sVar k (m + 1) j + MvPolynomial.C α) *
          e r = 0 := by
        rw [← map_mul, hr, map_zero]
      rw [hq_img] at her
      exact e.injective (by rw [monic_mul_eq_zero hmon her, map_zero])
    · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim r 0

/-! Decomposition of `Pair (n + 1)` into `0`-pairs and `Fin.succ`-pairs. -/

def liftPair (n : ℕ) (p : Pair n) : Pair (n + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩

lemma liftPair_inj (n : ℕ) : Function.Injective (liftPair n) := by
  rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
  simp only [liftPair, Subtype.mk.injEq, Prod.mk.injEq, Fin.succ_inj] at heq
  rcases heq with ⟨rfl, rfl⟩
  rfl

noncomputable def embedSucc (k : Type*) [CommRing k] (n : ℕ) : XRing k n →ₐ[k] XRing k (n + 1) :=
  MvPolynomial.rename (liftPair n)

noncomputable def restrictSucc (n : ℕ) (m : Pair (n + 1) →₀ ℕ) : Pair n →₀ ℕ :=
  m.comapDomain (liftPair n) (fun _ _ _ _ h => liftPair_inj n h)

lemma isForkless_restrictSucc {n : ℕ} {m : Pair (n + 1) →₀ ℕ} (hm : IsForkless (n + 1) m) :
    IsForkless n (restrictSucc n m) := by
  intro i j l hij hjl
  exact hm i.succ j.succ l.succ (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjl)

lemma forkless_unique_zero_idx {n : ℕ} {m : Pair (n + 1) →₀ ℕ} (hm : IsForkless (n + 1) m)
    {j₁ j₂ : Fin n} (hj₁ : m ⟨(0, j₁.succ), Fin.succ_pos j₁⟩ ≠ 0)
    (hj₂ : m ⟨(0, j₂.succ), Fin.succ_pos j₂⟩ ≠ 0) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hm 0 j₁.succ j₂.succ (Fin.succ_pos j₁) (Fin.succ_lt_succ_iff.mpr hlt) with h | h
    · exact hj₁ h
    · exact hj₂ h
  · rcases hm 0 j₂.succ j₁.succ (Fin.succ_pos j₂) (Fin.succ_lt_succ_iff.mpr hgt) with h | h
    · exact hj₂ h
    · exact hj₁ h

lemma mapDomain_liftPair_eq_of_zero {n : ℕ} {m : Pair (n + 1) →₀ ℕ}
    (h0 : ∀ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩ = 0) :
    (restrictSucc n m).mapDomain (liftPair n) = m := by
  ext ⟨⟨i, j⟩, hij⟩
  induction i using Fin.cases with
  | zero =>
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hij)
    rw [h0 j']
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨p, hp⟩
    have := congrArg (fun q : Pair (n + 1) => q.1.1) hp
    exact Fin.succ_ne_zero _ this
  | succ i' =>
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
    have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
    change ((restrictSucc n m).mapDomain (liftPair n)) (liftPair n ⟨(i', j'), hij'⟩) = _
    rw [Finsupp.mapDomain_apply (liftPair_inj n)]
    rfl

lemma mapDomain_liftPair_add_single {n : ℕ} {m : Pair (n + 1) →₀ ℕ} (hm : IsForkless (n + 1) m)
    {j : Fin n} (hj : m ⟨(0, j.succ), Fin.succ_pos j⟩ ≠ 0) :
    Finsupp.single ⟨(0, j.succ), Fin.succ_pos j⟩ (m ⟨(0, j.succ), Fin.succ_pos j⟩) +
      (restrictSucc n m).mapDomain (liftPair n) = m := by
  ext ⟨⟨i, l⟩, hil⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  induction i using Fin.cases with
  | zero =>
    obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hil)
    have hnotin : ⟨(0, l'.succ), hil⟩ ∉ Set.range (liftPair n) := by
      rintro ⟨p, hp⟩
      exact Fin.succ_ne_zero _ (congrArg (fun q : Pair (n + 1) => q.1.1) hp)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin, add_zero]
    by_cases hjl : j = l'
    · subst hjl; simp
    · have hzero : m ⟨(0, l'.succ), hil⟩ = 0 := by
        by_contra hnz
        exact hjl (forkless_unique_zero_idx hm hj hnz)
      have hne : (⟨(0, j.succ), Fin.succ_pos j⟩ : Pair (n + 1)) ≠ ⟨(0, l'.succ), hil⟩ := by
        intro h
        exact hjl (Fin.succ_inj.mp (congrArg (fun q : Pair (n + 1) => q.1.2) h))
      simp [hne, hzero]
  | succ i' =>
    obtain ⟨l', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hil))
    have hil' : i' < l' := Fin.succ_lt_succ_iff.mp hil
    have hne : (⟨(0, j.succ), Fin.succ_pos j⟩ : Pair (n + 1)) ≠ ⟨(i'.succ, l'.succ), hil⟩ := by
      intro h
      exact (Fin.succ_ne_zero i').symm (congrArg (fun q : Pair (n + 1) => q.1.1) h)
    simp only [hne, ↓reduceIte, zero_add]
    change ((restrictSucc n m).mapDomain (liftPair n)) (liftPair n ⟨(i', l'), hil'⟩) = _
    rw [Finsupp.mapDomain_apply (liftPair_inj n)]
    rfl

/-! Helper definitions for the `n + 1` localization map. -/

private noncomputable def sL (k : Type*) [CommRing k] (n : ℕ) (j : Fin n) : (LRing k n) :=
  algebraMap (PRing k n) (LRing k n) (sVar k n j)

private noncomputable def SZero (k : Type*) [CommRing k] (n : ℕ) :
    @Submonoid (Polynomial (LRing k n)) CommMonoid.toMonoid.toMulOneClass :=
  @Submonoid.closure (Polynomial (LRing k n)) CommMonoid.toMonoid.toMulOneClass
    { d | ∃ j : Fin n, d = Polynomial.X - Polynomial.C (sL k n j) }

private abbrev LocSZero (k : Type*) [CommRing k] (n : ℕ) :=
  Localization (SZero k n)

private noncomputable def toLocSZero (k : Type*) [CommRing k] (n : ℕ) :
    Polynomial (LRing k n) →ₐ[k] LocSZero k n :=
  IsScalarTower.toAlgHom k (Polynomial (LRing k n)) (LocSZero k n)

private noncomputable def evZero (k : Type*) [CommRing k] (n : ℕ) :
    PRing k (n + 1) →ₐ[k] Polynomial (LRing k n) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X (fun j => Polynomial.C (sL k n j)))

private noncomputable def evZeroLoc (k : Type*) [CommRing k] (n : ℕ) :
    PRing k (n + 1) →ₐ[k] LocSZero k n :=
  (toLocSZero k n).comp (evZero k n)

/-! Main inductive linear independence lemma for forkless polynomials. -/

private lemma cm_mul4 {α : Type*} [CommMonoid α] (a b c d : α) :
    (a * b) * (c * d) = (a * c) * b * d := by
  ac_rfl

private lemma cm_mul5 {α : Type*} [CommMonoid α] (a b c d e : α) :
    (a * b) * ((c * d) * e) = (a * c) * b * d * e := by
  ac_rfl

private lemma cm_swap_left {α : Type*} [CommMonoid α] (a b c : α) :
    a * (b * c) = b * a * c := by
  ac_rfl

private lemma poly_swap3 {α : Type*} [CommMonoid α] (a b c d : α) :
    (a * b) * c * d = c * a * b * d := by
  ac_rfl

private lemma poly_swap4 {α : Type*} [CommMonoid α] (a b c d e : α) :
    (a * b) * c * d * e = c * a * b * d * e := by
  ac_rfl

private lemma toLocSZero_eq_zero_iff (k : Type*) [CommRing k] (n : ℕ)
    (hS₀_monic : ∀ d ∈ SZero k n, d.Monic) (p : Polynomial (LRing k n)) :
    toLocSZero k n p = 0 → p = 0 := by
  intro hp
  have h_eq : ∀ q : Polynomial (LRing k n), toLocSZero k n q = Localization.mk q (1 : SZero k n) :=
    fun q => (Localization.mk_one_eq_algebraMap q).symm
  rw [h_eq p, ← map_zero (toLocSZero k n), h_eq 0,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hp
  rcases hp with ⟨u, hu⟩
  simp only [OneMemClass.coe_one, mul_zero] at hu
  exact submonoid_monic_mul_eq_zero hS₀_monic u.2 (by simpa using hu)

set_option maxHeartbeats 1200000 in
lemma forkless_mapAPre_eq_zero :
    ∀ (n : ℕ) (k : Type*) [CommRing k] (α β : k) (g : XRing k n),
      (∀ m ∈ g.support, IsForkless n m) → mapAPre k α β n g = 0 → g = 0 := by
  intro n
  induction n with
  | zero =>
    intro k _ α β g _ hmap
    have hC : g = MvPolynomial.C (g.coeff 0) := by
      ext m
      have hm0 : m = 0 := by
        ext p
        exact Fin.elim0 p.1.1
      subst hm0
      simp
    rw [hC] at hmap ⊢
    simp only [mapAPre, MvPolynomial.aeval_C] at hmap
    rw [IsScalarTower.algebraMap_apply k (PRing k 0) (LRing k 0),
      MvPolynomial.algebraMap_eq, ← Localization.mk_one_eq_algebraMap,
      ← Localization.mk_zero (1 : diffSubmonoid k 0), Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hmap
    rcases hmap with ⟨u, hu⟩
    have hbot : diffSubmonoid k 0 = ⊥ := by
      rw [diffSubmonoid, eq_bot_iff, Submonoid.closure_le]
      rintro d ⟨i, _⟩
      exact Fin.elim0 i
    have hu1 : (u : PRing k 0) = 1 := by
      have hu_mem : (u : PRing k 0) ∈ (⊥ : Submonoid (PRing k 0)) := hbot ▸ u.2
      exact Submonoid.mem_bot.mp hu_mem
    simp only [OneMemClass.coe_one, one_mul, mul_zero, hu1] at hu
    have hc0 : g.coeff 0 = 0 := by
      have h0 := congrArg (MvPolynomial.coeff 0) hu
      simpa using h0
    rw [hc0, map_zero]
  | succ n ih =>
    intro k _ α β g hgf hmap
    classical
    -- Decomposition of `g` by the `0`-pairs
    let E : ℕ := (g.support.sup fun m => ∑ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩) + 1
    let S_zero : Finset (Pair (n + 1) →₀ ℕ) :=
      g.support.filter fun m => ∀ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩ = 0
    let S_je (j : Fin n) (e : ℕ) : Finset (Pair (n + 1) →₀ ℕ) :=
      g.support.filter fun m => m ⟨(0, j.succ), Fin.succ_pos j⟩ = e
    let g₀ : XRing k n :=
      ∑ m ∈ S_zero, MvPolynomial.C (g.coeff m) * MvPolynomial.monomial (restrictSucc n m) 1
    let gJE (j : Fin n) (e : ℕ) : XRing k n :=
      ∑ m ∈ S_je j e, MvPolynomial.C (g.coeff m) * MvPolynomial.monomial (restrictSucc n m) 1
    have hg₀_fork : ∀ m' ∈ g₀.support, IsForkless n m' := by
      intro m' hm'
      by_contra hnf
      apply MvPolynomial.mem_support_iff.mp hm'
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq
        exact absurd (isForkless_restrictSucc (hgf m (Finset.filter_subset _ _ hm))) hnf
      · simp
    have hgJE_fork : ∀ j e, ∀ m' ∈ (gJE j e).support, IsForkless n m' := by
      intro j e m' hm'
      by_contra hnf
      apply MvPolynomial.mem_support_iff.mp hm'
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq
        exact absurd (isForkless_restrictSucc (hgf m (Finset.filter_subset _ _ hm))) hnf
      · simp
    have hg_decomp : g = embedSucc k n g₀ +
        ∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
          (xVar k (n + 1) 0 j.succ (Fin.succ_pos j)) ^ e * embedSucc k n (gJE j e) := by
      have hterm₀ : embedSucc k n g₀ = ∑ m ∈ S_zero, MvPolynomial.monomial m (g.coeff m) := by
        simp only [g₀, embedSucc, map_sum, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_monomial]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h0 : ∀ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩ = 0 := (Finset.mem_filter.mp hm).2
        rw [mapDomain_liftPair_eq_of_zero h0, MvPolynomial.C_mul_monomial, mul_one]
      have htermJE : ∀ j : Fin n, ∀ e ∈ Finset.Icc 1 E,
          (xVar k (n + 1) 0 j.succ (Fin.succ_pos j)) ^ e * embedSucc k n (gJE j e) =
            ∑ m ∈ S_je j e, MvPolynomial.monomial m (g.coeff m) := by
        intro j e he
        have he_pos : 0 < e := (Finset.mem_Icc.mp he).1
        simp only [gJE, embedSucc, map_sum, map_mul, MvPolynomial.rename_C,
          MvPolynomial.rename_monomial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmem := Finset.mem_filter.mp hm
        have hmj : m ⟨(0, j.succ), Fin.succ_pos j⟩ = e := hmem.2
        have hfork : IsForkless (n + 1) m := hgf m hmem.1
        have hmj_nz : m ⟨(0, j.succ), Fin.succ_pos j⟩ ≠ 0 := by omega
        rw [MvPolynomial.C_mul_monomial, mul_one]
        have hpow : (xVar k (n + 1) 0 j.succ (Fin.succ_pos j)) ^ e =
            MvPolynomial.monomial (Finsupp.single ⟨(0, j.succ), Fin.succ_pos j⟩ e) (1 : k) := by
          simp [xVar, MvPolynomial.X_pow_eq_monomial]
        rw [hpow, MvPolynomial.monomial_mul, one_mul, ← hmj, mapDomain_liftPair_add_single hfork hmj_nz]
      rw [hterm₀]
      conv_rhs =>
        arg 2
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => htermJE j e he
      have hdisj_zero : ∀ j : Fin n, ∀ e ∈ Finset.Icc 1 E, Disjoint S_zero (S_je j e) := by
        intro j e he
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := (Finset.mem_filter.mp hm1).2 j
        have h2 := (Finset.mem_filter.mp hm2).2
        have he1 := (Finset.mem_Icc.mp he).1
        omega
      have hdisj_je : ∀ (p₁ p₂ : Σ _ : Fin n, ℕ), p₁ ≠ p₂ → p₁.2 ≥ 1 → p₂.2 ≥ 1 →
          Disjoint (S_je p₁.1 p₁.2) (S_je p₂.1 p₂.2) := by
        rintro ⟨j₁, e₁⟩ ⟨j₂, e₂⟩ hne he₁ he₂
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        have h1 := Finset.mem_filter.mp hm1
        have h2 := Finset.mem_filter.mp hm2
        have h1e : m ⟨(0, j₁.succ), Fin.succ_pos j₁⟩ = e₁ := h1.2
        have h2e : m ⟨(0, j₂.succ), Fin.succ_pos j₂⟩ = e₂ := h2.2
        by_cases hj : j₁ = j₂
        · subst hj
          apply hne
          congr 1
          exact h1e.symm.trans h2e
        · exact hj (forkless_unique_zero_idx (hgf m h1.1)
            (by simpa [h1e] using Nat.ne_of_gt he₁)
            (by simpa [h2e] using Nat.ne_of_gt he₂))
      conv_lhs => rw [g.as_sum]
      ext m
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hm_sup : m ∈ g.support
      · by_cases h0 : ∀ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩ = 0
        · have hm_sz : m ∈ S_zero := Finset.mem_filter.mpr ⟨hm_sup, h0⟩
          have hL : (∑ m' ∈ S_zero, if m' = m then g.coeff m' else 0) = g.coeff m := by
            rw [Finset.sum_ite_eq' S_zero m (fun m' => g.coeff m'), if_pos hm_sz]
          have hR : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
              ∑ m' ∈ S_je j e, if m' = m then g.coeff m' else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e he =>
              Finset.sum_eq_zero fun m' hm' => ?_
            split_ifs with heq
            · subst heq
              exfalso
              exact Finset.disjoint_left.mp (hdisj_zero j e he) hm_sz hm'
            · rfl
          have hgL : (∑ m' ∈ g.support, if m' = m then g.coeff m' else 0) = g.coeff m := by
            rw [Finset.sum_ite_eq' g.support m (fun m' => g.coeff m'), if_pos hm_sup]
          rw [hL, hR, add_zero, hgL]
        · push Not at h0
          rcases h0 with ⟨j₀, hj₀⟩
          let e₀ := m ⟨(0, j₀.succ), Fin.succ_pos j₀⟩
          have he₀_pos : 1 ≤ e₀ := Nat.pos_of_ne_zero hj₀
          have he₀_le : e₀ ≤ E := by
            have hle_sum : e₀ ≤ ∑ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩ :=
              Finset.single_le_sum (f := fun j : Fin n => m ⟨(0, j.succ), Fin.succ_pos j⟩)
                (fun j _ => Nat.zero_le _) (Finset.mem_univ j₀)
            have hle_sup : (∑ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩) ≤
                g.support.sup (fun m => ∑ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩) :=
              Finset.le_sup (f := fun m => ∑ j : Fin n, m ⟨(0, j.succ), Fin.succ_pos j⟩) hm_sup
            omega
          have he₀_mem : e₀ ∈ Finset.Icc 1 E := Finset.mem_Icc.mpr ⟨he₀_pos, he₀_le⟩
          have hm_je : m ∈ S_je j₀ e₀ := Finset.mem_filter.mpr ⟨hm_sup, rfl⟩
          have hL : (∑ m' ∈ S_zero, if m' = m then g.coeff m' else 0) = 0 := by
            refine Finset.sum_eq_zero fun m' hm' => ?_
            split_ifs with heq
            · subst heq; exact absurd ((Finset.mem_filter.mp hm').2 j₀) hj₀
            · rfl
          have hR : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
              ∑ m' ∈ S_je j e, if m' = m then g.coeff m' else 0) = g.coeff m := by
            rw [Finset.sum_eq_single j₀]
            · rw [Finset.sum_eq_single e₀]
              · rw [Finset.sum_ite_eq' (S_je j₀ e₀) m (fun m' => g.coeff m'), if_pos hm_je]
              · intro e he hne
                refine Finset.sum_eq_zero fun m' hm' => ?_
                split_ifs with heq
                · subst heq
                  exfalso
                  have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he).1
                  exact Finset.disjoint_left.mp
                    (hdisj_je ⟨j₀, e₀⟩ ⟨j₀, e⟩ (by intro h; injection h with _ heq; exact hne heq.symm)
                      he₀_pos he_pos) hm_je hm'
                · rfl
              · intro h; exact absurd he₀_mem h
            · intro j _ hne
              refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun m' hm' => ?_
              split_ifs with heq
              · subst heq
                exfalso
                have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he).1
                exact Finset.disjoint_left.mp
                  (hdisj_je ⟨j₀, e₀⟩ ⟨j, e⟩ (by intro h; injection h with heq _; exact hne heq.symm)
                    he₀_pos he_pos) hm_je hm'
              · rfl
            · intro h; exact absurd (Finset.mem_univ j₀) h
          have hgL : (∑ m' ∈ g.support, if m' = m then g.coeff m' else 0) = g.coeff m := by
            rw [Finset.sum_ite_eq' g.support m (fun m' => g.coeff m'), if_pos hm_sup]
          rw [hL, zero_add, hR, hgL]
      · have hL : (∑ m' ∈ S_zero, if m' = m then g.coeff m' else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' hm' => ?_
          split_ifs with heq
          · subst heq; exact absurd (Finset.filter_subset _ _ hm') hm_sup
          · rfl
        have hR : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
            ∑ m' ∈ S_je j e, if m' = m then g.coeff m' else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ =>
            Finset.sum_eq_zero fun m' hm' => ?_
          split_ifs with heq
          · subst heq; exact absurd (Finset.filter_subset _ _ hm') hm_sup
          · rfl
        have hgL : (∑ m' ∈ g.support, if m' = m then g.coeff m' else 0) = 0 := by
          refine Finset.sum_eq_zero fun m' hm' => ?_
          split_ifs with heq
          · subst heq; exact absurd hm' hm_sup
          · rfl
        rw [hL, hR, add_zero, hgL]
    -- Now construct `Φ : LRing k (n + 1) →ₐ[k] Localization (SZero k n)`
    let sL := sL k n
    let S₀ := SZero k n
    have hS₀_monic : ∀ d ∈ S₀, d.Monic := by
      intro d hd
      refine Submonoid.closure_induction ?_ Polynomial.monic_one (fun _ _ _ _ ha hb => ha.mul hb) hd
      rintro _ ⟨j, rfl⟩
      exact Polynomial.monic_X_sub_C (sL j)
    let ev₀ : PRing k (n + 1) →ₐ[k] Polynomial (LRing k n) := evZero k n
    let ev₀_loc : PRing k (n + 1) →ₐ[k] LocSZero k n := evZeroLoc k n
    have hev₀_units : ∀ y : diffSubmonoid k (n + 1), IsUnit (ev₀_loc (y : PRing k (n + 1))) := by
      rintro ⟨y, hy⟩
      change IsUnit (ev₀_loc y)
      refine Submonoid.closure_induction ?_ (by rw [map_one]; exact isUnit_one)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact ha.mul hb) hy
      rintro _ ⟨i, j, hij, rfl⟩
      induction i using Fin.cases with
      | zero =>
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hij)
        have hev : ev₀ (sVar k (n + 1) 0 - sVar k (n + 1) j'.succ) =
            Polynomial.X - Polynomial.C (sL j') := by
          simp [ev₀, evZero, sVar, sL]
        have hmem : Polynomial.X - Polynomial.C (sL j') ∈ S₀ :=
          Submonoid.subset_closure ⟨j', rfl⟩
        dsimp only [ev₀_loc, evZeroLoc, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        change IsUnit (algebraMap (Polynomial (LRing k n)) (LocSZero k n) (ev₀ _))
        rw [hev]
        exact IsLocalization.map_units (M := SZero k n) (LocSZero k n)
          ⟨Polynomial.X - Polynomial.C (sL j'), hmem⟩
      | succ i' =>
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
        have hev : ev₀ (sVar k (n + 1) i'.succ - sVar k (n + 1) j'.succ) =
            Polynomial.C (algebraMap (PRing k n) (LRing k n) (sVar k n i' - sVar k n j')) := by
          simp [ev₀, evZero, sVar, OMA.P_mo_324516.sL, map_sub]
        have hu : IsUnit (algebraMap (PRing k n) (LRing k n) (sVar k n i' - sVar k n j')) :=
          IsLocalization.map_units (LRing k n)
            (⟨sVar k n i' - sVar k n j', Submonoid.subset_closure ⟨i', j', hij', rfl⟩⟩ :
              diffSubmonoid k n)
        dsimp only [ev₀_loc, evZeroLoc, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        change IsUnit (algebraMap (Polynomial (LRing k n)) (LocSZero k n) (ev₀ _))
        rw [hev]
        exact (hu.map Polynomial.C).map (algebraMap (Polynomial (LRing k n)) (LocSZero k n))
    let Φ : LRing k (n + 1) →ₐ[k] LocSZero k n :=
      IsLocalization.liftAlgHom (M := diffSubmonoid k (n + 1)) (S := LRing k (n + 1))
        (f := ev₀_loc) hev₀_units
    have hΦ_mk : ∀ a (b : diffSubmonoid k (n + 1)),
        Φ (Localization.mk a b) * ev₀_loc (b : PRing k (n + 1)) = ev₀_loc a := by
      intro a b
      have h1 : Localization.mk a b * algebraMap (PRing k (n + 1)) (LRing k (n + 1)) (b : PRing k (n + 1)) =
          algebraMap (PRing k (n + 1)) (LRing k (n + 1)) a := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
          ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_comm]
      have h_app : ∀ x : PRing k (n + 1),
          Φ (algebraMap (PRing k (n + 1)) (LRing k (n + 1)) x) = ev₀_loc x := by
        intro x
        dsimp only [Φ]
        rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
      calc Φ (Localization.mk a b) * ev₀_loc (b : PRing k (n + 1))
          = Φ (Localization.mk a b) * Φ (algebraMap (PRing k (n + 1)) (LRing k (n + 1)) (b : PRing k (n + 1))) := by
            rw [h_app]
        _ = Φ (Localization.mk a b * algebraMap (PRing k (n + 1)) (LRing k (n + 1)) (b : PRing k (n + 1))) := by
            rw [← map_mul]
        _ = Φ (algebraMap (PRing k (n + 1)) (LRing k (n + 1)) a) := by rw [h1]
        _ = ev₀_loc a := h_app a
    have hΦ_embed : ∀ h : XRing k n,
        Φ (mapAPre k α β (n + 1) (embedSucc k n h)) =
          toLocSZero k n (Polynomial.C (mapAPre k α β n h)) := by
      intro h
      let f₁ : XRing k n →ₐ[k] LocSZero k n :=
        (Φ.comp (mapAPre k α β (n + 1))).comp (embedSucc k n)
      let f₂ : XRing k n →ₐ[k] LocSZero k n :=
        { toRingHom := ((toLocSZero k n).toRingHom.comp
            (Polynomial.C : LRing k n →+* Polynomial (LRing k n))).comp
            (mapAPre k α β n).toRingHom
          commutes' := fun c => by
            change toLocSZero k n (Polynomial.C (mapAPre k α β n (algebraMap k (XRing k n) c))) =
              algebraMap k (LocSZero k n) c
            rw [AlgHom.commutes, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply k (LRing k n) (Polynomial (LRing k n)),
              AlgHom.commutes] }
      change f₁ h = f₂ h
      congr 1
      apply MvPolynomial.algHom_ext
      rintro ⟨⟨i, j⟩, hij⟩
      simp only [f₁, f₂, AlgHom.comp_apply, embedSucc, MvPolynomial.rename_X, mapAPre,
        MvPolynomial.aeval_X, liftPair, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      dsimp only [toLocSZero, IsScalarTower.coe_toAlgHom']
      let d_sub : diffSubmonoid k (n + 1) :=
        ⟨sVar k (n + 1) i.succ - sVar k (n + 1) j.succ,
          Submonoid.subset_closure ⟨i.succ, j.succ, Fin.succ_lt_succ_iff.mpr hij, rfl⟩⟩
      let d_sub_n : diffSubmonoid k n :=
        ⟨sVar k n i - sVar k n j, Submonoid.subset_closure ⟨i, j, hij, rfl⟩⟩
      have hu := hev₀_units d_sub
      rw [← hu.mul_left_inj]
      have hL : Φ (imgX k α β (n + 1) ⟨(i.succ, j.succ), Fin.succ_lt_succ_iff.mpr hij⟩) *
          ev₀_loc (d_sub : PRing k (n + 1)) =
          ev₀_loc (sVar k (n + 1) i.succ * sVar k (n + 1) j.succ +
            MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α) := by
        rw [imgX, hΦ_mk]
      have hR : toLocSZero k n
            (Polynomial.C (imgX k α β n ⟨(i, j), hij⟩)) *
          ev₀_loc (d_sub : PRing k (n + 1)) =
          ev₀_loc (sVar k (n + 1) i.succ * sVar k (n + 1) j.succ +
            MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α) := by
        have hd_eq : ev₀ (d_sub : PRing k (n + 1)) =
            Polynomial.C (algebraMap (PRing k n) (LRing k n) (d_sub_n : PRing k n)) := by
          simp [d_sub, d_sub_n, ev₀, evZero, sVar, OMA.P_mo_324516.sL, map_sub]
        have hnum_eq : ev₀ (sVar k (n + 1) i.succ * sVar k (n + 1) j.succ +
            MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α) =
            Polynomial.C (algebraMap (PRing k n) (LRing k n)
              (sVar k n i * sVar k n j + MvPolynomial.C β * sVar k n j + MvPolynomial.C α)) := by
          simp [ev₀, evZero, sVar, OMA.P_mo_324516.sL, map_add, map_mul]
          simp only [← MvPolynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply k (PRing k n) (LRing k n)]
        have hloc : imgX k α β n ⟨(i, j), hij⟩ *
            algebraMap (PRing k n) (LRing k n) (d_sub_n : PRing k n) =
            algebraMap (PRing k n) (LRing k n)
              (sVar k n i * sVar k n j + MvPolynomial.C β * sVar k n j + MvPolynomial.C α) := by
          rw [imgX, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one,
            ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [d_sub_n, mul_comm]⟩
        change toLocSZero k n (Polynomial.C (imgX k α β n ⟨(i, j), hij⟩)) *
            toLocSZero k n (ev₀ (d_sub : PRing k (n + 1))) =
          toLocSZero k n
            (ev₀ (sVar k (n + 1) i.succ * sVar k (n + 1) j.succ +
              MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α))
        rw [← map_mul, hd_eq, hnum_eq, ← Polynomial.C_mul, hloc]
      dsimp only [toLocSZero, IsScalarTower.coe_toAlgHom'] at hR
      rw [hL, hR]
    let Q_of (j : Fin n) : (LRing k n) :=
      sL j ^ 2 + algebraMap k (LRing k n) β * sL j + algebraMap k (LRing k n) α
    let d_of (j : Fin n) : S₀ :=
      ⟨Polynomial.X - Polynomial.C (sL j), Submonoid.subset_closure ⟨j, rfl⟩⟩
    have h_toLoc : ∀ p : Polynomial (LRing k n), toLocSZero k n p = Localization.mk p (1 : S₀) :=
      fun p => (Localization.mk_one_eq_algebraMap p).symm
    have hΦ_x0 : ∀ j : Fin n,
        Φ (mapAPre k α β (n + 1) (xVar k (n + 1) 0 j.succ (Fin.succ_pos j))) =
          toLocSZero k n (Polynomial.C (sL j)) +
            Localization.mk (Polynomial.C (Q_of j)) (d_of j) := by
      intro j
      simp only [mapAPre, xVar, MvPolynomial.aeval_X, imgX]
      let d_sub : diffSubmonoid k (n + 1) :=
        ⟨sVar k (n + 1) 0 - sVar k (n + 1) j.succ,
          Submonoid.subset_closure ⟨0, j.succ, Fin.succ_pos j, rfl⟩⟩
      have hd_ev : ev₀ (d_sub : PRing k (n + 1)) = (d_of j : Polynomial (LRing k n)) := by
        simp [d_sub, d_of, ev₀, evZero, sVar, sL]
      have hu : IsUnit (toLocSZero k n (d_of j : Polynomial (LRing k n))) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨Localization.mk 1 (d_of j), ?_⟩
        rw [h_toLoc, Localization.mk_mul, ← map_one (toLocSZero k n), h_toLoc,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp⟩
      rw [← hu.mul_left_inj]
      have hL : Φ (Localization.mk
            (sVar k (n + 1) 0 * sVar k (n + 1) j.succ +
              MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α) d_sub) *
          toLocSZero k n (d_of j : Polynomial (LRing k n)) =
          ev₀_loc (sVar k (n + 1) 0 * sVar k (n + 1) j.succ +
            MvPolynomial.C β * sVar k (n + 1) j.succ + MvPolynomial.C α) := by
        have heq_b : toLocSZero k n (d_of j : Polynomial (LRing k n)) =
            ev₀_loc (d_sub : PRing k (n + 1)) := by
          change _ = toLocSZero k n (ev₀ (d_sub : PRing k (n + 1)))
          rw [hd_ev]
        rw [heq_b, hΦ_mk]
      have hR : (toLocSZero k n (Polynomial.C (sL j)) +
            Localization.mk (Polynomial.C (Q_of j)) (d_of j)) *
          toLocSZero k n (d_of j : Polynomial (LRing k n)) =
          toLocSZero k n
            (Polynomial.C (sL j) * (d_of j : Polynomial (LRing k n)) + Polynomial.C (Q_of j)) := by
        rw [add_mul, ← map_mul, h_toLoc, h_toLoc, Localization.mk_mul]
        have hmk : Localization.mk (Polynomial.C (Q_of j) * (d_of j : Polynomial (LRing k n))) (d_of j * 1) =
            toLocSZero k n (Polynomial.C (Q_of j)) := by
          rw [h_toLoc, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, one_mul, mul_one]
          ring
        rw [hmk, ← h_toLoc, ← map_add]
      rw [hL, hR]
      dsimp only [ev₀_loc, evZeroLoc, AlgHom.comp_apply]
      congr 1
      have hevC : ∀ c : k, ev₀ (MvPolynomial.C c) =
          Polynomial.C (algebraMap k (LRing k n) c) := by
        intro c
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          IsScalarTower.algebraMap_apply k (LRing k n) (Polynomial (LRing k n)),
          Polynomial.algebraMap_eq]
      have hev0 : ev₀ (sVar k (n + 1) 0) = Polynomial.X := by
        simp [ev₀, evZero, sVar]
      have hevSucc : ev₀ (sVar k (n + 1) j.succ) = Polynomial.C (sL j) := by
        simp [ev₀, evZero, sVar, sL]
      rw [map_add, map_add, map_mul, map_mul, hev0, hevSucc, hevC β, hevC α]
      dsimp only [d_of, Q_of]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
      ring
    -- Apply `Φ` to `hmap`
    let c₀ : (LRing k n) := mapAPre k α β n g₀
    let cJE (j : Fin n) (e : ℕ) : (LRing k n) := mapAPre k α β n (gJE j e)
    have hΦ_eq : toLocSZero k n (Polynomial.C c₀) +
        ∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
          (toLocSZero k n (Polynomial.C (sL j)) +
            Localization.mk (Polynomial.C (Q_of j)) (d_of j)) ^ e *
            toLocSZero k n (Polynomial.C (cJE j e)) = 0 := by
      have h0' : Φ (mapAPre k α β (n + 1) g) = 0 := by rw [hmap, map_zero]
      conv_lhs at h0' => rw [hg_decomp]
      simp only [map_add, map_sum, map_mul, map_pow, hΦ_embed, hΦ_x0] at h0'
      exact h0'
    -- Show every `cJE j e = 0` for `e ∈ Icc 1 E`
    have hcJE_zero : ∀ j₀ : Fin n, ∀ e ∈ Finset.Icc 1 E, cJE j₀ e = 0 := by
      intro j₀
      by_contra hne
      push Not at hne
      let active := (Finset.Icc 1 E).filter fun e => cJE j₀ e ≠ 0
      have hact_ne : active.Nonempty := by
        rcases hne with ⟨e, he, hce⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨he, hce⟩⟩
      let e₀ := active.max' hact_ne
      have he₀_mem : e₀ ∈ active := Finset.max'_mem active hact_ne
      have he₀_icc : e₀ ∈ Finset.Icc 1 E := (Finset.mem_filter.mp he₀_mem).1
      have he₀_pos : 1 ≤ e₀ := (Finset.mem_Icc.mp he₀_icc).1
      have hce₀_ne : cJE j₀ e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
      have hce_above : ∀ e ∈ Finset.Icc 1 E, e₀ < e → cJE j₀ e = 0 := by
        intro e he hgt
        by_contra hnz
        have hle := Finset.le_max' active e (Finset.mem_filter.mpr ⟨he, hnz⟩)
        omega
      let restJ : Finset (Fin n) := Finset.univ.erase j₀
      let prodRest : Polynomial (LRing k n) := ∏ j ∈ restJ, (d_of j : Polynomial (LRing k n)) ^ E
      let D : Polynomial (LRing k n) := (d_of j₀ : Polynomial (LRing k n)) ^ e₀ * prodRest
      let prodExcept (j : Fin n) : Polynomial (LRing k n) := ∏ j' ∈ restJ.erase j, (d_of j' : Polynomial (LRing k n)) ^ E
      have hprodRest_split : ∀ j ∈ restJ, prodRest = (d_of j : Polynomial (LRing k n)) ^ E * prodExcept j := by
        intro j hj
        simp only [prodRest, prodExcept]
        rw [← Finset.mul_prod_erase restJ _ hj]
      let term (j : Fin n) : Polynomial (LRing k n) :=
        Polynomial.C (sL j) * (d_of j : Polynomial (LRing k n)) + Polynomial.C (Q_of j)
      let P : Polynomial (LRing k n) :=
        Polynomial.C c₀ * D +
        (∑ e ∈ Finset.Icc 1 e₀,
          Polynomial.C (cJE j₀ e) * (term j₀) ^ e * (d_of j₀ : Polynomial (LRing k n)) ^ (e₀ - e) * prodRest) +
        ∑ j ∈ restJ, ∑ e ∈ Finset.Icc 1 E,
          Polynomial.C (cJE j e) * (term j) ^ e * (d_of j : Polynomial (LRing k n)) ^ (E - e) *
            (d_of j₀ : Polynomial (LRing k n)) ^ e₀ * prodExcept j
      have hP_loc : toLocSZero k n P = 0 := by
        have hmul0 := congrArg (· * toLocSZero k n D) hΦ_eq
        rw [zero_mul] at hmul0
        rw [← hmul0]
        have hterm_pow : ∀ j : Fin n, ∀ e m : ℕ, e ≤ m →
            (toLocSZero k n (Polynomial.C (sL j)) +
              Localization.mk (Polynomial.C (Q_of j)) (d_of j)) ^ e *
              toLocSZero k n ((d_of j : Polynomial (LRing k n)) ^ m) =
            toLocSZero k n ((term j) ^ e * (d_of j : Polynomial (LRing k n)) ^ (m - e)) := by
          intro j e m hem
          have h1 : (toLocSZero k n (Polynomial.C (sL j)) +
                Localization.mk (Polynomial.C (Q_of j)) (d_of j)) *
              toLocSZero k n (d_of j : Polynomial (LRing k n)) =
              toLocSZero k n (term j) := by
            rw [add_mul, ← map_mul, h_toLoc, h_toLoc, Localization.mk_mul]
            have hmk : Localization.mk (Polynomial.C (Q_of j) * (d_of j : Polynomial (LRing k n))) (d_of j * 1) =
                toLocSZero k n (Polynomial.C (Q_of j)) := by
              rw [h_toLoc, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
              refine ⟨1, ?_⟩
              simp only [OneMemClass.coe_one, one_mul, mul_one]
              ring
            rw [hmk, ← h_toLoc, ← map_add]
          have hm_eq : m = e + (m - e) := by omega
          conv_lhs => rw [hm_eq, pow_add, map_mul]
          rw [← mul_assoc, map_pow, ← mul_pow, h1, ← map_pow, ← map_mul]
        rw [add_mul, Finset.sum_mul]
        have hj₀_split : ∀ f : Fin n → LocSZero k n,
            ∑ j : Fin n, f j = f j₀ + ∑ j ∈ restJ, f j := by
          intro f
          rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)]
        rw [hj₀_split]
        have hj₀_eq : (∑ e ∈ Finset.Icc 1 E,
            (toLocSZero k n (Polynomial.C (sL j₀)) +
              Localization.mk (Polynomial.C (Q_of j₀)) (d_of j₀)) ^ e *
              toLocSZero k n (Polynomial.C (cJE j₀ e))) *
            toLocSZero k n D =
            toLocSZero k n
              (∑ e ∈ Finset.Icc 1 e₀,
                Polynomial.C (cJE j₀ e) * (term j₀) ^ e *
                  (d_of j₀ : Polynomial (LRing k n)) ^ (e₀ - e) * prodRest) := by
          rw [Finset.sum_mul, map_sum]
          have he₀_le_E : e₀ ≤ E := (Finset.mem_Icc.mp he₀_icc).2
          have hIcc_split : Finset.Icc 1 E = Finset.Icc 1 e₀ ∪ Finset.Icc (e₀ + 1) E := by
            ext e
            simp only [Finset.mem_union, Finset.mem_Icc]
            omega
          rw [hIcc_split, Finset.sum_union (by
            rw [Finset.disjoint_left]; intro e h1 h2
            simp only [Finset.mem_Icc] at h1 h2; omega)]
          have htail : (∑ e ∈ Finset.Icc (e₀ + 1) E,
              (toLocSZero k n (Polynomial.C (sL j₀)) +
                Localization.mk (Polynomial.C (Q_of j₀)) (d_of j₀)) ^ e *
                toLocSZero k n (Polynomial.C (cJE j₀ e)) *
                toLocSZero k n D) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have he_mem : e ∈ Finset.Icc 1 E := by
              simp only [Finset.mem_Icc] at he ⊢; omega
            have hgt : e₀ < e := by simp only [Finset.mem_Icc] at he; omega
            rw [hce_above e he_mem hgt, map_zero, map_zero, mul_zero, zero_mul]
          rw [htail, add_zero]
          refine Finset.sum_congr rfl fun e he => ?_
          have hee₀ : e ≤ e₀ := (Finset.mem_Icc.mp he).2
          simp only [D, map_mul]
          calc _ = ((toLocSZero k n (Polynomial.C (sL j₀)) +
                  Localization.mk (Polynomial.C (Q_of j₀)) (d_of j₀)) ^ e *
                  toLocSZero k n ((d_of j₀ : Polynomial (LRing k n)) ^ e₀)) *
                toLocSZero k n (Polynomial.C (cJE j₀ e)) *
                toLocSZero k n prodRest := cm_mul4 _ _ _ _
            _ = _ := by
              rw [hterm_pow j₀ e e₀ hee₀, map_mul]
              exact poly_swap3 (α := LocSZero k n) _ _ _ _
        have hrest_eq : (∑ j ∈ restJ,
            (∑ e ∈ Finset.Icc 1 E,
              (toLocSZero k n (Polynomial.C (sL j)) +
                Localization.mk (Polynomial.C (Q_of j)) (d_of j)) ^ e *
                toLocSZero k n (Polynomial.C (cJE j e))) *
              toLocSZero k n D) =
            toLocSZero k n
              (∑ j ∈ restJ, ∑ e ∈ Finset.Icc 1 E,
                Polynomial.C (cJE j e) * (term j) ^ e * (d_of j : Polynomial (LRing k n)) ^ (E - e) *
                  (d_of j₀ : Polynomial (LRing k n)) ^ e₀ * prodExcept j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have heE : e ≤ E := (Finset.mem_Icc.mp he).2
          have hD_eq : D = (d_of j : Polynomial (LRing k n)) ^ E * (d_of j₀ : Polynomial (LRing k n)) ^ e₀ * prodExcept j := by
            simp only [D]
            rw [hprodRest_split j hj]
            exact cm_swap_left (α := Polynomial (LRing k n)) _ _ _
          rw [hD_eq, map_mul, map_mul]
          calc _ = ((toLocSZero k n (Polynomial.C (sL j)) +
                  Localization.mk (Polynomial.C (Q_of j)) (d_of j)) ^ e *
                  toLocSZero k n ((d_of j : Polynomial (LRing k n)) ^ E)) *
                toLocSZero k n (Polynomial.C (cJE j e)) *
                toLocSZero k n ((d_of j₀ : Polynomial (LRing k n)) ^ e₀) *
                toLocSZero k n (prodExcept j) := cm_mul5 _ _ _ _ _
            _ = _ := by
              rw [hterm_pow j e E heE, ← map_mul, ← map_mul, ← map_mul]
              congr 1
              exact poly_swap4 (α := Polynomial (LRing k n)) _ _ _ _ _
        dsimp only [P]
        rw [map_add, map_add, map_mul, hj₀_eq, hrest_eq, add_assoc]
      have hP0 : P = 0 := toLocSZero_eq_zero_iff k n hS₀_monic P hP_loc
      have heval : P.eval (sL j₀) = 0 := by rw [hP0, Polynomial.eval_zero]
      have hd₀_eval : (d_of j₀ : Polynomial (LRing k n)).eval (sL j₀) = 0 := by
        simp [d_of]
      have hterm₀_eval : (term j₀).eval (sL j₀) = Q_of j₀ := by
        simp [term, hd₀_eval]
      have hterm1 : (Polynomial.C c₀ * D).eval (sL j₀) = 0 := by
        simp [D, hd₀_eval, zero_pow (Nat.ne_of_gt he₀_pos)]
      have hterm3 : (∑ j ∈ restJ, ∑ e ∈ Finset.Icc 1 E,
          Polynomial.C (cJE j e) * (term j) ^ e * (d_of j : Polynomial (LRing k n)) ^ (E - e) *
            (d_of j₀ : Polynomial (LRing k n)) ^ e₀ * prodExcept j).eval (sL j₀) = 0 := by
        simp [Polynomial.eval_finsetSum, hd₀_eval, zero_pow (Nat.ne_of_gt he₀_pos)]
      have hterm2 : (∑ e ∈ Finset.Icc 1 e₀,
          Polynomial.C (cJE j₀ e) * (term j₀) ^ e * (d_of j₀ : Polynomial (LRing k n)) ^ (e₀ - e) *
            prodRest).eval (sL j₀) =
          cJE j₀ e₀ * (Q_of j₀) ^ e₀ * prodRest.eval (sL j₀) := by
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single e₀]
        · simp [hterm₀_eval]
        · intro e he hne
          have hee₀ : e < e₀ := by
            have := (Finset.mem_Icc.mp he).2
            omega
          simp [hd₀_eval, zero_pow (Nat.sub_ne_zero_of_lt hee₀)]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨he₀_pos, le_rfl⟩) h
      have hprod_eval : cJE j₀ e₀ * (Q_of j₀) ^ e₀ * prodRest.eval (sL j₀) = 0 := by
        have := heval
        simp only [P, Polynomial.eval_add, hterm1, zero_add, hterm2, hterm3, add_zero] at this
        exact this
      have hprod_unit : IsUnit (prodRest.eval (sL j₀)) := by
        simp only [prodRest, Polynomial.eval_prod, Polynomial.eval_pow]
        refine IsUnit.prod_iff.mpr fun j hj => ?_
        apply IsUnit.pow
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [d_of, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hu : IsUnit (algebraMap (PRing k n) (LRing k n) (sVar k n j - sVar k n j₀)) :=
            IsLocalization.map_units (LRing k n)
              (⟨sVar k n j - sVar k n j₀, Submonoid.subset_closure ⟨j, j₀, hlt, rfl⟩⟩ : diffSubmonoid k n)
          have hneg : sL j₀ - sL j = -(algebraMap (PRing k n) (LRing k n) (sVar k n j - sVar k n j₀)) := by
            simp only [sL, OMA.P_mo_324516.sL, map_sub]; ring
          rw [hneg]
          exact hu.neg
        · have hu : IsUnit (algebraMap (PRing k n) (LRing k n) (sVar k n j₀ - sVar k n j)) :=
            IsLocalization.map_units (LRing k n)
              (⟨sVar k n j₀ - sVar k n j, Submonoid.subset_closure ⟨j₀, j, hgt, rfl⟩⟩ : diffSubmonoid k n)
          have hpos : sL j₀ - sL j = algebraMap (PRing k n) (LRing k n) (sVar k n j₀ - sVar k n j) := by
            simp only [sL, OMA.P_mo_324516.sL, map_sub]
          rw [hpos]
          exact hu
      have hQ_pow_zero : cJE j₀ e₀ * (Q_of j₀) ^ e₀ = 0 := by
        rw [← hprod_unit.mul_left_inj, zero_mul]
        exact hprod_eval
      have hQ_reg : ∀ x : (LRing k n), Q_of j₀ * x = 0 → x = 0 := by
        intro x hx
        refine localization_regular_of_regular (diffSubmonoid k n)
          (quad_regular_in_PRing k α β n j₀) ?_
        convert hx using 1
        simp only [Q_of, sL, OMA.P_mo_324516.sL, map_add, map_pow, map_mul,
          ← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply k (PRing k n) (LRing k n)]
      have hQ_pow_reg : ∀ m : ℕ, ∀ x : (LRing k n), x * (Q_of j₀) ^ m = 0 → x = 0 := by
        intro m
        induction m with
        | zero => intro x hx; simpa using hx
        | succ m ihm =>
          intro x hx
          have hx' : Q_of j₀ * (x * (Q_of j₀) ^ m) = 0 := by
            calc Q_of j₀ * (x * (Q_of j₀) ^ m) = x * (Q_of j₀) ^ (m + 1) := by ring
              _ = 0 := hx
          exact ihm x (hQ_reg _ hx')
      exact hce₀_ne (hQ_pow_reg e₀ (cJE j₀ e₀) hQ_pow_zero)
    -- Now `c₀ = 0`
    have hc₀_zero : c₀ = 0 := by
      have hc₀_loc : toLocSZero k n (Polynomial.C c₀) = 0 := by
        have hsum0 : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 E,
            (toLocSZero k n (Polynomial.C (sL j)) +
              Localization.mk (Polynomial.C (Q_of j)) (d_of j)) ^ e *
              toLocSZero k n (Polynomial.C (cJE j e))) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e he => ?_
          rw [hcJE_zero j e he, map_zero, map_zero, mul_zero]
        simpa [hsum0] using hΦ_eq
      rw [h_toLoc (Polynomial.C c₀), ← map_zero (toLocSZero k n), h_toLoc 0,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hc₀_loc
      rcases hc₀_loc with ⟨u, hu⟩
      simp only [OneMemClass.coe_one, mul_zero] at hu
      have hpoly0 := submonoid_monic_mul_eq_zero hS₀_monic u.2 (by simpa using hu)
      exact Polynomial.C_injective (by simpa using hpoly0)
    -- Apply inductive hypothesis `ih` to `g₀` and every `gJE j e`
    have hg₀_zero : g₀ = 0 := ih k α β g₀ hg₀_fork hc₀_zero
    have hgJE_zero : ∀ j : Fin n, ∀ e ∈ Finset.Icc 1 E, gJE j e = 0 :=
      fun j e he => ih k α β (gJE j e) (hgJE_fork j e) (hcJE_zero j e he)
    rw [hg_decomp, hg₀_zero, map_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e he => ?_
    rw [hgJE_zero j e he, map_zero, mul_zero]

end OMA.P_mo_324516

open OMA.S_mo_324516 OMA.P_mo_324516 in
/-- The main theorem of MO 324516: `mapA k α β n` is injective for every `k, α, β, n`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324516.main := by
  intro k _ α β n _
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, hgf, hdiff⟩ := exists_forkless_equiv k α β n f
  have hmap_f : mapAPre k α β n f = 0 := by
    change mapAPre k α β n f = 0 at hz
    exact hz
  have hmap_diff : mapAPre k α β n (f - g) = 0 := by
    have hker : subdivIdeal k α β n ≤ RingHom.ker (mapAPre k α β n).toRingHom := by
      rw [subdivIdeal, Ideal.span_le]
      rintro _ ⟨i, j, l, hij, hjl, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        subdivRel, map_sub, map_add, map_mul, mapAPre, MvPolynomial.aeval_C,
        xVar, MvPolynomial.aeval_X, imgX]
      have hC : ∀ c : k, algebraMap k (LRing k n) c = Localization.mk (MvPolynomial.C c) 1 := by
        intro c
        rw [IsScalarTower.algebraMap_apply k (PRing k n) (LRing k n),
          MvPolynomial.algebraMap_eq, Localization.mk_one_eq_algebraMap]
      rw [hC β, hC α]
      simp only [Localization.mk_mul, Localization.add_mk, Localization.sub_mk]
      rw [← Localization.mk_zero (1 : diffSubmonoid k n), Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one, mul_zero, Submonoid.coe_mul]
      ring
    exact hker hdiff
  have hmap_g : mapAPre k α β n g = 0 := by
    rw [map_sub, hmap_f, zero_sub, neg_eq_zero] at hmap_diff
    exact hmap_diff
  have hg0 : g = 0 := forkless_mapAPre_eq_zero n k α β g hgf hmap_g
  rw [hg0, sub_zero] at hdiff
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hdiff
