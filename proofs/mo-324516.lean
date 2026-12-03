import OMAStatements.S_mo_324516

/-!
# Proof of MathOverflow #324516: Injectivity of the subdivision algebra map
-/

namespace OMA.P_mo_324516

open OMA.S_mo_324516
open scoped MvPolynomial Polynomial

noncomputable section

private def Forkless {n : ℕ} (m : Pair n →₀ ℕ) : Prop :=
  ∀ (i j l : Fin n) (hij : i < j) (hjl : j < l),
    m ⟨(i, j), hij⟩ = 0 ∨ m ⟨(i, l), hij.trans hjl⟩ = 0

private def monWeight {n : ℕ} (m : Pair n →₀ ℕ) : ℕ :=
  m.sum fun p c => c * (n + 1 - p.1.1.val)

private lemma monWeight_add {n : ℕ} (m₁ m₂ : Pair n →₀ ℕ) :
    monWeight (m₁ + m₂) = monWeight m₁ + monWeight m₂ := by
  classical exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma monWeight_single {n : ℕ} (p : Pair n) (c : ℕ) :
    monWeight (Finsupp.single p c) = c * (n + 1 - p.1.1.val) := by
  classical simp [monWeight, Finsupp.sum_single_index]

private lemma monomial_reduce {k : Type} [CommRing k] {n : ℕ} (α β : k) :
    ∀ (W : ℕ) (m : Pair n →₀ ℕ) (c : k), monWeight m ≤ W →
      ∃ g : PolyX k n, (∀ m' ∈ g.support, Forkless m') ∧
        MvPolynomial.monomial m c - g ∈ subdivIdeal n α β := by
  classical
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro m c hmW
    by_cases hf : Forkless m
    · exact ⟨MvPolynomial.monomial m c, fun m' hm' =>
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm') ▸ hf, by simp⟩
    · simp only [Forkless, not_forall, not_or] at hf
      obtain ⟨i, j, l, hij, hjl, h1, h2⟩ := hf
      let pij : Pair n := ⟨(i, j), hij⟩; let pjl : Pair n := ⟨(j, l), hjl⟩
      let pil : Pair n := ⟨(i, l), hij.trans hjl⟩
      have hpne : pij ≠ pil := fun h => (ne_of_lt hjl) (congrArg (fun x : Pair n => x.1.2) h)
      have h1' : m pij ≠ 0 := h1
      have h2' : m pil ≠ 0 := h2
      let m' : Pair n →₀ ℕ := (m - Finsupp.single pij 1) - Finsupp.single pil 1
      have hm_eq : m = m' + Finsupp.single pij 1 + Finsupp.single pil 1 := by
        ext p; by_cases hpi : p = pij
        · subst hpi; simp [m', hpne.symm]; omega
        · by_cases hpl : p = pil
          · subst hpl; simp [m', hpi]; omega
          · simp [m', hpi, hpl]
      let m1 := m' + Finsupp.single pij 1 + Finsupp.single pjl 1
      let m2 := m' + Finsupp.single pil 1 + Finsupp.single pjl 1
      let m3 := m' + Finsupp.single pil 1
      have hwm : monWeight m = monWeight m' + (n + 1 - i.val) + (n + 1 - i.val) := by
        rw [hm_eq, monWeight_add, monWeight_add, monWeight_single, monWeight_single]; simp [pij, pil]
      have hijv : i.val < j.val := hij
      have hjlt : j.val < n := j.isLt
      have hm1 : monWeight m1 < W := by
        rw [monWeight_add, monWeight_add, monWeight_single, monWeight_single]
        simp only [pij, pjl, one_mul]; omega
      have hm2 : monWeight m2 < W := by
        rw [monWeight_add, monWeight_add, monWeight_single, monWeight_single]
        simp only [pil, pjl, one_mul]; omega
      have hm3 : monWeight m3 < W := by
        rw [monWeight_add, monWeight_single]; simp only [pil, one_mul]; omega
      obtain ⟨g1, hg1f, hg1i⟩ := ih (monWeight m1) hm1 m1 c le_rfl
      obtain ⟨g2, hg2f, hg2i⟩ := ih (monWeight m2) hm2 m2 c le_rfl
      obtain ⟨g3, hg3f, hg3i⟩ := ih (monWeight m3) hm3 m3 (c * β) le_rfl
      obtain ⟨g4, hg4f, hg4i⟩ := ih (monWeight m') (by omega) m' (c * α) le_rfl
      let rel : PolyX k n := varX hij * varX hjl -
        varX (hij.trans hjl) * (varX hij + varX hjl + MvPolynomial.C β) - MvPolynomial.C α
      have hstep : MvPolynomial.monomial m c - (MvPolynomial.monomial m1 c -
          MvPolynomial.monomial m2 c - MvPolynomial.monomial m3 (c * β) -
          MvPolynomial.monomial m' (c * α)) = -(MvPolynomial.monomial m' c * rel) := by
        have e0 : MvPolynomial.monomial m c = MvPolynomial.monomial m' c * varX hij * varX (hij.trans hjl) := by
          rw [hm_eq, varX, varX, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
        have e1 : MvPolynomial.monomial m1 c = MvPolynomial.monomial m' c * varX hij * varX hjl := by
          rw [varX, varX, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
        have e2 : MvPolynomial.monomial m2 c = MvPolynomial.monomial m' c * varX (hij.trans hjl) * varX hjl := by
          rw [varX, varX, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
        have e3 : MvPolynomial.monomial m3 (c * β) = MvPolynomial.monomial m' c * varX (hij.trans hjl) * MvPolynomial.C β := by
          rw [varX, MvPolynomial.X, MvPolynomial.C_apply, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, add_zero]
        have e4 : MvPolynomial.monomial m' (c * α) = MvPolynomial.monomial m' c * MvPolynomial.C α := by
          rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul, add_zero]
        rw [e0, e1, e2, e3, e4]; dsimp only [rel]; ring
      refine ⟨g1 - g2 - g3 - g4, fun m0 hm0 => ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_sub hm0) with hm0 | hm0
        · rcases Finset.mem_union.mp (Finsupp.support_sub hm0) with hm0 | hm0
          · rcases Finset.mem_union.mp (Finsupp.support_sub hm0) with hm0 | hm0
            · exact hg1f m0 hm0
            · exact hg2f m0 hm0
          · exact hg3f m0 hm0
        · exact hg4f m0 hm0
      · have hcomb : MvPolynomial.monomial m c - (g1 - g2 - g3 - g4) =
            (MvPolynomial.monomial m c - (MvPolynomial.monomial m1 c -
              MvPolynomial.monomial m2 c - MvPolynomial.monomial m3 (c * β) -
              MvPolynomial.monomial m' (c * α))) +
            ((MvPolynomial.monomial m1 c - g1) - (MvPolynomial.monomial m2 c - g2) -
              (MvPolynomial.monomial m3 (c * β) - g3) - (MvPolynomial.monomial m' (c * α) - g4)) := by ring
        rw [hcomb, hstep]
        exact Ideal.add_mem _ (Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, j, l, hij, hjl, rfl⟩)))
          (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ hg1i hg2i) hg3i) hg4i)

private lemma exists_forkless_rep {k : Type} [CommRing k] {n : ℕ} (α β : k) (f : PolyX k n) :
    ∃ g : PolyX k n, (∀ m ∈ g.support, Forkless m) ∧ f - g ∈ subdivIdeal n α β := by
  classical
  choose g hg_f hg_i using fun m : Pair n →₀ ℕ =>
    monomial_reduce (k := k) α β (monWeight m) m (f.coeff m) le_rfl
  refine ⟨∑ m ∈ f.support, g m, fun m' hm' => ?_, ?_⟩
  · obtain ⟨m, _, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm'); exact hg_f m m' hm'
  · rw [show f - ∑ m ∈ f.support, g m = ∑ m ∈ f.support, (MvPolynomial.monomial m (f.coeff m) - g m) by
      rw [Finset.sum_sub_distrib, ← MvPolynomial.as_sum f]]
    exact Ideal.sum_mem _ fun m _ => hg_i m

private lemma isRegular_mv_elim {k : Type} [CommRing k] {n : ℕ} (i : Fin n) {p : PolyS k n}
    (hp : Polynomial.Monic (((MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe i).symm).trans
        (MvPolynomial.optionEquivLeft k {x : Fin n // x ≠ i})) p)) : IsRegular p := by
  classical
  let e := (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft k {x : Fin n // x ≠ i})
  have hr : IsRegular (e p) := hp.isRegular
  exact ⟨fun _ _ h => e.injective (hr.left (by dsimp only at h ⊢; rw [← map_mul, ← map_mul, h])),
    fun _ _ h => e.injective (hr.right (by dsimp only at h ⊢; rw [← map_mul, ← map_mul, h]))⟩

private lemma isRegular_X {k : Type} [CommRing k] {n : ℕ} (i : Fin n) :
    IsRegular (MvPolynomial.X i : PolyS k n) :=
  isRegular_mv_elim i <| by
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.optionSubtypeNe_symm_self, MvPolynomial.optionEquivLeft_X_none]
    exact Polynomial.monic_X

private lemma isRegular_X_sub_X {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsRegular (MvPolynomial.X i - MvPolynomial.X j : PolyS k n) :=
  isRegular_mv_elim i <| by
    rw [map_sub, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.optionSubtypeNe_symm_self, MvPolynomial.optionEquivLeft_X_none,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hsymm : (Equiv.optionSubtypeNe i).symm j = some ⟨j, hij.symm⟩ := by
      apply (Equiv.optionSubtypeNe i).injective
      simp [Equiv.optionSubtypeNe]
    rw [hsymm, MvPolynomial.optionEquivLeft_X_some]
    exact Polynomial.monic_X_sub_C _

private lemma diffSubmonoid_le_nonZeroDivisors {k : Type} [CommRing k] (n : ℕ) :
    diffSubmonoid k n ≤ nonZeroDivisors (PolyS k n) :=
  Submonoid.closure_le.mpr fun _ ⟨⟨⟨_, _⟩, hij⟩, h⟩ =>
    h ▸ (isRegular_X_sub_X (ne_of_lt hij)).mem_nonZeroDivisors

private def diffEl {k : Type} [CommRing k] {n : ℕ} (p : Pair n) : diffSubmonoid k n :=
  ⟨diffPair p, Submonoid.subset_closure (Set.mem_range_self _)⟩

private def allGenSubmonoid (k : Type) [CommRing k] (n : ℕ) : Submonoid (PolyS k n) :=
  Submonoid.closure (Set.range (MvPolynomial.X : Fin n → PolyS k n) ∪
    Set.range (diffPair (k := k) (n := n)))

private abbrev AllLoc (k : Type) [CommRing k] (n : ℕ) : Type :=
  Localization (allGenSubmonoid k n)

private def allXEl {k : Type} [CommRing k] {n : ℕ} (i : Fin n) : allGenSubmonoid k n :=
  ⟨MvPolynomial.X i, Submonoid.subset_closure (Or.inl (Set.mem_range_self _))⟩

private def allDiffEl {k : Type} [CommRing k] {n : ℕ} (p : Pair n) : allGenSubmonoid k n :=
  ⟨diffPair p, Submonoid.subset_closure (Or.inr (Set.mem_range_self _))⟩

private lemma allGenSubmonoid_le_nonZeroDivisors {k : Type} [CommRing k] (n : ℕ) :
    allGenSubmonoid k n ≤ nonZeroDivisors (PolyS k n) := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ (⟨i, rfl⟩ | ⟨⟨⟨_, _⟩, hij⟩, rfl⟩)
  · exact (isRegular_X i).mem_nonZeroDivisors
  · exact (isRegular_X_sub_X (ne_of_lt hij)).mem_nonZeroDivisors

private def invLocGen {k : Type} [CommRing k] {n : ℕ} (p : Pair n) : OrlikTeraoLoc k n :=
  Localization.mk 1 (diffEl p)

private def invLocEval {k : Type} [CommRing k] {n : ℕ} : PolyX k n →ₐ[k] OrlikTeraoLoc k n :=
  MvPolynomial.aeval (invLocGen (k := k) (n := n))

private def tailPair {n : ℕ} (p : Pair n) : Pair (n + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩

private lemma tailPair_injective {n : ℕ} : Function.Injective (tailPair (n := n)) := by
  rintro ⟨⟨a, b⟩, _⟩ ⟨⟨c, d⟩, _⟩ h
  exact Subtype.ext (Prod.ext (Fin.succ_injective _ (congrArg (fun x : Pair (n + 1) => x.1.1) h))
    (Fin.succ_injective _ (congrArg (fun x : Pair (n + 1) => x.1.2) h)))

private def restrictTail {n : ℕ} (m : Pair (n + 1) →₀ ℕ) : Pair n →₀ ℕ :=
  m.comapDomain tailPair tailPair_injective.injOn

private def headPair {n : ℕ} (j : Fin n) : Pair (n + 1) := ⟨(0, j.succ), Fin.succ_pos j⟩

private lemma forkless_restrictTail {n : ℕ} {m : Pair (n + 1) →₀ ℕ} (hm : Forkless m) :
    Forkless (restrictTail m) := fun i j l hij hjl => by
  simpa [restrictTail, tailPair] using hm i.succ j.succ l.succ
    (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjl)

private lemma forkless_head_decomp {n : ℕ} {m : Pair (n + 1) →₀ ℕ} (hm : Forkless m) :
    ((∀ j : Fin n, m (headPair j) = 0) ∧ m = (restrictTail m).mapDomain tailPair) ∨
    (∃ (j : Fin n), 0 < m (headPair j) ∧ (∀ l : Fin n, l ≠ j → m (headPair l) = 0) ∧
      m = Finsupp.single (headPair j) (m (headPair j)) + (restrictTail m).mapDomain tailPair) := by
  classical
  have hnone : ∀ (l : Fin n) (hab : (0 : Fin (n + 1)) < l.succ),
      (⟨(0, l.succ), hab⟩ : Pair (n + 1)) ∉ Set.range (tailPair (n := n)) := by
    rintro l hab ⟨q, hq⟩
    exact Fin.succ_ne_zero q.1.1 (congrArg (fun x : Pair (n + 1) => x.1.1) hq)
  by_cases h0 : ∀ j : Fin n, m (headPair j) = 0
  · refine Or.inl ⟨h0, ?_⟩
    ext ⟨⟨a, b⟩, hab⟩
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl 0)
      | succ l => rw [Finsupp.mapDomain_of_notMem_range _ _ (hnone l hab)]; exact h0 l
    | succ a' => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' =>
        let q : Pair n := ⟨(a', b'), Fin.succ_lt_succ_iff.mp hab⟩
        have hq : tailPair q = ⟨(a'.succ, b'.succ), hab⟩ := rfl
        rw [← hq, Finsupp.mapDomain_apply tailPair_injective]; simp [restrictTail]
  · push Not at h0; obtain ⟨j, hj⟩ := h0
    have hother : ∀ l : Fin n, l ≠ j → m (headPair l) = 0 := fun l hlj => by
      rcases lt_trichotomy j l with hjl | rfl | hlj'
      · exact (hm 0 j.succ l.succ (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjl)).resolve_left hj
      · exact absurd rfl hlj
      · exact (hm 0 l.succ j.succ (Fin.succ_pos l) (Fin.succ_lt_succ_iff.mpr hlj')).resolve_right hj
    refine Or.inr ⟨j, Nat.pos_of_ne_zero hj, hother, ?_⟩
    ext ⟨⟨a, b⟩, hab⟩
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl 0)
      | succ l =>
        rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (hnone l hab), add_zero]
        by_cases hlj : l = j
        · subst hlj; simp [headPair]
        · have hne : headPair j ≠ (⟨(0, l.succ), hab⟩ : Pair (n + 1)) :=
            fun h => hlj (Fin.succ_injective _ (congrArg (fun x : Pair (n + 1) => x.1.2) h)).symm
          rw [Finsupp.single_eq_of_ne hne.symm]
          exact hother l hlj
    | succ a' => cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' =>
        let q : Pair n := ⟨(a', b'), Fin.succ_lt_succ_iff.mp hab⟩
        have hq : tailPair q = ⟨(a'.succ, b'.succ), hab⟩ := rfl
        have hne : headPair j ≠ tailPair q := fun h => Fin.succ_ne_zero q.1.1 (congrArg (fun x : Pair (n + 1) => x.1.1) h.symm)
        rw [← hq, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, zero_add,
          Finsupp.mapDomain_apply tailPair_injective]; simp [restrictTail]

private lemma invLoc_forkless_linear_indep :
    ∀ (n : ℕ) (k : Type) [CommRing k] (g : PolyX k n),
      (∀ m ∈ g.support, Forkless m) → invLocEval g = 0 → g = 0 := by
  intro n; induction n with
  | zero =>
    intro k _ g _ hg
    have : IsEmpty (Pair 0) := ⟨fun p => Fin.elim0 p.1.1⟩
    have hgC : g = MvPolynomial.C (g.coeff 0) := by ext m; rw [Subsingleton.elim m 0]; simp
    rw [hgC, invLocEval, MvPolynomial.aeval_C] at hg
    have hc : g.coeff 0 = 0 := MvPolynomial.C_injective (Fin 0) k <|
      (IsLocalization.injective (OrlikTeraoLoc k 0) (diffSubmonoid_le_nonZeroDivisors 0)) <| by
        simpa [IsScalarTower.algebraMap_apply k (PolyS k 0) (OrlikTeraoLoc k 0)] using hg
    rw [hgC, hc, map_zero]
  | succ n ih =>
    intro k _ g hgf hgeval; classical
    let φ0 : PolyS k n →+* OrlikTeraoLoc k n := algebraMap _ _
    let φ1 : PolyS k (n + 1) →+* OrlikTeraoLoc k (n + 1) := algebraMap _ _
    let tailPolyS : PolyS k n →ₐ[k] PolyS k (n + 1) := MvPolynomial.rename Fin.succ
    have htail_unit : ∀ y : diffSubmonoid k n, IsUnit (φ1 (tailPolyS y.1)) := fun ⟨y, hy⟩ => by
      refine Submonoid.closure_induction (motive := fun x _ => IsUnit (φ1 (tailPolyS x)))
        ?_ (by simp) (fun _ _ _ _ ha hb => by simp only [map_mul]; exact ha.mul hb) hy
      rintro _ ⟨p, rfl⟩
      have htp : tailPolyS (diffPair p) = diffPair (tailPair p) := by
        simp [tailPolyS, diffPair, tailPair]
      rw [htp]
      exact IsLocalization.map_units (OrlikTeraoLoc k (n + 1)) (diffEl (k := k) (tailPair p))
    let tailLoc : OrlikTeraoLoc k n →ₐ[k] OrlikTeraoLoc k (n + 1) :=
      IsLocalization.liftAlgHom (S := OrlikTeraoLoc k n) (M := diffSubmonoid k n)
        (f := (IsScalarTower.toAlgHom k (PolyS k (n + 1)) (OrlikTeraoLoc k (n + 1))).comp tailPolyS) htail_unit
    have htailLoc_S : ∀ x : PolyS k n, tailLoc (φ0 x) = φ1 (tailPolyS x) := fun x =>
      IsLocalization.lift_eq (M := diffSubmonoid k n) htail_unit x
    have htailLoc_inv : ∀ p : Pair n, tailLoc (invLocGen p) = invLocGen (tailPair p) := fun p => by
      have hu : IsUnit (φ1 (diffPair (tailPair p))) :=
        IsLocalization.map_units (OrlikTeraoLoc k (n + 1)) (diffEl (k := k) (tailPair p))
      apply hu.mul_left_cancel
      have htp : diffPair (tailPair p) = tailPolyS (diffPair p) := by
        simp [tailPolyS, diffPair, tailPair]
      have h1 : φ1 (diffPair (tailPair p)) * tailLoc (invLocGen p) = tailLoc (φ0 (diffPair p) * invLocGen p) := by
        rw [map_mul, htailLoc_S, htp]
      have e0 : φ0 (diffPair p) * invLocGen p = 1 := by
        rw [invLocGen, Localization.mk_eq_mk']
        have h := IsLocalization.mk'_spec' (OrlikTeraoLoc k n) (1 : PolyS k n) (diffEl (k := k) p)
        rw [map_one] at h; exact h
      have e1 : φ1 (diffPair (tailPair p)) * invLocGen (tailPair p) = 1 := by
        rw [invLocGen, Localization.mk_eq_mk']
        have h := IsLocalization.mk'_spec' (OrlikTeraoLoc k (n + 1)) (1 : PolyS k (n + 1))
          (diffEl (k := k) (tailPair p))
        rw [map_one] at h; exact h
      rw [h1, e0, map_one, e1]
    have htailLoc_eval : ∀ h : PolyX k n,
        tailLoc (invLocEval h) = invLocEval (MvPolynomial.rename tailPair h) := fun h => by
      induction h using MvPolynomial.induction_on with
      | C c => simp [invLocEval]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a p ha =>
        rw [map_mul, map_mul, map_mul, map_mul, ha, MvPolynomial.rename_X]
        congr 1
        simp only [invLocEval, MvPolynomial.aeval_X, htailLoc_inv]
    let evalX0 : Polynomial (OrlikTeraoLoc k n) →ₐ[k] OrlikTeraoLoc k (n + 1) :=
      Polynomial.eval₂AlgHom tailLoc (φ1 (MvPolynomial.X 0)) (fun _ => Commute.all _ _)
    have hevalX0_inj : Function.Injective evalX0 := by
      rw [injective_iff_map_eq_zero]; intro Q hQ
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (diffSubmonoid k n) Q.support (fun i => Q.coeff i)
      choose c hc using fun i (hi : i ∈ Q.support) => hb i hi
      let Q0 : Polynomial (PolyS k n) := ∑ i ∈ Q.support.attach, Polynomial.monomial i.1 (c i.1 i.2)
      have hQ0 : Q0.map φ0 = Polynomial.C (φ0 b.1) * Q := by
        ext i; simp only [Q0, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
        by_cases hi : i ∈ Q.support
        · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg (fun h => hj (Subtype.ext h))) (by simp)]
          simp only [↓reduceIte]; exact (hc i hi).trans (Algebra.smul_def _ _)
        · rw [Finset.sum_eq_zero fun j _ => if_neg (fun h : j.1 = i => hi (h ▸ j.2))]
          simp [Polynomial.notMem_support_iff.mp hi]
      let p : PolyS k (n + 1) := (MvPolynomial.finSuccEquiv k n).symm Q0
      have hp_img : φ1 p = evalX0 (Q0.map φ0) := by
        have hcomp : (evalX0.toRingHom.comp (Polynomial.mapRingHom φ0)).comp (MvPolynomial.finSuccEquiv k n).toRingHom = φ1 := by
          apply MvPolynomial.ringHom_ext
          · intro r
            change evalX0 (Polynomial.map φ0 (MvPolynomial.finSuccEquiv k n (MvPolynomial.C r))) = φ1 (MvPolynomial.C r)
            have hC : MvPolynomial.finSuccEquiv k n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
              simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using
                (MvPolynomial.finSuccEquiv k n).commutes r
            rw [hC, Polynomial.map_C]
            simp only [evalX0, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
              htailLoc_S, tailPolyS, MvPolynomial.rename_C]
          · intro j; cases j using Fin.cases with
            | zero =>
              change evalX0 (Polynomial.map φ0 (MvPolynomial.finSuccEquiv k n (MvPolynomial.X 0))) = φ1 (MvPolynomial.X 0)
              rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
              simp [evalX0]
            | succ j =>
              change evalX0 (Polynomial.map φ0 (MvPolynomial.finSuccEquiv k n (MvPolynomial.X j.succ))) = φ1 (MvPolynomial.X j.succ)
              rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
              simp [evalX0, htailLoc_S, tailPolyS]
        simpa [p] using (congrArg (fun f => f p) hcomp).symm
      rw [hQ0, map_mul, hQ, mul_zero] at hp_img
      have hp0 : p = 0 := IsLocalization.injective (OrlikTeraoLoc k (n + 1)) (diffSubmonoid_le_nonZeroDivisors (n + 1)) (by simpa [φ1] using hp_img)
      have hQ0_zero : Q0 = 0 := by simpa [p] using congrArg (MvPolynomial.finSuccEquiv k n) hp0
      rw [hQ0_zero, Polynomial.map_zero] at hQ0
      exact (Polynomial.isUnit_C.mpr (IsLocalization.map_units (OrlikTeraoLoc k n) b)).mul_left_cancel (by simpa using hQ0.symm)
    let E : Fin n → ℕ := fun j => g.support.sup (fun m => m (headPair j))
    let g0 : PolyX k n := ∑ m ∈ g.support.filter (fun m => ∀ j : Fin n, m (headPair j) = 0), MvPolynomial.monomial (restrictTail m) (g.coeff m)
    let gje : Fin n → ℕ → PolyX k n := fun j e => ∑ m ∈ g.support.filter (fun m => m (headPair j) = e), MvPolynomial.monomial (restrictTail m) (g.coeff m)
    let s : Fin n → OrlikTeraoLoc k n := fun j => φ0 (MvPolynomial.X j)
    let Q : Polynomial (OrlikTeraoLoc k n) :=
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (s j)) ^ E j) * Polynomial.C (invLocEval g0) +
      ∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j),
        (Polynomial.X - Polynomial.C (s j)) ^ (E j - e) *
          (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (s l)) ^ E l) * Polynomial.C (invLocEval (gje j e))
    have hQ_eval : evalX0 Q = 0 := by
      have hX_sub : ∀ j : Fin n, evalX0 (Polynomial.X - Polynomial.C (s j)) = φ1 (diffPair (headPair j)) := fun j => by
        simp [evalX0, s, htailLoc_S, tailPolyS, diffPair, headPair, φ1]
      have hd_inv : ∀ j : Fin n, φ1 (diffPair (headPair j)) * invLocGen (headPair j) = 1 := fun j => by
        rw [invLocGen, Localization.mk_eq_mk']
        have h := IsLocalization.mk'_spec' (OrlikTeraoLoc k (n + 1)) (1 : PolyS k (n + 1))
          (diffEl (k := k) (headPair j))
        rw [map_one] at h; exact h
      have hpow_clear : ∀ (j : Fin n) (e : ℕ), e ≤ E j →
          φ1 (diffPair (headPair j)) ^ E j * invLocGen (headPair j) ^ e = φ1 (diffPair (headPair j)) ^ (E j - e) := fun j e he => by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, ← mul_pow, hd_inv, one_pow, mul_one]
      let Pprod := ∏ j : Fin n, φ1 (diffPair (headPair j)) ^ E j
      let fterm := fun m : Pair (n + 1) →₀ ℕ => Pprod * invLocEval (MvPolynomial.monomial m (g.coeff m))
      have hterm0 : evalX0 ((∏ j : Fin n, (Polynomial.X - Polynomial.C (s j)) ^ E j) * Polynomial.C (invLocEval g0)) =
          ∑ m ∈ g.support.filter (fun m => ∀ j : Fin n, m (headPair j) = 0), fterm m := by
        simp only [map_mul, map_prod, map_pow, hX_sub, evalX0, Polynomial.eval₂AlgHom_apply,
          Polynomial.eval₂_C, AlgHom.coe_toRingHom]
        rw [htailLoc_eval]; dsimp only [g0]; rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases forkless_head_decomp (hgf m (Finset.mem_filter.mp hm).1) with ⟨_, hmeq⟩ | ⟨j, hj, _⟩
        · rw [MvPolynomial.rename_monomial, ← hmeq]
        · exact absurd ((Finset.mem_filter.mp hm).2 j) (ne_of_gt hj)
      have hterm1 : evalX0 (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j), (Polynomial.X - Polynomial.C (s j)) ^ (E j - e) *
          (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (s l)) ^ E l) * Polynomial.C (invLocEval (gje j e))) =
          ∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j), ∑ m ∈ g.support.filter (fun m => m (headPair j) = e), fterm m := by
        simp only [map_sum, map_mul, map_prod, map_pow, hX_sub, evalX0, Polynomial.eval₂AlgHom_apply,
          Polynomial.eval₂_C, AlgHom.coe_toRingHom]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
        have heE : e ≤ E j := (Finset.mem_Icc.mp he).2
        rw [htailLoc_eval]; dsimp only [gje]; rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hme : m (headPair j) = e := (Finset.mem_filter.mp hm).2
        rcases forkless_head_decomp (hgf m (Finset.mem_filter.mp hm).1) with ⟨hm0, _⟩ | ⟨j', hj', hother, hmeq⟩
        · exfalso; have := hm0 j; have := (Finset.mem_Icc.mp he).1; omega
        · have hjj' : j' = j := by by_contra hne; have := hother j (Ne.symm hne); have := (Finset.mem_Icc.mp he).1; omega
          subst j'; rw [hme] at hmeq
          have hmono : MvPolynomial.monomial m (g.coeff m) = MvPolynomial.X (headPair j) ^ e *
              MvPolynomial.rename tailPair (MvPolynomial.monomial (restrictTail m) (g.coeff m)) := by
            rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, ← hmeq]
          dsimp only [fterm]
          rw [hmono, map_mul, map_pow, invLocEval, MvPolynomial.aeval_X]
          have hPprod : Pprod = φ1 (diffPair (headPair j)) ^ E j * ∏ l ∈ Finset.univ.erase j, φ1 (diffPair (headPair l)) ^ E l :=
            (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
          rw [hPprod, ← hpow_clear j e heE]
          ring
      have hpart : (∑ m ∈ g.support.filter (fun m => ∀ j : Fin n, m (headPair j) = 0), fterm m) +
          ∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j), ∑ m ∈ g.support.filter (fun m => m (headPair j) = e), fterm m =
          ∑ m ∈ g.support, fterm m := by
        have hswap : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j), ∑ m ∈ g.support.filter (fun m => m (headPair j) = e), fterm m) =
            ∑ m ∈ g.support.filter (fun m => ¬ ∀ j : Fin n, m (headPair j) = 0), fterm m := by
          simp_rw [Finset.sum_filter, Finset.sum_comm (s := Finset.Icc _ _)]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm => ?_
          by_cases hm_all : ∀ j : Fin n, m (headPair j) = 0
          · have hnot : ¬ (¬ ∀ j : Fin n, m (headPair j) = 0) := not_not.mpr hm_all
            rw [if_neg hnot]
            exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e he =>
              if_neg (by rw [hm_all j]; have := (Finset.mem_Icc.mp he).1; omega)
          · rw [if_pos hm_all]
            rcases forkless_head_decomp (hgf m hm) with ⟨h0, _⟩ | ⟨j, hj, hother, _⟩
            · exact absurd h0 hm_all
            · have hjE : m (headPair j) ∈ Finset.Icc 1 (E j) :=
                Finset.mem_Icc.mpr ⟨hj, Finset.le_sup (f := fun m => m (headPair j)) hm⟩
              rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun e he =>
                if_neg (by rw [hother j' hj']; have := (Finset.mem_Icc.mp he).1; omega)) (by simp)]
              exact Finset.sum_eq_single (m (headPair j)) (fun e _ he => if_neg he.symm) (fun h => absurd hjE h) |>.trans (if_pos rfl)
        rw [hswap, Finset.sum_filter_add_sum_filter_not]
      have hfull : Pprod * invLocEval g = 0 := by rw [hgeval, mul_zero]
      rw [← hfull, MvPolynomial.as_sum g, map_sum, Finset.mul_sum, ← hpart, ← hterm0, ← hterm1, map_add]
    have hQ0 : Q = 0 := hevalX0_inj (hQ_eval.trans (map_zero evalX0).symm)
    have hE0 : ∀ j : Fin n, E j = 0 := fun j => by
      by_contra hne; have hEpos : 0 < E j := Nat.pos_of_ne_zero hne
      have hev := congrArg (Polynomial.eval (s j)) hQ0
      rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod] at hev
      have hfirst : (∏ i : Fin n, Polynomial.eval (s j) ((Polynomial.X - Polynomial.C (s i)) ^ E i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Polynomial.eval_pow, zero_pow (Nat.ne_of_gt hEpos)])
      rw [hfirst, zero_mul, zero_add, Polynomial.eval_finsetSum] at hev
      have hsingle : ∀ j' : Fin n, ∀ e ∈ Finset.Icc 1 (E j'),
          Polynomial.eval (s j) ((Polynomial.X - Polynomial.C (s j')) ^ (E j' - e) *
            (∏ l ∈ Finset.univ.erase j', (Polynomial.X - Polynomial.C (s l)) ^ E l) * Polynomial.C (invLocEval (gje j' e))) =
          if j' = j ∧ e = E j then (∏ l ∈ Finset.univ.erase j, (s j - s l) ^ E l) * invLocEval (gje j (E j)) else 0 := by
        intro j' e he; split_ifs with hcond
        · rcases hcond with ⟨rfl, rfl⟩
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, Nat.sub_self, pow_zero, one_mul,
            Polynomial.eval_prod, Polynomial.eval_C]
          congr 1; refine Finset.prod_congr rfl fun l _ => ?_
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        · by_cases hjj : j' = j
          · subst hjj; have hlt : 0 < E j' - e := Nat.sub_pos_of_lt (lt_of_le_of_ne (Finset.mem_Icc.mp he).2 (fun h => hcond ⟨rfl, h⟩))
            rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (Nat.ne_of_gt hlt),
              zero_mul, zero_mul]
          · have hprod0 : (∏ l ∈ Finset.univ.erase j', Polynomial.eval (s j) ((Polynomial.X - Polynomial.C (s l)) ^ E l)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j⟩) (by
                rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                  sub_self, zero_pow (Nat.ne_of_gt hEpos)])
            rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod, hprod0, mul_zero, zero_mul]
      simp only [Polynomial.eval_finsetSum] at hev
      rw [Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun e he => hsingle j' e he] at hev
      rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun _ _ => if_neg fun h => hj' h.1)
        (fun h => absurd (Finset.mem_univ j) h)] at hev
      rw [Finset.sum_eq_single (E j) (fun e _ he => if_neg fun h => he h.2)
        (fun h => absurd (Finset.mem_Icc.mpr ⟨hEpos, le_rfl⟩) h)] at hev
      rw [if_pos ⟨rfl, rfl⟩] at hev
      have hunit_prod : IsUnit (∏ l ∈ Finset.univ.erase j, (s j - s l) ^ E l) := by
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun l hl => IsUnit.pow _ ?_
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hl).1 with hlt | hgt
        · rw [show s j - s l = -(φ0 (diffPair ⟨(l, j), hlt⟩)) by simp [s, diffPair, map_sub]]
          exact (IsLocalization.map_units (OrlikTeraoLoc k n) (diffEl (k := k) ⟨(l, j), hlt⟩)).neg
        · rw [show s j - s l = φ0 (diffPair ⟨(j, l), hgt⟩) by simp [s, diffPair, map_sub]]
          exact IsLocalization.map_units (OrlikTeraoLoc k n) (diffEl (k := k) ⟨(j, l), hgt⟩)
      have hgje0 : gje j (E j) = 0 := ih k (gje j (E j)) (fun m' hm' => by
        obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
        exact forkless_restrictTail (hgf m (Finset.mem_filter.mp hm).1))
        (hunit_prod.mul_left_cancel (by simpa using hev))
      have hsupp : g.support.Nonempty := by by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt; simp [E, hmt] at hne
      obtain ⟨m, hm_mem, hm_sup⟩ := Finset.exists_mem_eq_sup g.support hsupp (fun m => m (headPair j))
      have hm_eq_E : m (headPair j) = E j := hm_sup.symm
      have hcoeff : (gje j (E j)).coeff (restrictTail m) = g.coeff m := by
        simp only [gje, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_single m (fun m' hm' hm'ne => ?_) (fun h => absurd (Finset.mem_filter.mpr ⟨hm_mem, hm_eq_E⟩) h) |>.trans (if_pos rfl)
        rw [if_neg]; intro hrt; apply hm'ne
        have hm'E : m' (headPair j) = E j := (Finset.mem_filter.mp hm').2
        rcases forkless_head_decomp (hgf m' (Finset.mem_filter.mp hm').1) with ⟨h0, _⟩ | ⟨j1, _, ho1, heq1⟩
        · exact absurd (h0 j) (hm'E ▸ ne_of_gt hEpos)
        · rcases forkless_head_decomp (hgf m hm_mem) with ⟨h0, _⟩ | ⟨j2, _, ho2, heq2⟩
          · exact absurd (h0 j) (hm_eq_E ▸ ne_of_gt hEpos)
          · have hj1 : j1 = j := by by_contra hc; exact absurd (ho1 j (Ne.symm hc)) (hm'E ▸ ne_of_gt hEpos)
            have hj2 : j2 = j := by by_contra hc; exact absurd (ho2 j (Ne.symm hc)) (hm_eq_E ▸ ne_of_gt hEpos)
            subst j1; subst j2; rw [heq1, heq2, hm'E, hm_eq_E, hrt]
      rw [hgje0, MvPolynomial.coeff_zero] at hcoeff; exact MvPolynomial.mem_support_iff.mp hm_mem hcoeff.symm
    have hQeq : Q = Polynomial.C (invLocEval g0) := by
      dsimp only [Q]
      have h1 : (∏ j : Fin n, (Polynomial.X - Polynomial.C (s j)) ^ E j) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [hE0 j, pow_zero]
      have h2 : (∑ j : Fin n, ∑ e ∈ Finset.Icc 1 (E j),
          (Polynomial.X - Polynomial.C (s j)) ^ (E j - e) *
            (∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (s l)) ^ E l) *
            Polynomial.C (invLocEval (gje j e))) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [hE0 j, Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.sum_empty]
      rw [h1, one_mul, h2, add_zero]
    have hg0_zero : g0 = 0 := ih k g0 (fun m' hm' => by
      obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
      exact forkless_restrictTail (hgf m (Finset.mem_filter.mp hm).1))
      (Polynomial.C_inj.mp ((hQeq.symm.trans hQ0).trans Polynomial.C_0.symm))
    ext m; by_cases hm : m ∈ g.support
    · have hm0 : ∀ j : Fin n, m (headPair j) = 0 := fun j =>
        Nat.eq_zero_of_le_zero ((hE0 j) ▸ Finset.le_sup (f := fun m => m (headPair j)) hm)
      have hcoeff : g0.coeff (restrictTail m) = g.coeff m := by
        simp only [g0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_single m (fun m' hm' hm'ne => ?_) (fun h => absurd (Finset.mem_filter.mpr ⟨hm, hm0⟩) h) |>.trans (if_pos rfl)
        rw [if_neg]; intro hrt; apply hm'ne
        rcases forkless_head_decomp (hgf m' (Finset.mem_filter.mp hm').1) with ⟨_, heq1⟩ | ⟨j, hj, _⟩
        · rcases forkless_head_decomp (hgf m hm) with ⟨_, heq2⟩ | ⟨j, hj, _⟩
          · rw [heq1, heq2, hrt]
          · exact absurd (hm0 j) (ne_of_gt hj)
        · exact absurd ((Finset.mem_filter.mp hm').2 j) (ne_of_gt hj)
      rw [hg0_zero, MvPolynomial.coeff_zero] at hcoeff; exact hcoeff.symm
    · exact MvPolynomial.notMem_support_iff.mp hm

private lemma zero_params_forkless_linear_indep {k : Type} [CommRing k] {n : ℕ} (g : PolyX k n)
    (hgf : ∀ m ∈ g.support, Forkless m) (hg : mapToLoc (k := k) (n := n) 0 0 g = 0) : g = 0 := by
  classical
  let φB : PolyS k n →+* AllLoc k n := algebraMap _ _
  let φL : PolyS k n →+* OrlikTeraoLoc k n := algebraMap _ _
  have hle : diffSubmonoid k n ≤ allGenSubmonoid k n := Submonoid.closure_mono Set.subset_union_right
  let toB : OrlikTeraoLoc k n →ₐ[k] AllLoc k n :=
    IsLocalization.liftAlgHom (S := OrlikTeraoLoc k n) (M := diffSubmonoid k n)
      (f := IsScalarTower.toAlgHom k (PolyS k n) (AllLoc k n))
      (fun y => IsLocalization.map_units (AllLoc k n) ⟨y.1, hle y.2⟩)
  have htoB_S : ∀ x : PolyS k n, toB (φL x) = φB x := fun x =>
    IsLocalization.lift_eq (M := diffSubmonoid k n)
      (fun y => IsLocalization.map_units (AllLoc k n) ⟨y.1, hle y.2⟩) x
  have htoB_inj : Function.Injective toB := by
    rw [injective_iff_map_eq_zero]; intro x hx
    induction x using Localization.induction_on with
    | H y =>
      rcases y with ⟨a, d⟩
      have h1 : toB (Localization.mk a d) * φB d.1 = toB (Localization.mk a d * φL d.1) := by
        rw [map_mul, htoB_S]
      have hspec : Localization.mk a d * φL d.1 = φL a := by
        rw [mul_comm, Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' (OrlikTeraoLoc k n) a d
      rw [hx, zero_mul, hspec, htoB_S] at h1
      have hmul : φB a = φB 0 := by rw [map_zero]; exact h1.symm
      have ha0 : a = 0 := IsLocalization.injective (AllLoc k n) (allGenSubmonoid_le_nonZeroDivisors n) hmul
      simp [ha0, Localization.mk_zero]
  let negInv : PolyS k n →ₐ[k] AllLoc k n := MvPolynomial.aeval fun i => Localization.mk (-1) (allXEl i)
  have hdiff_id : ∀ p : Pair n, negInv (diffPair p) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2) = φB (diffPair p) := by
    rintro ⟨⟨i, j⟩, _⟩
    simp only [negInv, diffPair, map_sub, MvPolynomial.aeval_X, Localization.mk_eq_mk', map_mul]
    have ei : φB (MvPolynomial.X i) * IsLocalization.mk' (AllLoc k n) (-1 : PolyS k n) (allXEl i) = φB (-1) :=
      IsLocalization.mk'_spec' (AllLoc k n) (-1 : PolyS k n) (allXEl i)
    have ej : φB (MvPolynomial.X j) * IsLocalization.mk' (AllLoc k n) (-1 : PolyS k n) (allXEl j) = φB (-1) :=
      IsLocalization.mk'_spec' (AllLoc k n) (-1 : PolyS k n) (allXEl j)
    calc (IsLocalization.mk' (AllLoc k n) (-1) (allXEl i) - IsLocalization.mk' (AllLoc k n) (-1) (allXEl j)) *
          (φB (MvPolynomial.X i) * φB (MvPolynomial.X j))
        = (φB (MvPolynomial.X i) * IsLocalization.mk' (AllLoc k n) (-1) (allXEl i)) * φB (MvPolynomial.X j) -
          (φB (MvPolynomial.X j) * IsLocalization.mk' (AllLoc k n) (-1) (allXEl j)) * φB (MvPolynomial.X i) := by ring
      _ = φB (-1) * φB (MvPolynomial.X j) - φB (-1) * φB (MvPolynomial.X i) := by rw [ei, ej]
      _ = φB (MvPolynomial.X i) - φB (MvPolynomial.X j) := by simp [map_neg, map_one]; ring
  have hnegInv_unit : ∀ y : diffSubmonoid k n, IsUnit (negInv y.1) := fun ⟨y, hy⟩ => by
    refine Submonoid.closure_induction (motive := fun x _ => IsUnit (negInv x))
      ?_ (by simp) (fun _ _ _ _ ha hb => by simp only [map_mul]; exact ha.mul hb) hy
    rintro _ ⟨p, rfl⟩
    exact isUnit_of_mul_isUnit_left ((hdiff_id p).symm ▸ IsLocalization.map_units (AllLoc k n) (allDiffEl p))
  let invMap : OrlikTeraoLoc k n →ₐ[k] AllLoc k n :=
    IsLocalization.liftAlgHom (S := OrlikTeraoLoc k n) (M := diffSubmonoid k n) (f := negInv) hnegInv_unit
  have hinvMap_S : ∀ x : PolyS k n, invMap (φL x) = negInv x := fun x =>
    IsLocalization.lift_eq (M := diffSubmonoid k n) hnegInv_unit x
  have hinv_gen : ∀ p : Pair n, invMap (imgGen 0 0 p.2) = toB (invLocGen p) := fun p => by
    have hu : IsUnit (invMap (φL (diffPair p))) := by
      rw [hinvMap_S]; exact hnegInv_unit (diffEl (k := k) p)
    let xEl : allGenSubmonoid k n := ⟨MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2,
      Submonoid.mul_mem _ (allXEl p.1.1).2 (allXEl p.1.2).2⟩
    apply (hu.mul (IsLocalization.map_units (AllLoc k n) xEl)).mul_left_cancel
    have hL : (invMap (φL (diffPair p)) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2)) * invMap (imgGen 0 0 p.2) =
        φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2) * invMap (φL (diffPair p) * imgGen 0 0 p.2) := by
      rw [map_mul invMap]; ring
    have he1 : φL (diffPair p) * imgGen 0 0 p.2 = φL (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2) := by
      rw [imgGen, Localization.mk_eq_mk']
      have hsp := IsLocalization.mk'_spec' (OrlikTeraoLoc k n)
        (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 + MvPolynomial.C (0 : k) * MvPolynomial.X p.1.2 + MvPolynomial.C (0 : k))
        (diffEl (k := k) p)
      simpa [φL, diffEl] using hsp
    have hneg_prod : invMap (φL (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2)) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2) = 1 := by
      have hi : invMap (φL (MvPolynomial.X p.1.1)) = Localization.mk (-1) (allXEl p.1.1) := by
        rw [hinvMap_S]; simp [negInv]
      have hj : invMap (φL (MvPolynomial.X p.1.2)) = Localization.mk (-1) (allXEl p.1.2) := by
        rw [hinvMap_S]; simp [negInv]
      rw [map_mul, map_mul, hi, hj, map_mul]
      simp only [Localization.mk_eq_mk']
      have ei : φB (MvPolynomial.X p.1.1) * IsLocalization.mk' (AllLoc k n) (-1 : PolyS k n) (allXEl p.1.1) = φB (-1) :=
        IsLocalization.mk'_spec' (AllLoc k n) (-1 : PolyS k n) (allXEl p.1.1)
      have ej : φB (MvPolynomial.X p.1.2) * IsLocalization.mk' (AllLoc k n) (-1 : PolyS k n) (allXEl p.1.2) = φB (-1) :=
        IsLocalization.mk'_spec' (AllLoc k n) (-1 : PolyS k n) (allXEl p.1.2)
      calc (IsLocalization.mk' (AllLoc k n) (-1) (allXEl p.1.1) * IsLocalization.mk' (AllLoc k n) (-1) (allXEl p.1.2)) *
            (φB (MvPolynomial.X p.1.1) * φB (MvPolynomial.X p.1.2))
          = (φB (MvPolynomial.X p.1.1) * IsLocalization.mk' (AllLoc k n) (-1) (allXEl p.1.1)) *
            (φB (MvPolynomial.X p.1.2) * IsLocalization.mk' (AllLoc k n) (-1) (allXEl p.1.2)) := by ring
        _ = φB (-1) * φB (-1) := by rw [ei, ej]
        _ = 1 := by simp [map_neg, map_one]; ring
    have hdiff_id' : invMap (φL (diffPair p)) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2) = φB (diffPair p) := by
      rw [hinvMap_S]; exact hdiff_id p
    have he2 : φB (diffPair p) * toB (invLocGen p) = 1 := by
      have e : φL (diffPair p) * invLocGen p = 1 := by
        rw [invLocGen, Localization.mk_eq_mk']
        have h := IsLocalization.mk'_spec' (OrlikTeraoLoc k n) (1 : PolyS k n) (diffEl (k := k) p)
        rw [map_one] at h; exact h
      have hbe := congrArg toB e
      rw [map_mul, htoB_S, map_one] at hbe
      exact hbe
    change (invMap (φL (diffPair p)) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2)) * invMap (imgGen 0 0 p.2) =
        (invMap (φL (diffPair p)) * φB (MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2)) * toB (invLocGen p)
    rw [hL, he1, mul_comm (φB _), hneg_prod, hdiff_id', he2]
  have hcomp_all : ∀ h : PolyX k n, toB (invLocEval h) = invMap (mapToLoc 0 0 h) := fun h => by
    induction h using MvPolynomial.induction_on with
    | C c => simp [invLocEval, mapToLoc]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a p ha =>
      rw [map_mul, map_mul, map_mul, map_mul, ha]
      simp only [invLocEval, mapToLoc, MvPolynomial.aeval_X, hinv_gen]
  have hcomp := hcomp_all g
  rw [hg, map_zero] at hcomp
  exact invLoc_forkless_linear_indep n k g hgf (htoB_inj (hcomp.trans (map_zero toB).symm))

private lemma laurent_coeff_mul_of_degBound {R : Type*} [CommRing R]
    {f g : LaurentPolynomial R} {d₁ d₂ : ℤ}
    (hf : ∀ n : ℤ, d₁ < n → f.coeff n = 0) (hg : ∀ n : ℤ, d₂ < n → g.coeff n = 0) :
    (∀ n : ℤ, d₁ + d₂ < n → (f * g).coeff n = 0) ∧
      (f * g).coeff (d₁ + d₂) = f.coeff d₁ * g.coeff d₂ := by
  classical
  have hmul : ∀ m : ℤ, (f * g).coeff m =
      ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, if a + b = m then f.coeff a * g.coeff b else 0 := fun m => by
    simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  constructor
  · intro m hm; rw [hmul m]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    split_ifs with hab
    · have ha' : a ≤ d₁ := not_lt.mp fun h => (Finsupp.mem_support_iff.mp ha) (hf a h)
      have hb' : b ≤ d₂ := not_lt.mp fun h => (Finsupp.mem_support_iff.mp hb) (hg b h)
      omega
    · rfl
  · rw [hmul (d₁ + d₂)]
    have hsum : (∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, if a + b = d₁ + d₂ then f.coeff a * g.coeff b else 0) =
        ∑ a ∈ insert d₁ f.coeff.support, ∑ b ∈ insert d₂ g.coeff.support, if a + b = d₁ + d₂ then f.coeff a * g.coeff b else 0 := by
      rw [← Finset.sum_subset (Finset.subset_insert d₁ f.coeff.support) (fun a _ ha => by simp [Finsupp.notMem_support_iff.mp ha])]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.sum_subset (Finset.subset_insert d₂ g.coeff.support)
        (fun b _ hb => by simp [Finsupp.notMem_support_iff.mp hb]))
    rw [hsum]
    have hdiag : ∀ a ∈ insert d₁ f.coeff.support, ∀ b ∈ insert d₂ g.coeff.support,
        (if a + b = d₁ + d₂ then f.coeff a * g.coeff b else 0) =
          if a = d₁ ∧ b = d₂ then f.coeff d₁ * g.coeff d₂ else 0 := fun a _ b _ => by
      split_ifs with h1 h2 h2
      · rcases h2 with ⟨rfl, rfl⟩; rfl
      · by_cases ha0 : f.coeff a = 0; · simp [ha0]
        by_cases hb0 : g.coeff b = 0; · simp [hb0]
        have ha' : a ≤ d₁ := not_lt.mp fun h => ha0 (hf a h)
        have hb' : b ≤ d₂ := not_lt.mp fun h => hb0 (hg b h)
        exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hdiag a ha b hb]
    rw [Finset.sum_eq_single d₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => if_neg fun h => ha h.1)
      (fun h => absurd (Finset.mem_insert_self d₁ _) h)]
    rw [Finset.sum_eq_single d₂ (fun b _ hb => if_neg fun h => hb h.2)
      (fun h => absurd (Finset.mem_insert_self d₂ _) h)]
    simp

private def monDeg {n : ℕ} (m : Pair n →₀ ℕ) : ℕ := m.sum fun _ c => c

private lemma monDeg_add {n : ℕ} (m₁ m₂ : Pair n →₀ ℕ) :
    monDeg (m₁ + m₂) = monDeg m₁ + monDeg m₂ := by
  classical exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monDeg_single {n : ℕ} (p : Pair n) (c : ℕ) : monDeg (Finsupp.single p c) = c := by
  classical simp [monDeg, Finsupp.sum_single_index]

private lemma forkless_linear_indep {k : Type} [CommRing k] {n : ℕ} (α β : k) :
    ∀ (D : ℕ) (g : PolyX k n), (∀ m ∈ g.support, Forkless m) →
      (∀ m ∈ g.support, monDeg m ≤ D) → mapToLoc α β g = 0 → g = 0 := by
  classical
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro g hgf hgD hg0
    let φ : PolyS k n →+* OrlikTeraoLoc k n := algebraMap _ _
    let scalePoly : PolyS k n →+* LaurentPolynomial (OrlikTeraoLoc k n) :=
      MvPolynomial.eval₂Hom (LaurentPolynomial.C.comp (algebraMap k (OrlikTeraoLoc k n)))
        (fun i => LaurentPolynomial.C (φ (MvPolynomial.X i)) * LaurentPolynomial.T 1)
    have hscale_unit : ∀ y : diffSubmonoid k n, IsUnit (scalePoly y.1) := fun ⟨y, hy⟩ => by
      refine Submonoid.closure_induction (motive := fun x _ => IsUnit (scalePoly x))
        ?_ (by simp) (fun _ _ _ _ ha hb => by simp only [map_mul]; exact ha.mul hb) hy
      rintro _ ⟨p, rfl⟩
      have heq : scalePoly (diffPair p) = LaurentPolynomial.C (φ (diffPair p)) * LaurentPolynomial.T 1 := by
        simp [scalePoly, diffPair, map_sub]; ring
      rw [heq]
      exact (IsUnit.map LaurentPolynomial.C (IsLocalization.map_units (OrlikTeraoLoc k n) (diffEl p))).mul
        (LaurentPolynomial.isUnit_T 1)
    let scaleHom :=
      IsLocalization.lift (S := OrlikTeraoLoc k n) (M := diffSubmonoid k n) hscale_unit
    have hscaleHom_S : ∀ x : PolyS k n, scaleHom (φ x) = scalePoly x := fun x =>
      IsLocalization.lift_eq (M := diffSubmonoid k n) hscale_unit x
    have hscaleHom_C : ∀ c : k, scaleHom (algebraMap k (OrlikTeraoLoc k n) c) =
        LaurentPolynomial.C (algebraMap k (OrlikTeraoLoc k n) c) := fun c => by
      have h1 : algebraMap k (OrlikTeraoLoc k n) c = φ (MvPolynomial.C c) := by
        simp [φ, IsScalarTower.algebraMap_apply k (PolyS k n) (OrlikTeraoLoc k n), MvPolynomial.algebraMap_eq]
      rw [h1, hscaleHom_S]
      simp [scalePoly, h1]
    have hgen_deg : ∀ p : Pair n,
        (∀ d : ℤ, 1 < d → (scaleHom (imgGen α β p.2)).coeff d = 0) ∧
          (scaleHom (imgGen α β p.2)).coeff 1 = imgGen 0 0 p.2 := by
      intro p; rcases p with ⟨⟨i, j⟩, hij⟩
      let dL := φ (diffPair ⟨(i, j), hij⟩)
      have hdu : IsUnit (LaurentPolynomial.C dL * LaurentPolynomial.T 1) :=
        (IsUnit.map LaurentPolynomial.C (IsLocalization.map_units (OrlikTeraoLoc k n) (diffEl (k := k) ⟨(i, j), hij⟩))).mul
          (LaurentPolynomial.isUnit_T 1)
      have hdecomp : scaleHom (imgGen α β hij) =
          LaurentPolynomial.C (imgGen 0 0 hij) * LaurentPolynomial.T 1 +
          LaurentPolynomial.C (Localization.mk (MvPolynomial.C β * MvPolynomial.X j) (diffEl (k := k) ⟨(i, j), hij⟩)) +
          LaurentPolynomial.C (Localization.mk (MvPolynomial.C α) (diffEl (k := k) ⟨(i, j), hij⟩)) * LaurentPolynomial.T (-1) := by
        apply hdu.mul_left_cancel
        have hs : scaleHom (φ (diffPair ⟨(i, j), hij⟩)) = LaurentPolynomial.C dL * LaurentPolynomial.T 1 := by
          rw [hscaleHom_S]; simp [scalePoly, φ, dL, diffPair, map_sub]; ring
        have hm : φ (diffPair ⟨(i, j), hij⟩) * imgGen α β hij =
            φ (MvPolynomial.X i * MvPolynomial.X j + MvPolynomial.C β * MvPolynomial.X j + MvPolynomial.C α) := by
          rw [imgGen, Localization.mk_eq_mk']
          exact IsLocalization.mk'_spec' (OrlikTeraoLoc k n) _ (diffEl (k := k) ⟨(i, j), hij⟩)
        have hL : (LaurentPolynomial.C dL * LaurentPolynomial.T 1) * scaleHom (imgGen α β hij) =
            LaurentPolynomial.C (φ (MvPolynomial.X i * MvPolynomial.X j)) * LaurentPolynomial.T 2 +
            LaurentPolynomial.C (φ (MvPolynomial.C β * MvPolynomial.X j)) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (φ (MvPolynomial.C α)) := by
          rw [← hs, ← map_mul, hm, hscaleHom_S]
          have hC : ∀ c : k, scalePoly (MvPolynomial.C c) = LaurentPolynomial.C (φ (MvPolynomial.C c)) := fun c => by
            rw [← hscaleHom_S]; simpa [φ, IsScalarTower.algebraMap_apply k (PolyS k n) (OrlikTeraoLoc k n),
              MvPolynomial.algebraMap_eq] using hscaleHom_C c
          simp only [map_add, map_mul, hC, scalePoly, MvPolynomial.eval₂Hom_X']
          rw [show (2 : ℤ) = 1 + 1 by decide, LaurentPolynomial.T_add]; ring
        have e00 : dL * imgGen 0 0 hij = φ (MvPolynomial.X i * MvPolynomial.X j) := by
          rw [imgGen, Localization.mk_eq_mk']
          have hsp := IsLocalization.mk'_spec' (OrlikTeraoLoc k n)
            (MvPolynomial.X i * MvPolynomial.X j + MvPolynomial.C (0 : k) * MvPolynomial.X j + MvPolynomial.C (0 : k))
            (diffEl (k := k) ⟨(i, j), hij⟩)
          simpa [dL, φ, diffEl] using hsp
        have eb : dL * Localization.mk (MvPolynomial.C β * MvPolynomial.X j) (diffEl (k := k) ⟨(i, j), hij⟩) =
            φ (MvPolynomial.C β * MvPolynomial.X j) := by
          rw [Localization.mk_eq_mk']
          exact IsLocalization.mk'_spec' (OrlikTeraoLoc k n) _ (diffEl (k := k) ⟨(i, j), hij⟩)
        have ea : dL * Localization.mk (MvPolynomial.C α) (diffEl (k := k) ⟨(i, j), hij⟩) = φ (MvPolynomial.C α) := by
          rw [Localization.mk_eq_mk']
          exact IsLocalization.mk'_spec' (OrlikTeraoLoc k n) _ (diffEl (k := k) ⟨(i, j), hij⟩)
        rw [hL]
        calc LaurentPolynomial.C (φ (MvPolynomial.X i * MvPolynomial.X j)) * LaurentPolynomial.T 2 +
              LaurentPolynomial.C (φ (MvPolynomial.C β * MvPolynomial.X j)) * LaurentPolynomial.T 1 +
              LaurentPolynomial.C (φ (MvPolynomial.C α))
            = LaurentPolynomial.C (dL * imgGen 0 0 hij) * (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) +
              LaurentPolynomial.C (dL * Localization.mk (MvPolynomial.C β * MvPolynomial.X j) (diffEl (k := k) ⟨(i, j), hij⟩)) * LaurentPolynomial.T 1 +
              LaurentPolynomial.C (dL * Localization.mk (MvPolynomial.C α) (diffEl (k := k) ⟨(i, j), hij⟩)) * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
                rw [e00, eb, ea, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
          _ = (LaurentPolynomial.C dL * LaurentPolynomial.T 1) * _ := by
                simp only [map_mul]; ring
      rw [hdecomp]; constructor
      · intro d hd
        simp only [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.C_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        split_ifs <;> simp_all <;> omega
      · simp only [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.C_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        norm_num
    have hmon_deg : ∀ (m : Pair n →₀ ℕ) (c : k),
        (∀ d : ℤ, (monDeg m : ℤ) < d → (scaleHom (mapToLoc α β (MvPolynomial.monomial m c))).coeff d = 0) ∧
          (scaleHom (mapToLoc α β (MvPolynomial.monomial m c))).coeff (monDeg m) = mapToLoc 0 0 (MvPolynomial.monomial m c) := by
      intro m c
      induction m using Finsupp.induction generalizing c with
      | zero =>
        simp only [monDeg, Finsupp.sum_zero_index, Nat.cast_zero, MvPolynomial.monomial_zero',
          mapToLoc, MvPolynomial.aeval_C, hscaleHom_C, LaurentPolynomial.C_apply]
        exact ⟨fun d hd => by simp [ne_of_gt hd], by simp⟩
      | @single_add p a m hp ha ihm =>
        have h1 : ∀ (t : ℕ), (∀ d : ℤ, (t : ℤ) < d → (scaleHom (imgGen α β p.2 ^ t)).coeff d = 0) ∧
            (scaleHom (imgGen α β p.2 ^ t)).coeff t = imgGen 0 0 p.2 ^ t := fun t => by
          induction t with
          | zero =>
            rw [pow_zero, map_one, pow_zero, Nat.cast_zero]
            exact ⟨fun d hd => by
                rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, if_neg (ne_of_gt hd)],
              by
                rw [← map_one LaurentPolynomial.C, LaurentPolynomial.C_apply, if_pos rfl]⟩
          | succ t iht =>
            rw [pow_succ, map_mul, pow_succ]
            have hm := laurent_coeff_mul_of_degBound iht.1 (hgen_deg p).1
            have h2 := hm.2
            rw [iht.2, (hgen_deg p).2] at h2
            exact ⟨fun d hd => hm.1 d (by omega), by rwa [Nat.cast_add, Nat.cast_one]⟩
        have hm_eq : MvPolynomial.monomial (Finsupp.single p a + m) c = MvPolynomial.X p ^ a * MvPolynomial.monomial m c := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        rw [hm_eq, map_mul (mapToLoc α β), map_pow (mapToLoc α β), map_mul scaleHom,
          map_mul (mapToLoc 0 0), map_pow (mapToLoc 0 0), monDeg_add, monDeg_single, Nat.cast_add]
        have hx1 : mapToLoc α β (MvPolynomial.X p) = imgGen α β p.2 := MvPolynomial.aeval_X _ p
        have hx0 : mapToLoc (k := k) 0 0 (MvPolynomial.X p) = imgGen (k := k) 0 0 p.2 := MvPolynomial.aeval_X _ p
        rw [hx1, hx0]
        have hm_prod := laurent_coeff_mul_of_degBound (h1 a).1 (ihm c).1
        exact ⟨hm_prod.1, by rw [hm_prod.2, (h1 a).2, (ihm c).2]⟩
    let gTop : PolyX k n := ∑ m ∈ g.support.filter (fun m => monDeg m = D), MvPolynomial.monomial m (g.coeff m)
    have hgTop_eval : mapToLoc 0 0 gTop = 0 := by
      have hcoeffD : (scaleHom (mapToLoc α β g)).coeff D = mapToLoc 0 0 gTop := by
        conv_lhs => rw [MvPolynomial.as_sum g, map_sum, map_sum]
        have hsum_coeff : ∀ s : Finset (Pair n →₀ ℕ), ∀ F : (Pair n →₀ ℕ) → LaurentPolynomial (OrlikTeraoLoc k n),
            (∑ m ∈ s, F m).coeff D = ∑ m ∈ s, (F m).coeff D := fun s F => by
          induction s using Finset.induction with
          | empty => simp
          | @insert x s hx ihs => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ihs]; rfl
        dsimp only [gTop]
        rw [hsum_coeff, map_sum, ← Finset.sum_filter_add_sum_filter_not g.support (fun m => monDeg m = D)]
        have hrest : ∑ m ∈ g.support.filter (fun m => monDeg m ≠ D),
            (scaleHom (mapToLoc α β (MvPolynomial.monomial m (g.coeff m)))).coeff D = 0 :=
          Finset.sum_eq_zero fun m hm => (hmon_deg m (g.coeff m)).1 D
            (Int.ofNat_lt.mpr (lt_of_le_of_ne (hgD m (Finset.mem_filter.mp hm).1) (Finset.mem_filter.mp hm).2))
        rw [hrest, add_zero]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← (Finset.mem_filter.mp hm).2]; exact (hmon_deg m (g.coeff m)).2
      rw [← hcoeffD, hg0, map_zero]; rfl
    have hgTop0 : gTop = 0 := zero_params_forkless_linear_indep gTop (fun m hm => by
      obtain ⟨m', hm', hm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
      exact hgf m' (Finset.mem_filter.mp hm').1) hgTop_eval
    have hgTop_coeff : ∀ m ∈ g.support, monDeg m = D → False := fun m hm hmd => by
      have hm_mem : m ∈ g.support.filter (fun m => monDeg m = D) := Finset.mem_filter.mpr ⟨hm, hmd⟩
      have hc : gTop.coeff m = g.coeff m := by
        simp only [gTop, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine (Finset.sum_eq_single m (fun m' _ hne => if_neg hne)
          (fun h => absurd hm_mem h)).trans (if_pos rfl)
      rw [hgTop0, MvPolynomial.coeff_zero] at hc; exact MvPolynomial.mem_support_iff.mp hm hc.symm
    cases D with
    | zero =>
      ext m; by_cases hm : m ∈ g.support
      · exact absurd (Nat.eq_zero_of_le_zero (hgD m hm)) (hgTop_coeff m hm)
      · exact MvPolynomial.notMem_support_iff.mp hm
    | succ D' =>
      exact ih D' (Nat.lt_succ_self D') g hgf (fun m hm =>
        Nat.lt_succ_iff.mp (lt_of_le_of_ne (hgD m hm) (hgTop_coeff m hm))) hg0

end

end OMA.P_mo_324516

theorem OMA.solution : type_of% @OMA.S_mo_324516.main := by
  intro k _ α β n _
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, hgf, hfg⟩ := OMA.P_mo_324516.exists_forkless_rep (k := k) α β f
  have hmk : Ideal.Quotient.mk (OMA.S_mo_324516.subdivIdeal n α β) f =
      Ideal.Quotient.mk (OMA.S_mo_324516.subdivIdeal n α β) g := Ideal.Quotient.eq.mpr hfg
  rw [hmk] at hx ⊢
  have hg0 : OMA.S_mo_324516.mapToLoc α β g = 0 := by
    change Ideal.Quotient.lift (OMA.S_mo_324516.subdivIdeal n α β)
      (OMA.S_mo_324516.mapToLoc α β).toRingHom _ (Ideal.Quotient.mk _ g) = 0 at hx
    rwa [Ideal.Quotient.lift_mk] at hx
  have hg_zero : g = 0 := OMA.P_mo_324516.forkless_linear_indep α β
    (g.support.sup OMA.P_mo_324516.monDeg) g hgf (fun m hm => Finset.le_sup hm) hg0
  simp [hg_zero]
