import OMAStatements.S_mo_455832

open OMA.S_mo_455832 Polynomial

private lemma split_mem_E {K : Type*} [Field K] (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (c : K) (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    C c * ∏ i : Fin n, (X - C (a i)) ∈ E K n G := by
  let p : K[X] := C c * ∏ i : Fin n, (X - C (a i))
  have hmonic : (∏ i : Fin n, (X - C (a i)) : K[X]).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg_prod : (∏ i : Fin n, (X - C (a i)) : K[X]).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hp_deg : p.natDegree = n := by
    rw [natDegree_C_mul hc, hdeg_prod]
  have hp_ne : p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hmonic.ne_zero
  have hp_sep : p.Separable := by
    have hsep_prod : (∏ i : Fin n, (X - C (a i)) : K[X]).Separable :=
      Polynomial.separable_prod_X_sub_C_iff.mpr ha
    have hunit : IsUnit (C c : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    rw [Polynomial.Separable] at hsep_prod ⊢
    change IsCoprime (C c * ∏ i : Fin n, (X - C (a i)))
      (derivative (C c * ∏ i : Fin n, (X - C (a i))))
    rw [derivative_C_mul]
    exact (isCoprime_mul_unit_left_left hunit _ _).mpr
      ((isCoprime_mul_unit_left_right hunit _ _).mpr hsep_prod)
  let emb : K →+* p.SplittingField := algebraMap K p.SplittingField
  have hroot_mem : ∀ i : Fin n, emb (a i) ∈ p.rootSet p.SplittingField := by
    intro i
    rw [mem_rootSet_of_ne hp_ne]
    simp only [p, map_mul, aeval_C, map_prod, map_sub, aeval_X]
    have hzero : ∏ j : Fin n, (emb (a i) - emb (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    exact mul_eq_zero_of_right _ hzero
  have hroot_surj : ∀ y : p.rootSet p.SplittingField, ∃ i : Fin n, emb (a i) = y.1 := by
    intro ⟨y, hy⟩
    rw [mem_rootSet_of_ne hp_ne] at hy
    simp only [p, map_mul, aeval_C, map_prod, map_sub, aeval_X] at hy
    have hc' : emb c ≠ 0 := (map_ne_zero emb).mpr hc
    rcases mul_eq_zero.mp hy with h0 | hprod
    · exact absurd h0 hc'
    · rw [Finset.prod_eq_zero_iff] at hprod
      obtain ⟨i, _, hi⟩ := hprod
      exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  let r : Fin n ≃ p.rootSet p.SplittingField :=
    Equiv.ofBijective (fun i => ⟨emb (a i), hroot_mem i⟩) ⟨
      fun i j h => ha (emb.injective (congrArg Subtype.val h)),
      fun y => let ⟨i, hi⟩ := hroot_surj y; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨hp_deg, hp_sep, r, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
  change σ (algebraMap K p.SplittingField (a i)) = algebraMap K p.SplittingField (a i)
  exact σ.commutes (a i)

private lemma prod_coeff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (c : R) (a : Fin n → R) (j : ℕ) :
    φ ((C c * ∏ i : Fin n, (X - C (a i))).coeff j) =
      (C (φ c) * ∏ i : Fin n, (X - C (φ (a i)))).coeff j := by
  have hmap : (C c * ∏ i : Fin n, (X - C (a i))).map φ =
      C (φ c) * ∏ i : Fin n, (X - C (φ (a i))) := by
    simp [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub]
  rw [← Polynomial.coeff_map, hmap]

private lemma vieta_aeval {K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) (v : Fin (n + 1) → L) :
    MvPolynomial.aeval v
        (MvPolynomial.aeval
          (fun j : Fin (n + 1) =>
            (C (MvPolynomial.X 0) * ∏ i : Fin n, (X - C (MvPolynomial.X i.succ)) :
              (MvPolynomial (Fin (n + 1)) K)[X]).coeff j.val) F) =
      MvPolynomial.aeval
        (fun j : Fin (n + 1) => (C (v 0) * ∏ i : Fin n, (X - C (v i.succ))).coeff j.val) F := by
  have hcomp : (MvPolynomial.aeval v).comp
      (MvPolynomial.aeval (R := K) (S₁ := MvPolynomial (Fin (n + 1)) K)
        (fun j : Fin (n + 1) =>
          (C (MvPolynomial.X 0) * ∏ i : Fin n, (X - C (MvPolynomial.X i.succ)) :
            (MvPolynomial (Fin (n + 1)) K)[X]).coeff j.val)) =
      MvPolynomial.aeval
        (fun j : Fin (n + 1) => (C (v 0) * ∏ i : Fin n, (X - C (v i.succ))).coeff j.val) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    have h := prod_coeff_map (R := MvPolynomial (Fin (n + 1)) K) (S := L)
      (MvPolynomial.aeval v).toRingHom n (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ) j.val
    simpa using h
  exact AlgHom.congr_fun hcomp F

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  let R := MvPolynomial (Fin (n + 1)) K
  let P : R[X] := C (MvPolynomial.X 0) * ∏ i : Fin n, (X - C (MvPolynomial.X i.succ))
  let H : R := MvPolynomial.aeval (fun j : Fin (n + 1) => P.coeff j.val) F
  let V : R := MvPolynomial.X 0 *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (MvPolynomial.X i.succ - MvPolynomial.X j.succ)
  have hVH_zero : V * H = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, map_mul]
    by_cases hc : v 0 = 0
    · have hV0 : MvPolynomial.eval v V = 0 := by simp [V, hc]
      rw [hV0, zero_mul]
    · by_cases hinj : Function.Injective (fun i : Fin n => v i.succ)
      · have hH0 : MvPolynomial.eval v H = 0 := by
          have hev := vieta_aeval (L := K) n F v
          change MvPolynomial.aeval v H = _ at hev
          rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval] at hev
          rw [hev]
          exact hF _ (split_mem_E n G (v 0) hc (fun i => v i.succ) hinj)
        rw [hH0, mul_zero]
      · have hV0 : MvPolynomial.eval v V = 0 := by
          rw [Function.Injective] at hinj
          push Not at hinj
          obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
          have hpair : ∃ i' j' : Fin n, i' < j' ∧ v i'.succ = v j'.succ := by
            rcases lt_or_gt_of_ne hij_ne with hlt | hgt
            · exact ⟨i, j, hlt, hij_eq⟩
            · exact ⟨j, i, hgt, hij_eq.symm⟩
          obtain ⟨i', j', hlt, heq⟩ := hpair
          simp only [V, map_mul, map_prod, map_sub, MvPolynomial.eval_X]
          have hinner : ∏ j ∈ Finset.univ.filter (fun j : Fin n => i' < j), (v i'.succ - v j.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (sub_eq_zero.mpr heq)
          have houter : ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (v i.succ - v j.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i') hinner
          rw [houter, mul_zero]
        rw [hV0, zero_mul]
  have hV_ne : V ≠ 0 := by
    dsimp only [V]
    refine mul_ne_zero (MvPolynomial.X_ne_zero 0) ?_
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun k : Fin (n + 1) => if k = i.succ then (1 : K) else 0)) h0
    have hne : j.succ ≠ i.succ := fun h => ne_of_gt hlt (Fin.succ_inj.mp h)
    simp [hne] at hev
  have hH_zero : H = 0 := (mul_eq_zero.mp hVH_zero).resolve_left hV_ne
  let L := AlgebraicClosure K
  have hL_inf : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  let FL : MvPolynomial (Fin (n + 1)) L := MvPolynomial.map (algebraMap K L) F
  have hXFL_zero : MvPolynomial.X (Fin.last n) * FL = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_zero, map_mul, MvPolynomial.eval_X]
    by_cases hun : u (Fin.last n) = 0
    · rw [hun, zero_mul]
    · let q : L[X] := ∑ j : Fin (n + 1), C (u j) * X ^ j.val
      have hq_coeff : ∀ j : Fin (n + 1), q.coeff j.val = u j := by
        intro j
        simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hq_deg : q.natDegree = n := by
        apply le_antisymm
        · refine (natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le n, fun j _ => ?_⟩
          exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j.val).trans (Nat.lt_succ_iff.mp j.2))
        · refine le_natDegree_of_ne_zero ?_
          have hcn : q.coeff n = u (Fin.last n) := hq_coeff (Fin.last n)
          rw [hcn]
          exact hun
      have hq_lc : q.leadingCoeff = u (Fin.last n) := by
        rw [Polynomial.leadingCoeff, hq_deg]
        exact hq_coeff (Fin.last n)
      have hq_splits : q.Splits := IsAlgClosed.splits q
      have hq_roots_card : q.roots.card = n := by
        rw [Polynomial.Splits.natDegree_eq_card_roots hq_splits] at hq_deg
        exact hq_deg
      let rootsList : List L := q.roots.toList
      have hlen : rootsList.length = n := by
        rw [Multiset.length_toList, hq_roots_card]
      let a : Fin n → L := fun i => rootsList.get (Fin.cast hlen.symm i)
      have hq_prod : q = C (u (Fin.last n)) * ∏ i : Fin n, (X - C (a i)) := by
        have h1 := hq_splits.eq_prod_roots
        rw [hq_lc] at h1
        rw [h1]
        congr 1
        have hms : (q.roots.map fun r => X - C r).prod =
            (rootsList.map fun r => X - C r).prod := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
        rw [hms]
        have hlist : rootsList.map (fun r => X - C r) =
            List.ofFn (fun i : Fin n => X - C (a i)) := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2
            simp [a, List.get_eq_getElem]
        rw [hlist, List.prod_ofFn]
      have hFL_u : MvPolynomial.eval u FL = 0 := by
        let w : Fin (n + 1) → L := Fin.cases (u (Fin.last n)) a
        have hev := vieta_aeval (L := L) n F w
        change MvPolynomial.aeval w H = _ at hev
        rw [hH_zero, map_zero] at hev
        have hw0 : w 0 = u (Fin.last n) := rfl
        have hws : ∀ i : Fin n, w i.succ = a i := fun _ => rfl
        have hcoeff_eq : (fun j : Fin (n + 1) =>
            (C (w 0) * ∏ i : Fin n, (X - C (w i.succ))).coeff j.val) = u := by
          ext j
          rw [hw0]
          simp only [hws]
          rw [← hq_prod, hq_coeff j]
        rw [hcoeff_eq] at hev
        rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
        exact hev.symm
      rw [hFL_u, mul_zero]
  have hFL_zero : FL = 0 := (mul_eq_zero.mp hXFL_zero).resolve_left (MvPolynomial.X_ne_zero (Fin.last n))
  exact MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (by simpa [FL] using hFL_zero)
