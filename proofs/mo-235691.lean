import OMAStatements.S_mo_235691

open Finset MvPolynomial AddMonoidAlgebra OMA.S_mo_235691

private noncomputable def orbitRoot {n : ℕ} (m : ℕ) (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℤ :=
  ∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m

private theorem orbitCoeff {n m j : ℕ} (hm : m ≤ n) (hj : j ≤ n.choose m) :
    (orbitPolynomial n m).coeff (n.choose m - j) =
      (-1) ^ j * ∑ t ∈ ((univ : Finset (Fin n)).powersetCard (n - m)).powersetCard j,
        ∏ s ∈ t, orbitRoot m s := by
  let U := (univ : Finset (Fin n)).powersetCard (n - m)
  let roots := U.val.map (orbitRoot m)
  have hcard : roots.card = n.choose m := by
    simp [roots, U, Nat.choose_symm hm]
  have he := Multiset.prod_X_sub_C_coeff roots (k := n.choose m - j) (by rw [hcard]; omega)
  rw [hcard, Nat.sub_sub_self hj] at he
  rw [Finset.esymm_map_val] at he
  convert he using 1
  congr 1
  simp [roots, U, orbitRoot, orbitPolynomial, Multiset.map_map,
    Finset.prod_map_val]

private theorem orbitSymmetric (n m k : ℕ) :
    ((orbitPolynomial n m).coeff k).IsSymmetric := by
  intro e
  let r := (rename e : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ)
  have hr (s : Finset (Fin n)) : r (orbitRoot m s) = orbitRoot m (s.map e.toEmbedding) := by
    simp [r, orbitRoot, map_prod, map_pow]
  have hp : (orbitPolynomial n m).map r.toRingHom = orbitPolynomial n m := by
    change (∏ s ∈ (univ : Finset (Fin n)).powersetCard (n - m),
      (Polynomial.X - Polynomial.C (orbitRoot m s))).map r.toRingHom = _
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    change (∏ s ∈ (univ : Finset (Fin n)).powersetCard (n - m),
      (Polynomial.X - Polynomial.C (r (orbitRoot m s)))) = _
    simp_rw [hr]
    change _ = ∏ s ∈ (univ : Finset (Fin n)).powersetCard (n - m),
      (Polynomial.X - Polynomial.C (orbitRoot m s))
    nth_rw 2 [← map_univ_equiv e]
    rw [powersetCard_map, prod_map]; rfl
  have he := congrArg (fun p : Polynomial (MvPolynomial (Fin n) ℤ) => p.coeff k) hp
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, r] using he

private theorem rootDegree {n : ℕ} (m : ℕ) (i : Fin n) (s : Finset (Fin n)) :
    (orbitRoot m s).degreeOf i ≤ m := by
  classical
  apply (degreeOf_prod_le i s _).trans
  calc
    _ ≤ ∑ j ∈ s, if i = j then m else 0 := by
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        simp
      · simp [h, degreeOf_X_pow_of_ne _ h]
    _ ≤ _ := by
      simp only [sum_ite_eq]
      split <;> simp

private theorem orbitCoeffDegree {n m j : ℕ} (hm : m ≤ n) (hj : j ≤ n.choose m)
    (i : Fin n) : ((orbitPolynomial n m).coeff (n.choose m - j)).degreeOf i ≤ j * m := by
  classical
  rw [orbitCoeff hm hj]
  refine (degreeOf_mul_le _ _ _).trans ?_
  have hsign : ((-1 : MvPolynomial (Fin n) ℤ) ^ j).degreeOf i = 0 := by
    rw [← map_one (C (σ := Fin n) : ℤ →+* MvPolynomial (Fin n) ℤ), ← map_neg, ← map_pow]
    exact degreeOf_C _ _
  rw [hsign, zero_add]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
  intro t ht
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ t, m := sum_le_sum (fun s _ => rootDegree m i s)
    _ = _ := by simp [(mem_powersetCard.mp ht).2]

private theorem esymmDegree {n : ℕ} (A : MvPolynomial (Fin (n + 1)) ℤ) :
    A.totalDegree ≤ ((esymmAlgHom (Fin (n + 1)) ℤ (n + 1) A).val).degreeOf 0 := by
  classical
  by_cases hA : A = 0
  · simp [hA]
  let f (s : Fin (n + 1) →₀ ℕ) := esymmAlgHomMonomial (Fin (n + 1)) s (A.coeff s)
  let d (s : Fin (n + 1) →₀ ℕ) := (f s).supDegree toLex
  have hd (s) (hs : s ∈ A.support) :
      ⇑(ofLex (d s)) = Fin.accumulate (n + 1) (n + 1) s := by
    exact supDegree_esymmAlgHomMonomial (mem_support_iff.mp hs) s le_rfl
  obtain ⟨t, ht, htmax⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hA) d
  have hle (s) (hs : s ∈ A.support) : d s ≤ d t :=
    (le_sup hs).trans_eq htmax
  have hlt (s) (hs : s ∈ A.support) (hne : s ≠ t) : d s < d t := by
    refine (hle s hs).lt_of_ne (fun he => hne ?_)
    apply DFunLike.ext'
    apply Fin.accumulate_injective le_rfl
    rw [← hd s hs, ← hd t ht, he]
  have hsum : (esymmAlgHom (Fin (n + 1)) ℤ (n + 1) A).val =
      ∑ s ∈ A.support, f s := by
    conv_lhs => rw [A.as_sum]
    simp only [map_sum, AddSubmonoidClass.coe_finsetSum]
    rfl
  have htop := supDegree_leadingCoeff_sum_eq (D := toLex) ht hlt
  have hne : ∑ s ∈ A.support, f s ≠ 0 := by
    intro hzero
    have hc := htop.2
    rw [hzero, leadingCoeff_zero, leadingCoeff_esymmAlgHomMonomial t le_rfl] at hc
    exact (mem_support_iff.mp ht) hc.symm
  obtain ⟨u, hu, hdu⟩ := exists_supDegree_mem_support toLex hne
  have hu_eq : ofLex (d t) = u := congrArg ofLex (htop.1.symm.trans hdu)
  have hmem' : ofLex (d t) ∈ ((esymmAlgHom (Fin (n + 1)) ℤ (n + 1) A).val).support := by
    rw [hsum, hu_eq]
    exact hu
  refine (show A.totalDegree ≤ ofLex (d t) 0 from ?_).trans (le_degreeOf_of_mem_support 0 hmem')
  apply Finset.sup_le
  intro s hs
  have hzero : (ofLex (d s)) 0 ≤ (ofLex (d t)) 0 := by
    by_contra! hg
    exact (not_lt_of_ge (hle s hs)) (by
      refine ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, hg⟩)
  have hsum0 (u) (hu : u ∈ A.support) :
      (ofLex (d u)) 0 = u.sum (fun _ v => v) := by
    rw [congrFun (hd u hu) 0]
    simp [Fin.accumulate_apply, Finsupp.sum_fintype]
  rw [hsum0 s hs] at hzero
  exact hzero

theorem OMA.solution : type_of% @OMA.S_mo_235691.main := by
  intro n m j hm hj
  let p := (orbitPolynomial n m).coeff (n.choose m - j)
  obtain ⟨A, hA⟩ := (esymmAlgHom_fin_bijective ℤ n).2 ⟨p, orbitSymmetric n m _⟩
  have he : ((esymmAlgHom (Fin n) ℤ n A).val) = p :=
    congrArg Subtype.val hA
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · simpa only [esymmAlgHom_apply] using he
  · cases n with
    | zero =>
      have hz : A.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        apply Nat.eq_zero_of_le_zero (Finset.sup_le _)
        intro s _
        simp [Finsupp.sum_fintype]
      omega
    | succ n =>
      apply (esymmDegree A).trans
      rw [he]
      exact orbitCoeffDegree hm hj 0
  · intro B hB
    apply (esymmAlgHom_fin_bijective ℤ n).1
    apply Subtype.ext
    rw [esymmAlgHom_apply]
    exact hB.1.trans he.symm
