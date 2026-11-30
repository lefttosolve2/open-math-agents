import OMAStatements.S_mo_235691

open Finset MvPolynomial

namespace OMA_mo_235691

private lemma orbitPolynomial_coeff_isSymmetric (n m k : ℕ) :
    ((OMA.S_mo_235691.orbitPolynomial n m).coeff k).IsSymmetric := by
  intro σ
  have hmap : (OMA.S_mo_235691.orbitPolynomial n m).map (rename σ).toRingHom =
      OMA.S_mo_235691.orbitPolynomial n m := by
    simp only [OMA.S_mo_235691.orbitPolynomial, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [mem_powersetCard] at hs ⊢
      exact ⟨subset_univ _, by simp [hs.2]⟩
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective σ.toEmbedding h
    · intro s hs
      rw [mem_powersetCard] at hs
      refine ⟨s.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [mem_powersetCard]
        exact ⟨subset_univ _, by simp [hs.2]⟩
      · ext i
        simp
    · intro s _
      simp [map_prod, map_pow, rename_X]
  simpa [Polynomial.coeff_map] using congr_arg (fun P => P.coeff k) hmap

private lemma degreeOf_sub_le {σ R : Type*} [CommRing R] (i : σ)
    (p q : MvPolynomial σ R) :
    (p - q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le i p (-q)).trans ?_
  have hneg : (-q).degreeOf i = q.degreeOf i := by
    simp only [degreeOf_eq_sup, support_neg]
  rw [hneg]

private lemma degreeOf_prod_X_sub_C_coeff_le {α : Type*} [DecidableEq α] {n m : ℕ}
    (i₀ : Fin n) (T : Finset α) (c : α → MvPolynomial (Fin n) ℤ)
    (hc : ∀ t ∈ T, (c t).degreeOf i₀ ≤ m) :
    (∀ r > T.card, (∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))).coeff r = 0) ∧
    (∀ r, ((∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))).coeff r).degreeOf i₀ ≤
      (T.card - r) * m) := by
  induction T using Finset.induction with
  | empty =>
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [Finset.card_empty] at hr
      simp [Polynomial.coeff_one, Nat.ne_of_gt hr]
    · intro r
      by_cases hr : r = 0 <;> simp [Polynomial.coeff_one, hr]
  | @insert a T ha ih =>
    have hca : (c a).degreeOf i₀ ≤ m := hc a (mem_insert_self a T)
    have ih' := ih (fun t ht => hc t (mem_insert_of_mem ht))
    set P : Polynomial (MvPolynomial (Fin n) ℤ) := ∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))
    have hprod : ∏ t ∈ insert a T, (Polynomial.X - Polynomial.C (c t)) =
        (Polynomial.X - Polynomial.C (c a)) * P := by
      rw [Finset.prod_insert ha]
    have hcoeff : ∀ r, ((Polynomial.X - Polynomial.C (c a)) * P).coeff r =
        (Polynomial.X * P).coeff r - c a * P.coeff r := by
      intro r
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rw [hprod, Finset.card_insert_of_notMem ha]
    refine ⟨?_, ?_⟩
    · intro r hr
      rw [hcoeff]
      cases r with
      | zero => omega
      | succ r' =>
        rw [Polynomial.coeff_X_mul, ih'.1 r' (by omega), ih'.1 (r' + 1) (by omega)]
        simp
    · intro r
      rw [hcoeff]
      refine (degreeOf_sub_le i₀ _ _).trans (max_le ?_ ?_)
      · cases r with
        | zero => simp
        | succ r' =>
          rw [Polynomial.coeff_X_mul]
          refine (ih'.2 r').trans ?_
          have : T.card - r' = T.card + 1 - (r' + 1) := by omega
          rw [this]
      · by_cases hr : T.card < r
        · rw [ih'.1 r hr, mul_zero, degreeOf_zero]
          exact Nat.zero_le _
        · refine (degreeOf_mul_le i₀ (c a) (P.coeff r)).trans ?_
          have h1 := ih'.2 r
          have h2 : 1 + (T.card - r) = T.card + 1 - r := by omega
          calc
            (c a).degreeOf i₀ + (P.coeff r).degreeOf i₀
                ≤ m + (T.card - r) * m := Nat.add_le_add hca h1
            _ = (1 + (T.card - r)) * m := by ring
            _ = (T.card + 1 - r) * m := by rw [h2]

private lemma orbitPolynomial_coeff_degreeOf_le {n m j : ℕ} (hm : m ≤ n) (hj : j ≤ n.choose m)
    (i₀ : Fin n) :
    ((OMA.S_mo_235691.orbitPolynomial n m).coeff (n.choose m - j)).degreeOf i₀ ≤ j * m := by
  set T : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard (n - m)
  have hcard : T.card = n.choose m := by
    simp [T, Finset.card_powersetCard, Nat.choose_symm hm]
  have hc : ∀ s ∈ T, (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m).degreeOf i₀ ≤ m := by
    intro s _
    refine (degreeOf_prod_le i₀ s (fun i => (X i : MvPolynomial (Fin n) ℤ) ^ m)).trans ?_
    calc
      ∑ i ∈ s, ((X i : MvPolynomial (Fin n) ℤ) ^ m).degreeOf i₀
          = ∑ i ∈ s, if i = i₀ then m else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : i = i₀
            · subst h; simp
            · simp [h, degreeOf_X_pow_of_ne m (Ne.symm h)]
      _ ≤ m := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
  have hdeg := (degreeOf_prod_X_sub_C_coeff_le i₀ T
    (fun s => ∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m) hc).2 (n.choose m - j)
  rw [hcard] at hdeg
  have hsub : n.choose m - (n.choose m - j) = j := by omega
  simpa [OMA.S_mo_235691.orbitPolynomial, T, hsub] using hdeg

private lemma lex_zero_le_of_le {n : ℕ} (hn : 0 < n) {u v : Fin n →₀ ℕ}
    (h : toLex u ≤ toLex v) : u ⟨0, hn⟩ ≤ v ⟨0, hn⟩ := by
  rcases eq_or_lt_of_le h with heq | hlt
  · have : u = v := toLex.injective heq
    rw [this]
  · obtain ⟨j, hj, hjlt⟩ := hlt
    by_cases h0 : j = ⟨0, hn⟩
    · subst h0
      exact hjlt.le
    · have hlt0 : (⟨0, hn⟩ : Fin n) < j :=
        lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le j.val)) (Ne.symm h0)
      exact (hj ⟨0, hn⟩ hlt0).le

private lemma totalDegree_le_degreeOf_zero_aeval_esymm {n : ℕ} (hn : 0 < n)
    (A : MvPolynomial (Fin n) ℤ) :
    A.totalDegree ≤
      (aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A).degreeOf ⟨0, hn⟩ := by
  obtain rfl | hA := eq_or_ne A 0
  · simp
  let f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℤ :=
    fun t => esymmAlgHomMonomial (Fin n) t (A.coeff t)
  have hsum : aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A =
      ∑ t ∈ A.support, f t := by
    rw [← esymmAlgHom_apply (σ := Fin n) A]
    conv_lhs => rw [A.as_sum]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    rfl
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image A.support
    (fun t => AddMonoidAlgebra.supDegree toLex (f t)) (support_nonempty.2 hA)
  have hsup : ∀ t ∈ A.support,
      ⇑(ofLex (AddMonoidAlgebra.supDegree toLex (f t))) = Fin.accumulate n n t :=
    fun t ht => supDegree_esymmAlgHomMonomial (mem_support_iff.mp ht) t le_rfl
  have hstrict : ∀ t ∈ A.support, t ≠ t₀ →
      AddMonoidAlgebra.supDegree toLex (f t) < AddMonoidAlgebra.supDegree toLex (f t₀) := by
    intro t ht hne
    refine (hmax t ht).lt_of_ne fun heq => hne ?_
    have hacc : Fin.accumulate n n t = Fin.accumulate n n t₀ := by
      rw [← hsup t ht, ← hsup t₀ ht₀, heq]
    exact DFunLike.ext' (Fin.accumulate_injective le_rfl hacc)
  have hsum_deg := AddMonoidAlgebra.supDegree_leadingCoeff_sum_eq ht₀ hstrict
  set p := ∑ t ∈ A.support, f t
  have hlead : p.leadingCoeff toLex = A.coeff t₀ := by
    rw [hsum_deg.2]
    exact leadingCoeff_esymmAlgHomMonomial t₀ le_rfl
  have hmem : ofLex (p.supDegree toLex) ∈ p.support := by
    rw [mem_support_iff]
    rw [← leadingCoeff_toLex, hlead]
    exact mem_support_iff.mp ht₀
  have hdeg_le : (ofLex (AddMonoidAlgebra.supDegree toLex (f t₀))) ⟨0, hn⟩ ≤
      p.degreeOf ⟨0, hn⟩ := by
    rw [← hsum_deg.1]
    exact monomial_le_degreeOf ⟨0, hn⟩ hmem
  rw [hsum]
  refine (Finset.sup_le fun t ht => ?_).trans hdeg_le
  have hsum_eq : t.sum (fun _ v => v) =
      (ofLex (AddMonoidAlgebra.supDegree toLex (f t))) ⟨0, hn⟩ := by
    have := congr_fun (hsup t ht) ⟨0, hn⟩
    rw [this, Fin.accumulate_apply]
    have hfilt : (univ.filter fun i : Fin n => (⟨0, hn⟩ : Fin n).val ≤ i.val) = univ := by
      ext i; simp
    rw [hfilt, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum_eq]
  have hle : toLex (ofLex (AddMonoidAlgebra.supDegree toLex (f t))) ≤
      toLex (ofLex (AddMonoidAlgebra.supDegree toLex (f t₀))) := by
    simpa using hmax t ht
  exact lex_zero_le_of_le hn hle

end OMA_mo_235691

theorem OMA.solution : type_of% @OMA.S_mo_235691.main := by
  intro n m j hm hj
  set F := (OMA.S_mo_235691.orbitPolynomial n m).coeff (n.choose m - j)
  have hF : F.IsSymmetric := OMA_mo_235691.orbitPolynomial_coeff_isSymmetric n m (n.choose m - j)
  obtain ⟨h_inj, h_surj⟩ := MvPolynomial.esymmAlgHom_fin_bijective ℤ n
  obtain ⟨A, hA⟩ := h_surj ⟨F, hF⟩
  have hA_eq : aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A = F := by
    rw [← esymmAlgHom_apply (σ := Fin n) A, hA]
  have hA_deg : A.totalDegree ≤ j * m := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Finset.sup_le fun t _ => by simp [Finsupp.sum, Finset.eq_empty_of_isEmpty t.support]
    · exact (OMA_mo_235691.totalDegree_le_degreeOf_zero_aeval_esymm hn A).trans
        (hA_eq ▸ OMA_mo_235691.orbitPolynomial_coeff_degreeOf_le hm hj ⟨0, hn⟩)
  refine ⟨A, ⟨hA_eq, hA_deg⟩, ?_⟩
  intro A' ⟨hA'_eq, _⟩
  apply h_inj
  apply Subtype.ext
  rw [esymmAlgHom_apply, hA'_eq, hA]
