import OMAStatements.S_arxiv_2010_14754

open OMA.S_arxiv_2010_14754 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14754.main := by
  refine ⟨?_, ?_⟩
  · intro n s t hs ht
    constructor
    · intro hne
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hcon
      apply hne
      unfold RST
      rw [Matrix.det_apply']
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hex : ∃ j, j ≤ i ∧ i ≤ σ j := by
        by_contra hno
        push Not at hno
        have hinj : Set.InjOn σ (Finset.Iic i : Finset (Fin n)) := σ.injective.injOn
        have hmap : ∀ a ∈ (Finset.Iic i : Finset (Fin n)),
            σ a ∈ (Finset.Iio i : Finset (Fin n)) := by
          intro a ha
          exact Finset.mem_Iio.2 (hno a (Finset.mem_Iic.1 ha))
        have hc := Finset.card_le_card_of_injOn σ hmap hinj
        simp only [Fin.card_Iic, Fin.card_Iio] at hc
        omega
      obtain ⟨j, hji, hij⟩ := hex
      have hz : R (s (σ j)) (t j) = 0 := by
        have h1 : s i ≤ s (σ j) := hs.monotone hij
        have h2 : t j ≤ t i := ht.monotone hji
        unfold R
        rw [if_neg (by omega)]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hz), mul_zero]
    · intro hlt hzero
      let φ : MvPolynomial (ℕ × ℕ) (ZMod 2) →+* ZMod 2 :=
        MvPolynomial.eval (fun p => if ∃ i, p = (s i, t i) then 1 else 0)
      have h1 : φ (RST s t) = 1 := by
        unfold RST
        rw [RingHom.map_det]
        have : φ.mapMatrix (Matrix.of fun i j : Fin n => R (s i) (t j)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have : ∃ k, s i = s k ∧ t i = t k := ⟨i, rfl, rfl⟩
            simp [R, hlt i, φ, this]
          · have hno : ∀ k, s i = s k → ¬ t j = t k := by
              intro k hk1 hk2
              have e1 := hs.injective hk1
              have e2 := ht.injective hk2
              exact hij (e1.trans e2.symm)
            by_cases hl : s i < t j
            · simp [R, hl, φ, hij]
              exact hno
            · simp [R, hl, hij]
        rw [this, Matrix.det_one]
      rw [hzero, map_zero] at h1
      exact zero_ne_one h1
  · intro m n s₁ t₁ s₂ t₂ s t hs₁ ht₁ hs₂ ht₂ hs ht hrs hrt hcmp
    have key : ∀ (u : Fin (m + n) → ℕ) (u₁ : Fin m → ℕ) (u₂ : Fin n → ℕ), StrictMono u →
        Set.range u = Set.range u₁ ∪ Set.range u₂ →
        ∃ e : Fin (m + n) ≃ Fin m ⊕ Fin n, ∀ k, Sum.elim u₁ u₂ (e k) = u k := by
      intro u u₁ u₂ hu hr
      have hch : ∀ k, ∃ x : Fin m ⊕ Fin n, Sum.elim u₁ u₂ x = u k := by
        intro k
        have hk : u k ∈ Set.range u₁ ∪ Set.range u₂ := hr ▸ Set.mem_range_self k
        rcases hk with ⟨a, ha⟩ | ⟨b, hb⟩
        · exact ⟨Sum.inl a, ha⟩
        · exact ⟨Sum.inr b, hb⟩
      choose h hh using hch
      have hinj : Function.Injective h := by
        intro a b hab
        apply hu.injective
        rw [← hh a, ← hh b, hab]
      have hbij : Function.Bijective h :=
        (Fintype.bijective_iff_injective_and_card h).2 ⟨hinj, by simp⟩
      exact ⟨Equiv.ofBijective h hbij, hh⟩
    obtain ⟨e, he⟩ := key s s₁ s₂ hs hrs
    obtain ⟨f, hf⟩ := key t t₁ t₂ ht hrt
    have two : (-1 : MvPolynomial (ℕ × ℕ) (ZMod 2)) = 1 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      have h3 : (2 : MvPolynomial (ℕ × ℕ) (ZMod 2)) = 0 := by
        rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (ℕ × ℕ) (ZMod 2)) 2, h2, map_zero]
      linear_combination (-1 : MvPolynomial (ℕ × ℕ) (ZMod 2)) * h3
    set B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) (MvPolynomial (ℕ × ℕ) (ZMod 2)) :=
      Matrix.of fun x y => R (Sum.elim s₁ s₂ x) (Sum.elim t₁ t₂ y) with hB
    have hM : (Matrix.of fun i j : Fin (m + n) => R (s i) (t j)) =
        (B.submatrix id (e.symm.trans f)).submatrix e e := by
      ext k l
      simp [hB, he, hf]
    have hdetB : B.det = RST s₁ t₁ * RST s₂ t₂ := by
      have hblk : B = Matrix.fromBlocks
          (Matrix.of fun i j => R (s₁ i) (t₁ j)) (Matrix.of fun i j => R (s₁ i) (t₂ j))
          (Matrix.of fun i j => R (s₂ i) (t₁ j)) (Matrix.of fun i j => R (s₂ i) (t₂ j)) := by
        ext x y
        rcases x with x | x <;> rcases y with y | y <;> simp [hB]
      rw [hblk]
      rcases hcmp with h | h
      · have hz : (Matrix.of fun i j => R (s₂ i) (t₁ j)) =
            (0 : Matrix (Fin n) (Fin m) (MvPolynomial (ℕ × ℕ) (ZMod 2))) := by
          ext i j
          simp [R, not_lt.2 (h j i)]
        rw [hz, Matrix.det_fromBlocks_zero₂₁]
        rfl
      · have hz : (Matrix.of fun i j => R (s₁ i) (t₂ j)) =
            (0 : Matrix (Fin m) (Fin n) (MvPolynomial (ℕ × ℕ) (ZMod 2))) := by
          ext i j
          simp [R, not_lt.2 (h j i)]
        rw [hz, Matrix.det_fromBlocks_zero₁₂]
        rfl
    unfold RST
    rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_permute', hdetB]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e.symm.trans f)) with h | h <;> rw [h] <;>
      simp [two, RST]
