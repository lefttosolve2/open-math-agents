import OMAStatements.S_mo_140983

open OMA.S_mo_140983

lemma exists_functional (p : Fin 3 → (Fin 4 → ℂ)) (hp : LinearIndependent ℂ p) :
    ∃ c : Fin 4 → ℂ, c ≠ 0 ∧ ∀ i, ∑ j, c j * p i j = 0 := by
  have hlt : Submodule.span ℂ (Set.range p) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have h1 := finrank_span_eq_card hp
    rw [h, finrank_top] at h1
    simp at h1
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  refine ⟨fun j => f (Pi.single j 1), ?_, ?_⟩
  · intro h0
    apply hf
    apply LinearMap.ext
    intro v
    have : v = ∑ j, v j • (Pi.single j (1:ℂ) : Fin 4 → ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    simp only [map_smul, LinearMap.zero_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    have := congrFun h0 j
    simp only [Pi.zero_apply] at this
    rw [this]; simp
  · intro i
    have hmem : p i ∈ LinearMap.ker f := hle (Submodule.subset_span ⟨i, rfl⟩)
    rw [LinearMap.mem_ker] at hmem
    have : p i = ∑ j, p i j • (Pi.single j (1:ℂ) : Fin 4 → ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum] at hmem
    simp only [map_smul, smul_eq_mul] at hmem
    rw [← hmem]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem OMA.solution : type_of% @OMA.S_mo_140983.main := by
  intro p hp m hm
  obtain ⟨c, hc, hcp⟩ := exists_functional p hp
  set L : MvPolynomial (Fin 4) ℂ := ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j with hL
  have hLh : L.IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.sum
    intro j _
    exact MvPolynomial.isHomogeneous_C_mul_X _ _
  have hL0 : L ≠ 0 := by
    intro h0
    apply hc
    ext j
    have := congrArg (MvPolynomial.coeff (Finsupp.single j 1)) h0
    rw [hL, MvPolynomial.coeff_sum] at this
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro k _ hk
      have : ¬ (Finsupp.single k 1 = Finsupp.single j 1) := by
        intro h
        exact hk (by simpa using (Finsupp.single_left_injective one_ne_zero h))
      simp [this]
    · simp
  refine ⟨m, L ^ m, pow_ne_zero _ hL0, ?_, ?_, ?_⟩
  · simpa [mul_comm] using hLh.pow m
  · intro i s hs
    have hsub : MvPolynomial.aeval (fun k => (MvPolynomial.X k + MvPolynomial.C (p i k) :
        MvPolynomial (Fin 4) ℂ)) (L ^ m) = L ^ m := by
      have h1 : MvPolynomial.aeval (fun k => (MvPolynomial.X k + MvPolynomial.C (p i k) :
          MvPolynomial (Fin 4) ℂ)) L = L := by
        rw [hL, map_sum]
        have : ∀ j, (MvPolynomial.aeval (fun k => (MvPolynomial.X k + MvPolynomial.C (p i k) :
            MvPolynomial (Fin 4) ℂ))) (MvPolynomial.C (c j) * MvPolynomial.X j)
            = MvPolynomial.C (c j) * MvPolynomial.X j + MvPolynomial.C (c j * p i j) := by
          intro j
          simp [mul_add, map_mul]
        simp only [this, Finset.sum_add_distrib, ← map_sum]
        rw [hcp i]; simp
      rw [map_pow, h1]
    rw [hsub]
    apply (hLh.pow m).coeff_eq_zero
    simp only [one_mul]
    omega
  · have : 1 ≤ m := hm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [pow_pos (show 0 < m by omega) 2, pow_pos (show 0 < m by omega) 3, mul_pos (show 0 < m by omega) (pow_pos (show 0 < m by omega) 2)]
