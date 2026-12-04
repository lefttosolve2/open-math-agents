import OMAStatements.S_arxiv_2206_05177

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f hT
  unfold OMA.S_arxiv_2206_05177.heckeT at hT
  have hzero :
      OMA.S_arxiv_2206_05177.emb N
          (C OMA.S_arxiv_2206_05177.tpar * X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) /
        OMA.S_arxiv_2206_05177.emb N
          (X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) *
        (OMA.S_arxiv_2206_05177.emb N
            (rename (Equiv.swap (⟨i, by omega⟩ : Fin N) (⟨i + 1, hi⟩ : Fin N)) f) -
          OMA.S_arxiv_2206_05177.emb N f) = 0 := by
    linear_combination hT
  have hinj : Function.Injective (OMA.S_arxiv_2206_05177.emb N) :=
    IsFractionRing.injective (MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt) _
  have hne_idx : (⟨i, by omega⟩ : Fin N) ≠ (⟨i + 1, hi⟩ : Fin N) := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hnum_ne : C OMA.S_arxiv_2206_05177.tpar * X (⟨i, by omega⟩ : Fin N) -
      X (⟨i + 1, hi⟩ : Fin N) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (⟨i + 1, hi⟩ : Fin N) 1)) h0
    simp only [map_sub, coeff_C_mul, coeff_X', Finsupp.single_eq_single_iff, coeff_zero] at hc
    have hneq : (⟨i, by omega⟩ : Fin N) ≠ (⟨i + 1, hi⟩ : Fin N) := hne_idx
    simp [hneq.symm] at hc
  have hden_ne : X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N) ≠
      (0 : MvPolynomial (Fin N) OMA.S_arxiv_2206_05177.Kqt) := by
    intro h0
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (⟨i, by omega⟩ : Fin N) 1)) h0
    simp only [map_sub, coeff_X', Finsupp.single_eq_single_iff, coeff_zero] at hc
    simp [hne_idx] at hc
  have hfrac_ne :
      OMA.S_arxiv_2206_05177.emb N
          (C OMA.S_arxiv_2206_05177.tpar * X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) /
        OMA.S_arxiv_2206_05177.emb N
          (X (⟨i, by omega⟩ : Fin N) - X (⟨i + 1, hi⟩ : Fin N)) ≠ 0 := by
    apply div_ne_zero
    · intro h; apply hnum_ne; exact hinj (by rw [h, map_zero])
    · intro h; apply hden_ne; exact hinj (by rw [h, map_zero])
  have hdiff :
      OMA.S_arxiv_2206_05177.emb N
          (rename (Equiv.swap (⟨i, by omega⟩ : Fin N) (⟨i + 1, hi⟩ : Fin N)) f) -
        OMA.S_arxiv_2206_05177.emb N f = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hfrac_ne
  exact hinj (sub_eq_zero.mp hdiff)
