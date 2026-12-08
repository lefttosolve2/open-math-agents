import OMAStatements.S_arxiv_2409_15691

private lemma eval_esymm_ones (k : ℕ) :
    MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
      (MvPolynomial.esymm (Fin 2) ℚ k) = (Nat.choose 2 k : ℚ) := by
  rw [MvPolynomial.esymm]
  simp only [map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma m_cons_zero_ones :
    OMA.S_arxiv_2409_15691.m (Fin.cons 0 (fun _ : Fin 1 => 0)) (fun _ : Fin 2 => (1 : ℚ)) = 1 := by
  unfold OMA.S_arxiv_2409_15691.m
  have hconst :
      (Finset.univ : Finset (Equiv.Perm (Fin 2))).image
        (fun σ : Equiv.Perm (Fin 2) => Fin.cons 0 (fun _ : Fin 1 => 0) ∘ ⇑σ) =
        {fun _ : Fin 2 => 0} := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨σ, rfl⟩
      ext i
      dsimp only [Function.comp_apply]
      generalize σ i = j
      fin_cases j <;> rfl
    · rintro rfl
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [hconst, Finset.sum_singleton]
  norm_num

private lemma m_cons_nonzero_ones (k : ℕ) (hk : k ≠ 0) :
    OMA.S_arxiv_2409_15691.m (Fin.cons k (fun _ : Fin 1 => 0)) (fun _ : Fin 2 => (1 : ℚ)) = 2 := by
  unfold OMA.S_arxiv_2409_15691.m
  have hinj :
      Function.Injective
        (fun σ : Equiv.Perm (Fin 2) => Fin.cons k (fun _ : Fin 1 => 0) ∘ ⇑σ) := by
    intro σ₁ σ₂ h
    have h01 : ∀ x : Fin 2,
        (Fin.cons k (fun _ : Fin 1 => 0) : Fin 2 → ℕ) x = if x = 0 then k else 0 := by
      intro x
      fin_cases x <;> rfl
    have hsymm : σ₁.symm 0 = σ₂.symm 0 := by
      have hval := congrFun h (σ₁.symm 0)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, h01, ↓reduceIte] at hval
      have hzero : σ₂ (σ₁.symm 0) = 0 := by
        by_contra hne
        rw [if_neg hne] at hval
        exact hk hval
      exact σ₂.injective (hzero.trans (Equiv.apply_symm_apply σ₂ 0).symm)
    have hperm : ∀ a b : Equiv.Perm (Fin 2), a.symm 0 = b.symm 0 → a = b := by decide
    exact hperm σ₁ σ₂ hsymm
  have hprod :
      ∀ d : Fin 2 → ℕ, (∏ i : Fin 2, (1 : ℚ) ^ d i) = 1 := fun d => by
    simp [one_pow]
  simp_rw [hprod, Finset.sum_const, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro H
  have hspec := H 1 (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => 1)
  simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add] at hspec
  rw [eval_esymm_ones, eval_esymm_ones, eval_esymm_ones,
    m_cons_zero_ones, m_cons_nonzero_ones 1 one_ne_zero,
    m_cons_nonzero_ones 2 (by decide)] at hspec
  norm_num at hspec
