import OMAStatements.S_arxiv_2409_15691

open OMA.S_arxiv_2409_15691

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext σ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> simp
  rcases hfin2 (σ 0) with h0 | h0
  · left
    ext i
    rcases hfin2 i with rfl | rfl
    · simp [h0]
    · rcases hfin2 (σ 1) with h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · simp [h1]
  · right
    ext i
    rcases hfin2 i with rfl | rfl
    · simp [h0]
    · rcases hfin2 (σ 1) with h1 | h1
      · simp [h1]
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have h1 := h 1 (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => (1 : ℚ))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h1
  have he2 : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ 2) = 1 := by
    rw [MvPolynomial.esymm_eq_sum_subtype]
    simp only [map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_subtype]
    have : (Finset.univ.filter (fun s : Finset (Fin 2) => s.card = 2)).card = 1 := by decide
    rw [this]; norm_num
  have he1 : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ 1) = 2 := by
    rw [MvPolynomial.esymm_eq_sum_subtype]
    simp only [map_sum, map_prod, MvPolynomial.eval_X, Finset.prod_const_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_subtype]
    have : (Finset.univ.filter (fun s : Finset (Fin 2) => s.card = 1)).card = 2 := by decide
    rw [this]; norm_num
  have he0 : MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ 0) = 1 := by
    simp
  have hm_card : ∀ e : Fin 2 → ℕ, m e (fun _ : Fin 2 => (1 : ℚ)) =
      (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
        (fun σ : Equiv.Perm (Fin 2) => e ∘ ⇑σ)).card : ℚ) := by
    intro e
    unfold m
    simp
  have hm0 : m (Fin.cons 0 (fun _ : Fin 1 => 1)) (fun _ : Fin 2 => (1 : ℚ)) = 2 := by
    rw [hm_card, perm_fin2_univ, Finset.image_insert, Finset.image_singleton]
    have hne : (Fin.cons 0 (fun _ : Fin 1 => 1)) ∘ ⇑(1 : Equiv.Perm (Fin 2)) ≠
        (Fin.cons 0 (fun _ : Fin 1 => 1)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      intro heq
      have := congrFun heq 0
      simp at this
    rw [Finset.card_pair hne]; norm_num
  have hm1 : m (Fin.cons 1 (fun _ : Fin 1 => 1)) (fun _ : Fin 2 => (1 : ℚ)) = 1 := by
    rw [hm_card, perm_fin2_univ, Finset.image_insert, Finset.image_singleton]
    have heq : (Fin.cons 1 (fun _ : Fin 1 => 1)) ∘ ⇑(1 : Equiv.Perm (Fin 2)) =
        (Fin.cons 1 (fun _ : Fin 1 => 1)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      funext i; fin_cases i <;> simp
    rw [heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
    norm_num
  have hm2 : m (Fin.cons 2 (fun _ : Fin 1 => 1)) (fun _ : Fin 2 => (1 : ℚ)) = 2 := by
    rw [hm_card, perm_fin2_univ, Finset.image_insert, Finset.image_singleton]
    have hne : (Fin.cons 2 (fun _ : Fin 1 => 1)) ∘ ⇑(1 : Equiv.Perm (Fin 2)) ≠
        (Fin.cons 2 (fun _ : Fin 1 => 1)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      intro heq
      have := congrFun heq 0
      simp at this
    rw [Finset.card_pair hne]; norm_num
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, show (1 + 1 - 1 : ℕ) = 1 by rfl,
    show (1 + 1 : ℕ) = 2 by rfl] at h1
  rw [he2, he1, he0, hm0, hm1, hm2] at h1
  norm_num at h1
