import OMAStatements.S_arxiv_2409_15691

open OMA.S_arxiv_2409_15691 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have H := h 1 ![1] (fun i j _ => by fin_cases i; fin_cases j; exact le_rfl) (fun _ => 1)
  have hm : ∀ e : Fin 2 → ℕ, m e (fun _ => (1 : ℚ)) =
      ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image (fun σ : Equiv.Perm (Fin 2) => e ∘ ⇑σ)).card := by
    intro e
    simp [m]
  have he : ∀ k : ℕ, MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ))
      (MvPolynomial.esymm (Fin 2) ℚ k) = (Nat.choose 2 k : ℚ) := by
    intro k
    simp [MvPolynomial.esymm, Finset.card_powersetCard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hm, he] at H
  have c0 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => (Fin.cons 0 ![1] : Fin 2 → ℕ) ∘ ⇑σ)).card = 2 := by decide
  have c1 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => (Fin.cons 1 ![1] : Fin 2 → ℕ) ∘ ⇑σ)).card = 1 := by decide
  have c2 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
      (fun σ : Equiv.Perm (Fin 2) => (Fin.cons 2 ![1] : Fin 2 → ℕ) ∘ ⇑σ)).card = 2 := by decide
  rw [c0, c1, c2] at H
  norm_num [Nat.choose] at H
