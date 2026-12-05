import OMAStatements.S_arxiv_2409_15691
import Mathlib

theorem OMA.c0_15691 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
    (fun σ : Equiv.Perm (Fin 2) => (Fin.cons (0 : ℕ) (fun _ : Fin 1 => (1 : ℕ)) : Fin 2 → ℕ) ∘ ⇑σ)).card = 2 := by decide

theorem OMA.c1_15691 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
    (fun σ : Equiv.Perm (Fin 2) => (Fin.cons (1 : ℕ) (fun _ : Fin 1 => (1 : ℕ)) : Fin 2 → ℕ) ∘ ⇑σ)).card = 1 := by decide

theorem OMA.c2_15691 : ((Finset.univ : Finset (Equiv.Perm (Fin 2))).image
    (fun σ : Equiv.Perm (Fin 2) => (Fin.cons (2 : ℕ) (fun _ : Fin 1 => (1 : ℕ)) : Fin 2 → ℕ) ∘ ⇑σ)).card = 2 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro h
  have h1 := h 1 (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => 1)
  have hm : ∀ e : Fin 2 → ℕ, OMA.S_arxiv_2409_15691.m e (fun _ => (1 : ℚ)) =
      (((Finset.univ : Finset (Equiv.Perm (Fin 2))).image (fun σ : Equiv.Perm (Fin 2) => e ∘ ⇑σ)).card : ℚ) := by
    intro e; simp [OMA.S_arxiv_2409_15691.m]
  have he : ∀ k, MvPolynomial.eval (fun _ : Fin 2 => (1 : ℚ)) (MvPolynomial.esymm (Fin 2) ℚ k) =
      (Nat.choose 2 k : ℚ) := by
    intro k; simp [MvPolynomial.esymm, Finset.card_powersetCard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hm, he] at h1
  rw [OMA.c0_15691, OMA.c1_15691, OMA.c2_15691] at h1
  norm_num at h1
