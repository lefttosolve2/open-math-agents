import OMAReductions.R_arxiv_2611_17855_R1_H2_R1
lemma key : ∀ σ τ : Equiv.Perm (Fin 3), σ ≠ τ →
    ((Finset.univ : Finset (Fin 3)).filter (fun i => σ i = τ i)).card = 1 →
    Equiv.Perm.sign σ ≠ Equiv.Perm.sign τ := by
  decide
theorem OMA.solution : OMA.R_arxiv_2611_17855_R1_H2_R1.H1 := by
  intro A hA
  have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ) (A : Set (Equiv.Perm (Fin 3))) := by
    intro σ hσ τ hτ h
    by_contra hne
    exact key σ τ hne (hA σ hσ τ hτ hne) h
  have hc : A.card ≤ Fintype.card ℤˣ := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  rw [Fintype.card_units_int] at hc
  omega
