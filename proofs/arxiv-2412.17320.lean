import OMAStatements.S_arxiv_2412_17320

open OMA.S_arxiv_2412_17320

private theorem mem_core {G R : Type} [Group G] [CommRing R]
    (ρ : G →* (R ≃+* R)) (I : Ideal R) (x : R) :
    x ∈ orbitCore ρ I ↔ ∀ g : G, ρ g x ∈ I := by
  rw [orbitCore, Ideal.mem_iInf]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17320.main := by
  intro G R _ _ ρ I
  have below (J : Ideal R) : orbitCore ρ J ≤ J := by
    intro x hx
    simpa using (mem_core ρ J x).mp hx 1
  have invariant : Stable ρ (orbitCore ρ I) := by
    intro g x hx
    apply (mem_core ρ I _).mpr
    intro h
    have hh := (mem_core ρ I x).mp hx (h * g)
    simpa using hh
  have greatest (J : Ideal R) (hJI : J ≤ I) (hJ : Stable ρ J) : J ≤ orbitCore ρ I := by
    intro x hx
    exact (mem_core ρ I x).mpr fun g => hJI (hJ g x hx)
  refine ⟨invariant, le_antisymm (below _) ?_, le_antisymm ?_ ?_, ?_⟩
  · intro x hx
    exact (mem_core ρ _ x).mpr fun g => invariant g x hx
  · exact le_sSup ⟨below I, invariant⟩
  · exact sSup_le fun J hJ => greatest J hJ.1 hJ.2
  · intro hI
    exact Ideal.isRadical_iInf _ fun g => hI.comap (ρ g).toRingHom
