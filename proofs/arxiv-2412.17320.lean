import OMAStatements.S_arxiv_2412_17320

open OMA.S_arxiv_2412_17320

-- Orbit-core ideal: stability, idempotence, greatest stable subideal, radicality.
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17320.main := by
  intro G R _ _ ρ I
  have mem_core (J : Ideal R) (x : R) :
      x ∈ orbitCore ρ J ↔ ∀ g : G, ρ g x ∈ J := by
    simp [orbitCore, Submodule.mem_iInf, Ideal.mem_comap]
  have core_le (J : Ideal R) : orbitCore ρ J ≤ J := by
    intro x hx
    have h := (mem_core J x).mp hx 1
    simpa using h
  have stable_le_core (J : Ideal R) (h : Stable ρ J) :
      J ≤ orbitCore ρ J := by
    intro x hx
    apply (mem_core J x).mpr
    intro g
    exact h g x hx
  have hstable : Stable ρ (orbitCore ρ I) := by
    intro h x hx
    apply (mem_core I (ρ h x)).mpr
    intro g
    have hd := (mem_core I x).mp hx (g * h)
    simpa [map_mul] using hd
  refine ⟨hstable, ?_, ?_, ?_⟩
  · exact le_antisymm (core_le _) (stable_le_core _ hstable)
  · apply le_antisymm
    · apply le_sSup
      exact ⟨core_le I, hstable⟩
    · apply sSup_le
      intro J hJ
      rcases hJ with ⟨hJI, hst⟩
      intro x hx
      exact (mem_core I x).mpr (fun g => hJI (hst g x hx))
  · intro hrad
    unfold orbitCore
    exact Ideal.isRadical_iInf _ (fun g => hrad.comap (ρ g).toRingHom)

