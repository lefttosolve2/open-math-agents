import OMAStatements.S_mo_289913

open OMA.S_mo_289913
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T hT hN
  have hmap (W : Submodule ℝ E) (A : E ≃ₗᵢ[ℝ] E) (h : IsotropicOn A W)
      (x : E) (hx : x ∈ W) : A x ∈ Wᗮ := by
    apply (W.mem_orthogonal _).mpr
    intro y hy
    rw [real_inner_comm]
    exact h x hx y hy
  have ht : T = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hJ := hmap T J hT.2.1 x hx
    have hK := hmap T K hT.2.2 x hx
    have hI := hmap Tᗮ I hN.1 (J x) hJ
    rw [T.orthogonal_orthogonal, hIJ] at hI
    have hzero := Submodule.inner_right_of_mem_orthogonal hI hK
    have hz : K x = 0 := by simpa using hzero
    exact (Submodule.mem_bot ℝ).mpr (K.injective (by simpa using hz))
  have hn : IsotropicOn I (⊤ : Submodule ℝ E) := by simpa [ht] using hN.1
  have hall (x : E) : x = 0 := by
    have hi := hn x Submodule.mem_top (I x) Submodule.mem_top
    have hz : I x = 0 := by simpa using hi
    exact I.injective (by simpa using hz)
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩
