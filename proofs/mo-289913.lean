import OMAStatements.S_mo_289913
open OMA.S_mo_289913
open InnerProductSpace
namespace OMAAux_S_mo_289913

theorem main_aux :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (I J K : E ≃ₗᵢ[ℝ] E),
      (∀ x, I (I x) = -x) → (∀ x, J (J x) = -x) →
      (∀ x, K (K x) = -x) → (∀ x, I (J x) = K x) →
      ∀ T : Submodule ℝ E,
        (IsotropicOn I T ∧ IsotropicOn J T ∧ IsotropicOn K T) →
        (IsotropicOn I Tᗮ ∧ IsotropicOn J Tᗮ ∧ IsotropicOn K Tᗮ) →
        Subsingleton E  := by
  intro E _ _ _ I J K hI hJ hK hIJ T ⟨hTI, hTJ, hTK⟩ ⟨hPI, hPJ, hPK⟩
  have hT : T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : J x ∈ Tᗮ := (Submodule.mem_orthogonal' T _).mpr (fun u hu => hTJ x hx u hu)
    have h2 : I (J x) ∈ Tᗮᗮ := (Submodule.mem_orthogonal' _ _).mpr (fun u hu => hPI _ h1 u hu)
    rw [Submodule.orthogonal_orthogonal, hIJ] at h2
    have h3 := hTK x hx (K x) h2
    have h4 : K x = 0 := inner_self_eq_zero.mp h3
    exact K.map_eq_zero_iff.mp h4
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : E, x = 0 := by
    intro x
    have hx : x ∈ Tᗮ := by rw [hT, Submodule.bot_orthogonal_eq_top]; trivial
    have hy : K x ∈ Tᗮ := by rw [hT, Submodule.bot_orthogonal_eq_top]; trivial
    have h4 : K x = 0 := inner_self_eq_zero.mp (hPK x hx (K x) hy)
    exact K.map_eq_zero_iff.mp h4
  rw [h0 a, h0 b]
end OMAAux_S_mo_289913

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by exact @OMAAux_S_mo_289913.main_aux
