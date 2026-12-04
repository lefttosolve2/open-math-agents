import OMAStatements.S_mo_289913

namespace OMA.P_mo_289913

open OMA.S_mo_289913
open InnerProductSpace

private lemma maps_to_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (T : Submodule ℝ E) (hA : IsotropicOn A T) :
    ∀ x ∈ T, A x ∈ Tᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [real_inner_comm]
  exact hA x hx y hy

private lemma maps_orth_to {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (T : Submodule ℝ E) (hA : IsotropicOn A Tᗮ) :
    ∀ x ∈ Tᗮ, A x ∈ T := by
  intro x hx
  have horth : A x ∈ Tᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    exact hA x hx y hy
  rwa [Submodule.orthogonal_orthogonal] at horth

theorem solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T ⟨hIT, hJT, hKT⟩ ⟨hITo, hJTo, _⟩
  have hT_bot : T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hJx : J x ∈ Tᗮ := maps_to_orth J T hJT x hx
    have hIJx : I (J x) ∈ T := maps_orth_to I T hITo (J x) hJx
    have hKx_in : K x ∈ T := by rwa [← hIJ x]
    have hKx_orth : K x ∈ Tᗮ := maps_to_orth K T hKT x hx
    have hKx_zero : K x = 0 := by
      have h0 : ⟪K x, K x⟫_ℝ = 0 := (Submodule.mem_orthogonal T (K x)).mp hKx_orth (K x) hKx_in
      exact inner_self_eq_zero.mp h0
    exact K.injective (by rw [hKx_zero, map_zero])
  have hTo_bot : Tᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hJx : J x ∈ T := maps_orth_to J T hJTo x hx
    rw [hT_bot] at hJx
    exact J.injective (by rw [hJx, map_zero])
  have htop : (⊤ : Submodule ℝ E) = ⊥ := by
    calc (⊤ : Submodule ℝ E) = (⊥ : Submodule ℝ E)ᗮ := Submodule.bot_orthogonal_eq_top.symm
      _ = Tᗮ := by rw [hT_bot]
      _ = ⊥ := hTo_bot
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := (Submodule.mem_bot ℝ).mp (htop ▸ Submodule.mem_top)
  have hb : b = 0 := (Submodule.mem_bot ℝ).mp (htop ▸ Submodule.mem_top)
  rw [ha, hb]

end OMA.P_mo_289913

theorem OMA.solution : type_of% @OMA.S_mo_289913.main :=
  OMA.P_mo_289913.solution
