import OMAStatements.S_mo_289913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T hT hTo
  obtain ⟨hIT, hJT, hKT⟩ := hT
  obtain ⟨hIo, hJo, hKo⟩ := hTo
  -- Step 1: every vector of T is zero
  have key : ∀ x ∈ T, x = 0 := by
    intro x hx
    have hJx : J x ∈ Tᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      exact hJT x hx u hu
    have hKx : K x ∈ T := by
      rw [← hIJ x, ← Submodule.orthogonal_orthogonal T, Submodule.mem_orthogonal']
      intro z hz
      exact hIo (J x) hJx z hz
    have h0 : inner ℝ (K x) (K x) = 0 := hKT x hx (K x) hKx
    have h1 : K x = 0 := inner_self_eq_zero.mp h0
    exact (LinearIsometryEquiv.map_eq_zero_iff K).mp h1
  have hbot : T = ⊥ := (Submodule.eq_bot_iff T).mpr key
  -- Step 2: the orthogonal complement is everything, and K is isotropic on it
  have all : ∀ x : E, x = 0 := by
    intro x
    have hx : x ∈ Tᗮ := by
      rw [hbot, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top
    have hKx : K x ∈ Tᗮ := by
      rw [hbot, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top
    have h0 : inner ℝ (K x) (K x) = 0 := hKo x hx (K x) hKx
    have h1 : K x = 0 := inner_self_eq_zero.mp h0
    exact (LinearIsometryEquiv.map_eq_zero_iff K).mp h1
  exact ⟨fun a b => (all a).trans (all b).symm⟩
