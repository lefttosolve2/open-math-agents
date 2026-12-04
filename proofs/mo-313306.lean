import OMAStatements.S_mo_313306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  have hax : Module.finrank ℚ OMA.S_mo_313306.axis = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℚ ℚ ℚ)
    have hs : LinearMap.range (LinearMap.snd ℚ ℚ ℚ) = ⊤ :=
      LinearMap.range_eq_top.mpr (fun y => ⟨(0, y), rfl⟩)
    rw [hs] at h
    simp only [finrank_top, Module.finrank_prod, Module.finrank_self] at h
    unfold OMA.S_mo_313306.axis
    exact Nat.add_left_cancel h
  have hr : LinearMap.range ((LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ)) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨u, v⟩
    refine ⟨(2 * u - v, v - u), ?_⟩
    apply Prod.ext
    · simp
      ring
    · simp
      ring
  refine ⟨(LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · rw [hr, top_inf_eq, hax]
    exact Nat.one_pos
  · rw [hr, hax]
    have hq : Module.finrank ℚ (OMA.S_mo_313306.Plane ⧸ (⊤ : Submodule ℚ OMA.S_mo_313306.Plane)) = 0 := by
      have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℚ OMA.S_mo_313306.Plane)
      simp only [finrank_top] at h
      omega
    rw [hq]
    exact Nat.one_pos
