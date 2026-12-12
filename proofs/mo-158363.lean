import OMAStatements.S_mo_158363
import Mathlib

-- Proof of mo-158363
-- Credit: @shingokmg
-- Method: a nonzero projective module has a nonzero linear functional (a coordinate of its
-- splitting into a free module); composing it with the projection of M onto the summand P gives
-- a nonzero functional on M.

namespace OMA.P_mo_158363

theorem main_aux :
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      (∀ f : M →ₗ[R] R, f = 0) →
      ∀ (P Q : Submodule R M), P ≠ ⊥ → Module.Projective R P → ¬ IsCompl P Q := by
  intro R M _ _ _ hM P Q hP hproj hPQ
  obtain ⟨s, hs⟩ := Module.projective_def'.1 hproj
  obtain ⟨p, hpP, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hsp : s ⟨p, hpP⟩ ≠ 0 := by
    intro h
    have := congrArg (fun f => f ⟨p, hpP⟩) hs
    simp only [LinearMap.comp_apply, h, map_zero, LinearMap.id_apply] at this
    exact hp0 (by simpa using congrArg Subtype.val this.symm)
  obtain ⟨i, hi⟩ : ∃ i, s ⟨p, hpP⟩ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hsp (Finsupp.ext h)
  let φ : M →ₗ[R] R :=
    (Finsupp.lapply i).comp (s.comp (Submodule.projectionOnto P Q hPQ))
  have hpr : Submodule.projectionOnto P Q hPQ p = ⟨p, hpP⟩ :=
    Submodule.projectionOnto_apply_left hPQ ⟨p, hpP⟩
  have hφ : φ p = s ⟨p, hpP⟩ i := by
    simp only [φ, LinearMap.comp_apply, hpr, Finsupp.lapply_apply]
  exact hi (by rw [← hφ, hM φ]; rfl)

end OMA.P_mo_158363

theorem OMA.solution : type_of% @OMA.S_mo_158363.main := OMA.P_mo_158363.main_aux
