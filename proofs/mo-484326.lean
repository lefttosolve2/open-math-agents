import OMAStatements.S_mo_484326
import Mathlib

-- Problem: mo-484326, additive two-parameter functions on the simplex are increments f t - f s
-- Upstream: formal-conjectures statements/mo-484326.lean:0 (declaration OMA.S_mo_484326.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · refine hg.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).continuousOn ?_
      intro t ht
      exact ⟨le_refl 0, ht.1, ht.2⟩
    · intro s t hs hst htT
      have h1 := h 0 s t le_rfl hs hst htT
      rw [sub_eq_zero] at h1
      exact h1.symm
  · rintro ⟨f, _, hfg⟩ s u t hs hsu hut htT
    rw [hfg s t hs (hsu.trans hut) htT, hfg s u hs hsu (hut.trans htT),
      hfg u t (hs.trans hsu) hut htT]
    abel
