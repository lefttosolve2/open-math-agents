import OMAStatements.S_mo_484326
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Abel

-- f(t) = g(0, t): then f(t) - f(s) = g(0, t) - g(0, s) = g(s, t) by ∂g(0, s, t) = 0.

open OMA.S_mo_484326 in
theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, fun s t hs hst htT => ?_⟩
    · refine hg.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro t ht
      exact ⟨le_rfl, ht.1, ht.2⟩
    · have := h 0 s t le_rfl hs hst htT
      rw [sub_sub, sub_eq_zero] at this
      show g (s, t) = g (0, t) - g (0, s)
      rw [this]
      abel
  · rintro ⟨f, _, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT),
      hf u t (hs.trans hsu) hut htT]
    abel
