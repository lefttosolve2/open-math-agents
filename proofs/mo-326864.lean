import OMAStatements.S_mo_326864
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326864.main) := by
  intro h
  let K : C(Fin 2, ℝ) →L[ℝ] C(Fin 2, ℝ) := .smulRight (ContinuousMap.evalCLM ℝ 0 - ContinuousMap.evalCLM ℝ 1) 1
  have c (c : ℝ) : OMA.S_mo_326864.Fixed _ K (.const _ c) := ⟨.const _ (c^2), 0, by simp [K]⟩
  obtain ⟨g, s, hs, hr, hg⟩ := h _ K (fun f => by ext; simp [K]) ⟨(![1, 2] ·), continuous_of_discreteTopology⟩ 1 2 one_pos (by simp [Fin.forall_fin_two]) (c 1) (c 2)
  have := hr 0; have := hr 1; have := hg 0; have := hg 1; simp [K] at *
  nlinarith [hs.1, hs.2]
