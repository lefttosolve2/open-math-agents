import OMAStatements.S_mo_326864
import Mathlib
noncomputable section
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326864.main) := by
  intro h
  let K : C(Fin 2, ℝ) →L[ℝ] C(Fin 2, ℝ) := (ContinuousMap.evalCLM ℝ 0 - ContinuousMap.evalCLM ℝ 1 : _ →L[ℝ] ℝ).smulRight 1
  have hk (f : C(Fin 2, ℝ)) i : K f i = f 0 - f 1 := by simp [K]
  have hc (c : ℝ) : OMA.S_mo_326864.Fixed _ K (.const _ c) := ⟨.const _ (c ^ 2), 0, by simp, by simp [hk], by simp⟩
  obtain ⟨g, s, hs, hr, hg⟩ := h _ K (fun f => by ext; simp [hk]) ⟨![1, 2], continuous_of_discreteTopology⟩ 1 2 one_pos (fun i => by fin_cases i <;> norm_num) (hc 1) (hc 2)
  have a := hg 0
  have b := hg 1
  simp at a b
  nlinarith [hs 1, hr 0, hr 1, hk g 0, hk g 1, sq_nonneg (s 0 - 1)]
