import OMAStatements.S_mo_327396
import Mathlib
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_327396.main := by
  intro c hc h
  rcases h with ⟨act, δ, hu, hd, hb⟩
  have hd1 : δ 1 = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    apply (TensorProduct.lid ℂ ℂ).injective
    simpa using hd 1
  have he := hb 1 1
  rw [hd1, TensorProduct.map_tmul] at he
  have ha : act.flip 1 1 = (1 : ℂ) := hu 1
  rw [ha] at he
  have hs := congrArg (TensorProduct.lid ℂ ℂ) he
  apply hc
  simpa using hs.symm
