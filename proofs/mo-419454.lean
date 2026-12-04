import OMAStatements.S_mo_419454
import Mathlib
open OMA.S_mo_419454 in
theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, by decide, ?_⟩
  · have : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by decide
    rw [this]
    exact Ideal.subset_span rfl
  · intro hmem
    rw [I, Ideal.mem_span_singleton] at hmem
    obtain ⟨z, hz⟩ := hmem
    have h13 : Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 := by decide
    have h1 : Zsqrtd.norm (1 : GaussianInt) = 1 := by decide
    rw [h13, h1] at hz
    have hn := congrArg Zsqrtd.norm hz
    rw [Zsqrtd.norm_mul] at hn
    have e1 : Zsqrtd.norm (((13 : ℤ) : GaussianInt) - ((1 : ℤ) : GaussianInt)) = 144 := by decide
    have e2 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by decide
    rw [e1, e2] at hn
    omega
