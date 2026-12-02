import OMAStatements.S_mo_231678
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A _ hrow
  refine ⟨fun _ => 0, fun _ => isHermitian_zero, ?_⟩
  intro μ _
  have hblock : blockDiagonal (fun _ : N => (1 : Matrix M M ℂ)) = 1 :=
    blockDiagonal_one
  simp only [smul_zero, sub_zero, hblock, mul_one]
  have hspec : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [← spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · rw [toLin'_apply, one_smul]
      funext i
      simpa only [mulVec, dotProduct, map_apply, mul_one, Complex.ofReal_sum,
        Complex.ofReal_one] using congrArg Complex.ofReal (hrow i)
    · intro h
      obtain ⟨i⟩ := (inferInstance : Nonempty (M × N))
      exact one_ne_zero (congrFun h i)
  simpa [spectralRadius] using (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) =>
    (↑‖z‖₊ : ENNReal)) (1 : ℂ) hspec)
