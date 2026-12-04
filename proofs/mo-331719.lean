import OMAStatements.S_mo_331719

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  dsimp only
  have hp : HasFDerivAt (𝕜 := ℂ) (fun z : ℂ × ℂ => z.1 ^ 2) 0 0 := by
    refine ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp
  have hf : HasFDerivAt (𝕜 := ℂ) (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    convert (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).add hp) using 1 <;>
      ext z <;> simp
  have hg : HasFDerivAt (𝕜 := ℂ) (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    convert (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).prodMk
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).sub hp) using 1 <;>
      ext z <;> simp
  refine ⟨?_, ?_, ?_, ?_, hf.fderiv, hg.fderiv, ?_⟩
  · fun_prop
  · fun_prop
  · simp
  · simp
  · intro z
    constructor <;> ext <;> simp