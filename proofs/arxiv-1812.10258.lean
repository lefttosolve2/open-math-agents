import OMAStatements.S_arxiv_1812_10258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10258.main := by
  intro R _ a c c' hc
  subst hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_arxiv_1812_10258.changeCoordinates]
  · intro x y
    simp only [OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.multiply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    ext
    · simp
    · simp only; ring
  · intro x
    simp only [OMA.S_arxiv_1812_10258.changeCoordinates, OMA.S_arxiv_1812_10258.comultiply,
      OMA.S_arxiv_1812_10258.tensorChange,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_eq_mul]
    ext <;> simp only <;> ring
  · intro x
    simp [OMA.S_arxiv_1812_10258.changeCoordinates, ← mul_assoc]
  · intro b x
    simp only [OMA.S_arxiv_1812_10258.changeCoordinates,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Units.val_mul]
    ext
    · rfl
    · simp only; ring
