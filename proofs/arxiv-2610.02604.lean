import OMAStatements.S_arxiv_2610_02604

open OMA.S_arxiv_2610_02604

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02604.main := by
  intro K _ _ a s t
  have h₂ : (2 : K) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases a
    simp [flow, euler]
  · cases a
    simp only [flow, euler, State.mk.injEq, and_true]
    constructor <;> ring
  · intro h₃
    constructor <;> simp only [discreteInvariant, invariant, flow, euler] <;>
      field_simp <;> ring
  · simp [discreteInvariant]
  · simp [flow]
