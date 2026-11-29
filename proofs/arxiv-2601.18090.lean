import OMAStatements.S_arxiv_2601_18090

open OMA.S_arxiv_2601_18090

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_18090.main := by
  intro n
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Valid
    intro a b c hba habc
    simp only [restrictedMultiplicity]
    split_ifs <;> omega
  · unfold Valid at hf
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro b c hba habc
      have h := hf a b c hba habc
      simp only [restrictedMultiplicity] at h
      split_ifs at h <;>
      first
      | omega
      | (have e1 := ih (a - 1) (by omega) b (c + 1) (by omega) (by omega)
         omega)
      | (have e1 := ih (a - 1) (by omega) b (c + 1) (by omega) (by omega)
         have e2 := ih (a - 1) (by omega) (b + 1) c (by omega) (by omega)
         omega)
