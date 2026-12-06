import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843

private lemma count_cons_eq (ps : List (ℤ × Instruction)) (a : ℤ) (i : Instruction)
    (x : ℤ × Instruction) :
    (((a, i) :: ps).count x : ℤ) = (ps.count x : ℤ) + (if (a, i) = x then 1 else 0) := by
  by_cases h : (a, i) = x
  · simp [h]
  · simp [h]

private lemma step_eq (σ : ℤ → ℤ) (a v : ℤ) (i : Instruction) :
    applyInstruction σ (a, i) v =
      σ v + (if (a, i) = (v - 1, Instruction.right) then (1 : ℤ) else 0)
        + (if (a, i) = (v + 1, Instruction.left) then 1 else 0)
        - (if (a, i) = (v, Instruction.left) then 1 else 0)
        - (if (a, i) = (v, Instruction.right) then 1 else 0) := by
  rcases i with _ | _ | _
  · simp only [applyInstruction, Prod.mk.injEq]
    simp
    split_ifs <;> omega
  · simp only [applyInstruction, Prod.mk.injEq]
    simp
    split_ifs <;> omega
  · simp only [applyInstruction, Prod.mk.injEq]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil =>
      intro v
      simp [evolve]
  | cons p ps ih =>
      obtain ⟨a, i⟩ : ℤ × Instruction := p
      intro v
      simp only [evolve]
      rw [ih (applyInstruction σ (a, i))]
      rw [step_eq]
      rw [count_cons_eq, count_cons_eq, count_cons_eq, count_cons_eq]
      ring
