import OMAStatements.S_mo_203435

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def pellSeq : ℕ → ℕ × ℕ
  | 0 => (5, 1)
  | n + 1 =>
    let (x, y) := pellSeq n
    (55 * x + 252 * y, 12 * x + 55 * y)

private lemma pellSeq_spec (n : ℕ) :
    0 < (pellSeq n).1 ∧ 0 < (pellSeq n).2 ∧ (pellSeq n).1 ^ 2 = 4 + 21 * (pellSeq n).2 ^ 2 := by
  induction n with
  | zero =>
    simp [pellSeq]
  | succ n ih =>
    rcases ih with ⟨hx, hy, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [pellSeq]; omega
    · simp only [pellSeq]; omega
    · simp only [pellSeq]
      calc
        (55 * (pellSeq n).1 + 252 * (pellSeq n).2) ^ 2
            = (pellSeq n).1 ^ 2 + 3024 * (pellSeq n).1 ^ 2 +
              27720 * (pellSeq n).1 * (pellSeq n).2 + 63504 * (pellSeq n).2 ^ 2 := by ring
        _ = (4 + 21 * (pellSeq n).2 ^ 2) + 3024 * (pellSeq n).1 ^ 2 +
              27720 * (pellSeq n).1 * (pellSeq n).2 + 63504 * (pellSeq n).2 ^ 2 := by rw [heq]
        _ = 4 + 21 * (12 * (pellSeq n).1 + 55 * (pellSeq n).2) ^ 2 := by ring

private lemma pellSeq_fst_strictMono : StrictMono (fun n => (pellSeq n).1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hx := (pellSeq_spec n).1
  simp only [pellSeq]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_203435.main := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n => ((pellSeq n).1, (pellSeq n).2, (pellSeq n).2)) ?_ ?_
  · intro m n h
    exact pellSeq_fst_strictMono.injective (Prod.mk.inj h).1
  · intro n
    rcases pellSeq_spec n with ⟨hx, hy, heq⟩
    refine ⟨hx, hy, rfl, ?_⟩
    linarith
