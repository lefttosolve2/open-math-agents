import OMAStatements.S_mo_436347

open OMA.S_mo_436347

theorem OMA.solution : type_of% @OMA.S_mo_436347.main := by
  intro k a
  refine ⟨a.testBit, fun _ _ => rfl, ?_⟩
  let T : ℕ → ℕ × ℕ → Prop := fun n w => w = (n, a)
  have hT : IsTest T := by
    constructor
    · exact (Primrec.eq.comp Primrec.snd
        (Primrec.fst.pair (Primrec.const a))).computablePred.to_re
    · intro n s hs
      have hsub : s ⊆ {(n, a)} := fun w hw =>
        Finset.mem_singleton.mpr (hs w hw)
      calc
        _ ≤ ∑ w ∈ ({(n, a)} : Finset (ℕ × ℕ)), (1 / 2 : ℝ) ^ w.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
        _ = _ := by simp
  intro h
  obtain ⟨n, hn⟩ := h T hT
  exact hn (n, a) rfl fun _ _ => rfl
