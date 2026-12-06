import OMAStatements.S_mse_1564764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1564764.main := by
  intro R _ P hP hz
  have hnt : Nontrivial R := by
    refine ⟨⟨0, 1, fun h => hP.ne_top ?_⟩⟩
    rw [Ideal.eq_top_iff_one, ← h]
    exact P.zero_mem
  have hnz : NoZeroDivisors R := by
    refine ⟨fun {a b} hab => ?_⟩
    rcases hP.mem_or_mem (show a * b ∈ P by rw [hab]; exact P.zero_mem) with ha | hb
    · exact hz a ha b hab
    · rcases hz b hb a (by rw [mul_comm]; exact hab) with h | h
      · exact Or.inr h
      · exact Or.inl h
  exact NoZeroDivisors.to_isDomain R
