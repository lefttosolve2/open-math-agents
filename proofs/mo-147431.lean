import OMAStatements.S_mo_147431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨(k : ℚ), 1, Finset.Ioc 0 (N + 1), ?_, ?_⟩
  · simp [Nat.card_Ioc]
  · intro n hn
    exact ⟨(Finset.mem_Ioc.mp hn).1, k, hk, by simp⟩
