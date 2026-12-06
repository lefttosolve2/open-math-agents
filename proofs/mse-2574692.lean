import OMAStatements.S_mse_2574692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2574692.main := by
  intro A f n hn h
  obtain ⟨k, rfl⟩ : ∃ k, n = Nat.succ k := ⟨n - 1, by rw [Nat.succ_eq_add_one]; omega⟩
  have e1 : f^[k] ∘ f = id := by rw [← Function.iterate_succ, h]
  have e2 : f ∘ f^[k] = id := by rw [← Function.iterate_succ', h]
  have l1 : Function.LeftInverse (f^[k]) f := fun x => congrFun e1 x
  have r1 : Function.RightInverse (f^[k]) f := fun x => congrFun e2 x
  exact ⟨l1.injective, r1.surjective⟩
