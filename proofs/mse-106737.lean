import OMAStatements.S_mse_106737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_106737.main := by
  intro S op assoc comm a b ha hb
  calc op (op a b) (op a b) = op a (op b (op a b)) := assoc a b (op a b)
    _ = op a (op (op b a) b) := by rw [assoc b a b]
    _ = op a (op (op a b) b) := by rw [comm b a]
    _ = op a (op a (op b b)) := by rw [assoc a b b]
    _ = op (op a a) (op b b) := by rw [assoc a a (op b b)]
    _ = op a b := by rw [ha, hb]
