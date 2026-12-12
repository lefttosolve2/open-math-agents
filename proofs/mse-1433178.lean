import OMAStatements.S_mse_1433178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1433178.main := by
  have hS : ∀ a : ZMod 31, a ^ 5 ∈ ({0, 1, 5, 6, 25, 26, 30} : Finset (ZMod 31)) := by decide
  have hT : ∀ b : ZMod 31, b ^ 6 ∈ ({0, 1, 2, 4, 8, 16} : Finset (ZMod 31)) := by decide
  have key : ∀ u ∈ ({0, 1, 5, 6, 25, 26, 30} : Finset (ZMod 31)),
      ∀ v ∈ ({0, 1, 2, 4, 8, 16} : Finset (ZMod 31)), u - v ≠ 2115 := by decide
  rintro ⟨x, y, h⟩
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have h' := congrArg (fun z : ℤ => (z : ZMod 31)) h
  push_cast at h'
  have p5 : ∀ a : ZMod 31, a ^ 2015 = a ^ 5 := by
    intro a
    have ha : a ^ 31 = a := ZMod.pow_card a
    calc a ^ 2015 = (a ^ 31) ^ 65 := by ring
      _ = a ^ 65 := by rw [ha]
      _ = (a ^ 31) ^ 2 * a ^ 3 := by ring
      _ = a ^ 5 := by rw [ha]; ring
  have p6 : ∀ b : ZMod 31, b ^ 2016 = b ^ 6 := by
    intro b
    calc b ^ 2016 = b ^ 2015 * b := by ring
      _ = b ^ 5 * b := by rw [p5]
      _ = b ^ 6 := by ring
  rw [p5, p6] at h'
  generalize (x : ZMod 31) = a at h'
  generalize (y : ZMod 31) = b at h'
  exact key _ (hS a) _ (hT b) h'
