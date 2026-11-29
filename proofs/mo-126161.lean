import OMAStatements.S_mo_126161
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, by simp, ?_⟩
  intro z hz
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine ⟨h1, h3, ?_⟩
  nlinarith [Nat.mul_le_mul_left (2 * n + 1) h2, Nat.mul_le_mul_left (2 * m + 1) h4]
