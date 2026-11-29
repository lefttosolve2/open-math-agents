import OMAStatements.S_mo_204356
import Mathlib

open OMA.S_mo_204356

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  intro C
  refine ⟨3 * C + 1, by omega, fun N hN => ⟨?_, ?_⟩⟩
  · intro z hz
    simp only [progression, Finset.mem_image, Finset.mem_Icc] at hz
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hz
    simp only [Finset.mem_Icc]
    have hN' : ((3 * C + 1 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hw : w = -1 ∨ w = 0 ∨ w = 1 := by omega
    rcases hw with rfl | rfl | rfl <;> constructor <;> push_cast at hN' ⊢ <;> omega
  · have h1 : (progression (3 * C + 1)).card ≤ 3 := by
      unfold progression
      exact (Finset.card_image_le).trans (by simp)
    rw [Int.card_Icc]
    have h2 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [h2]
    calc C * (progression (3 * C + 1)).card ≤ C * 3 := Nat.mul_le_mul_left _ h1
      _ < 2 * N + 1 := by omega
