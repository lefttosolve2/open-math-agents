import OMAStatements.S_mo_204356
import Mathlib

open OMA.S_mo_204356 in
theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  intro C
  refine ⟨2 * C + 1, by omega, fun N hN => ⟨?_, ?_⟩⟩
  · intro t ht
    unfold progression at ht
    rw [Finset.mem_image] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    rw [Finset.mem_Icc] at hz ⊢
    have hN' : ((2 * C + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    have hp : (0 : ℤ) ≤ ((2 * C + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    constructor <;> nlinarith [hz.1, hz.2]
  · have h1 : (progression (2 * C + 1)).card ≤ 3 := by
      unfold progression
      exact Finset.card_image_le.trans (by decide)
    have h2 : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [h2]
    calc C * (progression (2 * C + 1)).card ≤ C * 3 := Nat.mul_le_mul_left C h1
      _ < 2 * N + 1 := by omega
