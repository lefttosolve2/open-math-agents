import OMAStatements.S_mo_204356

open OMA.S_mo_204356

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  intro C
  refine ⟨2 * C + 1, by omega, fun N hN => ⟨?_, ?_⟩⟩
  · intro z hz
    unfold progression at hz
    rw [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Finset.mem_Icc] at hw ⊢
    have hN' : ((2 * C + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    have hp : (0 : ℤ) ≤ ((2 * C + 1 : ℕ) : ℤ) := by positivity
    constructor <;> nlinarith [hw.1, hw.2]
  · have hcard : (progression (2 * C + 1)).card ≤ 3 := by
      unfold progression
      refine (Finset.card_image_le).trans ?_
      simp
    have hI : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hI]
    calc C * (progression (2 * C + 1)).card ≤ C * 3 := Nat.mul_le_mul_left _ hcard
      _ < 2 * N + 1 := by omega
