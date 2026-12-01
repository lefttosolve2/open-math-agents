import OMAStatements.S_mo_455425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455425.main := by
  constructor
  · constructor
    · intro x y h
      linarith
    · intro y
      refine ⟨y - 1, ?_⟩
      ring
  · let f : ℝ → ℝ := fun x => x ^ 101 + x ^ 3 + 17
    have hmono : StrictMono f := by
      exact ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 101)).add
        (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3))).add_const 17
    have hcont : Continuous f := by
      dsimp [f]
      fun_prop
    constructor
    · exact hmono.injective
    · intro y
      let M : ℝ := |y| + 20
      have hM : 1 ≤ M := by
        dsimp [M]
        have h := abs_nonneg y
        linarith
      have hM0 : 0 ≤ M := by linarith
      have hpow101 : M ≤ M ^ 101 := by
        simpa using (pow_le_pow_right₀ hM (by omega : (1 : ℕ) ≤ 101))
      have hpow3 : M ≤ M ^ 3 := by
        simpa using (pow_le_pow_right₀ hM (by omega : (1 : ℕ) ≤ 3))
      have hbot : f (-M) ≤ y := by
        dsimp [f]
        rw [(show Odd (101 : ℕ) by decide).neg_pow,
          (show Odd (3 : ℕ) by decide).neg_pow]
        have habs := neg_abs_le y
        dsimp [M] at *
        nlinarith
      have htop : y ≤ f M := by
        dsimp [f]
        have habs := le_abs_self y
        dsimp [M] at *
        nlinarith
      have hbds : -M ≤ M := by linarith
      obtain ⟨x, hx, hfx⟩ :=
        intermediate_value_Icc hbds hcont.continuousOn ⟨hbot, htop⟩
      exact ⟨x, hfx⟩
