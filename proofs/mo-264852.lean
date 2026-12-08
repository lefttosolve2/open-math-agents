import OMAStatements.S_mo_264852

/-!
The determinant test for the Schur complement in MathOverflow 264852.
Credit: @manolosake

PR #203038 by @janusnode treats the same mathematical criterion using
injectivity of the stacked map. Here we prove the determinant and common
kernel formulation on main. We use the auxiliary variable y with C y = Bᵀ x
so that only the two original semidefinite forms enter the calculation.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hu
  rw [isUnit_iff_ne_zero, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h x hx hb
    by_contra hn
    apply h
    exact ⟨x, hn, by simp [add_mulVec, ← mulVec_mulVec, hx, hb]⟩
  · rintro h ⟨x, hx, he⟩
    let y := C⁻¹ *ᵥ (Bᵀ *ᵥ x)
    have hy : C *ᵥ y = Bᵀ *ᵥ x := by
      unfold y
      rw [mulVec_mulVec, mul_nonsing_inv C hu, one_mulVec]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at he
    change A *ᵥ x + B *ᵥ y = 0 at he
    have energy : x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (C *ᵥ y) = 0 := by
      rw [hy, dotProduct_comm y, mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_add, he,
        dotProduct_zero]
    have h₁ : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
    have h₂ : 0 ≤ y ⬝ᵥ (C *ᵥ y) := by simpa using hC.dotProduct_mulVec_nonneg y
    apply hx
    apply h
    · apply (hA.dotProduct_mulVec_zero_iff x).mp
      simpa using (show x ⬝ᵥ (A *ᵥ x) = 0 by linarith)
    · rw [← hy]
      apply (hC.dotProduct_mulVec_zero_iff y).mp
      simpa using (show y ⬝ᵥ (C *ᵥ y) = 0 by linarith)
