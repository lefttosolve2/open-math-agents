import OMAStatements.S_mse_1558028
import Mathlib

-- Problem: mse-1558028
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mse_1558028

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G _ _ f n
    constructor
    · intro k x
      funext i
      simp only [barMap, barFace]
      split_ifs <;> simp
    · intro k x
      funext i
      simp only [barMap, barDegen]
      split_ifs <;> simp
  · intro H G _ _ f hf
    have h1 : f 1 = 1 := by
      apply mul_left_cancel (a := f 1)
      rw [← hf, one_mul, mul_one]
    refine ⟨⟨⟨f, h1⟩, hf⟩, fun _ => rfl, ?_⟩
    intro n k x
    funext i
    simp only [barMap, barFace]
    split_ifs <;> simp [hf]
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · unfold IsZ2Cocycle2
      decide
    · unfold IsZ2Cocycle2
      decide
    · rintro ⟨h, e⟩
      have e₀ := e false false
      have e₁ := e true true
      cases h false <;> cases h true <;> simp_all [z2Add]
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · unfold IsZ2Cocycle3
      decide
    · rintro ⟨μ, e⟩
      have h := e true false true
      have g := e true true true
      simp only [z2Add, Bool.true_xor, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.and_true, Bool.and_false] at h g
      revert h g
      cases μ true false <;> cases μ false true <;> cases μ true true <;> decide
