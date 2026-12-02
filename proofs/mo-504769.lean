import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have hxA : x ∈ A := hx.1
    have hxB : x ∈ B := hx.2
    have := @h (⟨x, hxA⟩, 1) (1, ⟨x, hxB⟩) (by simp)
    have h1 := congrArg (fun p : A × B => (p.1 : G)) this
    simpa using h1
  · intro h p q hpq
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := q
    simp only at hpq
    have h1 : a'⁻¹ * a ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem ha') ha, ?_⟩
      have : a'⁻¹ * a = b' * b⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact eq_mul_inv_of_mul_eq hpq
      rw [this]; exact B.mul_mem hb' (B.inv_mem hb)
    rw [h] at h1
    have h2 : a'⁻¹ * a = 1 := h1
    have e1 : a = a' := by
      rw [inv_mul_eq_one] at h2; exact h2.symm
    subst e1
    have : b = b' := mul_left_cancel hpq
    subst this; rfl
