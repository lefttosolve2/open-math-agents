import OMAStatements.S_mo_504769
import Mathlib

/-!
Proof for mo-504769. If (a, b) ↦ ab is injective and x ∈ A ∩ B, then x · 1 = 1 · x forces
x = 1. Conversely, ab = a'b' gives a'⁻¹a = b'b⁻¹ ∈ A ∩ B = 1, so a = a' and b = b'.
-/

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro hinj
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have h := @hinj (⟨x, hx.1⟩, 1) (1, ⟨x, hx.2⟩) (by simp)
    have := congrArg (fun p : A × B => (p.1 : G)) h
    simpa using this
  · intro hAB
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have hmem : (a' : G)⁻¹ * a ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a'.2) a.2, ?_⟩
      have e : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
      rw [e]; exact B.mul_mem b'.2 (B.inv_mem b.2)
    rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    have hb : (b : G) = b' := by
      rw [← hmem] at h; exact mul_left_cancel h
    exact Prod.ext (Subtype.ext hmem.symm) (Subtype.ext hb)
