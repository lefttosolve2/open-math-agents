import OMAStatements.S_mo_383341
import Mathlib

-- Problem: mo-383341
-- Upstream: https://mathoverflow.net/questions/383341
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_383341.main := by
  intro p hp
  have := Fact.mk hp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [AddSubgroup.mem_zmultiples_iff]
    have h1 : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; simpa [nsmul_eq_mul] using hx
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : p ∣ x.val := by
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [← pow_two]; exact h1)
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    have : x = ((x.val : ℕ) : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val x).symm
    rw [this, hk]; push_cast; ring
  · intro f x hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [map_zsmul]
    have : f (p : ZMod (p ^ 2)) = 0 := by
      have := map_nsmul f p 1
      rw [nsmul_eq_mul, mul_one] at this
      rw [this, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [this, smul_zero]
  · refine ⟨ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) |>.toAddMonoidHom, ?_⟩
    intro h
    have := congrArg (fun f : ZMod (p ^ 2) →+ ZMod p => f 1) h
    simp at this
