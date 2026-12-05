import OMAStatements.S_mo_160865
import Mathlib

/-!
If the maximal ideal kills `a`, then `a` is a module over the quotient by the maximal ideal, which
is the residue field, and the class of `r` acts as `r`. Conversely, if such a structure exists and
`r` lies in the maximal ideal, its class is zero, so `r • x = 0 • x = 0` for every `x` in `a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160865.main := by
  intro R _ _ _ a
  constructor
  · intro h
    have hM : Module.IsTorsionBySet R a (IsLocalRing.maximalIdeal R : Set R) := by
      intro x r
      apply Subtype.ext
      have hmem : (r : R) * (x : R) ∈ IsLocalRing.maximalIdeal R * a :=
        Ideal.mul_mem_mul r.2 x.2
      rw [h] at hmem
      exact hmem
    exact ⟨hM.module, fun r x => Module.IsTorsionBySet.mk_smul hM r x⟩
  · rintro ⟨inst, hc⟩
    rw [eq_bot_iff, Ideal.mul_le]
    intro r hr x hx
    have h0 := hc r ⟨x, hx⟩
    rw [(IsLocalRing.residue_eq_zero_iff r).mpr hr, zero_smul] at h0
    have h1 := congrArg Subtype.val h0
    exact h1.symm
