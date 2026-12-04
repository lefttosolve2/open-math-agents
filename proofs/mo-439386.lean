import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hn g hg
  have hc := (Subgroup.mem_centralizer_iff.mp hg) x (Set.mem_singleton x)
  have hfix : (MulAut.conj g) x = x := by
    change g * x * g⁻¹ = x
    rw [← hc, mul_inv_cancel_right]
  rcases hTI g with ht | he
  · have hm : x ∈ H ⊓ conjSub g H := ⟨hx, x, hx, hfix⟩
    rw [ht] at hm
    exact (hn (Subgroup.mem_bot.mp hm)).elim
  · intro y
    change y ∈ H ↔ (MulAut.conj g) y ∈ H
    constructor
    · intro hy
      rw [← he]
      exact ⟨y, hy, rfl⟩
    · intro hy
      rw [← he] at hy
      obtain ⟨z, hz, heq⟩ := hy
      exact (MulAut.conj g).injective heq ▸ hz
