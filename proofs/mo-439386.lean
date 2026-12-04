import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hgx : g * x * g⁻¹ = x := by
    have := hg x (Set.mem_singleton x)
    rw [← this, mul_inv_cancel_right]
  have hconj : conjSub g H = H := by
    rcases hTI g with h | h
    · exfalso
      have hmem : x ∈ H ⊓ conjSub g H := by
        refine ⟨hx, ?_⟩
        refine ⟨x, hx, ?_⟩
        simp [MulAut.conj_apply, hgx]
      rw [h] at hmem
      exact hx1 ((Subgroup.mem_bot).mp hmem)
    · exact h
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [← hconj]
    exact ⟨h, hh, by simp [MulAut.conj_apply]⟩
  · intro hh
    rw [← hconj] at hh
    obtain ⟨k, hk, hk2⟩ := hh
    simp [MulAut.conj_apply] at hk2
    rw [← hk2]; exact hk
