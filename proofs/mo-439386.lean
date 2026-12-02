import OMAStatements.S_mo_439386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hxH hx1 g hg
  have hgx : g * x * g⁻¹ = x := by
    have hcomm : x * g = g * x := Subgroup.mem_centralizer_iff.mp hg x (Set.mem_singleton x)
    calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [← hcomm]
      _ = x := mul_inv_cancel_right x g
  have hmem : x ∈ H ⊓ OMA.S_mo_439386.conjSub g H := by
    refine ⟨hxH, ?_⟩
    exact ⟨x, hxH, by simpa [MulAut.conj_apply] using hgx⟩
  have hne : H ⊓ OMA.S_mo_439386.conjSub g H ≠ ⊥ := by
    intro hbot
    rw [hbot] at hmem
    exact hx1 hmem
  have hconj : OMA.S_mo_439386.conjSub g H = H := (hTI g).resolve_left hne
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have : g * y * g⁻¹ ∈ OMA.S_mo_439386.conjSub g H := ⟨y, hy, rfl⟩
    rwa [hconj] at this
  · intro hy
    rw [← hconj] at hy
    rcases hy with ⟨z, hz, hzy⟩
    have heq : z = y := mul_left_cancel (mul_right_cancel hzy)
    rwa [← heq]
