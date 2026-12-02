import OMAStatements.S_mo_439386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 c hc
  have hcx : c * x = x * c := by
    rw [Subgroup.mem_centralizer_iff] at hc
    exact (hc x (Set.mem_singleton x)).symm
  have hxc : x ∈ OMA.S_mo_439386.conjSub c H := by
    unfold OMA.S_mo_439386.conjSub
    rw [Subgroup.mem_map]
    refine ⟨x, hx, ?_⟩
    show c * x * c⁻¹ = x
    rw [hcx, mul_inv_cancel_right]
  rcases hTI c with h | h
  · exfalso
    have h1 : x ∈ H ⊓ OMA.S_mo_439386.conjSub c H := Subgroup.mem_inf.mpr ⟨hx, hxc⟩
    rw [h, Subgroup.mem_bot] at h1
    exact hx1 h1
  · rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg
      have h1 : c * g * c⁻¹ ∈ OMA.S_mo_439386.conjSub c H := by
        unfold OMA.S_mo_439386.conjSub
        exact Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
      rw [h] at h1
      exact h1
    · intro hg
      have hg' : c * g * c⁻¹ ∈ OMA.S_mo_439386.conjSub c H := by
        rw [h]; exact hg
      unfold OMA.S_mo_439386.conjSub at hg'
      obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hg'
      have hyg' : c * y * c⁻¹ = c * g * c⁻¹ := hyg
      have h2 : y = g := mul_left_cancel (mul_right_cancel hyg')
      rw [← h2]
      exact hy
