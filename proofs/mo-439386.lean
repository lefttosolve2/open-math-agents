import OMAStatements.S_mo_439386

-- Problem: centralizers inside the normalizer for TI-subgroups (MathOverflow 439386)
-- Credit: @yhay81
-- If g commutes with x ≠ 1 in H, then x lies in H ∩ gHg⁻¹, so gHg⁻¹ = H and g normalizes H.

namespace OMA.P439386

open OMA.S_mo_439386

theorem mem_conjSub {G : Type} [Group G] (g : G) (H : Subgroup G) (y : G) :
    y ∈ conjSub g H ↔ ∃ k ∈ H, g * k * g⁻¹ = y := by
  unfold conjSub
  simp [Subgroup.mem_map, MulAut.conj_apply]

end OMA.P439386

open OMA.S_mo_439386 OMA.P439386 in
theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hc : g * x * g⁻¹ = x := by
    have := hg x (Set.mem_singleton x)
    rw [← this]; simp
  have hmem : x ∈ conjSub g H := (mem_conjSub g H x).2 ⟨x, hx, hc⟩
  have heq : conjSub g H = H := by
    rcases hTI g with h | h
    · exfalso
      have : x ∈ H ⊓ conjSub g H := ⟨hx, hmem⟩
      rw [h, Subgroup.mem_bot] at this
      exact hx1 this
    · exact h
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [← heq]
    exact (mem_conjSub g H _).2 ⟨h, hh, rfl⟩
  · intro hh
    rw [← heq, mem_conjSub] at hh
    obtain ⟨k, hk, hkh⟩ := hh
    have : k = h := by
      have := congrArg (fun z => g⁻¹ * z * g) hkh
      simpa [mul_assoc] using this
    rw [← this]; exact hk
