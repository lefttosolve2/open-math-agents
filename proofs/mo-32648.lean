import OMAStatements.S_mo_32648

-- Problem: Lifting criteria of covering space by using homology condition
-- Upstream: formal-conjectures statements/mo-32648.lean:0 (declaration OMA.S_mo_32648.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_mo_32648 in
private theorem pow_p_eq_one (p : ℕ) (x : Multiplicative (ZMod p)) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp

open OMA.S_mo_32648 in
private theorem ker_q_le (G : Type) [Group G] (p : ℕ)
    (χ : G →* Multiplicative (ZMod p)) (g : G) (hg : q G p g = 1) : χ g = 1 := by
  have h1 : (Abelianization.of g : Abelianization G) ∈ Powers G p := by
    have h2 : QuotientGroup.mk' (Powers G p) (Abelianization.of g) = 1 := hg
    exact (QuotientGroup.eq_one_iff _).mp h2
  obtain ⟨y, hy⟩ := h1
  have h3 : χ g = Abelianization.lift χ (Abelianization.of g) := by
    rw [Abelianization.lift_apply_of]
  rw [h3, ← hy]
  change Abelianization.lift χ (y ^ p) = 1
  rw [map_pow]
  exact pow_p_eq_one p _

open OMA.S_mo_32648 in
private theorem mem_iff (G : Type) [Group G] (p : ℕ)
    (χ : G →* Multiplicative (ZMod p)) (g : G) :
    q G p g ∈ χ.ker.map (q G p) ↔ g ∈ χ.ker := by
  constructor
  · rintro ⟨k, hk, hkq⟩
    have h1 : q G p (k⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hkq, inv_mul_cancel]
    have h2 : χ (k⁻¹ * g) = 1 := ker_q_le G p χ _ h1
    have h3 : χ k = 1 := hk
    rw [map_mul, map_inv, h3, inv_one, one_mul] at h2
    exact h2
  · intro h
    exact Subgroup.mem_map_of_mem _ h

open OMA.S_mo_32648 in
theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p _ χ _ f F hF hA g
  rw [← mem_iff G p χ (f g), ← mem_iff G p χ g, hF]
  constructor
  · intro h
    rw [← hA] at h
    obtain ⟨y, hy, hyF⟩ := h
    have : y = q G p g := F.injective hyF
    rw [← this]
    exact hy
  · intro h
    rw [← hA]
    exact Subgroup.mem_map_of_mem _ h
