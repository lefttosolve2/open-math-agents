import OMAStatements.S_mo_402775
import Mathlib

open OMA.S_mo_402775

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  have pres : ∀ {G M : Type _} [Group G] [MulAction G M] (S : Set M),
      preserves S (setStabilizer S : Subgroup G) := by
    intro G M _ _ S g hg x hx
    have hg' : ∀ x, g • x ∈ S ↔ x ∈ S := hg
    exact (hg' x).mpr hx
  have maxl : ∀ {G M : Type _} [Group G] [MulAction G M] (S : Set M) (H : Subgroup G),
      preserves S H → H ≤ setStabilizer S := by
    intro G M _ _ S H hH g hg
    show ∀ x, g • x ∈ S ↔ x ∈ S
    intro x
    constructor
    · intro hx
      have := hH g⁻¹ (H.inv_mem hg) (g • x) hx
      simpa using this
    · intro hx
      exact hH g hg x hx
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    refine ⟨pres S, maxl S, ?_⟩
    constructor
    · rintro ⟨H, hp, hc⟩ x hx y hy
      obtain ⟨g, hg, hgxy⟩ := hc x hx y hy
      exact ⟨g, maxl S H hp hg, hgxy⟩
    · intro hc
      exact ⟨setStabilizer S, pres S, hc⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      have hgb : g • b = b := hg
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [hf, hx, hgb]
    · intro x hx y hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      show g • b = b
      rw [← hx, ← hf, hg, hy]
      exact hx.symm
  · rintro ⟨H, hpres, hcov⟩
    obtain ⟨g, hg, hgxy⟩ := hcov (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    have := hpres g hg (7 / 8) ⟨by norm_num, by norm_num⟩
    have hg' : g = 1 / 4 := by linarith
    rw [hg'] at this
    norm_num at this