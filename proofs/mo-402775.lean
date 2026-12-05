import OMAStatements.S_mo_402775
import Mathlib

open OMA.S_mo_402775 in
theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have key : ∀ H : Subgroup G, preserves S H → H ≤ setStabilizer S := by
      intro H hH g hg
      show ∀ x, g • x ∈ S ↔ x ∈ S
      intro x
      constructor
      · intro hx
        have := hH g⁻¹ (H.inv_mem hg) (g • x) hx
        rwa [inv_smul_smul] at this
      · intro hx
        exact hH g hg x hx
    have h1 : preserves S (setStabilizer S : Subgroup G) := by
      intro g hg x hx
      have hg' : ∀ x, g • x ∈ S ↔ x ∈ S := hg
      exact (hg' x).2 hx
    refine ⟨h1, key, ?_, ?_⟩
    · rintro ⟨H, hH, hc⟩ x hx y hy
      obtain ⟨g, hg, rfl⟩ := hc x hx y hy
      exact ⟨g, key H hH hg, rfl⟩
    · intro hc
      exact ⟨setStabilizer S, h1, hc⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [hf, hx]
      exact MulAction.mem_stabilizer_iff.mp hg
    · intro x hx y hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
      obtain ⟨g, rfl⟩ := h x y
      refine ⟨g, ?_, rfl⟩
      rw [MulAction.mem_stabilizer_iff]
      calc g • b = g • f x := by rw [hx]
        _ = f (g • x) := (hf g x).symm
        _ = b := hy
  · rintro ⟨H, hp, hc⟩
    have hx : (1/4 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have hy : (3/4 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
    obtain ⟨g, hg, hgy⟩ := hc _ hx _ hy
    have h2 := (hp g hg _ hy).2
    linarith
