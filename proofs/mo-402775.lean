import OMAStatements.S_mo_402775
import Mathlib

/-!
A subgroup preserving `S` lies in the set stabiliser, because the inverse of each of its elements
also preserves `S`; so the stabiliser covers `S` as soon as some preserving subgroup does. For an
equivariant map out of a transitive action, the stabiliser of `b` preserves and covers the fibre
over `b`. On `(0, 1)`, a translation carrying `1 / 4` to `3 / 4` is by `1 / 2`, and it moves
`3 / 4` out of the interval.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  unfold OMA.S_mo_402775.preserves OMA.S_mo_402775.covers
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hstab : ∀ g ∈ (OMA.S_mo_402775.setStabilizer S : Subgroup G), ∀ x ∈ S, g • x ∈ S := by
      intro g hg x hx
      have hg' : ∀ z, g • z ∈ S ↔ z ∈ S := hg
      exact (hg' x).mpr hx
    have key : ∀ H : Subgroup G, (∀ g ∈ H, ∀ x ∈ S, g • x ∈ S) →
        H ≤ OMA.S_mo_402775.setStabilizer S := by
      intro H hH g hg
      show ∀ x, g • x ∈ S ↔ x ∈ S
      intro x
      constructor
      · intro hx
        have h2 := hH g⁻¹ (H.inv_mem hg) (g • x) hx
        rwa [inv_smul_smul] at h2
      · exact hH g hg x
    refine ⟨hstab, key, ?_, ?_⟩
    · rintro ⟨H, hp, hc⟩ x hx y hy
      obtain ⟨g, hg, hgx⟩ := hc x hx y hy
      exact ⟨g, key H hp hg, hgx⟩
    · intro hc
      exact ⟨_, hstab, hc⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      have hgb : g • b = b := MulAction.mem_stabilizer_iff.mp hg
      have hxb : f x = b := hx
      show f (g • x) = b
      rw [hf, hxb, hgb]
    · intro x hx y hy
      have hxb : f x = b := hx
      have hyb : f y = b := hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, MulAction.mem_stabilizer_iff.mpr ?_, hg⟩
      calc g • b = g • f x := by rw [hxb]
        _ = f (g • x) := (hf g x).symm
        _ = f y := by rw [hg]
        _ = b := hyb
  · rintro ⟨H, hp, hc⟩
    obtain ⟨g, hg, hgx⟩ := hc (1 / 4) ⟨by norm_num, by norm_num⟩ (3 / 4)
      ⟨by norm_num, by norm_num⟩
    have h2 := hp g hg (3 / 4) ⟨by norm_num, by norm_num⟩
    have h3 : g + 3 / 4 < 1 := h2.2
    linarith
