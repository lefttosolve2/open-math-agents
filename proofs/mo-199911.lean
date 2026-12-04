import OMAStatements.S_mo_199911
import Mathlib

/-!
(1) The line spanned by `(1, 0)` is fixed pointwise by the shear, hence by every element of the
cyclic group it generates (the stabiliser of a point is a subgroup containing the shear).
(2) Every nonzero shear-stable subspace contains `(1, 0)`: if `x = (a, b)` lies in it with
`b ≠ 0`, then `shear x - x = (b, 0)` lies in it too; if `b = 0` then `a ≠ 0`. So two such
subspaces share a nonzero vector.
-/

open OMA.S_mo_199911 in
theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  have hfix : ∀ x : ℂ × ℂ, x.2 = 0 → shear x = x := by
    intro x h
    change (x.1 + x.2, x.2) = x
    rw [h, add_zero]
    exact Prod.ext rfl h.symm
  have hmem : ∀ x : ℂ × ℂ, x ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} ↔ x.2 = 0 := by
    intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp
    · intro h
      exact ⟨x.1, Prod.ext (by simp) (by simp [h])⟩
  have heU : ∀ U : Submodule ℂ (ℂ × ℂ), U ≠ ⊥ → stableUnderShear U →
      ((1 : ℂ), (0 : ℂ)) ∈ U := by
    intro U hU hs
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    by_cases hb : x.2 = 0
    · have ha : x.1 ≠ 0 := fun ha => hx0 (Prod.ext ha hb)
      have he : ((1 : ℂ), (0 : ℂ)) = x.1⁻¹ • x := Prod.ext (by simp [ha]) (by simp [hb])
      rw [he]
      exact U.smul_mem _ hx
    · have h1 : shear x - x ∈ U := U.sub_mem (hs x hx) hx
      have h2 : shear x - x = (x.2, 0) := by
        change (x.1 + x.2, x.2) - x = _
        ext <;> simp
      have he : ((1 : ℂ), (0 : ℂ)) = x.2⁻¹ • (shear x - x) := by
        rw [h2]
        exact Prod.ext (by simp [hb]) (by simp)
      rw [he]
      exact U.smul_mem _ h1
  refine ⟨⟨Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} :=
      Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at h1
    simp at h1
  · intro h
    have h1 : ((0 : ℂ), (1 : ℂ)) ∈ Submodule.span ℂ {((1 : ℂ), (0 : ℂ))} := by
      rw [h]
      exact Submodule.mem_top
    have h2 := (hmem _).mp h1
    simp at h2
  · intro g x hx
    have hst : Subgroup.zpowers shear ≤ MulAction.stabilizer ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) x := by
      rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff, LinearEquiv.smul_def]
      exact hfix x ((hmem x).mp hx)
    have hg := hst g.2
    rw [MulAction.mem_stabilizer_iff, LinearEquiv.smul_def] at hg
    rw [hg]
    exact hx
  · intro U V hU hV hsU hsV hdis
    have h0 := Submodule.disjoint_def.mp hdis _ (heU U hU hsU) (heU V hV hsV)
    simp at h0
