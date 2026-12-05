import OMAStatements.S_arxiv_1901_03555

open OMA.S_arxiv_1901_03555

namespace OMA.P_arxiv_1901_03555
end OMA.P_arxiv_1901_03555

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ _ r hr
  have pair_zero : ∀ x : V, B.pair x 0 = 0 := by
    intro x
    have := B.smul_right 0 x 0
    simpa using this
  have inj1 : ∀ v, ρ r v = 0 → v = 0 := by
    intro v hv
    obtain ⟨W, hUW, _, α, αadj, _, h⟩ := hr (Submodule.span F {v})
      (Module.Finite.span_of_finite F (Set.finite_singleton v))
    have hvU : v ∈ Submodule.span F {v} := Submodule.subset_span rfl
    have h1 := (h ⟨v, hvU⟩).1
    have h2 : α ⟨v, hUW hvU⟩ = 0 := Subtype.ext (h1.trans hv)
    have h3 := α.map_eq_zero_iff.1 h2
    exact congrArg Subtype.val h3
  have inj2 : ∀ v, ρ (star r) v = 0 → v = 0 := by
    intro v hv
    apply B.nondegenerate
    intro x
    obtain ⟨W, hUW, _, α, αadj, hadj, h⟩ := hr (Submodule.span F {v, x})
      (Module.Finite.span_of_finite F (Set.toFinite _))
    have hvU : v ∈ Submodule.span F {v, x} := Submodule.subset_span (by simp)
    have hxU : x ∈ Submodule.span F {v, x} := Submodule.subset_span (by simp)
    have h2 := (h ⟨v, hvU⟩).2
    have hz : αadj ⟨v, hUW hvU⟩ = 0 := Subtype.ext (h2.trans hv)
    have h4 := hadj (α.symm ⟨x, hUW hxU⟩) ⟨v, hUW hvU⟩
    rw [hz, α.apply_symm_apply] at h4
    simpa [pair_zero] using h4
  obtain ⟨s, hs⟩ := hreg r
  have hsr : s * r = 1 := by
    apply hρ
    apply LinearMap.ext
    intro v
    have h1 : ρ r (ρ (s * r) v - v) = 0 := by
      rw [map_sub, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, hs, sub_self]
    have h2 := inj1 _ h1
    rw [map_one, Module.End.one_apply]
    exact sub_eq_zero.1 h2
  have hrs : r * s = 1 := by
    have hp : (1 - r * s) * r = 0 := by rw [sub_mul, one_mul, hs, sub_self]
    have hp' : star r * star (1 - r * s) = 0 := by rw [← star_mul, hp, star_zero]
    have h1 : star (1 - r * s) = 0 := by
      apply hρ
      rw [map_zero]
      apply LinearMap.ext
      intro v
      apply inj2
      rw [← Module.End.mul_apply, ← map_mul, hp', map_zero]
      rfl
    have h2 := star_eq_zero.1 h1
    exact (sub_eq_zero.1 h2).symm
  exact ⟨⟨r, s, hrs, hsr⟩, rfl⟩
