import OMAStatements.S_arxiv_1901_03555

open OMA.S_arxiv_1901_03555

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  classical
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ _ r h
  have hzero (x : V) : B.pair x 0 = 0 := by
    have := B.add_right x 0 0
    simpa using this
  have hr : Function.Injective (ρ r) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    let U := Submodule.span F ({x} : Set V)
    have hxU : x ∈ U := Submodule.subset_span (by simp)
    obtain ⟨W, hw, _, a, _, _, ha⟩ := h U (Module.Finite.span_of_finite F (Set.finite_singleton x))
    have hz : a ⟨x, hw hxU⟩ = 0 := Subtype.ext ((ha ⟨x, hxU⟩).1.trans hx)
    have hz' := a.injective (hz.trans a.map_zero.symm)
    exact congrArg Subtype.val hz'
  have hs : Function.Injective (ρ (star r)) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    apply B.nondegenerate x
    intro y
    let U := Submodule.span F ({x, y} : Set V)
    have hxU : x ∈ U := Submodule.subset_span (by simp)
    have hyU : y ∈ U := Submodule.subset_span (by simp)
    obtain ⟨W, hw, _, a, b, hab, ha⟩ := h U (Module.Finite.span_of_finite F (Set.toFinite _))
    have hz : (b ⟨x, hw hxU⟩ : V) = 0 := (ha ⟨x, hxU⟩).2.trans hx
    have hh := hab (a.symm ⟨y, hw hyU⟩) ⟨x, hw hxU⟩
    simpa [hz, hzero] using hh
  obtain ⟨s, he⟩ := hreg r
  have cancel (a b : R) (hinj : Function.Injective (ρ a)) (heq : a * b * a = a) :
      b * a = 1 := by
    apply hρ
    ext x
    apply hinj
    have he' := congrArg (fun z : R => ρ z x) heq
    simpa [Module.End.mul_apply] using he'
  have hsr := cancel r s hr he
  have hh : star r * star s * star r = star r := by
    simpa [mul_assoc] using congrArg star he
  have hrs := congrArg star (cancel _ _ hs hh)
  exact isUnit_iff_exists.mpr ⟨s, by simpa using hrs, hsr⟩
