import OMAStatements.S_arxiv_1901_03555

open OMA.S_arxiv_1901_03555 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ hadjρ r hloc
  have key : ∀ t s : R, t * s * t = t → (∀ x, ρ t x = 0 → x = 0) → s * t = 1 := by
    intro t s h hinj
    apply hρ
    rw [map_one]
    ext x
    have : ρ t (ρ (s * t) x - x) = 0 := by
      rw [map_sub, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, h, sub_self]
    have := hinj _ this
    simpa [sub_eq_zero] using this
  have inj1 : ∀ x, ρ r x = 0 → x = 0 := by
    intro x hx
    obtain ⟨W, hUW, _, α, αadj, _, hU⟩ := hloc (Submodule.span F {x}) inferInstance
    have h1 := (hU ⟨x, Submodule.mem_span_singleton_self x⟩).1
    simp only [hx] at h1
    have h2 : α ⟨x, hUW (Submodule.mem_span_singleton_self x)⟩ = 0 := Subtype.ext h1
    rw [α.map_eq_zero_iff] at h2
    exact congrArg Subtype.val h2
  have inj2 : ∀ x, ρ (star r) x = 0 → x = 0 := by
    intro x hx
    apply B.nondegenerate x
    intro y
    have hfin : Module.Finite F (Submodule.span F ({x, y} : Set V)) :=
      Module.Finite.span_of_finite F (Set.toFinite _)
    obtain ⟨W, hUW, _, α, αadj, hadj, hU⟩ := hloc (Submodule.span F {x, y}) hfin
    have hxU : x ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
    have hyU : y ∈ Submodule.span F ({x, y} : Set V) := Submodule.subset_span (by simp)
    have h1 := (hU ⟨x, hxU⟩).2
    simp only [hx] at h1
    have h2 : αadj ⟨x, hUW hxU⟩ = 0 := Subtype.ext h1
    have h3 := hadj (α.symm ⟨y, hUW hyU⟩) ⟨x, hUW hxU⟩
    rw [h2, LinearEquiv.apply_symm_apply] at h3
    have h0 : B.pair ((α.symm ⟨y, hUW hyU⟩ : W) : V) 0 = 0 := by
      have := B.add_right ((α.symm ⟨y, hUW hyU⟩ : W) : V) 0 0
      simpa using this
    simpa [h0] using h3
  obtain ⟨s, hs⟩ := hreg r
  obtain ⟨s', hs'⟩ := hreg (star r)
  have e1 : s * r = 1 := key r s hs inj1
  have e2 : s' * star r = 1 := key (star r) s' hs' inj2
  have e3 : r * star s' = 1 := by
    have := congrArg star e2
    simpa [star_mul] using this
  have e4 : s = star s' := by
    calc s = s * (r * star s') := by rw [e3, mul_one]
      _ = star s' := by rw [← mul_assoc, e1, one_mul]
  refine ⟨⟨r, s, ?_, e1⟩, rfl⟩
  rw [e4, e3]
