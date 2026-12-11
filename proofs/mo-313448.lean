import OMAStatements.S_mo_313448

open Set Topology OMA.S_mo_313448

theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  let torsion := AddCommGroup.torsion Torus
  let e : C(Unit, Torus) ≃ₜ Torus := Homeomorph.continuousMapOfUnique.symm
  have he (f : C(Unit, Torus)) :
      (∀ a b : Unit, f (a + b) - f a - f b ∈ torsion) ↔ e f ∈ torsion := by
    change (∀ a b : Unit, f (a + b) - f a - f b ∈ torsion) ↔ f () ∈ torsion
    constructor
    · intro h
      have h' := h () ()
      change f () - f () - f () ∈ torsion at h'
      rw [sub_self, zero_sub] at h'
      simpa using torsion.neg_mem h'
    · intro h a b
      cases a
      cases b
      change f () - f () - f () ∈ torsion
      rw [sub_self, zero_sub]
      exact torsion.neg_mem h
  let e' : Chars ≃ₜ (torsion : Set Torus) := e.subtype he
  intro lc
  have : LocallyCompactSpace (torsion : Set Torus) := e'.locallyCompactSpace_iff.mp lc
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let q : ℝ → Torus := fun x => (x : Torus)
  have hq : DenseRange q := QuotientAddGroup.mk_surjective.denseRange
  have hqc : Continuous q := AddCircle.continuous_mk' 1
  have hmem (x : ℝ) : q x ∈ torsion ↔ ∃ r : ℚ, (r : ℝ) = x := by
    change IsOfFinAddOrder (x : Torus) ↔ _
    simpa only [div_one] using
      (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ)) (a := x))
  have hd : Dense (torsion : Set Torus) := by
    refine (hq.comp Rat.denseRange_cast hqc).mono ?_
    rintro _ ⟨r, rfl⟩
    exact (hmem _).2 ⟨r, rfl⟩
  have hdc : Dense (torsion : Set Torus)ᶜ := by
    refine hq.dense_of_mapsTo hqc dense_irrational ?_
    intro x hx
    exact fun h => hx ((hmem x).1 h)
  have hf := hd.isDenseInducing_val
  let z : (torsion : Set Torus) := ⟨0, torsion.zero_mem⟩
  obtain ⟨s, hs, hz, _⟩ := exists_compact_subset isOpen_univ (mem_univ z)
  have hs' := hf.interior_compact_eq_empty (by simpa using hdc) hs
  simp [hs'] at hz
