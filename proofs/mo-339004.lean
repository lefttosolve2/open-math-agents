import OMAStatements.S_mo_339004

namespace OMA.X_mo_339004

universe u

/-- Lifting a linear map through another one over a field, when the ranges allow it. -/
theorem exists_lift {K : Type*} [Field K] {U V W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (g : U →ₗ[K] W) (f : V →ₗ[K] W) (h : LinearMap.range f ≤ LinearMap.range g) :
    ∃ s : V →ₗ[K] U, g ∘ₗ s = f := by
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective g.rangeRestrict
    (LinearMap.range_rangeRestrict g)
  refine ⟨r ∘ₗ f.codRestrict (LinearMap.range g) (fun x => h ⟨x, rfl⟩), ?_⟩
  ext x
  have := congrArg (fun φ => (φ (f.codRestrict (LinearMap.range g) (fun x => h ⟨x, rfl⟩) x)).1) hr
  simpa using this

/-- A contracting homotopy for an exact complex of vector spaces indexed by the naturals. -/
theorem contracting {K : Type*} [Field K] (M : ℕ → Type*) [∀ n, AddCommGroup (M n)]
    [∀ n, Module K (M n)] (d : ∀ n, M (n + 1) →ₗ[K] M n)
    (h0 : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, M n →ₗ[K] M (n + 1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n + 1) ∘ₗ δ (n + 1) + δ n ∘ₗ d n = LinearMap.id := by
  have hdd : ∀ n, d n ∘ₗ d (n + 1) = 0 := by
    intro n
    ext x
    have : d (n + 1) x ∈ LinearMap.ker (d n) := by
      rw [← hex n]; exact ⟨x, rfl⟩
    simpa using this
  -- the step: from a partial homotopy at level n build one at level n + 1
  have step : ∀ n (δ : M n →ₗ[K] M (n + 1)), d n ∘ₗ δ ∘ₗ d n = d n →
      ∃ δ' : M (n + 1) →ₗ[K] M (n + 2),
        d (n + 1) ∘ₗ δ' + δ ∘ₗ d n = LinearMap.id ∧
        d (n + 1) ∘ₗ δ' ∘ₗ d (n + 1) = d (n + 1) := by
    intro n δ hδ
    have hr : LinearMap.range (LinearMap.id - δ ∘ₗ d n) ≤ LinearMap.range (d (n + 1)) := by
      rw [hex n]
      rintro _ ⟨x, rfl⟩
      have := congrArg (fun φ => φ x) hδ
      simp only [LinearMap.comp_apply] at this
      simp [this]
    obtain ⟨δ', hδ'⟩ := exists_lift (d (n + 1)) (LinearMap.id - δ ∘ₗ d n) hr
    refine ⟨δ', ?_, ?_⟩
    · rw [hδ']; simp
    · rw [← LinearMap.comp_assoc, hδ', LinearMap.sub_comp, LinearMap.comp_assoc, hdd n]
      simp
  obtain ⟨δ0, hδ0⟩ := LinearMap.exists_rightInverse_of_surjective (d 0)
    (LinearMap.range_eq_top.2 h0)
  have h00 : d 0 ∘ₗ δ0 ∘ₗ d 0 = d 0 := by
    rw [← LinearMap.comp_assoc, hδ0]; simp
  -- recursive choice of the homotopy together with its invariant
  let F : ∀ n, {δ : M n →ₗ[K] M (n + 1) // d n ∘ₗ δ ∘ₗ d n = d n} := fun n =>
    Nat.rec (motive := fun n => {δ : M n →ₗ[K] M (n + 1) // d n ∘ₗ δ ∘ₗ d n = d n})
      ⟨δ0, h00⟩
      (fun n p => ⟨Classical.choose (step n p.1 p.2), (Classical.choose_spec (step n p.1 p.2)).2⟩)
      n
  refine ⟨fun n => (F n).1, hδ0, fun n => ?_⟩
  exact (Classical.choose_spec (step n (F n).1 (F n).2)).1

end OMA.X_mo_339004

theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε hε hd0 _ _ hex
  refine OMA.X_mo_339004.contracting (K := K) (OMA.S_mo_339004.CE K G) d ?_ hex
  intro c
  refine ⟨c • (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K] (1 : UniversalEnvelopingAlgebra K G)), ?_⟩
  rw [map_smul, hd0]
  simp
