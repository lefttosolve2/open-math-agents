import OMAStatements.S_mo_420681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hcov
  -- measurable sets of the sigma type are those with measurable fibres
  have hmeasSet : ∀ T : Set (Σ i, s i),
      MeasurableSet T ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' T) := by
    intro T
    exact MeasurableSpace.measurableSet_iInf
  -- the underlying map
  have hinj : Function.Injective (fun p : (Σ i, s i) => (p.2 : ℝ)) := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ hxy
    simp only at hxy
    subst hxy
    by_cases hij : i = j
    · subst hij
      rfl
    · exact absurd hy (Set.disjoint_left.mp (hdisj hij) hx)
  have hsurj : Function.Surjective (fun p : (Σ i, s i) => (p.2 : ℝ)) := by
    intro x
    have hx : x ∈ ⋃ i, s i := by rw [hcov]; exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have hmeas : Measurable (fun p : (Σ i, s i) => (p.2 : ℝ)) := by
    intro T hT
    rw [hmeasSet]
    intro i
    exact measurable_subtype_coe hT
  have himage : ∀ T : Set (Σ i, s i), MeasurableSet T →
      MeasurableSet ((fun p : (Σ i, s i) => (p.2 : ℝ)) '' T) := by
    intro T hT
    have hEq : (fun p : (Σ i, s i) => (p.2 : ℝ)) '' T
        = ⋃ i : ℕ, (Subtype.val : s i → ℝ) '' ((@Sigma.mk ℕ (fun j => s j) i) ⁻¹' T) := by
      ext x
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨⟨i, y⟩, hyT, rfl⟩
        exact ⟨i, y, hyT, rfl⟩
      · rintro ⟨i, y, hyT, rfl⟩
        exact ⟨⟨i, y⟩, hyT, rfl⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun i =>
      MeasurableSet.subtype_image (hs i) ((hmeasSet T).mp hT i)
  refine ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩
            measurable_toFun := hmeas
            measurable_invFun := ?_ }, ?_⟩
  · intro T hT
    rw [← Equiv.image_eq_preimage_symm]
    exact himage T hT
  · exact continuous_sigma fun i => continuous_subtype_val
