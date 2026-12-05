import OMAStatements.S_mo_420681
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  classical
  intro s hs hd hu
  let f : (Σ i, s i) → ℝ := fun x => x.2.val
  have hi : Function.Injective f := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
    change x = y at h
    subst y
    obtain rfl : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) hx hy
    rfl
  have hsur : Function.Surjective f := by
    intro x
    have hx : x ∈ ⋃ i, s i := by rw [hu]; trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i,x,hi⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨hi, hsur⟩
  have hc : Continuous f := continuous_sigma_iff.mpr (fun i => continuous_subtype_val)
  have hmi : Measurable e.symm := by
    intro t ht
    rw [← e.image_eq_preimage_symm]
    have heq : e '' t = ⋃ i, (Subtype.val : s i → ℝ) '' ((@Sigma.mk ℕ (fun j => ↥(s j)) i) ⁻¹' t) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_image]
      constructor
      · rintro ⟨⟨i,y⟩,hy,rfl⟩
        exact ⟨i,y,hy,rfl⟩
      · rintro ⟨i,y,hy,rfl⟩
        exact ⟨⟨i,y⟩,hy,rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i => (hs i).subtype_image ((MeasurableSpace.measurableSet_iInf.mp ht) i)
  have hm : Measurable e := by
    intro t ht
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro i
    exact measurable_subtype_coe ht
  exact ⟨⟨e,hm,hmi⟩,hc⟩
