import OMAStatements.S_mo_372385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have key : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J :=
    Ideal.comap_map_quotientMk I J
  have key2 : (I ⊔ J).map (Ideal.Quotient.mk I) = J.map (Ideal.Quotient.mk I) := by
    rw [← key, Ideal.map_comap_of_surjective _ hsurj]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← key2]
    have := h
    exact Ideal.map_isPrime_of_surjective hsurj (by rw [Ideal.mk_ker]; exact le_sup_left)
  · rw [← key]
    have := h
    exact Ideal.comap_isPrime _ _
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
    have hx : x ∈ I ⊔ J := by
      apply h
      refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
      rw [← key, Ideal.mem_comap, map_pow]
      exact hn
    rw [← key, Ideal.mem_comap] at hx
    exact hx
  · rw [← key]
    exact Ideal.IsRadical.comap (f := Ideal.Quotient.mk I) h
