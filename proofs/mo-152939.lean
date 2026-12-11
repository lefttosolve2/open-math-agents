import OMAStatements.S_mo_152939

theorem OMA.solution : type_of% @OMA.S_mo_152939.main := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ h
  -- Split a surjection from a finite free B-module onto C.
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' B C
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let b := Pi.basisFun B (Fin n)
  refine ⟨n, fun i => h.comp ((LinearMap.toSpanSingleton B C (q (b i))).restrictScalars A),
    fun i => (b.coord i).comp s, ?_⟩
  ext x
  have hx : ∑ i, (b.coord i (s x)) • q (b i) = x := calc
    _ = q (∑ i, b.repr (s x) i • b i) := by
      rw [map_sum]
      simp only [map_smul, Module.Basis.coord_apply]
    _ = x := by
      rw [b.sum_repr]
      exact DFunLike.congr_fun hs x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, ← map_sum, hx]
