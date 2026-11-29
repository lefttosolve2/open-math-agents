import OMAStatements.S_arxiv_2611_32387

open OMA.S_arxiv_2611_32387

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32387.main := by
  intro K _ A e u u' v v' h
  obtain ⟨hv, hu⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ e.ne_zero
    calc
      (e : K) * u v = u' (A v) := hu v
      _ = (e : K) * u' v' := by rw [hv, map_smul, smul_eq_mul]
  · constructor
    · intro hz
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := A.surjective x
      simpa [hz] using (hu y).symm
    · intro hz
      apply LinearMap.ext
      intro x
      have hx : (e : K) * u x = 0 := by simpa [hz] using hu x
      exact (mul_eq_zero.mp hx).resolve_left e.ne_zero
  · constructor
    · intro hz
      have hzero : (e : K) • v' = 0 := by simpa [hz] using hv.symm
      exact (smul_eq_zero.mp hzero).resolve_left e.ne_zero
    · intro hz
      apply A.injective
      simpa [hz] using hv