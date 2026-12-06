import OMAStatements.S_mo_384994

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  have hirr : IsIrreducible Z := hZ.1
  have hcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hcont : Continuous f := f.continuous
  constructor
  · rintro ⟨W, hW, hWeq⟩
    refine ⟨hirr.genericPoint, W, hirr.isGenericPoint_genericPoint hcl, hW, ?_⟩
    have h := (hirr.isGenericPoint_genericPoint hcl).image hcont
    rw [hWeq] at h
    exact h
  · rintro ⟨x, W, hx, hW, hfx⟩
    refine ⟨W, hW, ?_⟩
    have h := hx.image hcont
    exact h.def.symm.trans hfx.def
