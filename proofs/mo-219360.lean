import OMAStatements.S_mo_219360

open OMA.S_mo_219360

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _
  have hJ : (conductor R S).comap (algebraMap R S) =
      Module.annihilator R (S ⧸ LinearMap.range (Algebra.linearMap R S)) := by
    ext r
    rw [Ideal.mem_comap, Module.mem_annihilator]
    constructor
    · intro h m
      induction m using Submodule.Quotient.induction_on with
      | H t =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
        exact h t
    · intro h t
      have := h (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at this
      exact this
  refine ⟨?_, hJ, ?_⟩
  · intro D
    constructor
    · intro h x hx
      simpa using h hx 1
    · intro h x hx t
      have := h (t * x) (D.mul_mem_left t hx)
      simpa [mul_comm] using this
  · show PrimeSpectrum.zeroLocus _ = _
    rw [hJ, Module.support_eq_zeroLocus]
