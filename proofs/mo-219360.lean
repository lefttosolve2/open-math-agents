import OMAStatements.S_mo_219360
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have hJ : J = Module.annihilator R (S ⧸ A) := by
    ext r
    show algebraMap R S r ∈ I ↔ _
    rw [Module.mem_annihilator]
    change (∀ t : S, algebraMap R S r * t ∈ A) ↔ _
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
  refine ⟨fun D => ⟨fun h x hx => ?_, fun h x hx => ?_⟩, hJ, ?_⟩
  · have := (show ∀ t : S, x * t ∈ A from h hx) 1
    rwa [mul_one] at this
  · exact (show ∀ t : S, x * t ∈ A from fun t => h _ (D.mul_mem_right t hx))
  · rw [hJ, Module.support_eq_zeroLocus]
