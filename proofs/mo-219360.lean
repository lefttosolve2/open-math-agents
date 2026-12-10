import OMAStatements.S_mo_219360
import Mathlib

/-!
Membership in the conductor is by definition `∀ t, s * t ∈ A`, which gives the first claim.
An element `r` of the base ring lies in the comap iff `r • t ∈ A` for every `t`, i.e. iff `r`
kills the quotient `S ⧸ A`. Since `S ⧸ A` is a finite module, its support is the zero locus
of its annihilator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219360.main := by
  intro R S _ _ _ _ A I J
  have hJ : J = Module.annihilator R (S ⧸ A) := by
    ext r
    rw [Module.mem_annihilator]
    constructor
    · intro hr m
      have hr' : ∀ t : S, algebraMap R S r * t ∈ A := hr
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective A m
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
      exact hr' t
    · intro hr
      show ∀ t : S, algebraMap R S r * t ∈ A
      intro t
      have h := hr (Submodule.Quotient.mk t)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def] at h
      exact h
  refine ⟨fun D => ⟨?_, ?_⟩, hJ, ?_⟩
  · intro h x hx
    have h1 : ∀ t : S, x * t ∈ A := h hx
    have h2 := h1 1
    rwa [mul_one] at h2
  · intro h x hx
    show ∀ t : S, x * t ∈ A
    intro t
    exact h _ (D.mul_mem_right t hx)
  · rw [hJ, Module.support_eq_zeroLocus]
