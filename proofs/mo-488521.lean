import OMAStatements.S_mo_488521
import Mathlib


open AlgebraicGeometry CategoryTheory OMA.S_mo_488521 in
theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  have hmax : ∀ a : ℂ, (RingHom.ker (Polynomial.evalRingHom a)).IsMaximal := fun a =>
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩)
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · have : IrreducibleSpace (PrimeSpectrum (Polynomial ℂ)) := inferInstance
    exact (connectedSpace_iff_univ).mpr (IrreducibleSpace.isIrreducible_univ _).isConnected
  · intro h
    have h' : (point 0).asIdeal = (point 1).asIdeal := by rw [h]
    have h1 : (Polynomial.X : Polynomial ℂ) ∈ (point 0).asIdeal := by
      show Polynomial.X ∈ RingHom.ker (Polynomial.evalRingHom 0)
      simp
    rw [h'] at h1
    change Polynomial.X ∈ RingHom.ker (Polynomial.evalRingHom 1) at h1
    simp at h1
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (point 0)).mpr (hmax 0)
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (point 1)).mpr (hmax 1)
  · rintro ⟨U, p, _, hU, u0, u1, _, _, t, ht, h0, h1⟩
    have hval : ∀ x, U.Γevaluation x t = 0 ∨ U.Γevaluation x t = 1 := by
      intro x
      have e : (U.Γevaluation x t) ^ 2 = U.Γevaluation x t := by rw [← map_pow, ht]
      have e2 : U.Γevaluation x t * (U.Γevaluation x t - 1) = 0 := by
        rw [mul_sub, mul_one, ← sq, e, sub_self]
      rcases mul_eq_zero.mp e2 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hmem : ∀ x, x ∈ U.basicOpen t ↔ U.Γevaluation x t ≠ 0 :=
      fun x => (U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x trivial t).symm
    have hmem' : ∀ x, x ∈ U.basicOpen (1 - t) ↔ U.Γevaluation x t = 0 := by
      intro x
      rw [← U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x trivial, map_sub, map_one]
      rcases hval x with h | h
      · simp [h]
      · simp [h]
    have hcl : IsClopen ((U.basicOpen t : U.Opens) : Set U) := by
      refine ⟨?_, (U.basicOpen t).isOpen⟩
      rw [← isOpen_compl_iff]
      have : ((U.basicOpen t : U.Opens) : Set U)ᶜ = ((U.basicOpen (1 - t) : U.Opens) : Set U) := by
        ext x
        simp only [Set.mem_compl_iff, SetLike.mem_coe, hmem, hmem', not_not]
      rw [this]
      exact (U.basicOpen (1 - t)).isOpen
    rcases isClopen_iff.mp hcl with h | h
    · have : u1 ∈ ((U.basicOpen t : U.Opens) : Set U) := by
        rw [SetLike.mem_coe, hmem, h1]; exact one_ne_zero
      rw [h] at this; exact this
    · have : u0 ∈ ((U.basicOpen t : U.Opens) : Set U) := by rw [h]; trivial
      rw [SetLike.mem_coe, hmem] at this
      exact this h0
