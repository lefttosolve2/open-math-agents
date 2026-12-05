import OMAStatements.S_mo_210042
import Mathlib

/-!
Let c be the image of t in the residue field. If c = 0 the map is f ↦ -f, surjective. If c ≠ 0,
c X - 1 has degree 1, so it is not a unit and 1 is not in the image. So the locus is V(t).
It contains the prime (X), and it is not open: the generic point (0) specializes to (X), so an
open set containing (X) would contain (0), forcing X = 0.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _ t locus
  have hlocus : locus = {p | t ∈ p.asIdeal} := by
    ext p
    change Function.Surjective _ ↔ t ∈ p.asIdeal
    rw [← Ideal.algebraMap_residueField_eq_zero]
    constructor
    · intro hs
      by_contra hc
      obtain ⟨f, hf⟩ := hs 1
      have hu : IsUnit (C (algebraMap k[X] p.asIdeal.ResidueField t) * X - 1) :=
        IsUnit.of_mul_eq_one _ hf
      have hd := natDegree_eq_zero_of_isUnit hu
      rw [← C_1, natDegree_sub_C, natDegree_C_mul_X _ hc] at hd
      exact one_ne_zero hd
    · intro hc g
      exact ⟨-g, by simp [hc]⟩
  let p0 : PrimeSpectrum k[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩
  have hp0 : p0 ∈ locus := by
    rw [hlocus]
    exact Ideal.mem_span_singleton_self X
  refine ⟨hlocus, ⟨p0, hp0⟩, fun ho => ?_⟩
  let η : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
  have hsp : η ⤳ p0 := (PrimeSpectrum.le_iff_specializes η p0).1 (fun x hx => by
    rw [(Ideal.mem_bot).1 hx]
    exact Ideal.zero_mem _)
  have hη := hsp.mem_open ho hp0
  rw [hlocus] at hη
  exact X_ne_zero ((Ideal.mem_bot).1 hη)
