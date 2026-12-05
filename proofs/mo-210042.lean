import OMAStatements.S_mo_210042
import Mathlib

open Polynomial

lemma OMA.surj_iff_210042 {k : Type*} [Field k] (p : PrimeSpectrum k[X]) :
    Function.Surjective (fun f : p.asIdeal.ResidueField[X] =>
      (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f) ↔
      (X : k[X]) ∈ p.asIdeal := by
  rw [← Ideal.algebraMap_residueField_eq_zero (I := p.asIdeal)]
  constructor
  · intro h
    by_contra ha
    obtain ⟨f, hf⟩ := h 1
    have h2 := congrArg (Polynomial.eval (algebraMap k[X] p.asIdeal.ResidueField X)⁻¹) hf
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one] at h2
    rw [mul_inv_cancel₀ ha] at h2
    simp at h2
  · intro ha g
    refine ⟨-g, ?_⟩
    simp [ha]

theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _ t locus
  have hloc : locus = {p | t ∈ p.asIdeal} := by
    ext p
    exact OMA.surj_iff_210042 p
  have hp : (Ideal.span {(X : k[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  refine ⟨hloc, ?_, ?_⟩
  · rw [hloc]
    exact ⟨⟨Ideal.span {X}, hp⟩, Ideal.mem_span_singleton_self X⟩
  · rw [hloc]
    intro hopen
    have hspec : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k[X]) ⤳ ⟨Ideal.span {X}, hp⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp
        (show (⊥ : Ideal k[X]) ≤ Ideal.span {X} from bot_le)
    have hmem := hspec.mem_open hopen (Ideal.mem_span_singleton_self X)
    have hX : (X : k[X]) ∈ (⊥ : Ideal k[X]) := hmem
    have hX0 : (X : k[X]) = 0 := (Ideal.mem_bot).mp hX
    exact X_ne_zero hX0
