import OMAStatements.S_mo_123348
import Mathlib

/-!
Disproof of the claim of MathOverflow question 123348
(https://mathoverflow.net/questions/123348), as formalised in the statement: pulling back a
short exact sequence `0 → A → B → i_* C → 0` along a closed immersion `i : Y ⊂ X`, with `C`
locally free on `Y`, need not stay left exact.

Counterexample: `X = 𝔸¹ = Spec ℂ[X]`, `Y` the origin, i.e. `I = (X)`, and the sequence
`0 → ℂ[X] → ℂ[X] → ℂ[X]/(X) → 0` given by multiplication by `X` followed by the quotient map.
Here `C = ℂ[X]/(X)` is free of rank one over `ℂ[X]/(X)`. After tensoring with `ℂ[X]/(X)` the
first map sends `1 ⊗ 1` to `X ⊗ 1 = 1 ⊗ (X • 1) = 0`, while `1 ⊗ 1 ≠ 0` because
`ℂ[X] ⊗ ℂ[X]/(X) ≅ ℂ[X]/(X)` is a nonzero ring. (Equivalently `Tor₁(C, O_Y) = I/I² ≠ 0`.)

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P123348

open Polynomial TensorProduct

/-- The ideal `(X)` of `ℂ[X]`. -/
noncomputable abbrev I : Ideal ℂ[X] := Ideal.span {X}

instance : (I).IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero)).mpr prime_X

/-- Multiplication by `X` on `ℂ[X]`. -/
noncomputable abbrev f : ℂ[X] →ₗ[ℂ[X]] ℂ[X] := LinearMap.mulLeft ℂ[X] X

/-- The quotient map `ℂ[X] → ℂ[X]/(X)`. -/
noncomputable abbrev g : ℂ[X] →ₗ[ℂ[X]] (ℂ[X] ⧸ I) := Submodule.mkQ I

theorem f_injective : Function.Injective f := by
  intro a b h
  simpa [f] using h

theorem exact_f_g : Function.Exact f g := by
  intro y
  simp only [g, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range, f,
    LinearMap.mulLeft_apply]
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩

theorem g_surjective : Function.Surjective g := Submodule.mkQ_surjective _

theorem one_tmul_ne_zero : (1 : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I) ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lid ℂ[X] (ℂ[X] ⧸ I)) h
  simp at this

theorem rTensor_one_tmul :
    (f.rTensor (ℂ[X] ⧸ I)) ((1 : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I)) = 0 := by
  have h0 : (X : ℂ[X]) • (1 : ℂ[X] ⧸ I) = 0 := by
    have h : Ideal.Quotient.mk I ((X : ℂ[X]) • (1 : ℂ[X])) = 0 := by
      rw [smul_eq_mul, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact h
  have h1 : (X : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I)
      = (1 : ℂ[X]) ⊗ₜ[ℂ[X]] ((X : ℂ[X]) • (1 : ℂ[X] ⧸ I)) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [LinearMap.rTensor_tmul]
  simp only [f, LinearMap.mulLeft_apply, mul_one]
  rw [h1, h0, TensorProduct.tmul_zero]

end OMA.P123348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro h
  have hinj := h ℂ (Polynomial ℂ) OMA.P123348.I (Polynomial ℂ) (Polynomial ℂ)
    (Polynomial ℂ ⧸ OMA.P123348.I)
    OMA.P123348.f OMA.P123348.g OMA.P123348.f_injective OMA.P123348.exact_f_g
    OMA.P123348.g_surjective
  have := hinj (OMA.P123348.rTensor_one_tmul.trans (map_zero _).symm)
  exact OMA.P123348.one_tmul_ne_zero this
