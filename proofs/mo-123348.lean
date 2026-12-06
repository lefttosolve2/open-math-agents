import OMAStatements.S_mo_123348
import Mathlib

/-!
Counterexample: `R = ℂ[X]`, `I = (X)`, `0 → R --(X·)--> R → R/I → 0`. After `⊗ R/I` the map `X·`
becomes zero on `R ⊗ R/I ≅ R/I ≠ 0`, so it is not injective. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_123348

open Polynomial TensorProduct

noncomputable abbrev R : Type := ℂ[X]

noncomputable abbrev I : Ideal R := Ideal.span {(X : ℂ[X])}

instance instPrimeI : I.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

noncomputable def f : R →ₗ[R] R := LinearMap.mulLeft R (X : ℂ[X])

noncomputable def g : R →ₗ[R] R ⧸ I := Submodule.mkQ I

lemma f_apply (a : R) : f a = X * a := rfl

lemma f_inj : Function.Injective f := by
  intro a b h
  rw [f_apply, f_apply] at h
  exact mul_left_cancel₀ X_ne_zero h

lemma g_surj : Function.Surjective g := Submodule.mkQ_surjective I

lemma fg_exact : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    have hy' : y ∈ I := (Submodule.Quotient.mk_eq_zero I).1 hy
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hy'
    exact ⟨a, by rw [f_apply, mul_comm, ha]⟩
  · rintro ⟨a, rfl⟩
    show Submodule.Quotient.mk (f a) = 0
    rw [Submodule.Quotient.mk_eq_zero, f_apply]
    exact Ideal.mul_mem_right a I (Ideal.mem_span_singleton_self X)

lemma not_inj : ¬ Function.Injective (f.rTensor (R ⧸ I)) := by
  intro h
  have h1 : f.rTensor (R ⧸ I) ((1 : R) ⊗ₜ[R] (Submodule.Quotient.mk (1 : R) : R ⧸ I)) = 0 := by
    rw [LinearMap.rTensor_tmul, f_apply, ← smul_eq_mul, TensorProduct.smul_tmul,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero I).2 (Ideal.mem_span_singleton_self X),
      TensorProduct.tmul_zero]
  have h2 : ((1 : R) ⊗ₜ[R] (Submodule.Quotient.mk (1 : R) : R ⧸ I)) = 0 :=
    h (by rw [h1, map_zero])
  have h3 := congrArg (TensorProduct.lid R (R ⧸ I)) h2
  rw [TensorProduct.lid_tmul, map_zero, one_smul, Submodule.Quotient.mk_eq_zero] at h3
  exact (Ideal.ne_top_iff_one I).1 instPrimeI.ne_top h3

end OMA.P_mo_123348

open OMA.P_mo_123348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro h
  exact not_inj (h ℂ R I R R (R ⧸ I) f g f_inj fg_exact g_surj)
