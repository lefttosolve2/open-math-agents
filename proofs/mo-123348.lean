import OMAStatements.S_mo_123348
import Mathlib

/-!
# Disproof for MathOverflow 123348

Disproves `OMA.S_mo_123348.main` using `k = ℂ`, `R = ℂ[X]`, `I = Ideal.span {X}`,
`A = B = ℂ[X]`, `C = ℂ[X] ⧸ I`, `f = (X · -) : ℂ[X] →ₗ[ℂ[X]] ℂ[X]`, and `g = I.mkQ`.
Every hypothesis holds (`C` is free of rank 1 over `R ⧸ I`), yet `f.rTensor (R ⧸ I)` kills the
nonzero element `1 ⊗ₜ (1 : R ⧸ I)`.
-/

namespace OMA.P_mo_123348

end OMA.P_mo_123348

open scoped TensorProduct

/-- Disproves `OMA.S_mo_123348.main` via the short exact sequence
`0 → ℂ[X] →^{·X} ℂ[X] → ℂ[X]/(X) → 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro hmain
  let I : Ideal (Polynomial ℂ) := Ideal.span {(Polynomial.X : Polynomial ℂ)}
  have hI_prime : I.IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.irreducible_X.prime
  let f : Polynomial ℂ →ₗ[Polynomial ℂ] Polynomial ℂ :=
    (Polynomial.X : Polynomial ℂ) • LinearMap.id
  let g : Polynomial ℂ →ₗ[Polynomial ℂ] (Polynomial ℂ ⧸ I) := I.mkQ
  have hf_inj : Function.Injective f := by
    intro a b hab
    change Polynomial.X * a = Polynomial.X * b at hab
    exact mul_left_cancel₀ Polynomial.X_ne_zero hab
  have hg_surj : Function.Surjective g := I.mkQ_surjective
  have hfg_exact : Function.Exact f g := by
    intro b
    change Ideal.Quotient.mk I b = 0 ↔ b ∈ Set.range f
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by change Polynomial.X * c = b; exact hc.symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by change Polynomial.X * c = b at hc; exact hc.symm⟩
  have hinj := hmain ℂ (Polynomial ℂ) I (Polynomial ℂ) (Polynomial ℂ) (Polynomial ℂ ⧸ I)
    f g hf_inj hfg_exact hg_surj
  let z : Polynomial ℂ ⊗[Polynomial ℂ] (Polynomial ℂ ⧸ I) := (1 : Polynomial ℂ) ⊗ₜ[Polynomial ℂ] 1
  have hz_ne0 : z ≠ 0 := by
    intro hz0
    have hlid := congr_arg (TensorProduct.lid (Polynomial ℂ) (Polynomial ℂ ⧸ I)) hz0
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
    have h1 : (1 : Polynomial ℂ) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hlid
    exact hI_prime.ne_top ((Ideal.eq_top_iff_one I).mpr h1)
  have hfz : f.rTensor (Polynomial ℂ ⧸ I) z = 0 := by
    change (f 1) ⊗ₜ[Polynomial ℂ] (1 : Polynomial ℂ ⧸ I) = 0
    have hf1 : f 1 = Polynomial.X := by simp [f]
    have hX1 : (Polynomial.X : Polynomial ℂ) = (Polynomial.X : Polynomial ℂ) • (1 : Polynomial ℂ) := by
      rw [smul_eq_mul, mul_one]
    rw [hf1, hX1, TensorProduct.smul_tmul]
    have hX0 : (Polynomial.X : Polynomial ℂ) • (1 : Polynomial ℂ ⧸ I) = 0 := by
      change Ideal.Quotient.mk I Polynomial.X * (1 : Polynomial ℂ ⧸ I) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [hX0, TensorProduct.tmul_zero]
  exact hz_ne0 (hinj (hfz.trans (map_zero _).symm))
