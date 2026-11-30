import OMAStatements.S_mo_478879

open scoped TensorProduct
open Algebra.TensorProduct Polynomial

private abbrev A := Polynomial ℚ
private abbrev R := A ⊗[ℚ] A

theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  dsimp only
  let μ : R →ₐ[ℚ] A := lmul' ℚ
  let : Algebra R A := μ.toRingHom.toAlgebra
  refine ⟨inferInstance, fun h => ?_⟩
  let m : R →ₗ[R] A := Algebra.linearMap R A
  have hμ (x : R) : m x = μ x := rfl
  have hm : Function.Surjective m := by
    intro p
    exact ⟨p ⊗ₜ[ℚ] 1, by rw [hμ]; simp [μ]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property m LinearMap.id hm
  let e := s 1
  have he : μ e = 1 := by
    rw [← hμ]
    exact DFunLike.congr_fun hs (1 : A)
  let t : R := X ⊗ₜ[ℚ] (1 : A) - (1 : A) ⊗ₜ[ℚ] X
  have ht : μ t = 0 := by simp [μ, t]
  have hte : t * e = 0 := by
    change t • s 1 = 0
    rw [← s.map_smul, Algebra.smul_def]
    change s (μ t * 1) = 0
    simp [ht]
  let ev : A →ₐ[ℚ] ℚ := aeval 0
  let z : A →ₐ[ℚ] A := (Algebra.ofId ℚ A).comp ev
  let φ : R →ₐ[ℚ] A := lift (AlgHom.id ℚ A) z (fun _ _ => Commute.all _ _)
  have hφ : φ t = X := by simp [φ, t, z, ev, lift_tmul]
  have hp : φ e = 0 := by
    have hh : X * φ e = 0 := by simpa only [map_mul, map_zero, hφ] using congrArg φ hte
    exact (mul_eq_zero.mp hh).resolve_left X_ne_zero
  have hcomp : ev.comp φ = ev.comp μ := by
    apply Algebra.TensorProduct.ext'
    intro p q
    simp [φ, μ, z, ev, lift_tmul]
  have hz := DFunLike.congr_fun hcomp e
  change ev (φ e) = ev (μ e) at hz
  rw [hp, he, map_zero, map_one] at hz
  exact zero_ne_one hz
