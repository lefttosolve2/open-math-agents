import OMAStatements.S_mo_21751
import Mathlib
open OMA.S_mo_21751
open TensorProduct
namespace OMAAux_S_mo_21751
open TensorProduct
theorem main_aux :
    ¬ Function.Injective (fun p : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) =>
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom
          p))  := by
  intro h
  let f1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
    (fun _ _ => Commute.all _ _)
  let f2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
    (fun _ _ => Commute.all _ _)
  let p1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f1.toRingHom, RingHom.ker_isPrime _⟩
  let p2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f2.toRingHom, RingHom.ker_isPrime _⟩
  have hne : p1 ≠ p2 := by
    intro e
    have e' : RingHom.ker f1.toRingHom = RingHom.ker f2.toRingHom :=
      congrArg PrimeSpectrum.asIdeal e
    set t : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] Complex.I with ht
    have h1 : t ∈ RingHom.ker f1.toRingHom := by
      change f1 t = 0
      simp [ht, f1]
    rw [e'] at h1
    change f2 t = 0 at h1
    simp [ht, f2] at h1
  apply hne
  apply h
  have key : ∀ (f : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ) (g : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ),
      Ideal.comap g.toRingHom (RingHom.ker f.toRingHom) = ⊥ := by
    intro f g
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective _)
  refine Prod.ext (PrimeSpectrum.ext ?_) (PrimeSpectrum.ext ?_)
  · change Ideal.comap _ (RingHom.ker f1.toRingHom) = Ideal.comap _ (RingHom.ker f2.toRingHom)
    rw [key, key]
  · change Ideal.comap _ (RingHom.ker f1.toRingHom) = Ideal.comap _ (RingHom.ker f2.toRingHom)
    rw [key, key]
end OMAAux_S_mo_21751

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by exact @OMAAux_S_mo_21751.main_aux
