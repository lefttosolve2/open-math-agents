import OMAStatements.S_mo_286347
import Mathlib

-- Problem mo-286347: yes. For R = ℂ, the regular representation over ℝ,
-- x + iy ↦ [[x, -y], [y, x]], composed with the inclusion ℝ → ℂ on entries, is an injective
-- ring homomorphism ℂ → M₂(ℂ), and the image of i is not diagonal.

namespace OMA.P_mo_286347

theorem main_proof :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (n : ℕ)
      (f : R →+* Matrix (Fin n) (Fin n) R),
      Function.Injective f ∧ ∃ r : R, ¬ (f r).IsDiag := by
  let g : ℂ →+* Matrix (Fin 2) (Fin 2) ℂ :=
    ((algebraMap ℝ ℂ).mapMatrix).comp (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
  have hg : ∀ z : ℂ, g z = !![(z.re : ℂ), -(z.im : ℂ); (z.im : ℂ), (z.re : ℂ)] := by
    intro z
    simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.leftMulMatrix_complex]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨ℂ, inferInstance, inferInstance, 2, g, ?_, Complex.I, ?_⟩
  · intro a b h
    rw [hg, hg] at h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 0
    simp at h1 h2
    exact Complex.ext h1 h2
  · intro hd
    have := hd (i := 1) (j := 0) (by decide)
    rw [hg] at this
    simp at this

end OMA.P_mo_286347

theorem OMA.solution : type_of% @OMA.S_mo_286347.main := OMA.P_mo_286347.main_proof
