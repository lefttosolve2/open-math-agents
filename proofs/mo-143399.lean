import OMAStatements.S_mo_143399
import Mathlib

-- Problem: Hermitian forms over quaternion algebra
-- Upstream: formal-conjectures statements/mo-143399.lean:0 (declaration OMA.S_mo_143399.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Explicit splitting: `I = [[0, a], [1, 0]]`, `J = [[α, -a t], [t, -α]]` satisfy `I² = a`,
`J² = (α² - a t²) = b`, `J I = -I J`, giving an algebra map `ℍ[K, a, 0, b] → M₂(K)`
(`QuaternionAlgebra.Basis.liftHom`). Its kernel is trivial: the four entries of
`r + x I + y J + z IJ` force `2r = 0`, `2a x = 0`, `2ab y = 0`, `2ab z = 0` (using
`α² = a t² + b`). Both sides have dimension 4, so the map is bijective.
-/

namespace OMA.MO143399
open OMA.S_mo_143399

theorem solution_main' : type_of% @OMA.S_mo_143399.main := by
  intro K _ h2 a b t α ha hb hrel
  let I : Matrix (Fin 2) (Fin 2) K := !![0, a; 1, 0]
  let J : Matrix (Fin 2) (Fin 2) K := !![α, -(a * t); t, -α]
  let q : QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b :=
    { i := I, j := J, k := I * J,
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [I, Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination hrel
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [I, J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  let φ := q.liftHom
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : ∀ i j, (φ x) i j = 0 := fun i j => by rw [hx]; rfl
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp [φ, q, I, J, QuaternionAlgebra.Basis.lift, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.algebraMap_matrix_apply] at e00 e01 e10 e11
    have hre : (2 : K) * x.re = 0 := by linear_combination e00 + e11
    have himI : (2 * a) * x.imI = 0 := by linear_combination a * e10 + e01
    have himJ : (2 * a * b) * x.imJ = 0 := by
      linear_combination a * α * (e00 - e11) - t * a * (a * e10 - e01) - 2 * a * x.imJ * hrel
    have himK : (2 * a * b) * x.imK = 0 := by
      linear_combination α * (a * e10 - e01) - a * t * (e00 - e11) - 2 * a * x.imK * hrel
    have h2a : (2 * a) ≠ 0 := mul_ne_zero h2 ha
    have h2ab : (2 * a * b) ≠ 0 := mul_ne_zero h2a hb
    ext
    · exact (mul_eq_zero.1 hre).resolve_left h2
    · exact (mul_eq_zero.1 himI).resolve_left h2a
    · exact (mul_eq_zero.1 himJ).resolve_left h2ab
    · exact (mul_eq_zero.1 himK).resolve_left h2ab
  have hsurj : Function.Surjective φ := by
    have hdim : Module.finrank K (QuaternionAlgebra K a 0 b) =
        Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
      rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
      simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := φ.toLinearMap)).1 hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

end OMA.MO143399

theorem OMA.solution : type_of% @OMA.S_mo_143399.main := OMA.MO143399.solution_main'
