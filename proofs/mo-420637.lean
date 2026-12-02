import OMAStatements.S_mo_420637
import Mathlib

namespace H420637
open OMA.S_mo_420637 MvPolynomial

lemma zero_of (f : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hf : ∀ w ∈ orbit 1, MvPolynomial.eval (fun ij => w ij.1 ij.2) f = 0) : f = 0 := by
  set D : MvPolynomial (Fin 2 × Fin 2) ℂ := X (0,0) * X (1,1) - X (0,1) * X (1,0) with hD
  have hD0 : D ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => (1 : Mat) ij.1 ij.2)) h
    simp [hD] at this
  have hfD : f * D = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x D = 0
    · simp [hx]
    · let M : Mat := Matrix.of fun i j => x (i, j)
      have hdet : M.det ≠ 0 := by
        rw [Matrix.det_fin_two]; simpa [hD, M] using hx
      have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      let g : GL (Fin 2) ℂ := ⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩
      have := hf M ⟨g, by simp [g]⟩
      have hx' : (fun ij : Fin 2 × Fin 2 => M ij.1 ij.2) = x := by
        funext ij; simp [M]
      rw [hx'] at this
      simp [this]
  rcases mul_eq_zero.mp hfD with h | h
  · exact h
  · exact absurd h hD0

end H420637

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  open OMA.S_mo_420637 in
  refine ⟨fun f hf => by rw [H420637.zero_of f hf]; simp, fun t => !![t, -1; 0, 0], ?_, ?_⟩
  · intro t f hf; rw [H420637.zero_of f hf]; simp
  · rintro s t ⟨g, hg⟩
    have h1 := congrFun (congrFun hg 0) 0
    have h2 := congrFun (congrFun hg 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    rw [h2] at h1; simpa using h1
