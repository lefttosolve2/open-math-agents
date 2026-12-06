import OMAStatements.S_mo_224928
import Mathlib

/-!
# Proof of mo-224928: Non-cocycle generator on SU(2)

We take the traceless anti-Hermitian matrix `A = diag(i, -i)` and witness failure of the
right-action cocycle equation using `U = !![0, 1; -1, 0]` and `V = !![3/5, 4i/5; 4i/5, 3/5]`
in `SU(2)`, separating the `(0, 1)` entries (`24 / 25 ≠ 72 / 25`).
-/

namespace OMA.P_mo_224928

open OMA.S_mo_224928

private def A0 : M := !![Complex.I, 0; 0, -Complex.I]
private def Umat : M := !![0, 1; -1, 0]
private noncomputable def Vmat : M :=
  !![(3 : ℂ) / 5, 4 * Complex.I / 5; 4 * Complex.I / 5, (3 : ℂ) / 5]

private lemma Umat_mem : Umat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Umat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  · simp [Umat, Matrix.det_fin_two]

private lemma Vmat_mem : Vmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_⟩
  · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Vmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · simp [Vmat, Matrix.det_fin_two]
    ring_nf
    norm_num [Complex.I_sq]

theorem main_proof : type_of% @OMA.S_mo_224928.main := by
  refine ⟨A0, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A0, Matrix.conjTranspose_apply]
  · simp [A0, Matrix.trace, Matrix.diag]
  · intro hcoc
    let U : G := ⟨Umat, Umat_mem⟩
    let V : G := ⟨Vmat, Vmat_mem⟩
    have h01 := congrArg (fun X : M => X 0 1) (hcoc U V)
    simp only [generator, U, V, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, A0, Umat, Vmat] at h01
    have hre := congrArg Complex.re h01
    norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im] at hre

end OMA.P_mo_224928

theorem OMA.solution : type_of% @OMA.S_mo_224928.main := OMA.P_mo_224928.main_proof
