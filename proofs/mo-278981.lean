import OMAStatements.S_mo_278981
import Mathlib

open OMA.S_mo_278981 Matrix
open scoped Kronecker

noncomputable def Qm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -Complex.I, Complex.I]

noncomputable def lam (z : ℂ) : Fin 2 → ℂ := ![z, star z]

theorem eig (z : ℂ) (a b : Fin 2) :
    ∑ c : Fin 2, ((![![(z.re : ℂ), -(z.im : ℂ)], ![(z.im : ℂ), (z.re : ℂ)]] a c) * Qm c b) =
      Qm a b * lam z b := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, Qm, lam, Complex.star_def] <;>
    apply Complex.ext <;> simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have hreal : H.det.im = 0 := by
    have h1 : star H.det = H.det := by
      rw [← det_conjTranspose, hH.eq]
    have := congrArg Complex.im h1
    simp [Complex.star_def] at this
    linarith
  refine ⟨hreal, ?_⟩
  let HC : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := (Hreal H).map (fun x => (x : ℂ))
  let P : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Qm
  let BD : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℂ := blockDiagonal ![H, H.map star]
  have hcomm : HC * P = P * BD := by
    ext ⟨j, a⟩ ⟨k, b⟩
    simp only [HC, P, BD, mul_apply, Fintype.sum_prod_type, kronecker_apply, one_apply,
      blockDiagonal_apply', map_apply, Hreal]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := eig (H j k) a b
    rw [Finset.sum_eq_single k (fun x _ hx => by simp [hx]) (by simp)]
    simp only [if_true]
    have e : ∀ c, ((![![(H j k).re, -(H j k).im], ![(H j k).im, (H j k).re]] a c : ℝ) : ℂ) =
        ![![((H j k).re : ℂ), -((H j k).im : ℂ)], ![((H j k).im : ℂ), ((H j k).re : ℂ)]] a c := by
      intro c; fin_cases a <;> fin_cases c <;> simp
    simp only [e]
    rw [this]
    congr 1
    fin_cases b <;> simp [lam]
  have hdetP : P.det ≠ 0 := by
    simp only [P, det_kronecker, det_one, one_pow, one_mul, Qm, det_fin_two_of]
    apply pow_ne_zero
    intro h
    have := congrArg Complex.im h
    simp at this
  have hd := congrArg det hcomm
  rw [det_mul, det_mul, mul_comm] at hd
  have hHC : HC.det = BD.det := mul_left_cancel₀ hdetP hd
  have hBD : BD.det = H.det * star H.det := by
    simp only [BD, det_blockDiagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact (RingHom.map_det (starRingEnd ℂ) H).symm
  have hHC2 : HC.det = ((Hreal H).det : ℂ) := (RingHom.map_det Complex.ofRealHom (Hreal H)).symm
  rw [hHC2, hBD] at hHC
  have := congrArg Complex.re hHC
  simp [Complex.star_def, hreal] at this
  rw [this]; ring
