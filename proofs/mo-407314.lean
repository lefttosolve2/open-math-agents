import OMAStatements.S_mo_407314
import Mathlib

/-! Disproof: g = diag(1, C+1) fixes x = (1,0) and scales eta = (0,1) by C+1, so
(C+1) N_x(eta) <= C N_x(eta) with N_x(eta) > 0, a contradiction. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hdef, C, hC, hbound⟩
  set lam : ℝ := C + 1 with hlam
  have hlam0 : lam ≠ 0 := by positivity
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, lam]
  have hdet : IsUnit M.det := by
    simp [M, Matrix.det_fin_two_of, hlam0]
  let g : Matrix.GeneralLinearGroup (Fin 2) ℝ := Matrix.GeneralLinearGroup.mk'' M hdet
  have hg : g.1 = M := rfl
  have e1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  let x : {x : Fin 2 → ℝ // x ≠ 0} := ⟨![1, 0], e1⟩
  have hfd : ∀ η, fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec g.1 z) x.1 η = Matrix.mulVec g.1 η := by
    intro η
    have : (fun z : Fin 2 → ℝ => Matrix.mulVec g.1 z) =
        ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' g.1)) := by
      funext z; simp [Matrix.toLin'_apply]
    rw [this, ContinuousLinearMap.fderiv]
    simp [Matrix.toLin'_apply]
  have hy : x.1 = Matrix.mulVec g.1 x.1 := by
    rw [hg]; ext i; fin_cases i <;> simp [M, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this
  have h := hbound g x x hy ![0, 1]
  rw [hfd] at h
  have hv : Matrix.mulVec g.1 ![0, 1] = lam • (![0, 1] : Fin 2 → ℝ) := by
    rw [hg]; ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < lam)] at h
  have hpos : 0 < N x ![0, 1] := by
    rcases (apply_nonneg (N x) ![0, 1]).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (hdef x _ h'.symm) e2
  nlinarith
