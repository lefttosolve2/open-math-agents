import OMAStatements.S_mse_282748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_282748.main := by
  intro m k X P d _ hd h
  set Y : Matrix (Fin m) (Fin m) ℂ := (↑(P⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X * (↑P : Matrix (Fin m) (Fin m) ℂ) with hY
  have hpow : Y ^ k = Matrix.diagonal d := by
    rw [hY, Units.conj_pow']
    exact h
  have hc : Y * Matrix.diagonal d = Matrix.diagonal d * Y := by
    rw [← hpow]
    exact (Commute.self_pow Y k).eq
  have hoff : ∀ i j, i ≠ j → Y i j = 0 := by
    intro i j hij
    have h1 := congrFun (congrFun hc i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have hne : d j - d i ≠ 0 := sub_ne_zero.mpr (fun h2 => hij (hd h2).symm)
    have h3 : Y i j * (d j - d i) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_right hne
  have hdiag : Y = Matrix.diagonal (fun i => Y i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, hoff i j hij]
  refine ⟨fun i => Y i i, hdiag, ?_⟩
  have h1 : (Matrix.diagonal (fun i => Y i i)) ^ k = Matrix.diagonal d := by
    rw [← hdiag]
    exact hpow
  rw [Matrix.diagonal_pow] at h1
  intro i j hij
  apply hd
  have h2 := congrFun (congrFun h1 i) i
  have h3 := congrFun (congrFun h1 j) j
  simp only [Matrix.diagonal_apply_eq, Pi.pow_apply] at h2 h3
  have hij2 : Y i i = Y j j := hij
  rw [← h2, ← h3, hij2]
