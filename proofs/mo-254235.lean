import OMAStatements.S_mo_254235
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic
namespace V254235
noncomputable def X (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t,Real.sin t;Real.sin t,-Real.cos t]
noncomputable def Y (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin t,Real.cos t;Real.cos t,Real.sin t]
lemma square (t : ℝ) : X t ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]
lemma cube (t : ℝ) : X t ^ 3 = X t := by
  rw [show (3 : ℕ)=2+1 by omega,pow_succ,square,one_mul]
lemma perX : Function.Periodic X (2*Real.pi) := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X,Real.sin_add_two_pi,Real.cos_add_two_pi]
lemma perY : Function.Periodic Y (2*Real.pi) := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Y,Real.sin_add_two_pi,Real.cos_add_two_pi]
lemma derivX (t : ℝ) (i j : Fin 2) : HasDerivAt (fun s => X s i j) (Y t i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [X,Y] using Real.hasDerivAt_cos t
  · simpa [X,Y] using Real.hasDerivAt_sin t
  · simpa [X,Y] using Real.hasDerivAt_sin t
  · convert! (Real.hasDerivAt_cos t).neg using 1 <;> simp [X,Y]
lemma derivY (t : ℝ) (i j : Fin 2) : HasDerivAt (fun s => Y s i j) ((-X t) i j) t := by
  fin_cases i <;> fin_cases j
  · convert! (Real.hasDerivAt_sin t).neg using 1 <;> simp [X,Y]
  · simpa [X,Y] using Real.hasDerivAt_cos t
  · simpa [X,Y] using Real.hasDerivAt_cos t
  · simpa [X,Y] using Real.hasDerivAt_sin t
lemma not_diag (t : ℝ) : ¬ ((X t).IsDiag ∧ (Y t).IsDiag) := by
  rintro ⟨hx,hy⟩
  have hs : Real.sin t=0 := by simpa [X] using hx (i := 0) (j := 1) (by decide)
  have hc : Real.cos t=0 := by simpa [Y] using hy (i := 0) (j := 1) (by decide)
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma nonconstant : ∃ s t, (X s,Y s) ≠ (X t,Y t) := by
  refine ⟨0,Real.pi,?_⟩
  intro h
  have hc := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 0) h
  norm_num [X] at hc
lemma whole : ∃ (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ),
    0 < T ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
    (∃ s t, (X s,Y s) ≠ (X t,Y t)) ∧
    (∀ t i j,
      HasDerivAt (fun s => X s i j) ((Y t-(X t^3-X t)) i j) t ∧
      HasDerivAt (fun s => Y s i j) ((-X t) i j) t) ∧
    ∀ t, ¬ ((X t).IsDiag ∧ (Y t).IsDiag) := by
  refine ⟨X,Y,2*Real.pi,mul_pos (by norm_num) Real.pi_pos,perX,perY,nonconstant,?_,not_diag⟩
  intro t i j
  have hc : X t^3-X t=0 := sub_eq_zero.mpr (cube t)
  refine ⟨?_,derivY t i j⟩
  simpa only [hc,sub_zero] using derivX t i j
end V254235

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  exact V254235.whole
