import OMAStatements.S_mo_370883
import Mathlib

open Matrix Polynomial
private def f : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun p := !![p.1, p.2, 0; p.2, -p.1, 0; 0, 0, 0]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm] 
  map_smul' c p := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma fi : Function.Injective f := by
  intro p q h
  exact Prod.ext (congrFun (congrFun h 0) 0) (congrFun (congrFun h 0) 1)

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  refine ⟨LinearMap.range f, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj fi]; simp
  · rintro _ ⟨p, rfl⟩
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [Matrix.trace, Fin.sum_univ_three, f, Matrix.diag]
  · rintro _ ⟨⟨a,b⟩, rfl⟩ hn
    have hp : 0 < a^2+b^2 := by
      by_contra! h
      have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      subst a; subst b; exact hn (f.map_zero)
    let r := Real.sqrt (a^2+b^2)
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hs : r^2 = a^2+b^2 := Real.sq_sqrt hp.le
    refine ⟨-r, 0, r, by linarith, hr, ?_⟩
    have he := congrArg (C : ℝ → ℝ[X]) hs
    simp only [map_pow, map_add] at he
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, f, Matrix.diagonal] <;> linear_combination X * he
