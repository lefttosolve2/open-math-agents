import OMAStatements.S_mo_370483
import Mathlib

private def diagMap : ℤ × ℤ →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun z := !![z.1, 0; 0, z.2]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma centralImage {A : RingCat.{0}} {f : ℤ × ℤ →+* A}
    (h : OMA.S_mo_370483.ComesFromDecomposition f) (a : A) :
    f (1,0) * a = a * f (1,0) := by
  obtain ⟨B,C,e,he⟩ := h
  apply e.injective
  rw [map_mul, map_mul, he]
  ext <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  refine ⟨RingCat.of (Matrix (Fin 2) (Fin 2) ℤ), diagMap, ?_⟩
  intro h
  have hc := centralImage h (!![0,1;0,0] : Matrix (Fin 2) (Fin 2) ℤ)
  have hh := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℤ => m 0 1) hc
  trivial
