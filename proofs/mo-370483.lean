import OMAStatements.S_mo_370483
import Mathlib

open Matrix
def OMA.g : ℤ × ℤ →+* (Fin 2 → ℤ) := RingHom.pi ![RingHom.fst ℤ ℤ, RingHom.snd ℤ ℤ]

def OMA.f : ℤ × ℤ →+* RingCat.of (Matrix (Fin 2) (Fin 2) ℤ) :=
  (Matrix.diagonalRingHom (Fin 2) ℤ).comp OMA.g

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  refine ⟨RingCat.of (Matrix (Fin 2) (Fin 2) ℤ), OMA.f, ?_⟩
  rintro ⟨B, C, e, he⟩
  have hx := he (1, 0)
  simp only [Int.cast_one, Int.cast_zero] at hx
  let x : Matrix (Fin 2) (Fin 2) ℤ := OMA.f (1, 0)
  let y : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  have hxy : x * y = y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, OMA.f, OMA.g, RingHom.pi_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hyx : y * x = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x, y, OMA.f, OMA.g, RingHom.pi_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have key : e y = 0 := by
    have h1 : e y = e x * e y := by rw [← map_mul]; exact congrArg e hxy.symm
    have h2 : e y * e x = 0 := by rw [← map_mul]; rw [hyx]; exact map_zero e
    have hx' : e x = (1, 0) := hx
    rw [hx'] at h1 h2
    rw [h1]
    ext
    · have := congrArg Prod.fst h2; simpa using this
    · simp
  have : y = 0 := by
    have := e.injective (key.trans (map_zero e).symm); exact this
  have h01 := congrFun (congrFun this 0) 1
  simp [y] at h01
