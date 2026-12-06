import OMAStatements.S_mo_191946
open OMA.S_mo_191946
open scoped Classical

def W : Equiv.Perm (Fin 4) :=
  ⟨![1,3,0,2], ![2,0,3,1], by intro x; fin_cases x <;> rfl, by intro x; fin_cases x <;> rfl⟩

def YY : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 2 then 1 else 0

def s00 : FreeSlot W := ⟨(0,0), by decide⟩
def s21 : FreeSlot W := ⟨(2,1), by decide⟩
def s01 : FreeSlot W := ⟨(0,1), by decide⟩

theorem slot_cases (x : FreeSlot W) : x = s00 ∨ x = s21 ∨ x = s01 := by
  obtain ⟨⟨i, j⟩, h⟩ := x
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | (left; rfl) | (right; left; rfl) | (right; right; rfl)

theorem Eapply (x : FreeSlot W → ℂ) : echelonMatrix W x =
    Matrix.of ![![x s00, x s01, 1, 0], ![1, 0, 0, 0], ![0, x s21, 0, 1], ![0, 1, 0, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [echelonMatrix, W, s00, s21, s01]

theorem mem_iff (x : FreeSlot W → ℂ) :
    x ∈ springerIntersection YY W ↔ x s00 * x s21 = 0 := by
  constructor
  · rintro ⟨U, hU, h⟩
    have e11 := congrFun (congrFun h 1) 1
    have e01 := congrFun (congrFun h 0) 1
    rw [Eapply] at e11 e01
    have u11 := hU 1 1 le_rfl
    have u21 := hU 2 1 (by decide)
    have u31 := hU 3 1 (by decide)
    simp [Matrix.mul_apply, Fin.sum_univ_four, YY, u11, u21, u31] at e11 e01
    rcases e01 with h | h
    · simp [h]
    · simp [e11, h]
  · intro h
    refine ⟨Matrix.of ![![0, x s21, 0, 1], ![0,0,0,0], ![0,0,0,-(x s00)], ![0,0,0,0]], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [Eapply]
      have h2 := mul_eq_zero.1 h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, YY] <;> tauto

theorem hne : s21 ≠ s00 := by
  intro h
  have := congrArg (fun s => s.1) h
  simp [s21, s00] at this

theorem notAffine : ¬ IsAffineSpace (springerIntersection YY W) := by
  rintro ⟨d, f, g, h1, h2⟩
  have hz : g s00 * g s21 = 0 := by
    apply MvPolynomial.funext
    intro y
    have := (mem_iff _).1 (h2 y).1
    simpa using this
  rcases mul_eq_zero.1 hz with h | h
  · have := h1 (fun s => if s = s00 then 1 else 0) ((mem_iff _).2 (by
      simp [hne]))
    have h3 := congrFun this s00
    simp [h] at h3
  · have := h1 (fun s => if s = s21 then 1 else 0) ((mem_iff _).2 (by
      simp [hne.symm]))
    have h3 := congrFun this s21
    simp [h] at h3

theorem OMA.solution : type_of% @OMA.S_mo_191946.main := by
  refine ⟨4, YY, W, ?_, ⟨0, (mem_iff _).2 (by simp)⟩, notAffine⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [YY] at hij ⊢
