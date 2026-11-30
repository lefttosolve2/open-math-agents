import OMAStatements.S_mo_397839
import Mathlib

private def OMA.thirdColor (i j : Fin 3) : Fin 3 :=
  if i = j then i
  else if i = 0 then if j = 1 then 2 else 1
  else if i = 1 then if j = 0 then 2 else 0
  else if j = 0 then 1 else 0

private lemma OMA.color_left (i j : Fin 3) (h : i ≠ j) :
    i ≠ OMA.thirdColor i j := by
  fin_cases i <;> fin_cases j <;> simp_all [OMA.thirdColor]

private lemma OMA.color_right (i j : Fin 3) (h : i ≠ j) :
    OMA.thirdColor i j ≠ j := by
  fin_cases i <;> fin_cases j <;> simp_all [OMA.thirdColor]

private def OMA.boxF : (Fin 3 × Bool) → Fin 3 := Prod.fst

private def OMA.boxOp : (Fin 3 × Bool) → (Fin 3 × Bool) → (Fin 3 × Bool) :=
  fun x y => (OMA.thirdColor x.1 y.1, x.2)

private lemma OMA.isBox :
    OMA.S_mo_397839.IsBox OMA.boxF OMA.boxOp := by
  constructor
  · intro i
    exact ⟨(i, false), rfl⟩
  · intro x y h
    change x.1 ≠ y.1 at h
    change x.1 ≠ OMA.thirdColor x.1 y.1 ∧ OMA.thirdColor x.1 y.1 ≠ y.1
    exact ⟨OMA.color_left x.1 y.1 h, OMA.color_right x.1 y.1 h⟩
  · intro x y h
    change x.1 = y.1 at h
    change OMA.thirdColor x.1 y.1 = x.1
    rw [h]
    simp [OMA.thirdColor]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397839.main) := by
  intro hall
  have hh := hall (Fin 3 × Bool) OMA.boxF OMA.boxOp OMA.isBox
    ((0 : Fin 3), true) ((0 : Fin 3), false)
  have hb : true = false := congrArg Prod.snd hh
  cases hb
