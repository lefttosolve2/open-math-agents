import OMAStatements.S_mo_449410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449410.main := by
  intro n p q hp hq i j k hij hik hjk hcr
  let P := (p i - p k) * (q j - q k)
  let Q := (q i - q k) * (p j - p k)
  have hP : P ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hp.ne hik)) (sub_ne_zero.mpr (hq.ne hjk))
  have hQ : Q ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hq.ne hik)) (sub_ne_zero.mpr (hp.ne hjk))
  have hcross (l : Fin n) :
      P * (p j - p l) * (q i - q l) = Q * (q j - q l) * (p i - p l) := by
    by_cases hli : l = i
    · subst l
      simp
    by_cases hlj : l = j
    · subst l
      simp
    by_cases hlk : l = k
    · subst l
      dsimp [P, Q]
      ring
    have h := hcr l hli hlj hlk
    unfold OMA.S_mo_449410.cr at h
    have h' := (div_eq_div_iff
      (mul_ne_zero (sub_ne_zero.mpr (hp.ne (Ne.symm hli))) (sub_ne_zero.mpr (hp.ne hjk)))
      (mul_ne_zero (sub_ne_zero.mpr (hq.ne (Ne.symm hli))) (sub_ne_zero.mpr (hq.ne hjk)))).mp h
    dsimp [P, Q]
    linear_combination h'
  let a := q i * P - q j * Q
  let b := q j * Q * p i - q i * P * p j
  let c := P - Q
  let d := Q * p i - P * p j
  have hdet : a * d - b * c ≠ 0 := by
    have heq : a * d - b * c = P * Q * ((q i - q j) * (p i - p j)) := by
      dsimp [a, b, c, d]
      ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hP hQ)
      (mul_ne_zero (sub_ne_zero.mpr (hq.ne hij)) (sub_ne_zero.mpr (hp.ne hij)))
  refine ⟨a, b, c, d, hdet, ?_⟩
  intro l
  have heq : q l * (c * p l + d) = a * p l + b := by
    dsimp [a, b, c, d]
    linear_combination hcross l
  have hden : c * p l + d ≠ 0 := by
    intro hz
    have hnum : a * p l + b = 0 := by
      simpa [hz] using heq.symm
    apply hdet
    linear_combination a * hz - c * hnum
  exact ⟨hden, (eq_div_iff hden).mpr heq⟩
