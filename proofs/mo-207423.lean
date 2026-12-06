import OMAStatements.S_mo_207423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  have I2 := Complex.I_sq
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have part1 : ∀ u v : ℂ, (u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u) := by
    intro u v
    constructor
    · intro h
      have : (v - Complex.I * u) * (v - (-Complex.I * u)) = 0 := by
        linear_combination h - u ^ 2 * I2
      rcases mul_eq_zero.mp this with h' | h'
      · left; linear_combination h'
      · right; linear_combination h'
    · rintro (h | h) <;> subst h <;> linear_combination u ^ 2 * I2
  refine ⟨fun u v _ => part1 u v, fun L => ?_⟩
  constructor
  · rintro ⟨⟨p1, p2⟩, ⟨d1, d2⟩, hd, hdd, rfl⟩
    simp only at hdd
    have hd1 : d1 ≠ 0 := by
      rintro rfl
      apply hd
      have : d2 ^ 2 = 0 := by simpa using hdd
      simp [pow_eq_zero_iff] at this
      simp [this]
    rcases (part1 d1 d2).mp hdd with h | h
    · left
      refine ⟨p1 + Complex.I * p2, ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        rw [h]; linear_combination (t * d1) * I2
      · intro hz
        have ht : (z2 - p2) / (Complex.I * d1) * (Complex.I * d1) = z2 - p2 :=
          div_mul_cancel₀ _ (mul_ne_zero hI hd1)
        refine ⟨(z2 - p2) / (Complex.I * d1), ?_, ?_⟩
        · linear_combination hz + Complex.I * ht - (z2 - p2) / (Complex.I * d1) * d1 * I2
        · linear_combination -ht - (z2 - p2) / (Complex.I * d1) * h
    · right
      refine ⟨p1 - Complex.I * p2, ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        rw [h]; linear_combination (t * d1) * I2
      · intro hz
        have ht : (z2 - p2) / (-Complex.I * d1) * (-Complex.I * d1) = z2 - p2 :=
          div_mul_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr hI) hd1)
        refine ⟨(z2 - p2) / (-Complex.I * d1), ?_, ?_⟩
        · linear_combination hz - Complex.I * ht - (z2 - p2) / (-Complex.I * d1) * d1 * I2
        · linear_combination -ht - (z2 - p2) / (-Complex.I * d1) * h
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨(c, 0), (-Complex.I, 1), by simp, by simp [I2], ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · intro hz; exact ⟨z2, by linear_combination hz, by ring⟩
      · rintro ⟨t, rfl, rfl⟩; ring
    · refine ⟨(c, 0), (Complex.I, 1), by simp, by simp [I2], ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · intro hz; exact ⟨z2, by linear_combination hz, by ring⟩
      · rintro ⟨t, rfl, rfl⟩; ring
