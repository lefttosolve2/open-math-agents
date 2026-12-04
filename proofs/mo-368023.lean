import OMAStatements.S_mo_368023

def sgU (b : Bool) : ℂˣ := if b then -1 else 1

theorem sgU_mul (p q : Bool) : sgU p * sgU q = sgU (xor p q) := by
  cases p <;> cases q <;> simp [sgU]

theorem sgU_inv (p : Bool) : (sgU p)⁻¹ = sgU p := by
  cases p <;> simp [sgU]

theorem sgU_eq_one (p : Bool) : sgU p = 1 ↔ p = false := by
  cases p
  · simp [sgU]
  · simp only [sgU, if_true]
    constructor
    · intro h
      exfalso
      have := congrArg Units.val h
      simp at this
      norm_num at this
    · intro h
      cases h

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  refine ⟨fun a b c => sgU (decide (a = 1 ∧ b = 1 ∧ c = 1)), ?_, ?_, ?_⟩
  · intro a b c x
    simp only [sgU_inv, sgU_mul, sgU_eq_one]
    revert a b c x
    decide
  · intro a b c
    simp only [sgU_inv, sgU_mul, sgU_eq_one]
    revert a b c
    decide
  · rintro ⟨e, he⟩
    have h1 := he 1 1 1
    have h2 := he 1 0 1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11] at h1
    rw [add_zero, zero_add] at h2
    have hd1 : sgU (decide ((1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1)) = -1 := by
      simp [sgU]
    have hd2 : sgU (decide ((1 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1)) = 1 := by
      simp [sgU]
    beta_reduce at h1 h2
    rw [hd1] at h1
    rw [hd2] at h2
    have h1' := congrArg Units.val h1
    have h2' := congrArg Units.val h2
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one] at h1' h2'
    have ha := (e 1 0).ne_zero
    have hb := (e 0 1).ne_zero
    have hc := (e 1 1).ne_zero
    field_simp at h1' h2'
    have h3 : (2 : ℂ) * ((e 0 1 : ℂˣ) : ℂ) = 0 := by linear_combination -h1' - h2'
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact hb h
