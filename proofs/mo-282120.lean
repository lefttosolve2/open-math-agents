import OMAStatements.S_mo_282120

open OMA.S_mo_282120

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  have hassoc (u v w : T) : mul (mul u v) w = mul u (mul v w) := by
    rcases u with ⟨a,b,c⟩
    rcases v with ⟨d,e,f⟩
    rcases w with ⟨g,h,i⟩
    simp only [mul, Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  refine ⟨hassoc, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩
    simp [mul, inv, unit, add_assoc, CharTwo.add_self_eq_zero,
      CharTwo.add_cancel_left, CharTwo.add_cancel_right, add_left_comm, add_comm]
  · intro u v w
    have h₁ : (comm u v).1 = 0 := by
      change u.1 + v.1 + u.1 + v.1 = 0
      rw [show u.1 + v.1 + u.1 + v.1 = (u.1 + u.1) + (v.1 + v.1) by ring]
      simp [CharTwo.add_self_eq_zero]
    have h₂ : (comm u v).2.1 = 0 := by
      change u.2.1 + v.2.1 + u.2.1 + v.2.1 = 0
      rw [show u.2.1 + v.2.1 + u.2.1 + v.2.1 = (u.2.1 + u.2.1) + (v.2.1 + v.2.1) by ring]
      simp [CharTwo.add_self_eq_zero]
    simp [mul, h₁, h₂, add_comm]
  · intro u
    rw [hassoc]
    have h : mul u u = (0,0,u.1*u.2.1) := by simp [mul, CharTwo.add_self_eq_zero]
    rw [h]
    simp [mul, unit, CharTwo.add_self_eq_zero]
  · exact ⟨(1,0,0), (0,1,0), by decide⟩
