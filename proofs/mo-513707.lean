import OMAStatements.S_mo_513707

namespace D8AbelianRelators

lemma whole {G : Type*} [AddCommGroup G] (a b c d : G)
    (h1 : -a+b=0) (h2 : -(3 : ℤ) • b+c+d=0)
    (h6 : (2 : ℤ) • a-(3 : ℤ) • b+(2 : ℤ) • c=0)
    (h7 : a-(2 : ℤ) • b+c=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have hab : a=b := by
    apply sub_eq_zero.mp
    calc
      a-b = -(-a+b) := by abel
      _ = 0 := by rw [h1,neg_zero]
  subst b
  have hca : c=a := by
    apply sub_eq_zero.mp
    calc
      c-a = a-(2 : ℤ) • a+c := by abel
      _ = 0 := h7
  subst c
  have ha : a=0 := by
    calc
      a = (2 : ℤ) • a-(3 : ℤ) • a+(2 : ℤ) • a := by abel
      _ = 0 := h6
  have hd : d=0 := by simpa only [ha,zsmul_zero,add_zero,zero_add] using h2
  exact ⟨ha,ha,ha,hd⟩

end D8AbelianRelators

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := D8AbelianRelators.whole
