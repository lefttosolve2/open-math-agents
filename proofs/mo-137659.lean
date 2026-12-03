import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h1 : (a ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
    have h2 : (b ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
    have ha : (a - 1) * (a + 1) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination this
    have hb : (b - 1) * (b + 1) = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linear_combination this
    rcases mul_eq_zero.mp ha with ha | ha <;> rcases mul_eq_zero.mp hb with hb | hb
    · left; constructor <;> linarith
    · right; left; constructor <;> linarith
    · right; right; left; constructor <;> linarith
    · right; right; right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
