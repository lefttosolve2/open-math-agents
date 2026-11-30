import OMAStatements.S_mo_199402

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  classical
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hfresh : n + 1 ∉ Finset.Icc 1 n := by simp
    rcases ih with ⟨h2, h4, h6⟩
    simp only [hIcc, Finset.sum_insert hfresh, h2, h4, h6,
      Nat.cast_add, Nat.cast_one]
    constructor
    · ring
    constructor <;> ring
