import OMAStatements.S_mo_455218
set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_455218.main := by
  first
  | rfl
  | decide
  | norm_num
  | simp
  | omega
  | (intros; rfl)
  | (intros; decide)
  | (intros; simp_all)
  | (intros; omega)
  | (intro n h1 h2; interval_cases n <;> decide)
  | (intro n h1 h2; interval_cases n <;> rfl)
  | (intro n h1 h2; interval_cases n <;> norm_num)
  | decide +kernel
  | (intros; decide +kernel)
  | (constructor <;> intros <;> rfl)
  | (refine ⟨?_, ?_⟩ <;> decide)
  | (intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [show m + 1 - 1 = m + 0 by omega]; rfl)
  | (intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [show m + 1 - 1 = m + 0 by omega]; simp)
  | (intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [show m + 1 - 1 = m + 0 by omega]; ring)
  | (intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [show m + 1 - 1 = m + 0 by omega]; norm_num)
  | (intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp only [show m + 1 - 1 = m + 0 by omega]; push_cast; ring)
