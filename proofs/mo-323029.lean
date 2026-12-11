import OMAStatements.S_mo_323029

open OMA.S_mo_323029

theorem OMA.solution : type_of% @OMA.S_mo_323029.main := by
  intro K _ p r _ _ T hbr
  refine ⟨fun z => by simp [difference, carlitz], ?_⟩
  intro n
  induction n with
  | zero =>
    intro z
    have h1 : bracket (p ^ r) T 1 ≠ 0 := hbr 0
    unfold bracket at h1
    simp only [difference, carlitz, bracket, pow_one] at h1 ⊢
    rw [mul_pow]
    field_simp [h1]
    ring
  | succ n ih =>
    intro z
    have h1 : bracket (p ^ r) T (n + 1) ≠ 0 := hbr n
    have h2 : bracket (p ^ r) T (n + 2) ≠ 0 := hbr (n + 1)
    have hih : carlitz (p ^ r) T (n + 1) (T * z) =
        T * carlitz (p ^ r) T (n + 1) z + (carlitz (p ^ r) T n z) ^ (p ^ r) := by
      have h := ih z
      unfold difference at h
      linear_combination h
    have hrec : (carlitz (p ^ r) T n z) ^ (p ^ r) - carlitz (p ^ r) T n z =
        bracket (p ^ r) T (n + 1) * carlitz (p ^ r) T (n + 1) z := by
      have hc : carlitz (p ^ r) T (n + 1) z =
          ((carlitz (p ^ r) T n z) ^ (p ^ r) - carlitz (p ^ r) T n z) / bracket (p ^ r) T (n + 1) := rfl
      rw [hc]
      field_simp [h1]
    have hbr_id : (T ^ (p ^ r) - T) + (bracket (p ^ r) T (n + 1)) ^ (p ^ r) =
        bracket (p ^ r) T (n + 2) := by
      unfold bracket
      rw [sub_pow_char_pow, ← pow_mul, ← pow_succ]
      ring
    unfold difference
    change ((carlitz (p ^ r) T (n + 1) (T * z)) ^ (p ^ r) - carlitz (p ^ r) T (n + 1) (T * z)) /
        bracket (p ^ r) T (n + 2) -
      T * (((carlitz (p ^ r) T (n + 1) z) ^ (p ^ r) - carlitz (p ^ r) T (n + 1) z) /
        bracket (p ^ r) T (n + 2)) = (carlitz (p ^ r) T (n + 1) z) ^ (p ^ r)
    rw [hih, add_pow_char_pow, mul_pow]
    have hsub : ((carlitz (p ^ r) T n z) ^ (p ^ r)) ^ (p ^ r) - (carlitz (p ^ r) T n z) ^ (p ^ r) =
        (bracket (p ^ r) T (n + 1)) ^ (p ^ r) * (carlitz (p ^ r) T (n + 1) z) ^ (p ^ r) := by
      rw [← sub_pow_char_pow, hrec, mul_pow]
    field_simp [h2]
    linear_combination hsub + (carlitz (p ^ r) T (n + 1) z) ^ (p ^ r) * hbr_id
