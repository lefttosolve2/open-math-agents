import OMAStatements.S_mo_184381

open OMA.S_mo_184381

namespace OMA.Mo184381

lemma finRange_four : List.finRange 4 = [0, 1, 2, 3] := by
  decide

lemma words_length (n : ℕ) : (words n).length = 4 ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp [words, finRange_four, ih, pow_succ]
    omega

lemma words_count_succ (n : ℕ) (p : List (Fin 4) → Bool) :
    (words (n + 1)).countP p =
      (words n).countP (fun w => p (0 :: w)) +
      (words n).countP (fun w => p (1 :: w)) +
      (words n).countP (fun w => p (2 :: w)) +
      (words n).countP (fun w => p (3 :: w)) := by
  simp [words, finRange_four, List.countP_append, List.countP_map, Function.comp_def,
    Nat.add_assoc]

lemma safe_count (n : ℕ) (x : Point) : (words n).countP (safe x) = C n x := by
  induction n generalizing x with
  | zero =>
    cases h : quadrant x <;> simp [words, safe, C, h]
  | succ n ih =>
    rw [words_count_succ]
    cases h : quadrant x <;> simp [safe, C, h, ih]

lemma hit_count_zero (x : Point) : (words 0).countP (hitAt x) = if quadrant x then 1 else 0 := by
  cases h : quadrant x <;> simp [words, hitAt, h]

lemma hit_count_succ (n : ℕ) (x : Point) :
    (words (n + 1)).countP (hitAt x) = if quadrant x then 0 else
      (words n).countP (hitAt (step x 0)) + (words n).countP (hitAt (step x 1)) +
        (words n).countP (hitAt (step x 2)) + (words n).countP (hitAt (step x 3)) := by
  rw [words_count_succ]
  cases h : quadrant x <;> simp [hitAt, h]

lemma count_balance (n : ℕ) (x : Point) :
    (words (n + 1)).countP (hitAt x) + C (n + 1) x = 4 * C n x := by
  induction n generalizing x with
  | zero =>
    rw [hit_count_succ]
    cases h : quadrant x
    · have hzero (y : Point) : (words 0).countP (hitAt y) + C 0 y = 1 := by
        cases hy : quadrant y <;> simp [hit_count_zero, C, hy]
      have h0 := hzero (step x 0)
      have h1 := hzero (step x 1)
      have h2 := hzero (step x 2)
      have h3 := hzero (step x 3)
      simp [C, h] at h0 h1 h2 h3 ⊢
      omega
    · simp [C, h]
  | succ n ih =>
    rw [hit_count_succ]
    cases h : quadrant x
    · have h0 := ih (step x 0)
      have h1 := ih (step x 1)
      have h2 := ih (step x 2)
      have h3 := ih (step x 3)
      simp [C, h] at h0 h1 h2 h3 ⊢
      omega
    · simp [C, h]

end OMA.Mo184381

open OMA.Mo184381

theorem OMA.solution : type_of% @OMA.S_mo_184381.main := by
  intro n x
  refine ⟨?_, ?_, ?_⟩
  · simp [survivalProbability, safe_count, words_length]
  · cases h : quadrant x <;> simp [hittingProbability, words, hitAt, h]
  · unfold hittingProbability
    rw [words_length]
    push_cast
    have hb : ((words (n + 1)).countP (hitAt x) : ℚ) + (C (n + 1) x : ℚ) =
        4 * (C n x : ℚ) := by
      exact_mod_cast count_balance n x
    have hc : ((words (n + 1)).countP (hitAt x) : ℚ) = 4 * (C n x : ℚ) - (C (n + 1) x : ℚ) := by
      linarith
    rw [hc, sub_div]
    congr 1
    rw [pow_succ]
    have hn : (4 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
