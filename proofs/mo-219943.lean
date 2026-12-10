import OMAStatements.S_mo_219943

open OMA.S_mo_219943

namespace OMA.P_mo_219943

lemma weight_append (u v : List FibChar) :
    wordWeight (u ++ v) = wordWeight u + wordWeight v := by
  induction u with
  | nil => simp [wordWeight]
  | cons c cs ih =>
    simp [wordWeight, ih, Nat.add_assoc]

lemma cover_rank (u v : List FibChar) (h : Covers u v) :
    wordWeight v = wordWeight u + 1 := by
  rcases h with ⟨k, rest, rfl, rfl⟩ | ⟨k, rest, rfl, rfl⟩
  all_goals simp only [weight_append, wordWeight, FibChar.val]
  all_goals omega

lemma count_rank (n : ℕ) :
    (wordsOfWeight n).length = Nat.fib (n + 1) ∧
    (∀ w ∈ wordsOfWeight n, wordWeight w = n) ∧
    (wordsOfWeight n).Nodup := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wordsOfWeight, wordWeight]
  | one => simp [wordsOfWeight, wordWeight, FibChar.val, Nat.fib_add_two]
  | more n h0 h1 =>
    rw [wordsOfWeight]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, h0.1, h1.1]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two (n := n + 1)]
      omega
    · intro w hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
        simp [wordWeight, FibChar.val, h1.2.1 v hv]
        omega
      · rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
        simp [wordWeight, FibChar.val, h0.2.1 v hv, Nat.add_comm]
    · apply List.Nodup.append
      · apply List.Nodup.map _ h1.2.2
        intro a b hab
        exact (List.cons.inj hab).2
      · apply List.Nodup.map _ h0.2.2
        intro a b hab
        exact (List.cons.inj hab).2
      · intro w hw1 hw2
        rcases List.mem_map.mp hw1 with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hw2 with ⟨b, hb, he⟩
        cases he

lemma map_pos (w : List FibChar) (t : ℝ) (ht : 0 < t) : 0 < cfMap w t := by
  induction w with
  | nil => exact ht
  | cons c cs ih =>
    cases c <;> simp only [cfMap, FibChar.val, Nat.cast_one, Nat.cast_ofNat] <;> positivity

lemma map_lt (w : List FibChar) (t : ℝ) (hw : w ≠ []) (ht : 0 < t) :
    cfMap w t < 1 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons c cs =>
    have hp := map_pos cs t ht
    cases c <;> simp only [cfMap, FibChar.val, Nat.cast_one, Nat.cast_ofNat]
    all_goals rw [div_lt_iff₀ (by positivity)]
    all_goals linarith

lemma fixed_one : cfMap [FibChar.one] ((Real.sqrt 5 - 1) / 2) =
    (Real.sqrt 5 - 1) / 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  have ht : 0 < (Real.sqrt 5 - 1) / 2 := by nlinarith
  simp only [cfMap, FibChar.val, Nat.cast_one]
  apply (div_eq_iff (by positivity)).2
  nlinarith

lemma fixed_two : cfMap [FibChar.two] (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have ht : 0 < Real.sqrt 2 - 1 := by nlinarith
  change 1 / (2 + (Real.sqrt 2 - 1)) = _
  apply (div_eq_iff (by positivity)).2
  nlinarith

lemma map_four (t : ℝ) (ht : 0 < t) :
    cfMap [FibChar.one, FibChar.one, FibChar.two, FibChar.one] t =
      (4 + 3 * t) / (7 + 5 * t) := by
  simp only [cfMap, FibChar.val, Nat.cast_one, Nat.cast_ofNat]
  have h1 : 1 / (2 + 1 / (1 + t)) = (1 + t) / (3 + 2 * t) := by
    field_simp
    <;> ring
  rw [h1]
  have h2 : 1 / (1 + (1 + t) / (3 + 2 * t)) = (3 + 2 * t) / (4 + 3 * t) := by
    field_simp
    <;> ring
  rw [h2]
  field_simp
  <;> ring

lemma fixed_four :
    cfMap [FibChar.one, FibChar.one, FibChar.two, FibChar.one] ((2 * Real.sqrt 6 - 2) / 5) =
      (2 * Real.sqrt 6 - 2) / 5 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hn := Real.sqrt_nonneg (6 : ℝ)
  have ht : 0 < (2 * Real.sqrt 6 - 2) / 5 := by nlinarith
  rw [map_four _ ht]
  apply (div_eq_iff (by positivity)).2
  nlinarith

end OMA.P_mo_219943

open OMA.P_mo_219943

theorem OMA.solution : type_of% @OMA.S_mo_219943.main := by
  exact ⟨cover_rank, count_rank,
    fun w t hw ht => ⟨map_pos w t ht, map_lt w t hw ht⟩,
    fixed_one, fixed_two, fixed_four⟩
