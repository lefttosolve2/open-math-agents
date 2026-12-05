import OMAStatements.S_oeis_a285383

open OMA.S_oeis_a285383

namespace P

def ng (c : ℕ) : ℕ := if c = 0 then 1 else 0

lemma ml (c : ℕ) : (morph c).length = 2 := by
  cases c <;> rfl

lemma fl (w : List ℕ) : (w.flatMap morph).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons, List.length_append, ml, ih, List.length_cons]
    ring

lemma fe (w : List ℕ) (j : ℕ) :
    (w.flatMap morph)[2 * j]? = w[j]?.map ng := by
  induction w generalizing j with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      cases c <;> simp [morph, ng]
    | succ j =>
      rw [List.getElem?_append_right (by simp [ml]), ml,
        (by omega : 2 * (j + 1) - 2 = 2 * j), ih]
      simp

lemma fo (w : List ℕ) (j : ℕ) :
    (w.flatMap morph)[2 * j + 1]? = w[j]?.map fun _ => 1 := by
  induction w generalizing j with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      cases c <;> simp [morph]
    | succ j =>
      rw [List.getElem?_append_right (by rw [ml]; omega), ml,
        (by omega : 2 * (j + 1) + 1 - 2 = 2 * j + 1), ih]
      simp

lemma isc (k : ℕ) : iter (k + 1) = (iter k).flatMap morph := rfl

lemma il (k : ℕ) : (iter k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [isc, fl, ih, pow_succ]; ring

lemma ao (j : ℕ) : A035263 (2 * j + 1) = 1 := by
  unfold A035263
  have h : padicValNat 2 (2 * (2 * j + 1)) = 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by omega)]
  rw [h]

lemma ae (j : ℕ) (hj : 1 ≤ j) : A035263 (2 * j) = ng (A035263 j) := by
  unfold A035263 ng
  have h : padicValNat 2 (2 * (2 * j)) = 1 + padicValNat 2 (2 * j) := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  rw [h]
  split_ifs with h' <;> omega

lemma itl (k : ℕ) : ∀ i, 1 ≤ i → i < 2 ^ k → (iter k)[i]? = some (A035263 i) := by
  induction k with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    intro i h1 h2
    rw [isc]
    rw [pow_succ] at h2
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [fe, ih j (by omega) (by omega)]
      simp [ae j (by omega)]
    · rw [fo]
      have hj : j < (iter k).length := by rw [il]; omega
      rw [List.getElem?_eq_getElem hj]
      simp [ao]

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a285383.main := by
  intro n hn
  unfold a
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [iter, morph, A035263]
  · rw [List.getD_eq_getElem?_getD, P.itl (2 * n) (n - 1) (by omega) ?_]
    · simp
    · have := @Nat.lt_two_pow_self (2 * n)
      omega
