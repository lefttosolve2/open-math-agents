import OMAStatements.S_oeis_a351849
namespace OMA.S_oeis_a351849

private def q0 (w : List Symbol) (k : ℕ) : List Symbol :=
  (List.replicate k w).flatten

private theorem q1 (w : List Symbol) (k : ℕ) :
    q0 w (k + 1) = w ++ q0 w k := rfl

private theorem q2 (w : List Symbol) (k : ℕ) :
    q0 w (k + 1) = q0 w k ++ w := by
  simp [q0, List.replicate_add]

private theorem q3 (m n : ℕ) : encode (m + n) = encode m ++ encode n :=
  List.replicate_add m n Symbol.one

private theorem q4 (m k : ℕ) :
    q0 (encode m) k = encode (m * k) := by
  induction k with
  | zero => simp [q0, encode]
  | succ k ih =>
    rw [q1, ih, ← q3, Nat.mul_succ, Nat.add_comm m]

private theorem q5 (a b : Symbol) (w : List Symbol) :
    tagStep (a :: b :: w) = w ++ production a := by
  cases a <;> rfl

private theorem q6 (a b : Symbol) (k : ℕ) (tail : List Symbol) :
    tagStep^[k] (q0 [a, b] k ++ tail) = tail ++ q0 (production a) k := by
  induction k generalizing tail with
  | zero => simp [q0]
  | succ k ih =>
    rw [Function.iterate_succ_apply, q1]
    change tagStep^[k] (tagStep (a :: b :: (q0 [a, b] k ++ tail))) = _
    rw [q5, List.append_assoc, ih, q1, List.append_assoc]

private theorem q7 (a b : Symbol) (k : ℕ) :
    tagStep^[k] (q0 [a, b] k) = q0 (production a) k := by
  simpa only [List.append_nil, List.nil_append] using q6 a b k []

private theorem q8 (a b : Symbol) (k : ℕ) :
    a :: q0 [b, a] k = q0 [a, b] k ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [q1, q1]
    change a :: b :: a :: q0 [b, a] k = a :: b :: (q0 [a, b] k ++ [a])
    rw [ih]

private theorem q9 (m : ℕ) :
    tagStep (.one :: q0 [.two, .three] (m + 1)) =
      q0 [.three, .two] (m + 1) ++ [.three] := by
  rw [← q8]
  change tagStep (.one :: .two :: .three :: q0 [.two, .three] m) = _
  rw [q5]
  change .three :: (q0 [.two, .three] m ++ [.two, .three]) =
    .three :: q0 [.two, .three] (m + 1)
  rw [q2]

private theorem qa (m : ℕ) :
    tagStep^[m + m] (encode (2 * m)) = encode m := by
  rw [Function.iterate_add_apply, ← q4 2 m]
  change tagStep^[m] (tagStep^[m] (q0 [.one, .one] m)) = _
  rw [q7]
  change tagStep^[m] (q0 [.two, .three] m) = _
  rw [q7]
  change q0 (encode 1) m = _
  rw [q4, Nat.one_mul]

private theorem qb (m : ℕ) :
    tagStep^[(m + 1) + 1 + (m + 1) + 1] (encode (2 * (m + 1) + 1)) =
      encode (3 * (m + 1) + 2) := by
  have first_round :
      tagStep^[m + 1] (encode (2 * (m + 1) + 1)) =
        .one :: q0 [.two, .three] (m + 1) := by
    rw [q3, ← q4 2 (m + 1)]
    exact q6 .one .one (m + 1) [.one]
  rw [show (m + 1) + 1 + (m + 1) + 1 = 1 + ((m + 1) + (1 + (m + 1))) by omega,
    Function.iterate_add_apply tagStep 1 ((m + 1) + (1 + (m + 1))),
    Function.iterate_add_apply tagStep (m + 1) (1 + (m + 1)),
    Function.iterate_add_apply tagStep 1 (m + 1),
    Function.iterate_one, first_round, q9, q6]
  change tagStep (.three :: q0 (encode 3) (m + 1)) = _
  rw [q4, show 3 * (m + 1) = 1 + (3 * m + 2) by omega, q3]
  change tagStep (.three :: .one :: encode (3 * m + 2)) = _
  rw [q5]
  change encode (3 * m + 2) ++ encode 3 = _
  rw [← q3]
  congr 1
  omega

private theorem qc (n : ℕ) (hn : 1 < n) :
    tagStep^[2 * ((n + 1) / 2)] (encode n) = encode (collatzStep n) := by
  by_cases parity : n % 2 = 0
  · have seed : 2 * (n / 2) = n := by omega
    have steps : n / 2 + n / 2 = 2 * ((n + 1) / 2) := by omega
    simpa only [seed, steps, collatzStep, if_pos parity] using qa (n / 2)
  · let m := n / 2 - 1
    have seed : 2 * (m + 1) + 1 = n := by dsimp [m]; omega
    have steps : (m + 1) + 1 + (m + 1) + 1 = 2 * ((n + 1) / 2) := by
      dsimp [m]
      omega
    have next : 3 * (m + 1) + 2 = collatzStep n := by
      simp only [m, collatzStep, if_neg parity]
      omega
    simpa only [seed, steps, next] using qb m

private theorem qd (k n : ℕ) (hn : 1 ≤ n)
    (h : collatzStep^[k] n = 1) : ∃ j : ℕ, tagStep^[j] (encode n) = [.one] := by
  induction k generalizing n with
  | zero =>
    have hn1 : n = 1 := h
    subst n
    exact ⟨0, rfl⟩
  | succ k ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨0, rfl⟩
    have positive : 1 ≤ collatzStep n := by
      unfold collatzStep
      split <;> omega
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j, hj⟩ := ih (collatzStep n) positive h
    refine ⟨j + 2 * ((n + 1) / 2), ?_⟩
    rw [Function.iterate_add_apply, qc n (by omega), hj]

end OMA.S_oeis_a351849

open OMA.S_oeis_a351849 in
theorem OMA.solution : type_of% @OMA.S_oeis_a351849.main := by
  classical
  intro collatz n hn
  obtain ⟨k, hk⟩ := collatz n hn
  have reachable := qd k n hn hk
  refine ⟨Nat.find reachable, Nat.find_spec reachable, ?_, ?_⟩
  · exact fun _ hj => Nat.find_min reachable hj
  · rw [a351850, dif_pos reachable]
