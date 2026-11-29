import OMAStatements.S_oeis_a340488

/-! Credit: @unserus

Let P k be the XOR of the first k terms of A336033. The XOR of the terms after position j
(of the first n) is P j xor P n, so a(n+1) counts j < n with P j = P n. By induction the
first n terms of A340488 are P 0, ..., P (n-1); hence y(n+1) counts the same j, and a = y. -/

namespace OMAA340488Helpers
open OMA.S_oeis_a340488

theorem foldl_xor_shift : ∀ (l : List ℕ) (i : ℕ), l.foldl (· ^^^ ·) i = i ^^^ l.foldl (· ^^^ ·) 0
  | [], i => by simp
  | x :: l, i => by
    simp only [List.foldl_cons]
    rw [foldl_xor_shift l (i ^^^ x), foldl_xor_shift l (0 ^^^ x), Nat.zero_xor, Nat.xor_assoc]

theorem length_aPrefix : ∀ n, (aPrefix n).length = n
  | 0 => rfl
  | n + 1 => by simp [aPrefix, length_aPrefix n]

def cnt (n : ℕ) : ℕ :=
  ((List.range n).filter fun j => ((aPrefix n).drop j).foldl (· ^^^ ·) 0 = 0).length

theorem aPrefix_succ (n : ℕ) : aPrefix (n + 1) = aPrefix n ++ [cnt n] := rfl

theorem a_succ (n : ℕ) : a (n + 1) = cnt n := by
  simp only [a, aPrefix_succ, Nat.add_sub_cancel]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_aPrefix])]
  simp [length_aPrefix]

theorem take_aPrefix : ∀ n j, j ≤ n → (aPrefix n).take j = aPrefix j
  | 0, j, h => by obtain rfl : j = 0 := by omega
                  rfl
  | n + 1, j, h => by
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · rw [aPrefix_succ, List.take_append_of_le_length (by rw [length_aPrefix]; omega),
        take_aPrefix n j (by omega)]
    · obtain rfl : j = n + 1 := by omega
      exact List.take_of_length_le (by rw [length_aPrefix])

def P (k : ℕ) : ℕ := (aPrefix k).foldl (· ^^^ ·) 0

theorem P_succ (n : ℕ) : P (n + 1) = P n ^^^ cnt n := by
  simp only [P, aPrefix_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem drop_fold (n j : ℕ) (h : j ≤ n) :
    ((aPrefix n).drop j).foldl (· ^^^ ·) 0 = P j ^^^ P n := by
  have e : P n = P j ^^^ ((aPrefix n).drop j).foldl (· ^^^ ·) 0 := by
    unfold P
    conv_lhs => rw [← List.take_append_drop j (aPrefix n)]
    rw [List.foldl_append, foldl_xor_shift _ (List.foldl _ 0 _), take_aPrefix n j h]
  rw [e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_eq_zero_iff (u v : ℕ) : u ^^^ v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· ^^^ v) h
    simpa [Nat.xor_assoc, Nat.xor_self] using this
  · rintro rfl; exact Nat.xor_self u

theorem cnt_eq (n : ℕ) : cnt n = (List.range n).countP (fun j => P j == P n) := by
  rw [cnt, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [drop_fold n j hj.le]
  simp

theorem xPrefix_eq : ∀ n, xPrefix n = (List.range n).map P
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := xPrefix_eq (n + 1)
    have hcur : (xPrefix (n + 1)).getD n 0 = P n := by
      rw [ih, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    have htake : (xPrefix (n + 1)).take n = (List.range n).map P := by
      rw [ih, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    simp only [xPrefix]
    rw [hcur, htake, show List.range (n + 2) = List.range (n + 1) ++ [n + 1] from List.range_succ,
      List.map_append, ← ih]
    simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [P_succ, cnt_eq]
    congr 1
    rw [List.count_eq_countP, List.countP_map]
    apply List.countP_congr
    intro j _
    exact Iff.rfl

end OMAA340488Helpers

open OMAA340488Helpers OMA.S_oeis_a340488 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340488.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx : x (m + 1) = P m := by
    simp only [x, Nat.add_sub_cancel, xPrefix_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  simp only [y, Nat.add_sub_cancel, hx, xPrefix_eq]
  rw [a_succ, cnt_eq, ← List.map_take, List.take_range, Nat.min_eq_left (by omega),
    List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro j _
  exact Iff.rfl
