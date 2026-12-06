import OMAStatements.S_oeis_a342793

open OMA.S_oeis_a342793

private theorem wordPosition (w : List Bool) : word (position w) = w := by
  induction w with
  | nil => rw [position, word]; simp
  | cons b w ih =>
    cases b
    · let k := position w
      have hpos : 0 < k+k/2+1 := by omega
      have hmod : (k+k/2+1)%3 ≠ 0 := by omega
      have hindex : k+k/2+1 - (k+k/2+1)/3 - 1 = k := by omega
      change word (k+k/2+1) = false :: w
      rw [word, dif_neg (by omega), if_neg hmod, hindex]
      exact congrArg (List.cons false) ih
    · let k := position w
      have hpos : 0 < 3*(k+1) := by omega
      have hmod : (3*(k+1))%3 = 0 := by omega
      have hindex : (3*(k+1))/3-1 = k := by omega
      change word (3*(k+1)) = true :: w
      rw [word, dif_neg (by omega), if_pos hmod, hindex]
      exact congrArg (List.cons true) ih

private theorem positionWord (n : ℕ) : position (word n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [word]
      simp [position]
    · rw [word, dif_neg hn]
      split
      · rename_i hx
        rw [position, ih _ (by omega)]
        omega
      · rename_i hx
        rw [position, ih _ (by omega)]
        omega

private theorem bitsRead (w : List Bool) :
    0 < readLow (w ++ [true]) ∧ (readLow (w ++ [true])).bits = w ++ [true] := by
  induction w with
  | nil => simp [readLow,Nat.one_bits]
  | cons b w ih =>
    cases b
    · simp only [List.cons_append,readLow,Bool.toNat_false,add_zero]
      exact ⟨by omega, by rw [Nat.bit0_bits _ (by omega),ih.2]⟩
    · simp only [List.cons_append,readLow,Bool.toNat_true]
      exact ⟨by omega, by rw [Nat.bit1_bits, ih.2]⟩

private theorem positiveBits (n : ℕ) (hn : 0 < n) :
    ∃ w, n.bits = w ++ [true] ∧ readLow n.bits = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n
      exact ⟨[], Nat.one_bits, by rw [Nat.one_bits]; rfl⟩
    · obtain ⟨w, hw, hr⟩ := ih (n/2) (by omega) (by omega)
      by_cases hmod : n%2 = 0
      · have v : n = 2*(n/2) := by omega
        have hb : n.bits = false :: (n/2).bits := by
          conv_lhs => rw [v]
          exact Nat.bit0_bits _ (by omega)
        refine ⟨false :: w, by rw [hb,hw]; rfl, ?_⟩
        rw [hb,readLow,hr]
        simpa using v.symm
      · have v : n = 2*(n/2)+1 := by omega
        have hb : n.bits = true :: (n/2).bits := by
          conv_lhs => rw [v]
          exact Nat.bit1_bits _
        refine ⟨true :: w, by rw [hb,hw]; rfl, ?_⟩
        rw [hb,readLow,hr]
        simpa using v.symm

theorem OMA.solution : type_of% @OMA.S_oeis_a342793.main := by
  constructor
  · intro n hn
    obtain ⟨w,hw,hr⟩ := positiveBits n hn
    have hab : a342793 n = position w.reverse + 1 := by
      unfold a342793
      rw [hw, List.reverse_append]
      simp [position]
    refine ⟨by omega, ?_⟩
    unfold a342794
    rw [hab, show 3 * (position w.reverse + 1) = position (true :: w.reverse) by rfl, wordPosition]
    simpa [List.reverse_cons, ← hw] using hr
  · intro n hn
    have hword : word (3*n) = true :: word (n-1) := by
      have hi : (3*n)/3-1 = n-1 := by omega
      rw [word, dif_neg (by omega : 3*n ≠ 0), if_pos (by omega : (3*n)%3 = 0), hi]
    let w := (word (n-1)).reverse
    have hval : a342794 n = readLow (w ++ [true]) := by simp [a342794,hword,w]
    have hb := bitsRead w
    rw [hval]
    refine ⟨hb.1, ?_⟩
    unfold a342793
    rw [hb.2]
    simp [w, position, positionWord]
    omega
