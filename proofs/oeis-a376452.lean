import OMAStatements.S_oeis_a376452

open OMA.S_oeis_a376452

lemma sk {m r : ℕ} (hr : r < q (m + 1)) : ∀ d,
    (digits (m + 1 + d) r).getLastD 0 = (digits (m + 1) r).getLastD 0
  | 0 => rfl
  | d + 1 => by
    rw [← sk hr d, show m + 1 + (d + 1) = m + d + 2 by omega]
    simp [digits, Nat.mod_eq_of_lt (hr.trans_le (show q _ ≤ q (m + d + 1) from
      Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2))), Nat.add_right_comm]

lemma st (b k r s : ℕ) (hb : k + 2 ≤ b := by omega) (hr : r < q (k + 2) := by norm_num [q])
    (hs : r % q (k+1) = s := by norm_num [q]) :
    (digits b r).getLastD 0 = (digits (k+1) s).getLastD 0 := by
  rw [show b = k + 1 + 1 + (b - (k + 2)) by omega, sk hr, ← hs]; simp [digits]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376452.main) := by
  intro h
  have a : lastDigit 104080799 = 1 := by
    rw [lastDigit, st 104080800 20400 104080799 10197, st 20401 198 10197 97, st 199 16 97 7, st 17 2 7 1, st 3 0 1 1]; rfl
  have c : lastDigit 104080805 = 1 := by
    rw [lastDigit, st 104080806 20401 104080805 1, st 20402 0 1 1]; rfl
  have z : lastDigit 104080800 = 0 ∧ lastDigit 104080801 = 0 ∧ lastDigit 104080802 = 0 ∧ lastDigit 104080803 = 0 ∧ lastDigit 104080804 = 0 := by
    simp only [lastDigit]
    rw [st 104080801 20400 104080800 10198, st 20401 198 10198 98, st 199 16 98 8, st 17 2 8 2, st 3 0 2 0,
        st 104080802 20400 104080801 10199, st 20401 198 10199 99, st 199 16 99 9, st 17 3 9 0, st 4 0 0 0,
        st 104080803 20400 104080802 10200, st 20401 198 10200 100, st 199 17 100 0, st 18 0 0 0,
        st 104080804 20400 104080803 10201, st 20401 199 10201 0, st 200 0 0 0,
        st 104080805 20401 104080804 0, st 20402 0 0 0]
    decide
  let p : ℕ → Prop := fun m => lastDigit m ≠ 0
  let k : ℕ := Nat.count p 104080799
  have e : Nat.count p 104080805 = k + 1 := by
    change Nat.count p (104080799 + 1 + 1 + 1 + 1 + 1 + 1) = k + 1
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      if_pos (show p 104080799 by simp [p, a]), if_neg (show ¬p 104080800 by simp [p, z]),
      if_neg (show ¬p 104080801 by simp [p, z]), if_neg (show ¬p 104080802 by simp [p, z]),
      if_neg (show ¬p 104080803 by simp [p, z]), if_neg (show ¬p 104080804 by simp [p, z])]
  have : (6 : ℤ) ∈ ({2, 3, 4, 5} : Set ℤ) := by
    rw [← h]
    refine ⟨k + 1, by omega, ?_⟩
    rw [b, b, Nat.add_sub_cancel, Nat.add_sub_cancel, ← e, Nat.nth_count (p := p) (by simp [p, c]), Nat.nth_count (p := p) (by simp [p, a])]
    norm_num
  simp at this
