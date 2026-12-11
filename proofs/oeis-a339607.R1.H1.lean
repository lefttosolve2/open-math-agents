import OMAReductions.R_oeis_a339607_R1

open OMA.S_oeis_a339607

private theorem next_fresh (L : List ℕ) : OMA.S_oeis_a339607.next L ∉ L := by
  let w := wt (L.getLastD 0)
  let b := 2 ^ (Nat.digits 2 w).length
  let m := w + b * (L.sum + 1)
  have hb : 1 ≤ b := Nat.one_le_pow _ _ (by decide)
  have hlarge : L.sum < m := by
    have h := Nat.mul_le_mul_right (L.sum + 1) hb
    simp only [Nat.one_mul] at h
    dsimp [m]
    omega
  have hd : Nat.digits 2 w <:+: Nat.digits 2 m := by
    rw [show Nat.digits 2 m = Nat.digits 2 w ++ Nat.digits 2 (L.sum + 1) from
      (Nat.digits_append_digits (by decide : 0 < 2)).symm]
    exact List.infix_append_left
  have hex : {k : ℕ | 0 < k ∧ k ∉ L ∧ Nat.digits 2 w <:+: Nat.digits 2 k}.Nonempty :=
    ⟨m, by omega, fun h => hlarge.not_ge (List.le_sum_of_mem h), hd⟩
  exact (Nat.sInf_mem hex).2.1

private theorem term_seen {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [a, terms]
  | succ j ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact List.mem_append_left _ (ih h)
    · change (terms j ++ [OMA.S_oeis_a339607.next (terms j)]).getLastD 0 ∈
        terms j ++ [OMA.S_oeis_a339607.next (terms j)]
      rw [List.getLastD_concat]
      simp

private theorem distinct_terms {i j : ℕ} (h : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro he
  have hm := term_seen (show i ≤ k by omega)
  rw [he] at hm
  change (terms k ++ [OMA.S_oeis_a339607.next (terms k)]).getLastD 0 ∈ terms k at hm
  rw [List.getLastD_concat] at hm
  exact next_fresh _ hm

theorem OMA.solution : OMA.R_oeis_a339607_R1.H1 := by
  intro n m hn hm he
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases lt_trichotomy i j with h | rfl | h
  · exact (distinct_terms h he).elim
  · rfl
  · exact (distinct_terms h he.symm).elim
