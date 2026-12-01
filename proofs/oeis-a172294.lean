import OMAStatements.S_oeis_a172294

/-!
Consecutive labels of the spiral are orthogonally adjacent. So if `n ≥ 2` is a jewel, its
neighbours `n - 1` and `n + 1` are prime: `n - 1` starts a pair of twin primes. Distinct jewels
give distinct pairs.

For the adjacency, write `n = (2 k + 1) ^ 2 + t` with `t < 8 k + 8` (shell of radius `k + 1`):
inside a shell the four straight pieces and the three corners are checked from the formula, and
the last label of a shell is next to the first label of the following shell.
-/

open OMA.S_oeis_a172294

namespace A172294

theorem adj_symm {a b : ℤ × ℤ} (h : adjacent a b) : adjacent b a := by
  unfold adjacent at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

theorem radius_eq (k n : ℕ) (h1 : (2 * k + 1) ^ 2 ≤ n) (h2 : n < (2 * k + 3) ^ 2) :
    radius n = k + 1 := by
  unfold radius
  have a : 2 * k + 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt n < 2 * k + 3 := Nat.sqrt_lt'.mpr h2
  omega

theorem pos_eq (k t : ℕ) (ht : t < 8 * k + 8) :
    spiralPosition ((2 * k + 1) ^ 2 + t) = shellPosition (k + 1) t := by
  have hsq : (2 * k + 3) ^ 2 = (2 * k + 1) ^ 2 + (8 * k + 8) := by ring
  have hpos : 0 < (2 * k + 1) ^ 2 := by positivity
  have hr : radius ((2 * k + 1) ^ 2 + t) = k + 1 :=
    radius_eq k _ (Nat.le_add_right _ _) (by omega)
  unfold spiralPosition
  rw [if_neg (by omega), hr]
  have hs : shellStart (k + 1) = (2 * k + 1) ^ 2 := by
    unfold shellStart
    congr 1
  rw [hs, Nat.add_sub_cancel_left]

theorem adj_same (k t : ℕ) (ht : t + 1 < 8 * k + 8) :
    adjacent (shellPosition (k + 1) t) (shellPosition (k + 1) (t + 1)) := by
  unfold shellPosition adjacent
  split_ifs <;> simp only [] <;> push_cast <;>
    (try simp only [true_and]) <;> omega

theorem adj_next (k : ℕ) :
    adjacent (shellPosition (k + 1) (8 * k + 7)) (shellPosition (k + 2) 0) := by
  unfold shellPosition adjacent
  split_ifs <;> simp only [] <;> push_cast <;> omega

theorem adj_succ (n : ℕ) (hn : 1 ≤ n) : adjacent (spiralPosition n) (spiralPosition (n + 1)) := by
  -- the shell of `n`
  have s1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by simpa using hn)
  have s2 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have s3 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  obtain ⟨k, hk⟩ : ∃ k, (Nat.sqrt n + 1) / 2 = k + 1 := ⟨(Nat.sqrt n + 1) / 2 - 1, by omega⟩
  have h1 : (2 * k + 1) ^ 2 ≤ n :=
    (Nat.pow_le_pow_left (by omega : 2 * k + 1 ≤ Nat.sqrt n) 2).trans s2
  have h2 : n < (2 * k + 3) ^ 2 :=
    lt_of_lt_of_le s3 (Nat.pow_le_pow_left (by omega : Nat.sqrt n + 1 ≤ 2 * k + 3) 2)
  have hsq : (2 * k + 3) ^ 2 = (2 * k + 1) ^ 2 + (8 * k + 8) := by ring
  obtain ⟨t, rfl⟩ : ∃ t, n = (2 * k + 1) ^ 2 + t := ⟨n - (2 * k + 1) ^ 2, by omega⟩
  have ht : t < 8 * k + 8 := by omega
  rw [pos_eq k t ht]
  by_cases hlast : t + 1 < 8 * k + 8
  · rw [Nat.add_assoc, pos_eq k (t + 1) hlast]
    exact adj_same k t hlast
  · have ht2 : t = 8 * k + 7 := by omega
    subst ht2
    have e : (2 * k + 1) ^ 2 + (8 * k + 7) + 1 = (2 * (k + 1) + 1) ^ 2 + 0 := by ring
    rw [e, pos_eq (k + 1) 0 (by omega)]
    exact adj_next k

end A172294

open A172294 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  intro hJ
  have hinf : (jewels \ {0, 1}).Infinite := hJ.sdiff (Set.toFinite _)
  refine Set.infinite_of_injOn_mapsTo (f := fun n : ℕ => n - 1) ?_ ?_ hinf
  · rintro a ⟨_, ha⟩ b ⟨_, hb⟩ hab
    have ha2 : a ≠ 0 ∧ a ≠ 1 := by
      simpa [Set.mem_insert_iff] using ha
    have hb2 : b ≠ 0 ∧ b ≠ 1 := by
      simpa [Set.mem_insert_iff] using hb
    have hab2 : a - 1 = b - 1 := hab
    omega
  · rintro n ⟨hn, hn01⟩
    have hn2 : n ≠ 0 ∧ n ≠ 1 := by
      simpa [Set.mem_insert_iff] using hn01
    have hge : 2 ≤ n := by omega
    have hup : (n + 1).Prime := hn (n + 1) (adj_succ n (by omega))
    have hdown : (n - 1).Prime := by
      refine hn (n - 1) (adj_symm ?_)
      have h := adj_succ (n - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h
    refine ⟨hdown, ?_⟩
    have e : n - 1 + 2 = n + 1 := by omega
    show (n - 1 + 2).Prime
    rw [e]
    exact hup
