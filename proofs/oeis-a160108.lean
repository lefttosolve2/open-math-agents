import OMAStatements.S_oeis_a160108

-- First proof in PR 16353. After six steps Fibonacci residues are permuted
-- by multiplication by five. Each class then has a fixed increment.
open OMA.S_oeis_a160108 Finset

private def r (i : ℕ) := Nat.fib i % 8

private def hits (n x : ℕ) := ∑ j ∈ range n, if r j = x then 1 else 0

private def Filled (n : ℕ) : Prop :=
  ∀ k, (∃ j < n, a j = k) ↔ k / 8 < hits n (k % 8)

private lemma pick (n : ℕ) (h : Filled n) : a n = r n + 8 * hits n (r n) := by
  let b := r n + 8 * hits n (r n)
  have hr : r n < 8 := Nat.mod_lt _ (by decide)
  have hb : b % 8 = r n := by omega
  have mem : b ∈ {k | k % 8 = r n ∧ ∀ j : Fin n, a j ≠ k} := by
    refine ⟨hb, fun j hj => ?_⟩
    have ht := (h b).mp ⟨j, j.isLt, hj⟩
    rw [hb] at ht
    omega
  rw [a]
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨_, mem⟩ ?_)
  rintro k ⟨hk, hfree⟩
  change k % 8 = r n at hk
  by_contra! hlt
  obtain ⟨j, hj, e⟩ := (h k).mpr (by rw [hk]; omega)
  exact hfree ⟨j, hj⟩ e

private lemma filled (n : ℕ) : Filled n := by
  induction n with
  | zero => simp [Filled, hits]
  | succ n ih =>
    intro k
    have split : (∃ j < n + 1, a j = k) ↔ (∃ j < n, a j = k) ∨ a n = k := by
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    rw [split, ih, pick n ih]
    conv_rhs => rw [hits, sum_range_succ]
    change _ ↔ k / 8 < hits n (k % 8) + _
    have hr : r n < 8 := Nat.mod_lt _ (by decide)
    split_ifs with e
    · rw [← e]; omega
    · omega

private lemma shift (n : ℕ) : r (n + 6) = 5 * r n % 8 := by
  unfold r
  rw [show n + 6 = n + 5 + 1 by omega, Nat.fib_add,
    show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide]
  omega

private lemma more (n : ℕ) :
    hits (n + 6) (r (n + 6)) = hits 6 (r (n + 6)) + hits n (r n) := by
  unfold hits
  rw [add_comm n 6, sum_range_add, add_comm 6 n]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h : r (6 + j) = r (n + 6) ↔ r j = r n := by
    rw [add_comm 6 j, shift, shift]
    have hj : r j < 8 := Nat.mod_lt _ (by decide)
    have hn : r n < 8 := Nat.mod_lt _ (by decide)
    omega
  simp only [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a160108.main := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 + 6 := ⟨m - 12, by omega⟩
  have balance : ∀ x < 8, x + 4 * hits 6 x = 5*x%8 + 4 * hits 6 (5*x%8) := by decide
  have h := balance (r n) (Nat.mod_lt _ (by decide))
  have hh : r (n + 6 + 6) = r n := by
    rw [shift, shift]
    have : r n < 8 := Nat.mod_lt _ (by decide)
    omega
  rw [Nat.add_sub_cancel, show n + 6 + 6 - 12 = n by omega, pick _ (filled _),
    pick (n + 6) (filled _), pick n (filled n), more (n + 6), more n, hh, shift]
  omega
