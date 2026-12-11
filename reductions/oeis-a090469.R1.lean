import OMAStatements.S_oeis_a090469

-- Reduction oeis-a090469.R1 of A090469: Least (distinct) composite k such that k+n, k+2n, k+3n, ... up to n terms are all composite.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Proved here: 2p is never used before step p (a(n) <= 2n for n >= 8 by strong induction, since
-- 2n is always admissible), hence a(p) <= 2p. Left open: the Linnik-type lower bound a(p) >= 2p.

namespace OMA.R_oeis_a090469_R1

open OMA.S_oeis_a090469

/-- Linnik-type fact for composite residues below `p`: every composite `k < p` has a prime among
`k + p, k + 2p, ..., k + p*p` (a prime `≡ k (mod p)` below `p^2 + p`). -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 < p → 2 ≤ k → ¬ k.Prime → k < p →
    ∃ j ∈ Finset.Icc 1 p, (k + j * p).Prime

/-- Linnik-type fact for composites between `p` and `2p`: every composite `k` with `p < k < 2p`
has a prime among `k + p, k + 2p, ..., k + p*p`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 < p → 2 ≤ k → ¬ k.Prime → p < k → k < 2 * p →
    ∃ j ∈ Finset.Icc 1 p, (k + j * p).Prime

theorem good_two_mul (n : ℕ) (hn : 2 ≤ n) : Good n (2 * n) := by
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro h
    rcases Nat.prime_mul_iff.mp h with h | h <;> omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨by nlinarith, ?_⟩
    have e : 2 * n + j * n = (2 + j) * n := by ring
    rw [e]
    intro h
    rcases Nat.prime_mul_iff.mp h with h | h <;> omega

theorem nextTerm_le {n k : ℕ} {prev : List ℕ} (hg : Good n k) (hk : k ∉ prev) :
    nextTerm n prev ≤ k := Nat.sInf_le ⟨hg, hk⟩

theorem nextTerm_mem {n k : ℕ} {prev : List ℕ} (hg : Good n k) (hk : k ∉ prev) :
    Good n (nextTerm n prev) ∧ nextTerm n prev ∉ prev :=
  Nat.sInf_mem (s := {k | Good n k ∧ k ∉ prev}) ⟨k, hg, hk⟩

theorem nextTerm_eq {n k : ℕ} {prev : List ℕ} (hg : Good n k) (hk : k ∉ prev)
    (hmin : ∀ k' < k, Good n k' → k' ∈ prev) : nextTerm n prev = k := by
  apply le_antisymm (nextTerm_le hg hk)
  by_contra h
  rw [not_le] at h
  obtain ⟨h1, h2⟩ := nextTerm_mem hg hk
  exact h2 (hmin _ h h1)

theorem a_succ (n : ℕ) : a (n + 1) = nextTerm (n + 1) (history n) := rfl

theorem history_succ (n : ℕ) : history (n + 1) = a (n + 1) :: history n := rfl

theorem mem_history {n x : ℕ} : x ∈ history n → ∃ m, 1 ≤ m ∧ m ≤ n ∧ a m = x := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history_succ]
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨n + 1, by omega, le_rfl, h.symm⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih h
      exact ⟨m, h1, by omega, h3⟩

theorem a1 : a 1 = 8 := by
  rw [a_succ]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist1 : history 1 = [8] := by rw [history_succ, a1]; rfl

theorem a2 : a 2 = 4 := by
  rw [a_succ, hist1]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist2 : history 2 = [4, 8] := by rw [history_succ, a2, hist1]

theorem a3 : a 3 = 6 := by
  rw [a_succ, hist2]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist3 : history 3 = [6, 4, 8] := by rw [history_succ, a3, hist2]

theorem a4 : a 4 = 10 := by
  rw [a_succ, hist3]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist4 : history 4 = [10, 6, 4, 8] := by rw [history_succ, a4, hist3]

theorem a5 : a 5 = 15 := by
  rw [a_succ, hist4]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist5 : history 5 = [15, 10, 6, 4, 8] := by rw [history_succ, a5, hist4]

theorem a6 : a 6 = 9 := by
  rw [a_succ, hist5]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem hist6 : history 6 = [9, 15, 10, 6, 4, 8] := by rw [history_succ, a6, hist5]

theorem a7 : a 7 = 14 := by
  rw [a_succ, hist6]
  exact nextTerm_eq (by decide) (by decide) (by decide)

theorem small_vals (i : ℕ) (h1 : 1 ≤ i) (h7 : i ≤ 7) : a i ≤ 15 ∧ (i < 7 → a i ≠ 14) := by
  interval_cases i <;> simp [a1, a2, a3, a4, a5, a6, a7]

/-- Fact (i): from index 8 on, every term is at most twice its index. -/
theorem a_le (n : ℕ) (hn : 8 ≤ n) : a n ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hnot : 2 * (m + 1) ∉ history m := by
      intro h
      obtain ⟨i, hi1, hi2, hi3⟩ := mem_history h
      by_cases hi : i ≤ 7
      · have := (small_vals i hi1 hi).1
        omega
      · have := ih i (by omega) (by omega)
        omega
    rw [a_succ]
    exact nextTerm_le (good_two_mul (m + 1) (by omega)) hnot

/-- `2p` is not among the first `p - 1` terms. -/
theorem unused (p : ℕ) (hp : 7 ≤ p) (i : ℕ) (hi1 : 1 ≤ i) (hip : i < p) : a i ≠ 2 * p := by
  by_cases hi : i ≤ 7
  · have h := small_vals i hi1 hi
    rcases Nat.lt_or_ge i 7 with h7 | h7
    · have := h.2 h7
      have := h.1
      omega
    · have : i = 7 := by omega
      subst this
      rw [a7]
      omega
  · have := a_le i (by omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090469.main := by
  intro h1 h2 p hp h5
  have h7 : 7 ≤ p := by
    by_contra hc
    have h6 : p = 6 := by omega
    rw [h6] at hp
    exact absurd hp (by decide)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hnot : 2 * (m + 1) ∉ history m := by
    intro h
    obtain ⟨i, hi1, hi2, hi3⟩ := mem_history h
    exact unused (m + 1) (by omega) i hi1 (by omega) hi3
  have hg := good_two_mul (m + 1) (by omega)
  rw [a_succ]
  apply le_antisymm (nextTerm_le hg hnot)
  obtain ⟨⟨⟨hk2, hkp⟩, hall⟩, -⟩ := nextTerm_mem hg hnot
  by_contra hlt
  rw [not_le] at hlt
  have key : ∃ j ∈ Finset.Icc 1 (m + 1), (nextTerm (m + 1) (history m) + j * (m + 1)).Prime := by
    rcases lt_trichotomy (nextTerm (m + 1) (history m)) (m + 1) with h | h | h
    · exact h1 _ _ hp h5 hk2 hkp h
    · rw [h] at hkp
      exact absurd hp hkp
    · exact h2 _ _ hp h5 hk2 hkp h hlt
  obtain ⟨j, hj, hpr⟩ := key
  exact (hall j hj).2 hpr

end OMA.R_oeis_a090469_R1
