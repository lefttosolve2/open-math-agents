import OMAReductions.R_oeis_a396188_R1

-- Step oeis-a396188.R1.H2: hypothesis H2 of reduction oeis-a396188.R1
-- Credit: @survexman
-- Proof: the knight conditions are monotone under clearing bits, so a submask of `a n` is
-- compatible at step `n` and at most `a n`; greedy minimality (`Nat.sInf_le`) forces it to be
-- `a n` itself or one of the earlier terms.

namespace OMA.P_oeis_a396188_R1_H2

open OMA.S_oeis_a396188

theorem tb_false {x j : ℕ} (h : x ≤ j) : x.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h))

theorem exists_ok (l : List ℕ) (x y : ℕ) : ∃ m, m ∉ l ∧ Ok1 x m ∧ Ok2 y m := by
  refine ⟨2 ^ (l.sum + x + y + 3), ?_, ?_, ?_⟩
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 : l.sum + x + y + 3 < 2 ^ (l.sum + x + y + 3) := Nat.lt_two_pow_self
    omega
  · intro k
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [tb_false (by omega)] at h1
      exact absurd h1 (by simp)
    · rintro ⟨h1, h2⟩
      rw [tb_false (by omega)] at h1
      exact absurd h1 (by simp)
  · intro k
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [tb_false (by omega)] at h1
      exact absurd h1 (by simp)
    · rintro ⟨h1, h2⟩
      rw [tb_false (by omega)] at h1
      exact absurd h1 (by simp)

theorem ok1_mono {x m m' : ℕ} (hs : ∀ j, m'.testBit j = true → m.testBit j = true)
    (h : Ok1 x m) : Ok1 x m' := fun k =>
  ⟨fun ⟨h1, h2⟩ => (h k).1 ⟨h1, hs _ h2⟩, fun ⟨h1, h2⟩ => (h k).2 ⟨h1, hs _ h2⟩⟩

theorem ok2_mono {x m m' : ℕ} (hs : ∀ j, m'.testBit j = true → m.testBit j = true)
    (h : Ok2 x m) : Ok2 x m' := fun k =>
  ⟨fun ⟨h1, h2⟩ => (h k).1 ⟨h1, hs _ h2⟩, fun ⟨h1, h2⟩ => (h k).2 ⟨h1, hs _ h2⟩⟩

theorem next_spec (l : List ℕ) :
    next l ∉ l ∧ Ok1 (l.getD 0 0) (next l) ∧ Ok2 (l.getD 1 0) (next l) :=
  Nat.sInf_mem (exists_ok l _ _)

theorem next_le (l : List ℕ) {m : ℕ} (h1 : m ∉ l) (h2 : Ok1 (l.getD 0 0) m)
    (h3 : Ok2 (l.getD 1 0) m) : next l ≤ m :=
  Nat.sInf_le ⟨h1, h2, h3⟩

theorem a_eq (n : ℕ) : a n = next (terms n) := by
  simp [a, terms]

theorem mem_terms (n m : ℕ) : m ∈ terms n ↔ ∃ i < n, a i = m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    simp only [terms, List.mem_cons, ih, ← a_eq]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact Or.inr ⟨i, hi, h⟩
      · subst hi; exact Or.inl h.symm

end OMA.P_oeis_a396188_R1_H2

open OMA.S_oeis_a396188 OMA.P_oeis_a396188_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a396188_R1.H2 := by
  intro n m hs
  by_cases he : m = a n
  · exact ⟨n, he.symm⟩
  by_cases hm : m ∈ terms n
  · obtain ⟨i, -, h⟩ := (mem_terms n m).mp hm
    exact ⟨i, h⟩
  exfalso
  obtain ⟨-, h2, h3⟩ := next_spec (terms n)
  rw [← a_eq] at h2 h3
  have hle := next_le (terms n) hm (ok1_mono hs h2) (ok2_mono hs h3)
  rw [← a_eq] at hle
  have hle2 : m ≤ a n := Nat.le_of_testBit hs
  exact he (le_antisymm hle2 hle)
