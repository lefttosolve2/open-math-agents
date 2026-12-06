import OMAStatements.S_oeis_a194828
import Mathlib

-- Original statement and proof by @AndrewG179, Left to Solve PR #170824.

open OMA.S_oeis_a194828

private lemma candidate_iff (n q : ℕ) : candidate n q ↔ Admissible n q := by
  constructor
  · rintro ⟨hq, he, hp⟩
    refine ⟨hq, (n - q) / 2, hp, ?_⟩
    have := hp.two_le
    omega
  · rintro ⟨hq, p, hp, he⟩
    have : n - q = 2 * p := by omega
    simp [candidate, this, hq, hp]

private lemma first_iff (n q : ℕ) : first n q ↔ Least n q := by
  simp only [first, Finset.mem_range, candidate_iff, Least]
  grind

private lemma least_lt {n q : ℕ} (h : Least n q) : q < n := by
  obtain ⟨⟨_, p, hp, he⟩, _⟩ := h
  have := hp.two_le
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a194828.main := by
  intro n
  simp only [recordTest, decide_eq_true_eq, Finset.mem_range, first_iff, Record]
  constructor
  · rintro ⟨hn, ho, q, _, hq, h⟩
    exact ⟨hn, ho, q, hq, fun m hm hmn hmo r hr => h m hmn hm hmo r (least_lt hr) hr⟩
  · rintro ⟨hn, ho, q, hq, h⟩
    exact ⟨hn, ho, q, least_lt hq, hq, fun m hmn hm hmo r _ hr => h m hm hmn hmo r hr⟩
