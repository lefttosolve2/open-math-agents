import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R6 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz through a sufficient pure `(2,3)`-adic arithmetic progression

This reduction isolates two independent statements.  `H1` is the arithmetic-progression
sufficiency input for the fixed progression

`50815 + 2^85 * 3^63 * k`,

in the raw ordinary Collatz orbit-intersection form.  `H2` is the sharper within-family
index-descent property: every positive-index member meets an earlier member of the same
progression.  The seed `k = 0` reaches `1` after 277 ordinary steps, so `H2` implies that
every member of the progression is good by strong induction, and `H1` then transfers that
to every positive integer.

The proof of the reduction itself is self-contained.  The two hypotheses are intentionally
left as separate child steps.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R6

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 50815 + 2 ^ 85 * 3 ^ 63 * k

/-- Raw orbit-intersection sufficiency of the fixed progression. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k t s : ℕ,
    collatzStep^[t] n = collatzStep^[s] (fam k)

/-- Within-family index descent: every positive-index member meets an earlier member. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ j t s : ℕ, j < k ∧
    collatzStep^[t] (fam k) = collatzStep^[s] (fam j)

lemma iterate_add (a b x : ℕ) :
    collatzStep^[a + b] x = collatzStep^[a] (collatzStep^[b] x) := by
  rw [Function.iterate_add_apply]

lemma cycle_state_gen (x q : ℕ)
    (hx : x = 1 ∨ x = 2 ∨ x = 4) :
    collatzStep^[q] x = 1 ∨ collatzStep^[q] x = 2 ∨ collatzStep^[q] x = 4 := by
  induction q generalizing x with
  | zero => simpa using hx
  | succ q ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      rcases hx with h | h | h <;> subst x
      · right; right; decide
      · left; decide
      · right; left; decide

lemma cycle_state (q : ℕ) :
    collatzStep^[q] 1 = 1 ∨ collatzStep^[q] 1 = 2 ∨ collatzStep^[q] 1 = 4 :=
  cycle_state_gen 1 q (Or.inl rfl)

lemma cycle_tail (q : ℕ) : ∃ u : ℕ, collatzStep^[u] (collatzStep^[q] 1) = 1 := by
  rcases cycle_state q with h | h | h
  · exact ⟨0, by simpa [h]⟩
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨2, by rw [h]; decide⟩

lemma good_tail (y s : ℕ) (hy : Good y) :
    ∃ u : ℕ, collatzStep^[u] (collatzStep^[s] y) = 1 := by
  obtain ⟨r, hr⟩ := hy
  by_cases hsr : s ≤ r
  · use r - s
    have split : r = (r - s) + s := by omega
    rw [split, iterate_add] at hr
    exact hr
  · have split : s = (s - r) + r := by omega
    rw [split, iterate_add, hr]
    exact cycle_tail (s - r)

lemma good_of_meet {x y : ℕ} (hy : Good y)
    (meet : ∃ t s : ℕ, collatzStep^[t] x = collatzStep^[s] y) : Good x := by
  obtain ⟨t, s, hts⟩ := meet
  obtain ⟨u, hu⟩ := good_tail y s hy
  use u + t
  rw [iterate_add, hts]
  exact hu

lemma family_zero_good : Good (fam 0) := by
  exact ⟨277, by decide +kernel⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro sufficient descent n hn
  have family_good : ∀ k : ℕ, Good (fam k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk : k = 0
        · subst k
          exact family_zero_good
        · obtain ⟨j, t, s, hjk, meet⟩ := descent k (Nat.pos_of_ne_zero hk)
          exact good_of_meet (ih j hjk) ⟨t, s, meet⟩
  obtain ⟨k, t, s, meet⟩ := sufficient n hn
  exact good_of_meet (family_good k) ⟨t, s, meet⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R6
