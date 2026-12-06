import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R7 of Collatz conjecture
-- Credit: @devin

/-!
# Collatz through the elementary progression `3*k+1`

The first odd term on any positive raw Collatz orbit is either already congruent to `1`
modulo `3`, or its odd-step image `3*x+1` is congruent to `1` modulo `3`.  Thus every
positive orbit hits the arithmetic progression `1+3*k`.  No lifting theorem is needed.

This file proves that elementary sufficiency input.  It isolates the whole remaining
difficulty in the within-family index-descent statements `H1` and `H2`: every positive
index `k` must meet the orbit of an earlier index `j<k`, split by the parity of `k`.  Since the seed value `fam 0 = 1` is
already in the trivial cycle, strong induction on the index then proves Collatz.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R7

open CollatzConjecture

private abbrev Good (n : ℕ) : Prop := ∃ t : ℕ, collatzStep^[t] n = 1

private def fam (k : ℕ) : ℕ := 1 + 3 * k

/-- Within-family index descent on even positive indices. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k % 2 = 0 → ∃ j t s : ℕ, j < k ∧
    collatzStep^[t] (fam k) = collatzStep^[s] (fam j)

/-- Within-family index descent on odd positive indices. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → k % 2 = 1 → ∃ j t s : ℕ, j < k ∧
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

/-- Every positive orbit reaches the progression `1+3*k`, in fact at zero time on the
family side.  The proof repeatedly halves even inputs until the first odd input. -/
lemma hits_family (n : ℕ) (hn : 0 < n) : ∃ k t : ℕ, collatzStep^[t] n = fam k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases even : n % 2 = 0
      · have poshalf : 0 < n / 2 := by omega
        have small : n / 2 < n := by omega
        obtain ⟨k, t, hit⟩ := ih (n / 2) small poshalf
        refine ⟨k, t + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have step : collatzStep n = n / 2 := by
          have he : Even n := Nat.even_iff.mpr even
          simp [collatzStep, he]
        rw [step, hit]
      · by_cases hitmod : n % 3 = 1
        · refine ⟨(n - 1) / 3, 0, ?_⟩
          simp only [Function.iterate_zero, id_eq]
          change n = 1 + 3 * ((n - 1) / 3)
          omega
        · refine ⟨n, 1, ?_⟩
          rw [Function.iterate_succ_apply]
          have step : collatzStep n = 3 * n + 1 := by
            have ho : ¬ Even n := by rw [Nat.even_iff]; omega
            simp [collatzStep, ho]
          rw [step]
          change 3 * n + 1 = 1 + 3 * n
          omega

lemma family_zero_good : Good (fam 0) := by
  exact ⟨0, by decide⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro descentEven descentOdd n hn
  have family_good : ∀ k : ℕ, Good (fam k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        by_cases hk : k = 0
        · subst k
          exact family_zero_good
        · by_cases parity : k % 2 = 0
          · obtain ⟨j, t, s, hjk, meet⟩ := descentEven k (Nat.pos_of_ne_zero hk) parity
            exact good_of_meet (ih j hjk) ⟨t, s, meet⟩
          · have odd : k % 2 = 1 := by omega
            obtain ⟨j, t, s, hjk, meet⟩ := descentOdd k (Nat.pos_of_ne_zero hk) odd
            exact good_of_meet (ih j hjk) ⟨t, s, meet⟩
  obtain ⟨k, t, hit⟩ := hits_family n hn
  exact good_of_meet (family_good k) ⟨t, 0, by simpa using hit⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R7
