import Mathlib

/-!
# A349044: the Restore operation is never needed for a shortest program

Source: https://oeis.org/A349044
Credit: @trnorga

A349044 lists the non-Brauer numbers: the `n` for which no shortest addition chain is a star
(Brauer) chain, that is, `A003313 n < l*(n)`, where `l*(n)` is the length of a shortest Brauer
chain. The first term is `12509`.

The entry describes these numbers with a machine: it starts with a `1` in a cache, and at each
step executes one of two operations: (1) add any number that has ever been in cache to the
current contents of cache, or (2) restore any number that has previously been in cache to the
cache, replacing its prior contents. The entry states that `n` belongs to the sequence exactly
when some shortest program producing `n` in the cache contains a Restore step, and continues:
`The definition of A293771 is based on a similar machine with a separate Store operation that
puts the cache value into memory, and one could formulate an analogous conjecture here that the
Restore operation is never necessary for a shortest program.`

We state that conjecture in a form that needs no minimum: every program of length `L` that ends
with `n` in the cache can be replaced by a program of length at most `L` that uses no Restore
step. This is the same claim as `shortest length with Restore = l*(n)`, because a program
without Restore steps is exactly a star chain: every step adds a number that has ever been in
the cache (a number already used) to the current contents of the cache (the last number used).

Read with the arithmetic of the machine: a program of length `L` executes at most `L`
additions, and the numbers it creates, in the order it creates them, form an addition chain for
`n`; hence `L` is at least `A003313 n`, and `l*(n)` is always an upper bound, given by a shortest
Brauer chain. The conjecture is that the two bounds meet, that is, that no program is made
shorter by restoring an earlier cache value.
-/

namespace OMA.S_oeis_a349044

/-- A length-`L` program for the cache machine of A349044: the cache starts at `1`, and each of
the `L` steps either adds a number that has ever been in the cache to the current contents of
the cache, or restores a number that has previously been in the cache to the cache. -/
def IsCacheProgram (L : ℕ) (v : ℕ → ℕ) : Prop :=
  v 0 = 1 ∧ ∀ i, i < L → (∃ j, j ≤ i ∧ v (i + 1) = v i + v j) ∨ ∃ j, j ≤ i ∧ v (i + 1) = v j

/-- A length-`L` program for the same machine that never uses the Restore operation, that is, a
star (Brauer) chain: every step adds a number that has ever been in the cache to the current
contents of the cache. -/
def IsRestoreFreeProgram (L : ℕ) (v : ℕ → ℕ) : Prop :=
  v 0 = 1 ∧ ∀ i, i < L → ∃ j, j ≤ i ∧ v (i + 1) = v i + v j

theorem main : ∀ (n L : ℕ) (v : ℕ → ℕ), 0 < n → IsCacheProgram L v → v L = n →
    ∃ (L' : ℕ) (w : ℕ → ℕ), L' ≤ L ∧ IsRestoreFreeProgram L' w ∧ w L' = n := by
  sorry

end OMA.S_oeis_a349044
