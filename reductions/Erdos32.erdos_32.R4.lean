import FormalConjectures.ErdosProblems.«32»
import Mathlib

/-!
# Even-only almost-complement repair reduction for Erdős Problem 32

Strengthens `R1`, `R2`, and `R3` simultaneously: it suffices to construct a set `A₀ ⊆ ℕ` with
`|A₀ ∩ [1, N]| = o((log N)^2)` that covers **even** integers up to an exceptional set
`E = {n | Even n ∧ ¬ ∃ p, p.Prime ∧ ∃ a ∈ A₀, n = p + a}` that ALSO has size `o((log N)^2)`.

Every uncovered even integer `n ≥ 2` is repaired via `n = 2 + (n - 2)`, producing an exact
even-covering set `A₁ = A₀ ∪ {k | k + 2 ∈ E}`, and adjoining `Nat.succ '' A₁` covers every
odd integer `n ≥ 3` via `n = p + (a + 1)` from `n - 1 = p + a`.

* `H1`: Shifted-repair and parity-doubling asymptotic counting bound (`o((log N)^2)`).
* `H2`: Existence of an `o((log N)^2)` set `A₀` whose uncovered even set is also `o((log N)^2)`.
-/

namespace OMA.R_Erdos32_erdos_32_R4

open Filter Asymptotics
open scoped Classical

/-- Repairing `o((log N)^2)` exceptions via `k ↦ k + 2` and adjoining successors preserves
the `o((log N)^2)` counting bound. -/
def H1 : Prop :=
  ∀ A₀ E : Set ℕ,
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A₀)).card : ℝ)) =o[atTop]
      (fun N => (Real.log N) ^ 2) →
    (fun N => (((Finset.Icc 1 N).filter (· ∈ E)).card : ℝ)) =o[atTop]
      (fun N => (Real.log N) ^ 2) →
    let A₁ : Set ℕ := A₀ ∪ {k : ℕ | k + 2 ∈ E}
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A₁ ∪ Nat.succ '' A₁)).card : ℝ)) =o[atTop]
      (fun N => (Real.log N) ^ 2)

/-- Open core: an `o((log N)^2)` set covering all but `o((log N)^2)` even integers by primes. -/
def H2 : Prop :=
  ∃ A₀ : Set ℕ,
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A₀)).card : ℝ)) =o[atTop]
      (fun N => (Real.log N) ^ 2) ∧
    (fun N => (((Finset.Icc 1 N).filter
      (· ∈ {n : ℕ | Even n ∧ ¬ ∃ p, p.Prime ∧ ∃ a ∈ A₀, n = p + a})).card : ℝ)) =o[atTop]
      (fun N => (Real.log N) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos32.erdos_32 := by
  intro h1 h2
  obtain ⟨A₀, hA₀, hE⟩ := h2
  let E : Set ℕ := {n : ℕ | Even n ∧ ¬ ∃ p, p.Prime ∧ ∃ a ∈ A₀, n = p + a}
  let A₁ : Set ℕ := A₀ ∪ {k : ℕ | k + 2 ∈ E}
  let A : Set ℕ := A₁ ∪ Nat.succ '' A₁
  refine ⟨A, ?_, by convert h1 A₀ E hA₀ (by convert hE)⟩
  have heven : ∀ n : ℕ, 2 ≤ n → Even n → ∃ p, p.Prime ∧ ∃ a ∈ A₁, n = p + a := by
    intro n hn hev
    by_cases hcov : ∃ p, p.Prime ∧ ∃ a ∈ A₀, n = p + a
    · obtain ⟨p, hp, a, ha, hnp⟩ := hcov
      exact ⟨p, hp, a, Or.inl ha, hnp⟩
    · refine ⟨2, Nat.prime_two, n - 2, Or.inr ?_, by omega⟩
      show (n - 2) + 2 ∈ E
      rw [Nat.sub_add_cancel hn]
      exact ⟨hev, hcov⟩
  rw [Erdos32.IsAdditiveComplementToPrimes, Filter.eventually_atTop]
  refine ⟨3, fun n hn => ?_⟩
  by_cases hev : Even n
  · obtain ⟨p, hp, a, ha, hnp⟩ := heven n (by omega) hev
    exact ⟨p, hp, a, Or.inl ha, hnp⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    have hev1 : Even (n - 1) := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    obtain ⟨p, hp, a, ha, hnp⟩ := heven (n - 1) (by omega) hev1
    exact ⟨p, hp, a.succ, Or.inr ⟨a, ha, rfl⟩, by omega⟩

end OMA.R_Erdos32_erdos_32_R4
