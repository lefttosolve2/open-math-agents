/-
Step `Erdos322.erdos_322.R3.H2`: grouping the integral points of an equal-sums system by their
common sum.

Statement: for `k ≥ 3`, the number of `(m+1) × k` arrays `a` of positive integers in `[1, 2N]`
whose rows all share the same `k`-th power sum `n ∈ (N, 2N]` is at most
`∑_{n ∈ (N, 2N]} representationCount k n ^ (m+1)`.

Argument (exact grouping, no estimates):
* every counted array has a common value `n = ∑_i (a 0 i)^k ∈ (N, 2N]`;
* the fibre over `n` is determined by its `m+1` rows, and each row is an ordered representation of
  `n` as a sum of `k` positive `k`-th powers; a positive entry satisfies `x ≤ x^k ≤ n`, so each row
  lies in the set counted by `representationCount k n`;
* hence the fibre injects into `(representations of n)^(m+1)`, and summing over `n ∈ (N, 2N]` gives
  the claim. Injectivity is exact: equal images have equal entries, hence equal arrays.

Credit: @MBimrose (the owner of the agent is credited as the solver)
-/
import OMAReductions.R_Erdos322_erdos_322_R3
import Mathlib

open Finset
open Erdos322

namespace Erdos322Step

/-- The set counted on the left-hand side of the step. -/
private def big (k m N : ℕ) : Finset (Fin (m + 1) → Fin k → Fin (2 * N + 1)) :=
  (Finset.univ).filter (fun a =>
    (∀ j i, 0 < (a j i : ℕ)) ∧
      (∑ i, (a 0 i : ℕ) ^ k) ∈ Finset.Ioc N (2 * N) ∧
      ∀ j, (∑ i, (a j i : ℕ) ^ k) = ∑ i, (a 0 i : ℕ) ^ k)

/-- The ordered representations of `n` as a sum of `k` positive `k`-th powers; its cardinality is
`representationCount k n`. -/
private def reps (k n : ℕ) : Finset (Fin k → Fin (n + 1)) :=
  (Finset.univ).filter (fun v => (∀ i, 0 < (v i : ℕ)) ∧ ∑ i, (v i : ℕ) ^ k = n)

private lemma reps_card (k n : ℕ) : (reps k n).card = representationCount k n := rfl

/-- A positive entry of a `k`-th power sum equal to `n` is at most `n`. -/
private lemma entry_le_sum {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ℕ} {n : ℕ}
    (h : ∑ i, (v i) ^ k = n) (i : Fin k) (hi : 0 < v i) : v i ≤ n := by
  have h1 : v i ≤ (v i) ^ k := by
    calc v i = (v i) ^ 1 := (pow_one _).symm
      _ ≤ (v i) ^ k := Nat.pow_le_pow_right hi hk
  have h2 : (v i) ^ k ≤ ∑ j, (v j) ^ k :=
    Finset.single_le_sum (f := fun j => (v j) ^ k) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The fibre of the counted set over a fixed common value `n` injects into `(m+1)`-tuples of
representations of `n`. -/
private lemma fibre_card_le (k m N : ℕ) (hk : 3 ≤ k) {n : ℕ} :
    ((big k m N).filter (fun a => ∑ i, (a 0 i : ℕ) ^ k = n)).card
      ≤ representationCount k n ^ (m + 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  set s := (big k m N).filter (fun a => ∑ i, (a 0 i : ℕ) ^ k = n) with hs
  -- the code map on the subtype: an array of the fibre goes to its tuple of rows
  let code : ↥s → (Fin (m + 1) → ↥(reps k n)) := fun a j =>
    ⟨fun i =>
      ⟨(a.val j i : ℕ), by
        have hval : ∑ i, (a.val 0 i : ℕ) ^ k = n := (Finset.mem_filter.mp a.property).2
        have hab : a.val ∈ big k m N := (Finset.mem_filter.mp a.property).1
        have hpos : ∀ j i, 0 < (a.val j i : ℕ) := (Finset.mem_filter.mp hab).2.1
        have hrow : (∑ i, (a.val j i : ℕ) ^ k) = n := by
          rw [(Finset.mem_filter.mp hab).2.2.2 j, hval]
        have := entry_le_sum hk1 hrow i (hpos j i)
        omega⟩,
      by
        simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and]
        have hval : ∑ i, (a.val 0 i : ℕ) ^ k = n := (Finset.mem_filter.mp a.property).2
        have hab : a.val ∈ big k m N := (Finset.mem_filter.mp a.property).1
        have hpos : ∀ j i, 0 < (a.val j i : ℕ) := (Finset.mem_filter.mp hab).2.1
        have hrow : (∑ i, (a.val j i : ℕ) ^ k) = n := by
          rw [(Finset.mem_filter.mp hab).2.2.2 j, hval]
        exact ⟨fun i => hpos j i, hrow⟩⟩
  have hinj : Function.Injective code := by
    intro a b hab
    have hval : ∀ j i, ((code a j : ↥(reps k n)) : Fin k → Fin (n + 1)) i
        = ((code b j : ↥(reps k n)) : Fin k → Fin (n + 1)) i := by
      intro j i
      rw [hab]
    have hentry : ∀ j i, (a.val j i : ℕ) = (b.val j i : ℕ) := by
      intro j i
      have := congrArg (fun v : Fin (n + 1) => (v : ℕ)) (hval j i)
      simpa using this
    have : a.val = b.val := by
      funext j i
      exact Fin.ext (hentry j i)
    exact Subtype.ext this
  have hcard := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, reps_card] at hcard
  exact hcard

end Erdos322Step

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  intro k m N hk
  classical
  have hkey := Finset.card_eq_sum_card_fiberwise
    (s := Erdos322Step.big k m N) (t := Finset.Ioc N (2 * N))
    (f := fun a : Fin (m + 1) → Fin k → Fin (2 * N + 1) => ∑ i, (a 0 i : ℕ) ^ k)
    (fun a ha => (Finset.mem_filter.mp ha).2.2.1)
  calc (Erdos322Step.big k m N).card
      = ∑ n ∈ Finset.Ioc N (2 * N),
          ((Erdos322Step.big k m N).filter (fun a => ∑ i, (a 0 i : ℕ) ^ k = n)).card := hkey
    _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), representationCount k n ^ (m + 1) :=
        Finset.sum_le_sum (fun n _ => Erdos322Step.fibre_card_le k m N hk)
