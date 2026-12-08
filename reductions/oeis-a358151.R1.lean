import OMAStatements.S_oeis_a358151
import Mathlib

-- Reduction oeis-a358151.R1 of A358151: Earliest infinite sequence of distinct integers on a square spiral such that every number equals the sum of its eight adjacent neighbors.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` builds the priority-greedy spiral from any valid spiral and leaves only the permutation
claim open.
* `step`: among the valid spirals that agree with a valid `b` below `n`, one minimizes the priority
  of its entry at `n` (`Nat.find` on the attained priorities).
* `exists_greedy`: start from a valid spiral `B 0` (`H1`) and let `B (n + 1)` be the minimizer for
  `B n` at `n`. Each `B m` agrees with `B n` below `n` for `m ≥ n`, so `A n = B (n + 1) n` agrees
  with `B m` below `m`. Every sum condition involves the finite neighbour set of one cell, so `A`
  inherits injectivity and all sum conditions from a late enough `B m`, and the greedy inequality
  holds by the choice of `B (n + 1)`.
* `H1` is the existence of a valid spiral: an injective integer sequence on the spiral in which
  every cell is the sum of its eight neighbours. Product solutions such as
  `F x * (-1) ^ y * (1 + 3 * y)` with `F (x + 1) = -3 * F x - F (x - 1)` satisfy every sum
  condition but are not injective (`2 * (-10) = 5 * (-4)`), so `H1` still needs an injective
  construction.
* `H2` is the permutation conjecture of the entry: a valid priority-greedy spiral takes every
  integer value.
-/

namespace OMA.R_oeis_a358151_R1

open OMA.S_oeis_a358151

/-- Some injective integer sequence on the spiral has every cell equal to the sum of its eight
neighbours. -/
def H1 : Prop := ∃ b : ℕ → ℤ, IsSumSpiral b

/-- Every valid priority-greedy spiral takes every integer value. -/
def H2 : Prop := ∀ a : ℕ → ℤ, IsSumSpiral a →
    (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) →
    ∀ x : ℤ, x ∈ Set.range a

/-- Among the valid spirals agreeing with `b` below `n`, one has the least priority at `n`. -/
theorem step (b : ℕ → ℤ) (hb : IsSumSpiral b) (n : ℕ) :
    ∃ b' : ℕ → ℤ, IsSumSpiral b' ∧ (∀ i < n, b' i = b i) ∧
      ∀ c : ℕ → ℤ, IsSumSpiral c → (∀ i < n, c i = b i) → priority (b' n) ≤ priority (c n) := by
  classical
  have hex : ∃ k, ∃ c : ℕ → ℤ, IsSumSpiral c ∧ (∀ i < n, c i = b i) ∧ priority (c n) = k :=
    ⟨_, b, hb, fun _ _ => rfl, rfl⟩
  obtain ⟨b', hb', hagree, hk⟩ := Nat.find_spec hex
  refine ⟨b', hb', hagree, fun c hc hca => ?_⟩
  rw [hk]
  exact Nat.find_min' hex ⟨c, hc, hca, rfl⟩

/-- A valid spiral yields a valid priority-greedy spiral. -/
theorem exists_greedy (h1 : H1) : ∃ a : ℕ → ℤ, IsSumSpiral a ∧
    ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n) := by
  classical
  have stepV : ∀ (v : {b : ℕ → ℤ // IsSumSpiral b}) (n : ℕ),
      ∃ w : {b : ℕ → ℤ // IsSumSpiral b}, (∀ i < n, w.1 i = v.1 i) ∧
        ∀ c : ℕ → ℤ, IsSumSpiral c → (∀ i < n, c i = v.1 i) →
          priority (w.1 n) ≤ priority (c n) := by
    intro v n
    obtain ⟨b', hb', hagree, hmin⟩ := step v.1 v.2 n
    exact ⟨⟨b', hb'⟩, hagree, hmin⟩
  choose f hf using stepV
  obtain ⟨b0, hb0⟩ := h1
  let B : ℕ → {b : ℕ → ℤ // IsSumSpiral b} := fun n =>
    Nat.rec (motive := fun _ => {b : ℕ → ℤ // IsSumSpiral b}) ⟨b0, hb0⟩ (fun k v => f v k) n
  have hB : ∀ n, B (n + 1) = f (B n) n := fun n => rfl
  -- later spirals agree with earlier ones below the earlier index
  have hmono : ∀ n m, n ≤ m → ∀ i < n, (B m).1 i = (B n).1 i := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro i _; rfl
    | succ m hnm ih =>
      intro i hi
      rw [hB, (hf (B m) m).1 i (by omega)]
      exact ih i hi
  refine ⟨fun n => (B (n + 1)).1 n, ?_, ?_⟩
  · have hA : ∀ m i, i < m → (B (i + 1)).1 i = (B m).1 i :=
      fun m i hi => (hmono (i + 1) m (by omega) i (by omega)).symm
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h := hij
      simp only at h
      rw [hA (max i j + 1) i (by omega), hA (max i j + 1) j (by omega)] at h
      exact (B (max i j + 1)).2.1 h
    · intro n
      obtain ⟨N, hN, -⟩ := hb0.2 n
      obtain ⟨N', hN', hsum⟩ := (B (N.sup id + n + 1)).2.2 n
      have hNN : N' = N := Finset.ext fun i => (hN' i).trans (hN i).symm
      subst hNN
      refine ⟨N', hN, ?_⟩
      simp only
      rw [hA (N'.sup id + n + 1) n (by omega), hsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ N'.sup id := Finset.le_sup (f := id) hi
      exact (hA (N'.sup id + n + 1) i (by omega)).symm
  · intro c hc n hca
    have hagree : ∀ i < n, c i = (B n).1 i := by
      intro i hi
      rw [← hca i hi]
      exact hmono (i + 1) n (by omega) i (by omega) |>.symm
    show priority ((B (n + 1)).1 n) ≤ priority (c n)
    rw [hB]
    exact (hf (B n) n).2 c hc hagree

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358151.main := by
  intro h1 h2
  obtain ⟨a, ha, hg⟩ := exists_greedy h1
  exact ⟨a, ha, hg, h2 a ha hg⟩

end OMA.R_oeis_a358151_R1
