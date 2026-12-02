import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2
import Mathlib

/-!
Step `Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H1.R2.H1`: hypothesis H1 of the merged reduction
`Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H1.R2`.

Statement (an inventory of the peeling process). The parent reduction replaces, one prime at a
time, the largest prime `p` of the current value outside `{2, 3, 139}` by `p + 1`. The process stops
when there is no such prime, when `p` fails one of the side conditions `p < cutoff` or
`p ∈ {5, 19, 23, 137, 151, 547, 4831, 9661}`, or when it collapses to `(0, 0)`. This step says that
a *positive* endpoint cannot have lost information: if after `k` steps the first component is the
positive number `v`, then there is a finite set `P` of primes — all below the original cut-off and
outside the eleven forbidden primes — recording every peeled prime, with

`n * ∏ p ∈ P, (p + 1) = v * ∏ p ∈ P, p`.

That is the bookkeeping identity the parent reduction needs before it can bound the number of
peeled primes: a peel `v ↦ v / p * (p + 1)` trades one factor `p` for one factor `p + 1`, so the
quotient `∏ (p + 1) / ∏ p` telescopes over the whole run, and the primes are recorded without
repetition because the cut-off strictly decreases.

The file is a small development of four named facts:

1. `mem_of_sup_ne_zero` — a nonzero `sup id` over a finite set of naturals is one of its members
   (the supremum of the empty set is `0`).
2. `peel_split` — a peel step either does nothing, collapses to `(0, 0)`, or records one prime
   satisfying all four side conditions (primality, divisibility, cut-off, exclusion list).
3. `iterate_pair_eq_zero` — the collapsed state `(0, 0)` is absorbing, so a time at which the first
   component is positive is never reached through it.
4. `invariant` — the telescoping identity together with the side conditions, by induction on the
   number of steps; the newly peeled prime is not already in the recorded set because the cut-off
   drops strictly below it.

Credit: the peeling construction, its eleven excluded primes, and the surrounding reductions are
from the merged parent reduction `Erdos1052.erdos_1052.R2.H2.R8.H2.R2` of the same tree; this file
supplies only the step obligation H1.
-/

namespace Erdos1052PeelInvariant

open scoped BigOperators

/-- The eleven primes the peeling process refuses to touch: `2, 3, 139` are struck out of the
support when the next prime is chosen, and `5, 19, 23, 137, 151, 547, 4831, 9661` are excluded by
the side condition. -/
def blocked : Finset ℕ := {2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661}

/-- One step of the peeling process of the parent reduction: take the largest prime of the current
value outside `{2, 3, 139}`, and if it clears the side conditions, trade it for `p + 1`. -/
def peel (s : ℕ × ℕ) : ℕ × ℕ :=
  let p := (s.1.primeFactors \ {2,3,139}).sup id
  if p = 0 then s
  else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
  then (s.1 / p * (p+1), p) else (0,0)

/-- A nonzero supremum of a finite set of natural numbers is one of the members.
(For the empty set the supremum is `⊥ = 0`.) -/
theorem mem_of_sup_ne_zero {s : Finset ℕ} (h : s.sup id ≠ 0) : s.sup id ∈ s := by
  rcases Finset.eq_empty_or_nonempty s with hs | hs
  · rw [hs] at h
    simp at h
  · simpa using Finset.sup_mem_of_nonempty (f := id) hs

/-- The three possible outcomes of a peel step: a no-op, the collapsed state `(0, 0)`, or the
recording of one prime `p` that is prime, divides the current value, lies below the current cut-off
and outside the eleven forbidden primes. In the recording case the value is divided by `p` and
multiplied by `p + 1`, and the new cut-off is `p` itself. -/
theorem peel_split {s : ℕ × ℕ} :
    peel s = s ∨ peel s = (0, 0) ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ s.1 ∧ p < s.2 ∧ p ∉ blocked ∧
        peel s = (s.1 / p * (p + 1), p) := by
  by_cases h0 : (s.1.primeFactors \ ({2,3,139} : Finset ℕ)).sup id = 0
  · refine Or.inl ?_
    dsimp only [peel]
    rw [if_pos h0]
  by_cases h1 : (s.1.primeFactors \ ({2,3,139} : Finset ℕ)).sup id < s.2 ∧
      (s.1.primeFactors \ ({2,3,139} : Finset ℕ)).sup id ∉
        ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
  · obtain ⟨hlt, hout⟩ := h1
    obtain ⟨hpf, hsub⟩ :=
      Finset.mem_sdiff.mp (mem_of_sup_ne_zero h0)
    refine Or.inr (Or.inr
      ⟨(s.1.primeFactors \ ({2,3,139} : Finset ℕ)).sup id, ?_, ?_, hlt, ?_, ?_⟩)
    · exact Nat.prime_of_mem_primeFactors hpf
    · exact (Nat.mem_primeFactors.mp hpf).2.1
    · simp only [blocked, Finset.mem_insert, Finset.mem_singleton] at hsub hout ⊢
      tauto
    · dsimp only [peel]
      rw [if_neg h0, if_pos ⟨hlt, hout⟩]
  · refine Or.inr (Or.inl ?_)
    dsimp only [peel]
    rw [if_neg h0, if_neg h1]

/-- The collapsed state is absorbing, so a run that reaches `(0, 0)` stays there. -/
theorem peel_pair_zero : peel (0, 0) = (0, 0) := by
  simp only [peel]
  simp

theorem iterate_pair_eq_zero (k : ℕ) : (peel^[k]) (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, peel_pair_zero]
    exact ih

/-- The telescoping bookkeeping identity of the peeling process, together with the side conditions
on the recorded primes. After `k` steps from the state `s`, if the first component is nonzero there
is a finite set `P` of primes — each below the cut-off `s.2` of the starting state and outside the
eleven forbidden primes — with

`s.1 * ∏ p ∈ P, (p + 1) = ((peel^[k]) s).1 * ∏ p ∈ P, p`. -/
theorem invariant :
    ∀ k : ℕ, ∀ s : ℕ × ℕ, ((peel^[k]) s).1 ≠ 0 →
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ∉ blocked) ∧ (∀ p ∈ P, p < s.2) ∧
        s.1 * (∏ p ∈ P, (p + 1)) = ((peel^[k]) s).1 * ∏ p ∈ P, p := by
  intro k
  induction k with
  | zero =>
    intro s _
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro s h
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨P, hP1, hP2, hP3⟩ := ih (peel s) h
    rcases peel_split (s := s) with hss | hsz | ⟨p, hpp, hpdvd, hplt, hpblk, hpeq⟩
    · refine ⟨P, hP1, ?_, ?_⟩
      · intro q hq
        simpa [hss] using hP2 q hq
      · simpa [hss] using hP3
    · rw [hsz] at h
      exact absurd h (by simp [iterate_pair_eq_zero])
    · have hnotmem : p ∉ P := by
        intro hmem
        have hlt' := hP2 p hmem
        rw [hpeq] at hlt'
        simp at hlt'
      refine ⟨insert p P, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨hpp, hpblk⟩
        · exact hP1 q hq
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hplt
        · have hlt' := hP2 q hq
          rw [hpeq] at hlt'
          have hqp : q < p := by simpa using hlt'
          exact lt_trans hqp hplt
      · rw [Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
        have hval : (peel s).1 = s.1 / p * (p + 1) := by rw [hpeq]
        have hcancel : s.1 / p * (p + 1) * p = s.1 * (p + 1) := by
          rw [Nat.mul_right_comm (s.1 / p) (p + 1) p, Nat.div_mul_cancel hpdvd]
        calc s.1 * ((p + 1) * ∏ q ∈ P, (q + 1))
            = (s.1 / p * (p + 1) * p) * ∏ q ∈ P, (q + 1) := by rw [hcancel]; ring
          _ = ((peel s).1 * p) * ∏ q ∈ P, (q + 1) := by rw [← hval]
          _ = ((peel s).1 * ∏ q ∈ P, (q + 1)) * p := by ring
          _ = (((peel^[k]) (peel s)).1 * ∏ q ∈ P, q) * p := by rw [hP3]
          _ = ((peel^[k]) (peel s)).1 * (p * ∏ q ∈ P, q) := by ring

end Erdos1052PeelInvariant

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1 := by
  change ∀ n b k v : ℕ, 0 < v → ((Erdos1052PeelInvariant.peel^[k]) (n, b)).1 = v →
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p < b ∧
      p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
      n * (∏ p ∈ P, (p+1)) = v * ∏ p ∈ P, p
  intro n b k v hv h
  have hv0 : ((Erdos1052PeelInvariant.peel^[k]) (n, b)).1 ≠ 0 := by
    rw [h]
    exact hv.ne'
  obtain ⟨P, hP1, hP2, hP3⟩ := Erdos1052PeelInvariant.invariant k (n, b) hv0
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨hprime, hblk⟩ := hP1 p hp
    exact ⟨hprime, hP2 p hp, by simpa [Erdos1052PeelInvariant.blocked] using hblk⟩
  · rw [h] at hP3
    exact hP3
