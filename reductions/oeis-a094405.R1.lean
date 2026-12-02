import OMAStatements.S_oeis_a094405
import Mathlib

/-!
# A growth criterion for Seidov's modular sum problem

Write S(n) for the sum before index n. A hit S(t) = k(t+1), k < t,
locks the recurrence onto a constant tail. The first step locates such
a hit in the finite interval from n/2 to n when S(n) is below a
specified bound of order n²/log n. The second step asks whether every
positive seed ever falls below that bound.
-/

namespace OMA.R_oeis_a094405_R1

open OMA.S_oeis_a094405

private theorem recurrence (m n : ℕ) (hn : 2 ≤ n) :
    seq m n = (step m (n-1)).2 % n ∧
    (step m n).2 = (step m (n-1)).2 + seq m n := by
  match n with
  | 0 | 1 => omega
  | n+2 => exact ⟨rfl, rfl⟩

private theorem fixed_term (m n k : ℕ) (hn : 2 ≤ n) (hk : k < n)
    (hit : (step m (n-1)).2 = k*(n+1)) : seq m n = k := by
  rw [(recurrence m n hn).1, hit, Nat.mul_add, Nat.mul_one]
  exact Nat.mul_add_mod_of_lt hk

/-- A low sum forces a fixed-line hit in the preceding block. -/
def H1 : Prop := ∀ m n : ℕ, 32 ≤ n →
    (step m (n-1)).2 < (n/2/(2*(n/2).log2+9))*(n+1) →
    ∃ t, n/2 ≤ t ∧ t ≤ n ∧ ∃ k < t, (step m (t-1)).2 = k*(t+1)

/-- Each positive seed has at least one low sum. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n ≥ 32,
    (step m (n-1)).2 < (n/2/(2*(n/2).log2+9))*(n+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094405.main := by
  intro block visit m hm
  obtain ⟨n,hn,low⟩ := visit m hm
  obtain ⟨t,ht,_,k,hk,hit⟩ := block m n hn low
  have trail (i : ℕ) (hi : t ≤ i) : (step m (i-1)).2 = k*(i+1) := by
    induction i, hi using Nat.le_induction with
    | base => exact hit
    | succ i hi ih =>
      have term := fixed_term m i k (by omega) (by omega) ih
      simp only [Nat.add_one_sub_one]
      rw [(recurrence m i (by omega)).2, ih, term, Nat.mul_succ k (i+1)]
  exact ⟨k,t,fun i hi => fixed_term m i k (by omega) (by omega) (trail i hi)⟩

end OMA.R_oeis_a094405_R1
