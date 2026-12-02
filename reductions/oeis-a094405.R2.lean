import OMAStatements.S_oeis_a094405
import Mathlib

/-!
# Centered digits for Seidov's modular sum conjecture

Write the sum preceding index t as k(t+1)+b, with 0 ≤ b ≤ t. The
next remainder doubles unless one of two corrections occurs. Set the
digit to one if either correction occurs, and to zero otherwise.
The same digit is used in both steps below. The first step asks why
a periodic digit tail forces a hit on a fixed line. The second asks
whether the digit word of every positive seed has a periodic tail.
-/
namespace OMA.R_oeis_a094405_R2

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

/-- A periodic digit word forces a fixed-line hit in the original recurrence. -/
def H1 : Prop := ∀ m : ℕ,
  let d (n : ℕ) : ℤ :=
    let t := n+(m+2)
    let s := (step m (t-1)).2
    let k := s/(t+1)
    let b := s%(t+1)
    let decisions : ℕ × ℕ :=
      if t ≤ k+b then (0,1) else if t+2 ≤ 2*b then (1,1) else (0,0)
    decisions.2
  (∃ p : ℕ, 0 < p ∧ ∃ N, ∀ n ≥ N, d (n+p) = d n) →
  ∃ t ≥ 2, ∃ k < t, (step m (t-1)).2 = k*(t+1)

/-- Every positive seed eventually produces a periodic centered digit word. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m →
  let d (n : ℕ) : ℤ :=
    let t := n+(m+2)
    let s := (step m (t-1)).2
    let k := s/(t+1)
    let b := s%(t+1)
    let decisions : ℕ × ℕ :=
      if t ≤ k+b then (0,1) else if t+2 ≤ 2*b then (1,1) else (0,0)
    decisions.2
  ∃ p : ℕ, 0 < p ∧ ∃ N, ∀ n ≥ N, d (n+p) = d n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094405.main := by
  intro rigidity periods m hm
  obtain ⟨t,ht,k,hk,hit⟩ := rigidity m (periods m hm)
  have trail (i : ℕ) (hi : t ≤ i) : (step m (i-1)).2 = k*(i+1) := by
    induction i, hi using Nat.le_induction with
    | base => exact hit
    | succ i hi ih =>
      have term := fixed_term m i k (by omega) (by omega) ih
      simp only [Nat.add_one_sub_one]
      rw [(recurrence m i (by omega)).2, ih, term, Nat.mul_succ k (i+1)]
  exact ⟨k,t,fun i hi => fixed_term m i k (by omega) (by omega) (trail i hi)⟩

end OMA.R_oeis_a094405_R2
