import Mathlib

/-!
# Secretary problem extensions

Source: https://mathoverflow.net/questions/81423
Credit: @bufoproover

In the classical secretary problem, the known number `n` of candidates are
strictly ranked from best to worst. They arrive one at a time in uniformly
random order. At each arrival we learn the new candidate's rank among those
seen so far, not her absolute rank. We must accept or reject her immediately,
and a rejected candidate cannot be recalled.

Find an optimal strategy and its exact probability of success in each extension:

1. With one selection, choose either the best or the worst candidate (`n ≥ 1`).
2. With one selection, choose the median candidate. Since no convention for an
   even number of candidates is specified, use odd `n` and the unique median.
3. With two selections, choose both the best and the worst candidate, in either
   order (`n ≥ 2`).

Arrival positions and ranks start at zero, with absolute rank zero denoting the
best candidate. An observed relative rank counts earlier candidates better than
the current one. A strategy decides using the entire observed rank prefix,
including the current arrival. The selection limit is a cap on every arrival
order; using fewer selections than the goal calls for is a failure.

The solution below computes a strategy and a success count by backward
induction over observed ranks. In each branch it chooses the legal action with
the larger continuation count, favoring acceptance on a tie when a selection
is available. The exact success probability is the root count divided by the
number of arrival orders.
-/

namespace OMA.S_mo_81423

abbrev Policy := List ℕ → Bool

def observations {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n =>
    (Finset.univ.filter fun j : Fin n => j < i ∧ π j < π i).card

def selected (p : Policy) (h : List ℕ) : Finset ℕ :=
  (Finset.range h.length).filter fun t => p (h.take (t + 1)) = true

def selectedRanks {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset ℕ) :
    Finset ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val ∈ s).image fun i => (π i).val

def admissible (n k : ℕ) (p : Policy) : Prop :=
  ∀ π : Equiv.Perm (Fin n), (selected p (observations π)).card ≤ k

def successProbability (n : ℕ) (wins : Finset ℕ → Bool) (p : Policy) : ℚ :=
  let successful :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      wins (selectedRanks π (selected p (observations π))) = true
  (successful.card : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ)

def backward (n k : ℕ) (wins : Finset ℕ → Bool) :
    ℕ → Finset (Equiv.Perm (Fin n)) → Finset ℕ → ℕ × Policy :=
  Nat.rec
    (motive := fun _ => Finset (Equiv.Perm (Fin n)) → Finset ℕ → ℕ × Policy)
    (fun ps s =>
      ((ps.filter fun π => wins (selectedRanks π s) = true).card, fun _ => false))
    (fun m cont ps s =>
      let t := n - (m + 1)
      let branch := fun r : ℕ =>
        ps.filter fun π => ((observations π)[t]?).getD 0 = r
      let reject := fun r => cont (branch r) s
      let accept := fun r => cont (branch r) (insert t s)
      let takeIt := fun r => decide (s.card < k ∧ (reject r).1 ≤ (accept r).1)
      let chosen := fun r => if takeIt r then accept r else reject r
      (Finset.sum (Finset.range (t + 1)) (fun r => (chosen r).1),
        fun h =>
          match h with
          | [] => false
          | r :: rs => if rs.isEmpty then takeIt r else (chosen r).2 rs))

def solves (n k : ℕ) (wins : Finset ℕ → Bool) : Prop :=
  let result := backward n k wins n Finset.univ ∅
  admissible n k result.2 ∧
    successProbability n wins result.2 =
      (result.1 : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ∧
    ∀ p : Policy, admissible n k p →
      successProbability n wins p ≤ successProbability n wins result.2

theorem main :
    (∀ n : ℕ, 0 < n →
      solves n 1 (fun s => decide (s = {0} ∨ s = {n - 1}))) ∧
    (∀ n : ℕ, Odd n →
      solves n 1 (fun s => decide (s = {n / 2}))) ∧
    (∀ n : ℕ, 2 ≤ n →
      solves n 2 (fun s => decide (s = {0, n - 1}))) := by
  sorry

end OMA.S_mo_81423
