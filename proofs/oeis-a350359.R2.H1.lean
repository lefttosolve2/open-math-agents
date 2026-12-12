import OMAReductions.R_oeis_a350359_R2

namespace SycamorePrefix
open OMA.S_oeis_a350359

private abbrev legal (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ Nat.gcd (l.getD 2 0) m = 1 ∧ 1 < Nat.gcd (l.getD 1 0) m ∧
    Nat.gcd (l.getD 0 0) m = 1

private def checkStep (l : List ℕ) (n : ℕ) : Bool :=
  decide (legal l n ∧ ∀ i : Fin n, ¬ legal l i.val)

private theorem step_eq {l : List ℕ} {n : ℕ} (h : checkStep l n = true) :
    OMA.S_oeis_a350359.next l = n := by
  obtain ⟨hn, lower⟩ := of_decide_eq_true h
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | legal l m}) hn)
  by_contra! bad
  exact lower ⟨_,bad⟩ (Nat.sInf_mem (s := {m : ℕ | legal l m}) ⟨n,hn⟩)

private def replay : List ℕ → List ℕ → Bool
  | _, [] => true
  | l, n :: ns => checkStep l n && replay (n :: l) ns

private theorem replay_values {k : ℕ} {l ns : List ℕ}
    (base : terms k = l) (ok : replay l ns = true) :
    ∀ i, (hi : i < ns.length) → OMA.S_oeis_a350359.next (terms (k+i)) = ns[i] := by
  induction ns generalizing k l with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨h, tail⟩ := Bool.and_eq_true_iff.mp ok
    have head := step_eq h
    have adv : terms (k+1) = n :: l := by rw [terms, base, head]
    intro i hi
    cases i with
    | zero => simpa [base] using head
    | succ i =>
      have x := ih adv tail i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using x

def tailValues : List ℕ :=
  [4,9,8,15,14,5,7,25,21,10,27,16,33,20,11,26,77,6,35,12,49,18,91,22,13]

theorem certified_tail (i : ℕ) (hi : i < tailValues.length) :
    OMA.S_oeis_a350359.next (terms i) = tailValues[i] := by
  have cert : replay [3,2,1] tailValues = true := by decide
  simpa using replay_values (k := 0) (by rfl : terms 0 = [3,2,1]) cert i hi

end SycamorePrefix

namespace SycamoreSmallPrimes
open OMA.S_oeis_a350359 SycamoreComposite SycamorePrefix

private def table : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | i+3 => tailValues[i]?.getD 0

private theorem correct {n : ℕ} (hn : n < 28) : a (n+1) = table n := by
  by_cases small : n < 3
  · interval_cases n <;> rfl
  · let i := n-3
    have eq : n=i+3 := by dsimp [i]; omega
    have bound : i < tailValues.length := by change i < 25; omega
    have h := certified_tail i bound
    rw [next_as_value] at h
    rw [eq]
    exact h.trans (by simp [table, List.getElem?_eq_getElem bound])

theorem initial_order : OMA.R_oeis_a350359_R2.H1 := by
  have finite : ∀ p : Fin 14, p.val.Prime → ∃ j : Fin 28,
      table j.val = p.val ∧ ∀ i : Fin 28, i < j → (table i.val).Prime → table i.val < p.val := by
    decide
  intro p prime small
  obtain ⟨j, eq, earlier⟩ := finite ⟨p,by omega⟩ prime
  refine ⟨j.val+1, by omega, (correct j.isLt).trans eq, ?_⟩
  intro i hi less pi
  let k := i-1
  have ik : i = k+1 := by dsimp [k]; omega
  have below : k < j.val := by omega
  have bound : k < 28 := lt_trans below j.isLt
  rw [ik, correct bound] at pi ⊢
  exact earlier ⟨k,bound⟩ below pi

end SycamoreSmallPrimes

theorem OMA.solution : OMA.R_oeis_a350359_R2.H1 := SycamoreSmallPrimes.initial_order
