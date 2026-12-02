import OMAStatements.S_oeis_a365658
import Mathlib

-- The counterexample at n = 60 is due to @avivorly.
namespace OMA.A365658Proof

open OMA.S_oeis_a365658

def mk (l : List ℕ) : Nat.Partition 60 :=
  if h : (∀ i ∈ l, 0 < i) ∧ l.sum = 60 then
    ⟨(l : Multiset ℕ), fun hi => h.1 _ (Multiset.mem_coe.mp hi), by rw [Multiset.sum_coe]; exact h.2⟩
  else Nat.Partition.indiscrete 60

-- A partition of s whose subset sums cover every integer from 0 to s.
def consecutiveParts : ℕ → ℕ → List ℕ
  | 0, _ => []
  | depth + 1, s => if s = 0 then [] else (s - s / 2) :: consecutiveParts depth (s / 2)

-- An odd requested count is obtained with one separated large part.
-- Adjoining a part equal to the sum of all others doubles the count.
def oddParts (total count : ℕ) : List ℕ :=
  (total - count / 2) :: consecutiveParts 6 (count / 2)

def witness (k : ℕ) : List ℕ :=
  if k % 2 = 1 then oddParts 60 k
  else if k % 4 = 2 then 30 :: oddParts 30 (k / 2)
  else if k % 8 = 4 then 30 :: 15 :: oddParts 15 (k / 4)
  else if k = 8 then [29, 29, 1, 1]
  else 30 :: 14 :: (16 - k / 8) :: consecutiveParts 6 (k / 8)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rowCertificate : ∀ j : Fin 60, (subsums (mk (witness (j.val + 1)))).card = j.val + 1 := by
  decide +kernel

end OMA.A365658Proof

open OMA.S_oeis_a365658 OMA.A365658Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365658.main) := by
  intro h
  have impossible : ¬ unitaryDivisorCount 60 ∣ 60 := by decide +kernel
  apply impossible
  apply (h 60 (by decide)).mp
  intro k hk1 hk2
  let j : Fin 60 := ⟨k - 1, by omega⟩
  have cert := rowCertificate j
  have index : j.val + 1 = k := by dsimp [j]; omega
  rw [index] at cert
  unfold T
  exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cert⟩⟩
