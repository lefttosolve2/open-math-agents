import Mathlib

/-!
# OEIS A364281: permutations with one cycle-length label per cycle

Source: Alois P. Heinz, OEIS A364281, https://oeis.org/A364281.
Vaclav Kotesovec conjectured the asymptotic limit in May 2025.

Distinct cycle lengths form a set with sum n+1. For a set of k+1
lengths, the distinguished labels can be assigned to cycles in
(k+1)! ways. This is equivalent to listing the lengths in the
order of their distinguished labels as a distinct composition.
The remaining n-k labels fill the slots of the rooted cycles in
(n-k)! ways. Thus cycleCount n is the source's factorial-weighted
enumeration at index n+1, with the (k+1)! factor absorbed into
the ordering of the distinct composition.
-/

open Filter Topology Finset

namespace OMA.S_oeis_a364281

noncomputable section

abbrev OfLength (n k : ℕ) := {c : Composition (n + 1) // c.length = k + 1}

def partValue {n k : ℕ} (c : OfLength n k) (i : Fin (k+1)) : ℕ :=
  c.val.blocks[i.val]'(by rw [c.val.blocks_length, c.property]; exact i.isLt)

open Classical in
def allDistinct (n k : ℕ) : Finset (OfLength n k) :=
  univ.filter (fun c => Function.Injective (partValue c))

def distinctCount (n k : ℕ) : ℕ := #(allDistinct n k)

/-- Enumeration of the valid permutations of [n+1] by their canonically
    ordered marked cycles. Order the cycles by their marked labels. The
    list of lengths is a distinct composition, and the (n-k) other labels
    can be assigned to cycle positions in (n-k)! ways. -/
def cycleCount (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), distinctCount n k * (n-k).factorial

def Conjecture : Prop :=
  Tendsto (fun n : ℕ => (cycleCount n : ℝ) / n.factorial) atTop (𝓝 (Real.exp 1))

theorem main : Conjecture := by
  sorry

end
end OMA.S_oeis_a364281
