import FormalConjectures.ErdosProblems.«890»

/-! Reduction of Erdős Problem 890(b) by induction on the block length.  The length-one case is
the classical normalized maximal order of `ω(n)`; the remaining input is a uniform block-length
lifting principle. -/

namespace OMA.R_Erdos890_erdos_890_parts_b_R2

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

/-- Base case `k = 1`: the classical normalized maximal order of the prime-factor counting
function. -/
def H1 : Prop :=
  limsup (fun n ↦ (∑ i ∈ range 1, (ω (n + i) : EReal)) *
    (log (log n) / log n)) atTop = 1

/-- Block-length lifting: the normalized limsup statement at length `k ≥ 1` can be lifted to
length `k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (limsup (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop = 1) →
    limsup (fun n ↦ (∑ i ∈ range (k + 1), (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop = 1

theorem main : H1 → H2 → type_of% @Erdos890.erdos_890.parts.b := by
  intro hbase hstep k hk
  have hall : ∀ j : ℕ,
      limsup (fun n ↦ (∑ i ∈ range (1 + j), (ω (n + i) : EReal)) *
        (log (log n) / log n)) atTop = 1 := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => simpa [Nat.add_assoc] using hstep (1 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 1 + j := ⟨k - 1, by omega⟩
  exact hall j

end OMA.R_Erdos890_erdos_890_parts_b_R2
