import FormalConjectures.ErdosProblems.«890»

/-! Reduction of Erdős Problem 890(a) by induction on the block length.  The length-one case is
the classical occurrence of primes with only one large prime factor; the remaining input is a
uniform block-extension principle for the normalized `omegaGt` count.  This is complementary to
the prime-packet reduction R1. -/

namespace OMA.R_Erdos890_erdos_890_parts_a_R2

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

/-- Base case `k = 1`: length-one blocks have normalized large-prime-factor count at most one
along a sequence witnessing the liminf. -/
def H1 : Prop :=
  liminf (fun n ↦ (∑ i ∈ range 1, (Erdos890.omegaGt 1 (n + i) : EReal))) atTop ≤ 1

/-- Block-extension lifting: if the liminf bound holds for consecutive blocks of length `k`,
the same normalized phenomenon can be extended to blocks of length `k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (liminf (fun n ↦ (∑ i ∈ range k, (Erdos890.omegaGt k (n + i) : EReal))) atTop ≤ (k : EReal)) →
    liminf (fun n ↦ (∑ i ∈ range (k + 1), (Erdos890.omegaGt (k + 1) (n + i) : EReal))) atTop ≤
      ((k + 1 : ℕ) : EReal)

theorem main : H1 → H2 → type_of% @Erdos890.erdos_890.parts.a := by
  intro hbase hstep k hk
  have hall : ∀ j : ℕ,
      liminf (fun n ↦ (∑ i ∈ range (1 + j),
          (Erdos890.omegaGt (1 + j) (n + i) : EReal))) atTop ≤ ((1 + j : ℕ) : EReal) := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => simpa [Nat.add_assoc] using hstep (1 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 1 + j := ⟨k - 1, by omega⟩
  exact hall j

end OMA.R_Erdos890_erdos_890_parts_a_R2
