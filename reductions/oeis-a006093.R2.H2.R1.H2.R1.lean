import OMAReductions.R_oeis_a006093_R2_H2_R1

/-!
Once the sum starting at index 5000 overtakes the whole preceding
prefix, every later block starting at or before 5000 is too large
from that point on. A single finite mass comparison therefore removes
all unbounded terminal indices for those starts.
-/

open Finset OMA.S_oeis_a006093

namespace OMA.R_oeis_a006093_R2_H2_R1_H2_R1

private lemma interval_mono {a b c d : ℕ} (hca : c ≤ a) (hbd : b ≤ d) :
    intervalSum 1 1 a b ≤ intervalSum 1 1 c d := by
  unfold intervalSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hca hbd)
  intro k _ _
  norm_num <;> positivity

/-- A finite prefix witnesses that the possible earlier sums have all been overtaken. -/
def H1 : Prop :=
  ∃ n : ℕ, 5000 ≤ n ∧ Nat.nth Nat.Prime (n-1) ≤ 10^50 ∧
    intervalSum 1 1 1 4999 < intervalSum 1 1 5000 n

/-- Both the later start and the terminal prime are bounded. -/
def H2 : Prop :=
  ∀ i j s t : ℕ, 0<i → i≤j → j<s → s≤t →
    s≤5000 → Nat.nth Nat.Prime (t-1)≤10^50 →
    intervalSum 1 1 i j = intervalSum 1 1 s t →
    i=4 ∧ j=4 ∧ s=8 ∧ t=10

/-- Only the later starting index remains unrestricted above the cutoff. -/
def H3 : Prop :=
  ∀ i j s t : ℕ, 0<i → i≤j → j<s → s≤t → 5000<s →
    intervalSum 1 1 i j ≠ intervalSum 1 1 s t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006093_R2_H2_R1.H2 := by
  intro mass bounded large i j s t hi hij hjs hst eq
  by_cases hs : s≤5000
  · by_cases cap : Nat.nth Nat.Prime (t-1)≤10^50
    · exact bounded i j s t hi hij hjs hst hs cap eq
    · obtain ⟨n,hn,hp,hit⟩ := mass
      have nt : n≤t := by
        by_contra! lt
        have before : t-1<n-1 := by omega
        have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime before
        change Nat.nth Nat.Prime (t-1)<Nat.nth Nat.Prime (n-1) at inc
        exact cap (inc.le.trans hp)
      have left := interval_mono (show 1≤i by omega) (show j≤4999 by omega)
      have right := interval_mono hs nt
      exact False.elim ((ne_of_lt ((left.trans_lt hit).trans_le right)) eq)
  · exact False.elim (large i j s t hi hij hjs hst (by omega) eq)

end OMA.R_oeis_a006093_R2_H2_R1_H2_R1
