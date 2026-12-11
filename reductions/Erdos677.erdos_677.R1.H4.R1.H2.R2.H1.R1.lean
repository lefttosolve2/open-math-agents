import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R2
import Mathlib

-- Upstream Exact-Match Direct Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H1
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Upstream Direct Child Reduction
(`Erdos677.erdos_677.R1.H4.R1.H2.R2.H1.R1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H1`):

Splits the Wall 1B small-length `(n + k)`-smooth regime (`5 <= k <= 28`) cleanly
into four disjoint `k`-regimes via pure `Nat` arithmetic (`omega`):
1. `H1`: `k = 5`.
2. `H2`: `k = 6`.
3. `H3`: `7 <= k <= 16`.
4. `H4`: `17 <= k <= 28`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1

/-- Pure `Nat` four-way split of `5 ≤ k ≤ 28`. -/
private lemma split_wall1b_k {k : ℕ} (hk5 : 5 ≤ k) (hk28 : k ≤ 28) :
    k = 5 ∨ k = 6 ∨ (7 ≤ k ∧ k ≤ 16) ∨ (17 ≤ k ∧ k ≤ 28) := by
  omega

/-- Wall 1B `(n + 5)`-smooth regime `k = 5`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 5 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Wall 1B `(n + 6)`-smooth regime `k = 6`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 6 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 6 → p ≤ n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

/-- Wall 1B `(n + k)`-smooth regime `7 ≤ k ≤ 16`. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → k ≤ 16 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

/-- Wall 1B `(n + k)`-smooth regime `17 ≤ k ≤ 28`. -/
def H4 : Prop :=
  ∀ m n k : ℕ, 17 ≤ k → k ≤ 28 → n + k ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2.H1
  try dsimp only
  intro m n k hk5 hk28 hm hsmooth
  rcases split_wall1b_k hk5 hk28 with rfl | rfl | ⟨hk7, hk16⟩ | ⟨hk17, hk28'⟩
  · exact h1 m n hm hsmooth
  · exact h2 m n hm hsmooth
  · exact h3 m n k hk7 hk16 hm hsmooth
  · exact h4 m n k hk17 hk28' hm hsmooth

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R2_H1_R1
