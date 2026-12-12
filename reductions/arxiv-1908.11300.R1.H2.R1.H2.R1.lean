import OMAReductions.R_arxiv_1908_11300_R1_H2_R1

/-!
# A 4-circuit with at least three odd circuits: split off three and four odd circuits

Credit: @mht77

The conjecture is due to Hertz and Picouleau (2019, arXiv:1908.11300). For the 4-circuit with odd
circuits they prove `C_4 + C_{2k+1}` (Lemma 5) and `C_4 + n C_3` (Lemma 8). The 4-circuit with
two odd circuits is our step arxiv-1908.11300.R1.H2.R1.H1. To our knowledge the 4-circuit with
three or four odd circuits of arbitrary lengths is not in the literature (no prior proof found).

* `H1`: `C_4` together with three or four odd circuits, each of length at least 3, has a graceful
  difference labeling. `C_4` and the two largest odd circuits get a labeling with no difference
  `1` or `-1`; the one or two remaining circuits are added around it, each using one of `±1`.
* `H2`: the remainder, the 4-circuit together with at least five odd circuits.
-/

namespace OMA.R_arxiv_1908_11300_R1_H2_R1_H2_R1

open OMA.S_arxiv_1908_11300

/-- The 4-circuit together with three or four odd circuits of length at least 3 has a gdl. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → ks.length ≤ 4 → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    HasGDL (4 :: ks)

/-- The 4-circuit together with at least five odd circuits of length at least 3 has a gdl. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 5 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → HasGDL (4 :: ks)

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H2_R1.H2 := by
  intro h1 h2 ks hlen hodd
  rcases Nat.lt_or_ge ks.length 5 with h | h
  · exact h1 ks hlen (by omega) hodd
  · exact h2 ks h hodd

end OMA.R_arxiv_1908_11300_R1_H2_R1_H2_R1
