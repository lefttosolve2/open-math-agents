import OMAReductions.R_arxiv_2506_01739_R1
import Mathlib

/-!
Reduction of `arxiv-2506.01739.R1.H2` (the upper-bound half of the Brown–Erdős–Sós `(10, 8)`
problem for `3`-uniform hypergraphs) by proving the sharp codegree bound `≤ 7`, unconditionally
discharging every constant `c ≥ 7 / 6` via double counting, and splitting the remaining interval
`(3 / 16, 7 / 6)` into `[1 / 4, 7 / 6)` (`H1`) and `(3 / 16, 1 / 4)` (`H2`).

We prove unconditionally:
1. In any `3`-uniform hypergraph satisfying `AvoidsEightInTen`, every pair of distinct vertices
   `u ≠ v` lies in at most `7` edges (otherwise `8` such edges span at most `2 + 8 = 10` vertices).
2. Double-counting ordered pairs `(u, v)` (`u ≠ v`) contained in edges gives
   `6 * edges.card ≤ 7 * n ^ 2`, immediately discharging all `7 / 6 ≤ c` with `N = 0`.
-/

namespace OMA.R_arxiv_2506_01739_R1_H2_R1

open OMA.S_arxiv_2506_01739

private lemma codegree_le_seven {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) (hav : AvoidsEightInTen edges)
    (u v : Fin n) (huv : u ≠ v) :
    (edges.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 7 := by
  by_contra hlt
  have h8 : 8 ≤ (edges.filter (fun e => u ∈ e ∧ v ∈ e)).card := by omega
  obtain ⟨chosen, hsub, hcard⟩ := Finset.exists_subset_card_eq h8
  have hsub_edges : chosen ⊆ edges := hsub.trans (Finset.filter_subset _ _)
  have hspan_sub : chosen.biUnion (fun e => e) ⊆
      ({u, v} : Finset (Fin n)) ∪ chosen.biUnion (fun e => (e.erase u).erase v) := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨e, he, hwe⟩ := hw
    rw [Finset.mem_union]
    by_cases hwu : w = u
    · left; subst hwu; simp
    · by_cases hwv : w = v
      · left; subst hwv; simp
      · right
        rw [Finset.mem_biUnion]
        refine ⟨e, he, Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, hwe⟩⟩⟩
  have hrem_card : ∀ e ∈ chosen, ((e.erase u).erase v).card = 1 := by
    intro e he
    have hef := Finset.mem_filter.mp (hsub he)
    have he3 : e.card = 3 := h3 e hef.1
    have hu : u ∈ e := hef.2.1
    have hv : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hef.2.2⟩
    have h1 := Finset.card_erase_add_one hu
    have h2 := Finset.card_erase_add_one hv
    omega
  have hle : (chosen.biUnion (fun e => e)).card ≤ 10 := by
    calc
      (chosen.biUnion (fun e => e)).card
          ≤ (({u, v} : Finset (Fin n)) ∪ chosen.biUnion (fun e => (e.erase u).erase v)).card :=
            Finset.card_le_card hspan_sub
      _ ≤ ({u, v} : Finset (Fin n)).card + (chosen.biUnion (fun e => (e.erase u).erase v)).card :=
            Finset.card_union_le _ _
      _ ≤ 2 + ∑ e ∈ chosen, ((e.erase u).erase v).card := by
            have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
            have hbi : (chosen.biUnion (fun e => (e.erase u).erase v)).card ≤
                ∑ e ∈ chosen, ((e.erase u).erase v).card := Finset.card_biUnion_le
            omega
      _ = 2 + ∑ _e ∈ chosen, 1 := by rw [Finset.sum_congr rfl hrem_card]
      _ = 2 + chosen.card := by simp
      _ = 10 := by omega
  have hgt := hav chosen hsub_edges hcard
  omega

private lemma six_mul_card_le_seven_mul_sq {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) (hav : AvoidsEightInTen edges) :
    6 * edges.card ≤ 7 * (n * n) := by
  have hdouble :
      ∑ e ∈ edges, e.offDiag.card =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (edges.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card := by
    calc
      ∑ e ∈ edges, e.offDiag.card
          = ∑ e ∈ edges, ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
              if p.1 ∈ e ∧ p.2 ∈ e then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext p
            simp [Finset.mem_offDiag]
            tauto
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            ∑ e ∈ edges, if p.1 ∈ e ∧ p.2 ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (edges.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_boole, Nat.cast_id]
  have hlhs : ∑ e ∈ edges, e.offDiag.card = 6 * edges.card := by
    have heach : ∀ e ∈ edges, e.offDiag.card = 6 := by
      intro e he
      rw [Finset.offDiag_card, h3 e he]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs :
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (edges.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card ≤
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, 7 := by
    apply Finset.sum_le_sum
    intro p hp
    exact codegree_le_seven edges h3 hav p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  have hoff_le : (Finset.univ : Finset (Fin n)).offDiag.card ≤ n * n := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le _ _
  rw [hlhs] at hdouble
  rw [hdouble]
  calc
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        (edges.filter (fun e => p.1 ∈ e ∧ p.2 ∈ e)).card
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, 7 := hrhs
    _ = (Finset.univ : Finset (Fin n)).offDiag.card * 7 := by simp
    _ ≤ (n * n) * 7 := Nat.mul_le_mul_right 7 hoff_le
    _ = 7 * (n * n) := mul_comm _ _

/-- Intermediate upper-bound range `1 / 4 ≤ c < 7 / 6` with codegree bound `≤ 7`. -/
def H1 : Prop :=
  ∀ c : ℝ, 1 / 4 ≤ c → c < 7 / 6 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) → AvoidsEightInTen edges →
      (∀ u v : Fin n, u ≠ v → (edges.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 7) →
      (edges.card : ℝ) ≤ c * (n : ℝ) ^ 2

/-- Tight upper-bound range `3 / 16 < c < 1 / 4` with codegree bound `≤ 7`. -/
def H2 : Prop :=
  ∀ c : ℝ, 3 / 16 < c → c < 1 / 4 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ edges : Finset (Finset (Fin n)), (∀ e ∈ edges, e.card = 3) → AvoidsEightInTen edges →
      (∀ u v : Fin n, u ≠ v → (edges.filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 7) →
      (edges.card : ℝ) ≤ c * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2506_01739_R1.H2 := by
  intro h1 h2 c hc
  by_cases hc76 : 7 / 6 ≤ c
  · refine ⟨0, fun n _ edges h3 hav => ?_⟩
    have hnat := six_mul_card_le_seven_mul_sq edges h3 hav
    have hreal : (6 : ℝ) * (edges.card : ℝ) ≤ 7 * ((n : ℝ) ^ 2) := by
      have : ((6 * edges.card : ℕ) : ℝ) ≤ ((7 * (n * n) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at this
      linarith [sq (n : ℝ)]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · push Not at hc76
    by_cases hc14 : 1 / 4 ≤ c
    · obtain ⟨N, hN⟩ := h1 c hc14 hc76
      exact ⟨N, fun n hn edges h3 hav =>
        hN n hn edges h3 hav (codegree_le_seven edges h3 hav)⟩
    · push Not at hc14
      obtain ⟨N, hN⟩ := h2 c hc hc14
      exact ⟨N, fun n hn edges h3 hav =>
        hN n hn edges h3 hav (codegree_le_seven edges h3 hav)⟩

end OMA.R_arxiv_2506_01739_R1_H2_R1
