import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2
import Mathlib

/-!
Reduction of `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H2`
(`ω(G) < χ(G)`) by proving the greedy upper bound `χ(G) ≤ Δ(G) + 1`, discharging all graphs
with `Δ(G) ≤ ω(G)` or `Δ(G) ≤ 2`, and splitting the remaining frontier into triangle-free graphs
(`ω(G) = 2`, `H1`) and graphs with triangles (`3 ≤ ω(G)`, `ω(G) + 1 ≤ Δ(G)`, `H2`).

We prove unconditionally for every finite graph `G` with `(G.cliqueNum : ℕ∞) < G.chromaticNumber`:
1. `G.Colorable (G.maxDegree + 1)` by greedy vertex coloring, hence `G.chromaticNumber ≤ Δ + 1`.
2. If `G.maxDegree ≤ G.cliqueNum`, then `2 * χ ≤ 2 * (Δ + 1) ≤ ω + Δ + 2`, discharging all
   `Δ ≤ ω`.
3. `2 ≤ G.cliqueNum` (if `G.maxDegree = 0` then `χ ≤ 1` and `ω < χ` is impossible) and
   `3 ≤ G.maxDegree` (since `ω < Δ` forces `2 < Δ`).
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H2_R1

open SimpleGraph
open scoped Classical

private lemma greedy_colorable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) := by
  have haux : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ c : V → Fin (G.maxDegree + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro n
    induction n with
    | zero =>
      intro S hS
      have hemp : S = ∅ := Finset.card_eq_zero.mp hS
      subst hemp
      exact ⟨fun _ => 0, fun _ hu => absurd hu (Finset.notMem_empty _)⟩
    | succ n ih =>
      intro S hS
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hcard' : (S.erase v).card = n := by
        have := Finset.card_erase_add_one hv; omega
      obtain ⟨c, hc⟩ := ih (S.erase v) hcard'
      let used : Finset (Fin (G.maxDegree + 1)) := (G.neighborFinset v).image c
      have hused : used.card < Fintype.card (Fin (G.maxDegree + 1)) := by
        calc
          used.card ≤ (G.neighborFinset v).card := Finset.card_image_le
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ G.maxDegree := G.degree_le_maxDegree v
          _ < G.maxDegree + 1 := Nat.lt_succ_self _
          _ = Fintype.card (Fin (G.maxDegree + 1)) := (Fintype.card_fin _).symm
      have hex : ∃ col : Fin (G.maxDegree + 1), col ∉ used := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card
          (show (Finset.univ : Finset (Fin (G.maxDegree + 1))) ⊆ used from fun x _ => hall x)
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨col, hcol⟩ := hex
      refine ⟨fun x => if x = v then col else c x, ?_⟩
      intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := (G.ne_of_adj hab).symm
        simp only [ite_true, if_neg hbv]
        intro hEq
        exact hcol (Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, hEq.symm⟩)
      · by_cases hbv : b = v
        · subst hbv
          simp only [if_neg hav, ite_true]
          intro hEq
          exact hcol (Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, hEq⟩)
        · simp only [if_neg hav, if_neg hbv]
          exact hc a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := haux (Finset.univ : Finset V).card Finset.univ rfl
  exact ⟨⟨c, fun {a b} hab => hc a (Finset.mem_univ a) b (Finset.mem_univ b) hab⟩⟩

private lemma cliqueNum_ge_two_of_lt_chromaticNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlt : (G.cliqueNum : ℕ∞) < G.chromaticNumber) :
    2 ≤ G.cliqueNum := by
  have hex_edge : ∃ u v : V, G.Adj u v := by
    by_contra hno
    push Not at hno
    by_cases hne : Nonempty V
    · obtain ⟨v₀⟩ := hne
      have h1 : 1 ≤ G.cliqueNum := by
        have hcl : G.IsNClique 1 ({v₀} : Finset V) := ⟨by simp, by simp⟩
        simpa using hcl.1.card_le_cliqueNum
      have hcol1 : G.Colorable 1 :=
        ⟨⟨fun _ => 0, fun {a b} hab => absurd hab (hno a b)⟩⟩
      have hle1 : G.chromaticNumber ≤ (1 : ℕ∞) := hcol1.chromaticNumber_le
      have h1' : (1 : ℕ∞) ≤ (G.cliqueNum : ℕ∞) := by exact_mod_cast h1
      exact not_lt_of_ge (hle1.trans h1') hlt
    · rw [not_nonempty_iff] at hne
      have hcol0 : G.Colorable 0 := ⟨⟨fun v => isEmptyElim v, fun {a} _ => isEmptyElim a⟩⟩
      have hle0 : G.chromaticNumber ≤ (0 : ℕ∞) := hcol0.chromaticNumber_le
      exact not_lt_of_ge (hle0.trans bot_le) hlt
  obtain ⟨u, v, huv⟩ := hex_edge
  have hcl2 : G.IsNClique 2 ({u, v} : Finset V) := by
    refine ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact huv
    · exact huv.symm
    · exact absurd rfl hxy
  simpa [Finset.card_pair (G.ne_of_adj huv)] using hcl2.1.card_le_cliqueNum

/-- Triangle-free case (`ω(G) = 2`) with `3 ≤ Δ(G)` and `3 ≤ χ(G)`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.cliqueNum = 2 → 3 ≤ G.maxDegree → (3 : ℕ∞) ≤ G.chromaticNumber →
    2 * G.chromaticNumber ≤ (G.maxDegree : ℕ∞) + 4

/-- Graphs containing a triangle (`3 ≤ ω(G)`) with `ω(G) + 1 ≤ Δ(G)` and `ω(G) < χ(G)`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.cliqueNum → G.cliqueNum + 1 ≤ G.maxDegree → (G.cliqueNum : ℕ∞) < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2.H2 := by
  intro h1 h2 V _ _ G _ hlt
  have hgreedy : G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
    (greedy_colorable G).chromaticNumber_le
  by_cases hdw : G.maxDegree ≤ G.cliqueNum
  · have hstep : 2 * ((G.maxDegree + 1 : ℕ) : ℕ∞) ≤ (G.cliqueNum : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by
      norm_cast
      omega
    exact (mul_le_mul_of_nonneg_left hgreedy (by exact bot_le)).trans hstep
  · have hw2 := cliqueNum_ge_two_of_lt_chromaticNumber G hlt
    have hwd : G.cliqueNum + 1 ≤ G.maxDegree := by omega
    rcases eq_or_lt_of_le hw2 with hwEq2 | hw3
    · have h3 : (3 : ℕ∞) ≤ G.chromaticNumber := by
        have hlt2 : (2 : ℕ∞) < G.chromaticNumber := by
          rw [← hwEq2] at hlt; exact hlt
        exact Order.add_one_le_of_lt hlt2
      have hres := h1 G hwEq2.symm (by omega) h3
      rw [← hwEq2]
      calc
        2 * G.chromaticNumber ≤ (G.maxDegree : ℕ∞) + 4 := hres
        _ = (2 : ℕ∞) + (G.maxDegree : ℕ∞) + 2 := by ring
    · exact h2 G hw3 hwd hlt

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H2_R1
