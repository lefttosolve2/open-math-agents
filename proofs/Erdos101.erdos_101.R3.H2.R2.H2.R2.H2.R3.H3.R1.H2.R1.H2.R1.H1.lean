import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @MBimrose (submitter)

/-!
Erdős 101, step `R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H2.R1.H1`: peeling low-degree points leaves a
nonempty four-line core.

The root problem statement is from the Formal Conjectures project, and the immediate
reduction is due to @cesaregardito (#105631). The proof below is an original formalization
written for this submission; it does not reproduce any other author's proof.

If a finite point set `U` carries strictly more than `d * |U|` lines through exactly four of its
points, then some nonempty `V ⊆ U` has the property that every `p ∈ V` lies on at least `d` lines
through exactly four points of `V`.

Proof: induction on `|U|`. If every point is already incident to `d` such lines, take `V = U`
(nonempty, since a set carrying a four-point line is nonempty). Otherwise pick a point `p` with
fewer than `d` four-point lines and delete it. Deleting `p` destroys only four-point lines through
`p` (a line keeps its other four points), so at most `d - 1` lines are lost, while the budget drops
by exactly `d`; the counting hypothesis therefore survives on `U \ {p}`, and the induction
hypothesis supplies the core inside it.
-/

namespace OMA.Erdos101Core

open EuclideanGeometry Finset
open scoped Classical EuclideanGeometry

/-- Four-point lines of a finite point set form a finite set. -/
lemma finite_lines (U : Finset ℝ²) (k : ℕ) :
    (linesWithPointsFor k (U : Set ℝ²)).Finite := by
  classical
  refine Set.Finite.subset (Set.Finite.image (fun q : ℝ² × ℝ² => affineSpan ℝ {q.1, q.2})
    (U ×ˢ U).finite_toSet) ?_
  rintro L ⟨⟨a, ha, b, hb, _hab, rfl⟩, -⟩
  exact ⟨(a, b), by simp [ha, hb], rfl⟩

/-- No four distinct points sit in the empty set, so there are no four-point lines at all. -/
lemma lines_empty : linesWithPointsFor 4 (∅ : Set ℝ²) = ∅ := by
  ext L
  simp [linesWithPointsFor]

/-- Deleting a point destroys at most the four-point lines through that point. -/
lemma ncard_lines_erase_le {U : Finset ℝ²} {p : ℝ²} (_hp : p ∈ U) :
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²)).ncard +
        ({L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).ncard := by
  classical
  set U' : Finset ℝ² := U.erase p with hU'
  have hcoe : (U' : Set ℝ²) = (U : Set ℝ²) \ {p} := by
    rw [hU', Finset.coe_erase]
  -- A four-point line of `U` is either still a four-point line of `U.erase p`, or it ran through `p`.
  have hsub : linesWithPointsFor 4 (U : Set ℝ²) ⊆
      linesWithPointsFor 4 (U' : Set ℝ²) ∪ {L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Set.mem_union_right _ ⟨hL, hpL⟩
    · refine Set.mem_union_left _ ?_
      obtain ⟨⟨a, haU, b, hbU, hab, hLab⟩, hcard⟩ := hL
      have haL : a ∈ L := hLab ▸ subset_affineSpan ℝ {a, b} (by simp)
      have hbL : b ∈ L := hLab ▸ subset_affineSpan ℝ {a, b} (by simp)
      have ha' : a ∈ U' := by
        rw [hU']
        exact Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ haL), Finset.mem_coe.mp haU⟩
      have hb' : b ∈ U' := by
        rw [hU']
        exact Finset.mem_erase.mpr ⟨fun h => hpL (h ▸ hbL), Finset.mem_coe.mp hbU⟩
      have hset : ((L : Set ℝ²) ∩ ((U : Set ℝ²) \ {p})) =
          ((L : Set ℝ²) ∩ (U : Set ℝ²)) \ {p} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have hcard' : (((L : Set ℝ²) ∩ (U' : Set ℝ²))).ncard = 4 := by
        rw [hcoe, hset, Set.sdiff_singleton_eq_self (fun h => hpL h.1), hcard]
      exact ⟨⟨a, ha', b, hb', hab, hLab⟩, hcard'⟩
  have hfin : (linesWithPointsFor 4 (U' : Set ℝ²) ∪
      {L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).Finite :=
    (finite_lines U' 4).union (Set.Finite.subset (finite_lines U 4)
      (fun L hL => hL.1))
  calc (linesWithPointsFor 4 (U : Set ℝ²)).ncard
      ≤ (linesWithPointsFor 4 (U' : Set ℝ²) ∪
          {L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ _ + _ := Set.ncard_union_le _ _

/-- **Peeling lemma.** A finite point set with more than `d * |U|` four-point lines contains a
nonempty subset on which every point lies on at least `d` four-point lines. -/
lemma core (U : Finset ℝ²) (d : ℕ)
    (h : d * U.card < (linesWithPointsFor 4 (U : Set ℝ²)).ncard) :
    ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
      d ≤ ({L | L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∈ L}).ncard := by
  classical
  have main : ∀ n : ℕ, ∀ U : Finset ℝ², U.card = n → ∀ d : ℕ,
      d * U.card < (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
      ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
        d ≤ ({L | L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ p ∈ L}).ncard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro U hU d hhyp
      by_cases hdeg : ∀ p ∈ U,
          d ≤ ({L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).ncard
      · refine ⟨U, subset_rfl, ?_, hdeg⟩
        rcases Finset.eq_empty_or_nonempty U with rfl | hne
        · rw [Finset.coe_empty, lines_empty] at hhyp
          simp at hhyp
        · exact hne
      · push Not at hdeg
        obtain ⟨p, hpU, hpdeg⟩ := hdeg
        set U' : Finset ℝ² := U.erase p with hU'
        have hstep : U'.card + 1 = U.card := by
          rw [hU']; exact Finset.card_erase_add_one hpU
        have hcard' : U'.card = n - 1 := by
          rw [hU', Finset.card_erase_of_mem hpU, hU]
        -- at most `d - 1` four-point lines are lost while `d` is removed from the budget
        have hnc := ncard_lines_erase_le hpU
        have h1 : d * U.card + 1 ≤
            (linesWithPointsFor 4 (U' : Set ℝ²)).ncard +
              ({L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).ncard :=
          hhyp.trans_le hnc
        have h2 : ({L | L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ p ∈ L}).ncard + 1 ≤ d :=
          Nat.succ_le_of_lt hpdeg
        have h3 : d * U'.card + d = d * U.card := by
          calc d * U'.card + d = d * (U'.card + 1) := by ring
            _ = d * U.card := by rw [hstep]
        have hhyp' : d * U'.card < (linesWithPointsFor 4 (U' : Set ℝ²)).ncard := by omega
        have hlt : U'.card < n := by omega
        obtain ⟨V, hVU', hVne, hVdeg⟩ := ih U'.card hlt U' rfl d hhyp'
        exact ⟨V, hVU'.trans (by rw [hU']; exact Finset.erase_subset p U), hVne, hVdeg⟩
  exact main U.card U rfl d h

end OMA.Erdos101Core

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.Erdos101Core.core
