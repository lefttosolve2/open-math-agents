import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1
import Mathlib

/-! Pruning four-point lines to lines of nonanchors with pairwise disjoint witness sets.
Fix one witness set per point: a point of G witnesses itself, any other point of U gets the
four anchors of two distinct secants of G through it. A line of A has exactly four points of U.
Keep the lines none of whose four points lies in B and whose four witness sets are pairwise
disjoint, listed injectively. A discarded line is the span of an ordered pair of two of its
points, either with the first point in B (at most |B| |T| pairs), or with both points outside B
and overlapping witness sets. A fixed anchor a lies in the witness set of a point q of U outside
B only if q lies on a line through a and a second anchor; such a line holds at most four points
of T, two of them in B. So each anchor is in at most 2|B| such witness sets, each point overlaps
at most 8|B| others, and at most 9 |B| |T| lines are discarded. -/

namespace PruneWitness

open EuclideanGeometry Finset
open scoped Classical

/- The next two lemmas are copied from the merged proof
proofs/Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.lean by DPS0340. -/

private lemma line_eq_of_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

/-- A line through two points holds at most four points of a set with no five collinear. -/
private lemma pair_line_card_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  have hgt' := not_le.mp hgt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (by omega : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hTS : (T : Set ℝ²) ⊆ (S : Set ℝ²) := fun x hx =>
    (Finset.mem_filter.mp (hTsub hx)).1
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_finset_of_subset_line fun x hx => (Finset.mem_filter.mp (hTsub hx)).2
  exact hnc (T : Set ℝ²) hTS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact hTcard) hTcol

/-- Off the anchors, a line through two distinct anchors holds at most two points. -/
private lemma off_anchor_card_le_two {U B : Finset ℝ²} (hBU : B ⊆ U)
    (hnc : NonCollinearFor 5 (U : Set ℝ²)) {a y : ℝ²} (ha : a ∈ B) (hy : y ∈ B) (hne : a ≠ y) :
    ((U \ B).filter (fun q => q ∈ line[ℝ, a, y])).card ≤ 2 := by
  set S := U.filter (fun p => p ∈ line[ℝ, a, y]) with hS
  have h4 : S.card ≤ 4 := pair_line_card_le_four hnc a y
  have hpair : ({a, y} : Finset ℝ²) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_filter.mpr ⟨hBU ha, left_mem_affineSpan_pair ℝ _ _⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_filter.mpr ⟨hBU hy, right_mem_affineSpan_pair ℝ _ _⟩
  have hsub : (U \ B).filter (fun q => q ∈ line[ℝ, a, y]) ⊆ S \ {a, y} := by
    intro q hq
    obtain ⟨hqUB, hqL⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqU, hqB⟩ := Finset.mem_sdiff.mp hqUB
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqU, hqL⟩, ?_⟩
    intro hq2
    rcases Finset.mem_insert.mp hq2 with rfl | hq2
    · exact hqB ha
    · rw [Finset.mem_singleton] at hq2
      subst hq2
      exact hqB hy
  have hcard := Finset.card_sdiff_add_card_eq_card hpair
  rw [Finset.card_pair hne] at hcard
  have := Finset.card_le_card hsub
  omega

/-- Witness sets: an anchor witnesses itself, any other point gets the four anchors of two
secants through it. -/
private lemma exists_witness (U B : Finset ℝ²)
    (hsup : ∀ p ∈ U, (p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) :
    ∀ p : ℝ², ∃ w : Finset ℝ², w ⊆ B ∧ w.card ≤ 4 ∧
      (p ∈ U → (p ∈ w ∨ ∃ a ∈ w, ∃ b ∈ w, ∃ c ∈ w, ∃ d ∈ w,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])) ∧
      (p ∈ B → w = {p}) ∧
      (p ∉ B → ∀ x ∈ w, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ, x, y]) := by
  intro p
  by_cases hpB : p ∈ B
  · refine ⟨{p}, Finset.singleton_subset_iff.mpr hpB, by simp, fun _ => Or.inl (by simp),
      fun _ => rfl, fun h => absurd hpB h⟩
  by_cases hpU : p ∈ U
  · rcases hsup p hpU with h | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩
    · exact absurd h hpB
    · refine ⟨{a, b, c, d}, ?_, Finset.card_le_four, ?_, fun h => absurd h hpB, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · intro _
        exact Or.inr ⟨a, by simp, b, by simp, c, by simp, d, by simp, hab, hcd, hne, hpab, hpcd⟩
      · intro _ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨b, hb, hab, hpab⟩
        · exact ⟨a, ha, fun h => hab h.symm, by rw [Set.pair_comm]; exact hpab⟩
        · exact ⟨d, hd, hcd, hpcd⟩
        · exact ⟨c, hc, fun h => hcd h.symm, by rw [Set.pair_comm]; exact hpcd⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, fun h => absurd h hpU, fun h => absurd h hpB,
      fun _ x hx => absurd hx (Finset.notMem_empty x)⟩

/-- A line of A holds exactly four points of U. -/
private lemma four_card {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) : (U.filter (fun z => z ∈ L)).card = 4 := by
  have h := hL.2
  have hcoe : (↑L ∩ (U : Set ℝ²)) = (((U.filter (fun z => z ∈ L)) : Finset ℝ²) : Set ℝ²) := by
    ext z
    simp [and_comm]
  rw [hcoe, Set.ncard_coe_finset] at h
  exact h

/-- Besides any given point, such a line holds another point of U. -/
private lemma exists_other {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (q : ℝ²) :
    ∃ r ∈ U, r ∈ L ∧ q ≠ r := by
  have h4 := four_card hL
  have h3 : 0 < ((U.filter (fun z => z ∈ L)).erase q).card := by
    have := Finset.pred_card_le_card_erase (s := U.filter (fun z => z ∈ L)) (a := q)
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp h3
  obtain ⟨hrq, hrs⟩ := Finset.mem_erase.mp hr
  obtain ⟨hrU, hrL⟩ := Finset.mem_filter.mp hrs
  exact ⟨r, hrU, hrL, fun h => hrq h.symm⟩

/-- An injective listing of the four points of U on each line of A. -/
private lemma exists_points {U : Finset ℝ²} (L : AffineSubspace ℝ ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∃ f : Fin 4 → ℝ², L ∈ A → Function.Injective f ∧ ∀ i, f i ∈ U ∧ f i ∈ L := by
  by_cases hLA : L ∈ A
  · have hs := four_card (hA L hLA)
    let e := (U.filter (fun z => z ∈ L)).equivFinOfCardEq hs
    refine ⟨fun i => (e.symm i).1, fun _ => ⟨?_, ?_⟩⟩
    · intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    · intro i
      exact Finset.mem_filter.mp (e.symm i).2
  · exact ⟨fun _ => 0, fun h => absurd h hLA⟩

theorem prune : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1.H1]
  intro T B G U hnc hGB hBT hUT hsup A hA
  choose w hwG hw4 hwS hwself hwoff using exists_witness U G hsup
  -- each anchor lies in the witness sets of at most 2|B| points of U \ B
  have hanchor : ∀ a ∈ G, ((U \ B).filter (fun q => a ∈ w q)).card ≤ 2 * B.card := by
    intro a ha
    have haB : a ∈ B := hGB ha
    have hsub : (U \ B).filter (fun q => a ∈ w q) ⊆
        (G.erase a).biUnion (fun y => (T \ B).filter (fun q => q ∈ line[ℝ, a, y])) := by
      intro q hq
      obtain ⟨hqUB, haq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqU, hqB⟩ := Finset.mem_sdiff.mp hqUB
      have hqG : q ∉ G := fun h => hqB (hGB h)
      obtain ⟨y, hyG, hay, hqline⟩ := hwoff q hqG a haq
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨fun h => hay h.symm, hyG⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hUT hqU, hqB⟩, hqline⟩
    calc ((U \ B).filter (fun q => a ∈ w q)).card
        ≤ ((G.erase a).biUnion (fun y => (T \ B).filter (fun q => q ∈ line[ℝ, a, y]))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ G.erase a, ((T \ B).filter (fun q => q ∈ line[ℝ, a, y])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y ∈ G.erase a, 2 := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨hya, hyG⟩ := Finset.mem_erase.mp hy
          exact off_anchor_card_le_two hBT hnc haB (hGB hyG) (fun h => hya h.symm)
      _ ≤ 2 * B.card := by
          rw [Finset.sum_const, smul_eq_mul]
          have h1 := Finset.card_erase_le (s := G) (a := a)
          have h2 := Finset.card_le_card hGB
          omega
  -- a point of U \ B overlaps the witness sets of at most 8|B| points of U \ B
  have hpoint : ∀ p ∈ U \ B, ((U \ B).filter (fun q => ¬ Disjoint (w p) (w q))).card ≤
      4 * (2 * B.card) := by
    intro p hp
    have hsub : (U \ B).filter (fun q => ¬ Disjoint (w p) (w q)) ⊆
        (w p).biUnion (fun a => (U \ B).filter (fun q => a ∈ w q)) := by
      intro q hq
      obtain ⟨hqU, hdis⟩ := Finset.mem_filter.mp hq
      obtain ⟨a, hap, haq⟩ := Finset.not_disjoint_iff.mp hdis
      exact Finset.mem_biUnion.mpr ⟨a, hap, Finset.mem_filter.mpr ⟨hqU, haq⟩⟩
    calc ((U \ B).filter (fun q => ¬ Disjoint (w p) (w q))).card
        ≤ ((w p).biUnion (fun a => (U \ B).filter (fun q => a ∈ w q))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ w p, ((U \ B).filter (fun q => a ∈ w q)).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ w p, (2 * B.card) := by
          apply Finset.sum_le_sum
          intro a ha
          exact hanchor a (hwG p ha)
      _ = (w p).card * (2 * B.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * (2 * B.card) := Nat.mul_le_mul_right _ (hw4 p)
  -- ordered pairs that span a discarded line
  set P := (U ×ˢ U).filter (fun pq => pq.1 ≠ pq.2 ∧
    (pq.1 ∈ B ∨ (pq.1 ∉ B ∧ pq.2 ∉ B ∧ ¬ Disjoint (w pq.1) (w pq.2)))) with hP
  have hPcard : P.card ≤ 9 * B.card * T.card := by
    have hsub : P ⊆ ((U.filter (fun z => z ∈ B)) ×ˢ U) ∪ (U \ B).biUnion (fun p =>
        ((U \ B).filter (fun q => ¬ Disjoint (w p) (w q))).image (fun q => (p, q))) := by
      intro pq hpq
      obtain ⟨hmem, _, hcase⟩ := Finset.mem_filter.mp hpq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      rcases hcase with hB | ⟨h1B, h2B, hdis⟩
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hB⟩, h2⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨pq.1, Finset.mem_sdiff.mpr ⟨h1, h1B⟩, Finset.mem_image.mpr ⟨pq.2, ?_, rfl⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h2, h2B⟩, hdis⟩
    have hA1 : ((U.filter (fun z => z ∈ B)) ×ˢ U).card ≤ B.card * T.card := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2))
        (Finset.card_le_card hUT)
    have hA2 : ((U \ B).biUnion (fun p =>
        ((U \ B).filter (fun q => ¬ Disjoint (w p) (w q))).image (fun q => (p, q)))).card ≤
        T.card * (4 * (2 * B.card)) := by
      calc _ ≤ ∑ p ∈ U \ B, (((U \ B).filter (fun q => ¬ Disjoint (w p) (w q))).image
              (fun q => (p, q))).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ U \ B, (4 * (2 * B.card)) := by
            apply Finset.sum_le_sum
            intro p hp
            exact Finset.card_image_le.trans (hpoint p hp)
        _ = (U \ B).card * (4 * (2 * B.card)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ T.card * (4 * (2 * B.card)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.sdiff_subset.trans hUT))
    calc P.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ B.card * T.card + T.card * (4 * (2 * B.card)) := Nat.add_le_add hA1 hA2
      _ = 9 * B.card * T.card := by ring
  -- kept lines: no point of U on them is an anchor, and their witness sets are disjoint
  set J := A.filter (fun L => ∀ q ∈ U, q ∈ L → q ∉ B ∧
    ∀ r ∈ U, r ∈ L → q ≠ r → Disjoint (w q) (w r)) with hJ
  have hbad : A.filter (fun L => ¬ (∀ q ∈ U, q ∈ L → q ∉ B ∧
      ∀ r ∈ U, r ∈ L → q ≠ r → Disjoint (w q) (w r))) ⊆
      P.image (fun pq => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨hLA, hnot⟩ := Finset.mem_filter.mp hL
    have hL4 := hA L hLA
    by_contra hnotin
    apply hnot
    intro q hqU hqL
    have hqB : q ∉ B := by
      intro hqB
      obtain ⟨r, hrU, hrL, hqr⟩ := exists_other hL4 q
      apply hnotin
      refine Finset.mem_image.mpr ⟨(q, r), ?_, line_eq_of_four_line hL4 hqL hrL hqr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqU, hrU⟩, hqr, Or.inl hqB⟩
    refine ⟨hqB, ?_⟩
    intro r hrU hrL hqr
    by_contra hdis
    apply hnotin
    by_cases hrB : r ∈ B
    · refine Finset.mem_image.mpr
        ⟨(r, q), ?_, line_eq_of_four_line hL4 hrL hqL (fun h => hqr h.symm)⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hrU, hqU⟩, fun h => hqr h.symm, Or.inl hrB⟩
    · refine Finset.mem_image.mpr ⟨(q, r), ?_, line_eq_of_four_line hL4 hqL hrL hqr⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hqU, hrU⟩, hqr, Or.inr ⟨hqB, hrB, hdis⟩⟩
  choose p hp using fun L => exists_points (U := U) L A hA
  refine ⟨J, Finset.filter_subset _ _, ?_, p, fun L i => w (p L i), ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := A)
      (fun L => ∀ q ∈ U, q ∈ L → q ∉ B ∧ ∀ r ∈ U, r ∈ L → q ≠ r → Disjoint (w q) (w r))
    have h1 := Finset.card_le_card hbad
    have h2 := Finset.card_image_le (s := P) (f := fun pq => line[ℝ, pq.1, pq.2])
    have h3 : 9 * B.card * T.card ≤ 17 * B.card * T.card :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← hJ] at hsplit
    omega
  · intro L hLJ
    obtain ⟨hLA, hgood⟩ := Finset.mem_filter.mp hLJ
    obtain ⟨hinj, hpts⟩ := hp L hLA
    have hne : p L 0 ≠ p L 1 := fun h => absurd (hinj h) (by decide)
    refine ⟨hinj, (line_eq_of_four_line (hA L hLA) (hpts 0).2 (hpts 1).2 hne).symm, ?_, ?_⟩
    · intro i j hij
      exact (hgood _ (hpts i).1 (hpts i).2).2 _ (hpts j).1 (hpts j).2 (fun h => hij (hinj h))
    · intro i
      exact ⟨hwG _, hw4 _, (hpts i).1, (hgood _ (hpts i).1 (hpts i).2).1, (hpts i).2,
        hwS _ (hpts i).1⟩

end PruneWitness

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1.H1 := PruneWitness.prune
