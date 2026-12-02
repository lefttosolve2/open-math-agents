import OMAReductions.R_Erdos101_erdos_101_R30
import Mathlib

/-!
# Erdos Problem 101 — R30.H1 proved

Proves `H1` of the reduction `R30` (`H1 -> H2 -> statement`, `reductions/Erdos101.erdos_101.R30.lean`):
for every finite set `S` and every family `B` of lines carrying exactly four points of `S`, there are

* `Cross`, the ordered pairs of distinct `B`-lines meeting at a unique point off `S`;
* `g`, that unique intersection point;
* `Ghost`, the image of `g` on `Cross`,

such that the per-line bound `12*|B| + 64 <= 19*|S| + 12*|{L2 in B : (L1,L2) in Cross}|` holds for
every `L1` in `B` (tight at `|S| = 4`, `|B| = 1`), every ghost point lies on at least two lines,
and the Solymosi–Tardos multiplicity identity `sum_{z in Ghost} deg(z)*(deg(z)-1) = |Cross|` holds.

Content: the intersection dichotomy of two distinct four-point lines; the two packing bounds
(lines point-disjoint from a fixed line, and lines meeting it at a point of `S`); the partition of
`B.erase L1` into the three families, which turns the packing bounds into the row inequality; the
ghost fibers, whose cardinality is `deg*(deg-1)`, and their disjoint union over `Ghost`.
-/

-- Intersection dichotomy of two distinct four-point lines, and the two packing bounds.

namespace OMASub3b

open EuclideanGeometry
open scoped Classical BigOperators
open Finset Submodule AffineSubspace

open OMA.R_Erdos101_erdos_101_R30

abbrev A := AffineSubspace ℝ ℝ²

theorem finrank_plane : Module.finrank ℝ (ℝ²) = 2 := finrank_euclideanSpace_fin

theorem line_witness {S : Finset ℝ²} {L : A} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ p q : ℝ², p ∈ (S : Set ℝ²) ∧ q ∈ (S : Set ℝ²) ∧ p ≠ q ∧ L = line[ℝ, p, q] := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩ := hL
  exact ⟨p, q, hp, hq, hpq, rfl⟩

theorem dir_rank {S : Finset ℝ²} {L : A} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    Module.finrank ℝ ↥L.direction = 1 := by
  obtain ⟨p, q, _, _, hpq, rfl⟩ := line_witness hL
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  exact fun h => hpq (vsub_eq_zero_iff_eq.mp h)

theorem nonempty_of_mem {S : Finset ℝ²} {L : A}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : Set.Nonempty (L : Set ℝ²) := by
  obtain ⟨p, q, _, _, _, rfl⟩ := line_witness hL
  exact ⟨p, left_mem_affineSpan_pair ℝ p q⟩

/-- Complementary directions, from unequal directions (no common point needed). -/
theorem dir_compl {L₁ L₂ : A}
    (h1 : Module.finrank ℝ ↥L₁.direction = 1)
    (h2 : Module.finrank ℝ ↥L₂.direction = 1) (hdne : L₁.direction ≠ L₂.direction) :
    IsCompl L₁.direction L₂.direction := by
  have hfin_inf_le : Module.finrank ℝ ↥(L₁.direction ⊓ L₂.direction) ≤ 1 :=
    (finrank_mono inf_le_left : Module.finrank ℝ ↥(L₁.direction ⊓ L₂.direction) ≤
      Module.finrank ℝ ↥L₁.direction).trans h1.le
  have hinf_zero : Module.finrank ℝ ↥(L₁.direction ⊓ L₂.direction) = 0 := by
    rcases lt_trichotomy (Module.finrank ℝ ↥(L₁.direction ⊓ L₂.direction)) 1 with
      hlt | heq | hgt
    · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
    · exfalso
      have e1 : L₁.direction ⊓ L₂.direction = L₁.direction :=
        eq_of_le_of_finrank_eq inf_le_left (heq.trans h1.symm)
      have e2 : L₁.direction ⊓ L₂.direction = L₂.direction :=
        eq_of_le_of_finrank_eq inf_le_right (heq.trans h2.symm)
      exact hdne (e1.symm.trans e2)
    · omega
  have hdisj : Disjoint L₁.direction L₂.direction := by
    rw [disjoint_iff_inf_le, le_bot_iff, ← finrank_eq_zero (S := L₁.direction ⊓ L₂.direction)]
    exact hinf_zero
  refine (isCompl_iff_disjoint L₁.direction L₂.direction ?_).mpr hdisj
  rw [finrank_plane, h1, h2]

theorem coe_inf_eq (L₁ L₂ : A) : ((L₁ ⊓ L₂ : A) : Set ℝ²) = (L₁ : Set ℝ²) ∩ L₂ := rfl

/-- Two distinct `B`-lines share at most one point. -/
theorem at_most_one {S : Finset ℝ²} {L₁ L₂ : A}
    (h1 : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hne : L₁ ≠ L₂) :
    ∀ x y : ℝ², x ∈ ((L₁ ⊓ L₂ : A) : Set ℝ²) → y ∈ ((L₁ ⊓ L₂ : A) : Set ℝ²) → x = y := by
  obtain ⟨a, b, ha, hb, hab, he1⟩ := line_witness h1
  obtain ⟨c, d, hc, hd, hcd, he2⟩ := line_witness h2
  intro x y hx hy
  rw [coe_inf_eq] at hx hy
  rw [he1] at hx hy
  rw [he2] at hx hy
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have e1 : line[ℝ, x, y] = line[ℝ, a, b] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hxy
    have e2 : line[ℝ, x, y] = line[ℝ, c, d] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 hxy
    exact hne (he1.trans (e1.symm.trans (e2.trans he2.symm)))

/-- Point-disjoint `B`-lines have equal directions. -/
theorem dir_eq_of_disjoint {S : Finset ℝ²} {L₁ L₂ : A}
    (h1 : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hempty : ((L₁ ⊓ L₂ : A) : Set ℝ²) = ∅) : L₁.direction = L₂.direction := by
  rcases eq_or_ne L₁.direction L₂.direction with heq | hdne
  · exact heq
  · exfalso
    have hc := dir_compl (dir_rank h1) (dir_rank h2) hdne
    obtain ⟨w, hw⟩ := inter_nonempty_of_nonempty_of_sup_direction_eq_top
      (nonempty_of_mem h1) (nonempty_of_mem h2) hc.sup_eq_top
    rw [coe_inf_eq, Set.eq_empty_iff_forall_notMem] at hempty
    exact hempty w hw

/-- Dichotomy for two distinct `B`-lines: disjoint, or a single meeting point. -/
theorem inf_cases {S : Finset ℝ²} {L₁ L₂ : A}
    (h1 : L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hne : L₁ ≠ L₂) :
    ((L₁ ⊓ L₂ : A) : Set ℝ²) = ∅ ∨ ∃ p : ℝ², ((L₁ ⊓ L₂ : A) : Set ℝ²) = {p} := by
  by_cases hempty : ((L₁ ⊓ L₂ : A) : Set ℝ²) = ∅
  · exact Or.inl hempty
  · refine Or.inr ?_
    by_cases hdne : L₁.direction = L₂.direction
    · exfalso
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      exact hne (ext_of_direction_eq hdne ⟨w, hw.1, hw.2⟩)
    · rw [coe_inf_eq]
      exact inter_eq_singleton_of_nonempty_of_isCompl (nonempty_of_mem h1) (nonempty_of_mem h2)
        (dir_compl (dir_rank h1) (dir_rank h2) hdne)

/-- Helper: a `Finset` whose carrier set is a singleton has cardinality `1`. -/
private theorem card_one_of_coe_singleton {α : Type _} {s : Finset α} {p : α}
    (h : (s : Set α) = {p}) : s.card = 1 := by
  rw [← Set.ncard_coe_finset, h]
  exact Set.ncard_singleton p

/-- Packing lemma (quads): `I ⊆ B` whose `S`-point sets are pairwise disjoint: `4 * I.card ≤ S.card`. -/
theorem pack4 {S : Finset ℝ²} {B : Finset A} (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {I : Finset A} (hI : I ⊆ B)
    (hdisj : (I : Set A).PairwiseDisjoint (fun L => S.filter (fun p => p ∈ L))) :
    4 * I.card ≤ S.card := by
  classical
  have hcard4 : ∀ L ∈ I, (S.filter (fun p => p ∈ L)).card = 4 := fun L hL =>
    four_points (hB L (hI hL))
  have hsub : I.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  calc
    4 * I.card = ∑ L ∈ I, (S.filter (fun p => p ∈ L)).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (I.biUnion (fun L => S.filter (fun p => p ∈ L))).card := (card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Packing bound A: lines of `B` point-disjoint from `L₁` (hence mutually parallel) pack disjoint
`4`-tuples of `S`: `4 * Par.card ≤ S.card - 4`. -/
theorem pack_par {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {L₁ : A} (hL₁ : L₁ ∈ B)
    {Par : Finset A} (hPar : Par ⊆ B.erase L₁)
    (hdis : ∀ L ∈ Par, ((L ⊓ L₁ : A) : Set ℝ²) = ∅) :
    4 * Par.card ≤ S.card - 4 := by
  classical
  have hmem : ∀ L ∈ Par, L ∈ B := fun L hL => (Finset.mem_erase.mp (hPar hL)).2
  have hne : ∀ L ∈ Par, L ≠ L₁ := fun L hL => (Finset.mem_erase.mp (hPar hL)).1
  have hnotmem : L₁ ∉ Par := fun hL => hne L₁ hL rfl
  have hpdpair : ((insert L₁ Par : Finset A) : Set A).PairwiseDisjoint (fun L => S.filter (fun p => p ∈ L)) := by
    · intro La hLa Lb hLb hab
      show Disjoint (S.filter (fun p => p ∈ La)) (S.filter (fun p => p ∈ Lb))
      rw [Finset.disjoint_left]
      intro p hpa hpb
      obtain ⟨_, hpLa⟩ := Finset.mem_filter.mp hpa
      obtain ⟨_, hpLb⟩ := Finset.mem_filter.mp hpb
      obtain hLa' : (La = L₁ ∨ La ∈ Par) := Finset.mem_insert.mp hLa
      obtain hLb' : (Lb = L₁ ∨ Lb ∈ Par) := Finset.mem_insert.mp hLb
      rcases hLa' with hLa1 | hPa
      · rcases hLb' with hLb1 | hPb
        · exact absurd (hLa1.trans hLb1.symm) hab
        · have hmeet : p ∈ ((La ⊓ Lb : A) : Set ℝ²) := by
            rw [coe_inf_eq, Set.mem_inter_iff]
            exact ⟨hpLa, hpLb⟩
          rw [inf_comm, hLa1, hdis Lb hPb] at hmeet
          exact hmeet
      · rcases hLb' with hLb1 | hPb
        · have hmeet : p ∈ ((La ⊓ Lb : A) : Set ℝ²) := by
            rw [coe_inf_eq, Set.mem_inter_iff]
            exact ⟨hpLa, hpLb⟩
          rw [hLb1, hdis La hPa] at hmeet
          exact hmeet
        · have hd : La.direction = Lb.direction :=
            (dir_eq_of_disjoint (hB La (hmem La hPa)) (hB L₁ hL₁) (hdis La hPa)).trans
              (dir_eq_of_disjoint (hB Lb (hmem Lb hPb)) (hB L₁ hL₁) (hdis Lb hPb)).symm
          refine hab (ext_of_direction_eq hd ⟨p, hpLa, hpLb⟩)
  have hsubset : insert L₁ Par ⊆ B := Finset.insert_subset hL₁ (hPar.trans (Finset.erase_subset L₁ B))
  have hcard : 4 * (insert L₁ Par).card ≤ S.card := pack4 hB hsubset hpdpair
  have hci : (insert L₁ Par).card = Par.card + 1 := card_insert_of_notMem hnotmem
  have h4 : 4 * Par.card + 4 ≤ S.card := by
    have hstep : 4 * (insert L₁ Par).card = 4 * Par.card + 4 := by
      rw [hci]; ring
    omega
  omega

/-- Packing bound B: lines of `B` meeting `L₁` at a point of `S` pack distinct pairs of
`(S ∩ L₁) × (S \ L₁)`: `3 * OnS.card ≤ 4 * (S.card - 4)`. -/
theorem pack_onS {S : Finset ℝ²} {B : Finset A} {L₁ : A} (hL₁ : L₁ ∈ B)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {OnS : Finset A}
    (hOnS : OnS ⊆ B.erase L₁)
    (hmeet : ∀ L ∈ OnS, ∃ p ∈ (S.filter (fun x => x ∈ L₁) : Set ℝ²),
      ((L₁ ⊓ L : A) : Set ℝ²) = {p}) :
    3 * OnS.card ≤ 4 * (S.card - 4) := by
  classical
  have hmem : ∀ L ∈ OnS, L ∈ B := fun L hL => (Finset.mem_erase.mp (hOnS hL)).2
  have hneL : ∀ L ∈ OnS, L ≠ L₁ := fun L hL => (Finset.mem_erase.mp (hOnS hL)).1
  set P₁ : Finset ℝ² := S.filter (fun x => x ∈ L₁) with hP₁def
  have hP₁ : P₁.card = 4 := four_points (hB L₁ hL₁)
  have hPs : (S.filter (fun x => x ∉ (L₁ : Set ℝ²))).card = S.card - 4 := by
    have hdiff : S.filter (fun x => x ∉ (L₁ : Set ℝ²)) = S \ P₁ := by
      rw [hP₁def]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hPS : P₁ ⊆ S :=
      Finset.filter_subset (p := fun x => x ∈ (L₁ : Set ℝ²)) (s := S)
    rw [hdiff, card_sdiff_of_subset hPS]
    rw [hP₁]
  -- membership destructors for the two factors used below
  have hxP : ∀ (L : A) (x : ℝ²), x ∈ P₁.filter (fun y => y ∈ L) →
      x ∈ (S : Set ℝ²) ∧ x ∈ (L₁ : Set ℝ²) ∧ x ∈ (L : Set ℝ²) := by
    intro L x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp (show x ∈ S.filter (fun y => y ∈ L₁) from h1)
    exact ⟨h3, h4, h2⟩
  have hyA : ∀ (L : A) (y : ℝ²),
      y ∈ (S.filter (fun z => z ∈ L)).filter (fun z => z ∉ (L₁ : Set ℝ²)) →
        y ∈ (S : Set ℝ²) ∧ y ∈ (L : Set ℝ²) ∧ y ∉ (L₁ : Set ℝ²) := by
    intro L y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hcard3 : ∀ L ∈ OnS, (P₁.filter (fun x => x ∈ L)).card *
      ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card = 3 := by
    intro L hL
    obtain ⟨p, hp, hsing⟩ := hmeet L hL
    have hpS : p ∈ (S : Set ℝ²) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    have hpL1 : p ∈ (L₁ : Set ℝ²) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hpL : p ∈ (L : Set ℝ²) := by
      have hinf : p ∈ ((L₁ ⊓ L : A) : Set ℝ²) := by
        rw [hsing]
        exact Set.mem_singleton_iff.mpr rfl
      exact hinf.2
    have hB1f : P₁.filter (fun x => x ∈ L) = ({p} : Finset ℝ²) := by
      rw [hP₁def]
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨hFS, hL2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hS, hL1'⟩ := Finset.mem_filter.mp hFS
        have hxinf : x ∈ ((L₁ ⊓ L : A) : Set ℝ²) := by
          rw [coe_inf_eq, Set.mem_inter_iff]
          exact ⟨hL1', hL2⟩
        rw [hsing, Set.mem_singleton_iff] at hxinf
        exact Finset.mem_singleton.mpr hxinf
      · intro hx
        simp at hx
        subst hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpL1⟩, hpL⟩
    have hB1 : (P₁.filter (fun x => x ∈ L) : Set ℝ²) = {p} := by
      rw [← Finset.coe_singleton, ← hB1f]
    have hB1card : (P₁.filter (fun x => x ∈ L)).card = 1 := card_one_of_coe_singleton hB1
    have hAcard : (S.filter (fun x => x ∈ L)).card = 4 := four_points (hB L (hmem L hL))
    have hC1 : (S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²)) =
        S.filter (fun x => x ∈ L) \ P₁.filter (fun x => x ∈ L) := by
      rw [hP₁def]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, and_assoc]
      tauto
    have hCcard : ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card = 3 := by
      have hdiffL : P₁.filter (fun x => x ∈ L) ⊆ S.filter (fun x => x ∈ L) := by
        rw [hP₁def]
        intro x hx
        obtain ⟨hFS, hLx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hS, _⟩ := Finset.mem_filter.mp hFS
        exact Finset.mem_filter.mpr ⟨hS, hLx⟩
      rw [hC1, card_sdiff_of_subset hdiffL, hAcard]
      have hb : ((S.filter (fun x => x ∈ L₁)).filter (fun x => x ∈ L)).card = 1 := by
        rw [← hP₁def]
        exact hB1card
      rw [hb]
    exact calc
      (P₁.filter (fun x => x ∈ L)).card *
          ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card =
          1 * 3 := by rw [hB1card, hCcard]
      _ = 3 := by norm_num
  have hdisj : (OnS : Set A).PairwiseDisjoint (fun L => (P₁.filter (fun x => x ∈ L)) ×ˢ
      ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²)))) := by
    intro La ha Lb hb hab
    show Disjoint ((P₁.filter (fun x => x ∈ La)) ×ˢ
      ((S.filter (fun x => x ∈ La)).filter (fun x => x ∉ (L₁ : Set ℝ²))))
      ((P₁.filter (fun x => x ∈ Lb)) ×ˢ
      ((S.filter (fun x => x ∈ Lb)).filter (fun x => x ∉ (L₁ : Set ℝ²))))
    rw [Finset.disjoint_left]
    intro pq hpa hpb
    simp only [Finset.mem_product] at hpa hpb
    obtain ⟨hxa, hyb⟩ := hpa
    obtain ⟨hxa', hyb'⟩ := hpb
    obtain ⟨_, h1x, hax⟩ := hxP La pq.1 hxa
    obtain ⟨_, h1x', hbx⟩ := hxP Lb pq.1 hxa'
    obtain ⟨_, hal, hn1⟩ := hyA La pq.2 hyb
    obtain ⟨_, hbl, _⟩ := hyA Lb pq.2 hyb'
    have hxy : pq.1 = pq.2 := at_most_one (hB La (hmem La ha)) (hB Lb (hmem Lb hb)) hab pq.1 pq.2
      ⟨hax, hbx⟩ ⟨hal, hbl⟩
    exact hn1 (hxy ▸ h1x)
  have hsum : (∑ L ∈ OnS, (P₁.filter (fun x => x ∈ L)).card *
      ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card) = 3 * OnS.card := by
    rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbiu : (OnS.biUnion (fun L => (P₁.filter (fun x => x ∈ L)) ×ˢ
      ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))))).card =
      ∑ L ∈ OnS, (P₁.filter (fun x => x ∈ L)).card *
        ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card := by
    rw [Finset.card_biUnion hdisj]
    simp only [Finset.card_product]
  have hsub : OnS.biUnion (fun L => (P₁.filter (fun x => x ∈ L)) ×ˢ
      ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²)))) ⊆
      P₁ ×ˢ (S.filter (fun x => x ∉ (L₁ : Set ℝ²))) := by
    intro pq hpq
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hpq
    simp only [Finset.mem_product] at hpL
    obtain ⟨hxa, hyb⟩ := hpL
    obtain ⟨hSx, h1x, _⟩ := hxP L pq.1 hxa
    obtain ⟨hSy, _, hn1⟩ := hyA L pq.2 hyb
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hSx, h1x⟩, Finset.mem_filter.mpr ⟨hSy, hn1⟩⟩
  have hcardP : (P₁ ×ˢ (S.filter (fun x => x ∉ (L₁ : Set ℝ²)))).card = 4 * (S.card - 4) := by
    rw [card_product, hP₁, hPs]
  calc
    3 * OnS.card = ∑ L ∈ OnS, (P₁.filter (fun x => x ∈ L)).card *
        ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))).card := hsum.symm
    _ = (OnS.biUnion (fun L => (P₁.filter (fun x => x ∈ L)) ×ˢ
        ((S.filter (fun x => x ∈ L)).filter (fun x => x ∉ (L₁ : Set ℝ²))))).card := hbiu.symm
    _ ≤ (P₁ ×ˢ (S.filter (fun x => x ∉ (L₁ : Set ℝ²)))).card := Finset.card_le_card hsub
    _ = 4 * (S.card - 4) := hcardP

end OMASub3b

-- The witnesses `CrossF`, `gF`, `GhostF`, and the proof of `H1`.

namespace OMASub3e

open EuclideanGeometry
open scoped Classical BigOperators
open Finset Submodule AffineSubspace

open OMA.R_Erdos101_erdos_101_R30 OMASub3b

abbrev A := AffineSubspace ℝ ℝ²

/-- Witness 1 for `H1`: ordered pairs of distinct `B`-lines whose intersection is
nonempty and disjoint from `S`. -/
noncomputable def CrossF (S : Finset ℝ²) (B : Finset A) : Finset (A × A) :=
  (B ×ˢ B).filter (fun lm => lm.1 ≠ lm.2 ∧
    ((lm.1 ⊓ lm.2 : A) : Set ℝ²).Nonempty ∧
    Disjoint ((lm.1 ⊓ lm.2 : A) : Set ℝ²) (S : Set ℝ²))

/-- Witness 2 for `H1`: the intersection point of a `CrossF` pair (unique by
`at_most_one`); arbitrary (`0`) off `CrossF`. -/
noncomputable def gF (lm : A × A) : ℝ² :=
  if h : ((lm.1 ⊓ lm.2 : A) : Set ℝ²).Nonempty then Classical.choose h else (0 : ℝ²)

/-- Witness 3 for `H1`: the ghost locus. -/
noncomputable def GhostF (S : Finset ℝ²) (B : Finset A) : Finset ℝ² :=
  Finset.image gF (CrossF S B)

/-- Fiber of `CrossF` over a point `z`: ordered pairs of distinct `B`-lines
through `z`. -/
noncomputable def fiber (_S : Finset ℝ²) (B : Finset A) (z : ℝ²) : Finset (A × A) :=
  ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))) ×ˢ
    B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).filter (fun lm => lm.1 ≠ lm.2)

theorem mem_CrossF {S : Finset ℝ²} {B : Finset A} {lm : A × A}
    (h : lm ∈ CrossF S B) :
    lm ∈ B ×ˢ B ∧ lm.1 ≠ lm.2 ∧
      ((lm.1 ⊓ lm.2 : A) : Set ℝ²).Nonempty ∧
      Disjoint ((lm.1 ⊓ lm.2 : A) : Set ℝ²) (S : Set ℝ²) := by
  obtain ⟨hprod, hne, hI, hD⟩ := Finset.mem_filter.mp h
  exact ⟨hprod, hne, hI, hD⟩

theorem gF_mem {S : Finset ℝ²} {B : Finset A} {lm : A × A}
    (hlm : lm ∈ CrossF S B) :
    gF lm ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) := by
  obtain ⟨_, _, hI, _⟩ := mem_CrossF hlm
  show (if h : ((lm.1 ⊓ lm.2 : A) : Set ℝ²).Nonempty
    then Classical.choose h else (0 : ℝ²)) ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²)
  rw [dif_pos hI]
  exact Classical.choose_spec hI

theorem CrossF_subset {S : Finset ℝ²} {B : Finset A} :
    CrossF S B ⊆ B ×ˢ B := Finset.filter_subset _ _

/-- The intersection of a `CrossF` pair is the singleton `{gF lm}`. -/
theorem inf_singleton {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {lm : A × A} (hlm : lm ∈ CrossF S B) :
    ((lm.1 ⊓ lm.2 : A) : Set ℝ²) = {gF lm} := by
  classical
  obtain ⟨hprod, hne, _, _⟩ := mem_CrossF hlm
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨gF_mem hlm, ?_⟩
  intro w hw
  exact at_most_one (hB lm.1 (Finset.mem_product.mp hprod).1)
    (hB lm.2 (Finset.mem_product.mp hprod).2) hne w (gF lm) hw (gF_mem hlm)

/-- A ghost point `z` is exactly the intersection of any two distinct `B`-lines
through it; in particular `{z}` is disjoint from `S`. -/
theorem inf_at_ghost {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {z : ℝ²} (hz : z ∈ GhostF S B) {L L' : A}
    (hL : L ∈ B.filter (fun (K : A) => z ∈ (K : Set ℝ²)))
    (hL' : L' ∈ B.filter (fun (K : A) => z ∈ (K : Set ℝ²))) (hne : L ≠ L') :
    ((L ⊓ L' : A) : Set ℝ²) = {z} ∧ Disjoint ({z} : Set ℝ²) (S : Set ℝ²) := by
  obtain ⟨lm, hlm, hz'⟩ := Finset.mem_image.mp hz
  obtain ⟨hLm, hzL⟩ := Finset.mem_filter.mp hL
  obtain ⟨hLm', hzL'⟩ := Finset.mem_filter.mp hL'
  obtain ⟨_, _, _, hD⟩ := mem_CrossF hlm
  obtain hmeet : z ∈ ((L ⊓ L' : A) : Set ℝ²) := ⟨hzL, hzL'⟩
  have hsing : ((L ⊓ L' : A) : Set ℝ²) = {z} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmeet, ?_⟩
    intro w hw
    obtain ⟨hwL, hwL'⟩ := hw
    by_cases hwz : w = z
    · exact hwz
    · exact Eq.symm (at_most_one (hB L hLm) (hB L' hLm') hne z w
        ⟨hzL, hzL'⟩ ⟨hwL, hwL'⟩)
  refine ⟨hsing, ?_⟩
  rw [Set.disjoint_singleton_left]
  intro hzS
  obtain hzmeet : z ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) := by rw [← hz']; exact gF_mem hlm
  have hmemz : z ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) ∩ (S : Set ℝ²) :=
    Set.mem_inter hzmeet hzS
  rw [Set.disjoint_iff_inter_eq_empty] at hD
  rw [hD] at hmemz
  exact (Set.mem_empty_iff_false z).mp hmemz

/-- `H1` conjunct 3: the crossing specification for every pair of `CrossF`. -/
theorem cross_spec {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {lm : A × A} (hlm : lm ∈ CrossF S B) :
    lm.1 ≠ lm.2 ∧ gF lm ∈ GhostF S B ∧
      (∀ w : ℝ², (w ∈ (lm.1 : Set ℝ²) ∧ w ∈ (lm.2 : Set ℝ²)) ↔ w = gF lm) := by
  classical
  obtain ⟨hprod, hne, _, _⟩ := mem_CrossF hlm
  obtain hmeet : gF lm ∈ (lm.1 : Set ℝ²) ∧ gF lm ∈ (lm.2 : Set ℝ²) := gF_mem hlm
  refine ⟨hne, Finset.mem_image.mpr ⟨lm, hlm, rfl⟩, fun w => ?_⟩
  refine ⟨fun hw => ?_, fun h => ?_⟩
  · obtain hwmeet : w ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) := ⟨hw.1, hw.2⟩
    rw [inf_singleton hB hlm] at hwmeet
    exact hwmeet
  · subst h
    exact hmeet

/-- `H1` conjunct 2: `Ghost ∩ S = ∅`. -/
theorem ghost_disjoint {S : Finset ℝ²} {B : Finset A}
    {z : ℝ²} (hz : z ∈ GhostF S B) : z ∉ (S : Set ℝ²) := by
  obtain ⟨lm, hlm, hz'⟩ := Finset.mem_image.mp hz
  obtain ⟨_, _, _, hD⟩ := mem_CrossF hlm
  intro hS
  obtain hzmeet : z ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) := by rw [← hz']; exact gF_mem hlm
  have hmemz : z ∈ ((lm.1 ⊓ lm.2 : A) : Set ℝ²) ∩ (S : Set ℝ²) := Set.mem_inter hzmeet hS
  rw [Set.disjoint_iff_inter_eq_empty] at hD
  rw [hD] at hmemz
  exact (Set.mem_empty_iff_false z).mp hmemz

/-- A `CrossF` pair lives exactly in the fiber of its own ghost. -/
theorem mem_fiber {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {z : ℝ²} (hz : z ∈ GhostF S B) {lm : A × A} :
    lm ∈ fiber S B z ↔ (lm ∈ CrossF S B ∧ gF lm = z) := by
  classical
  constructor
  · intro hf
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hf
    obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
    obtain ⟨h1B, h1L⟩ := Finset.mem_filter.mp h1m
    obtain ⟨h2B, h2L⟩ := Finset.mem_filter.mp h2m
    obtain ⟨hsing, hdisj⟩ := inf_at_ghost hB hz h1m h2m hne
    have hdisj' : Disjoint ((lm.1 ⊓ lm.2 : A) : Set ℝ²) (S : Set ℝ²) := by
      rw [hsing]
      exact hdisj
    have hnon : ((lm.1 ⊓ lm.2 : A) : Set ℝ²).Nonempty := ⟨z, h1L, h2L⟩
    have hcross : lm ∈ CrossF S B :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, ⟨hne, hnon, hdisj'⟩⟩
    refine ⟨hcross, ?_⟩
    rw [← Set.singleton_eq_singleton_iff]
    exact (inf_singleton hB hcross).symm.trans hsing
  · intro h
    obtain ⟨hcross, hz'⟩ := h
    subst hz'
    obtain ⟨hprod, hne, _, _⟩ := mem_CrossF hcross
    obtain hmeet := ((cross_spec hB hcross).2.2 (gF lm)).mpr rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hmeet.1⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hmeet.2⟩

/-- The `CrossF` pairs are the union of the ghost fibers. -/
theorem biUnion_fibers {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    Finset.biUnion (GhostF S B) (fiber S B) = CrossF S B := by
  classical
  apply Finset.ext
  intro lm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hf⟩ := Finset.mem_biUnion.mp h
    exact (mem_fiber hB hz).mp hf |>.1
  · exact Finset.mem_biUnion.mpr ⟨gF lm,
      Finset.mem_image.mpr ⟨lm, h, rfl⟩,
      (mem_fiber hB (Finset.mem_image.mpr ⟨lm, h, rfl⟩)).mpr ⟨h, rfl⟩⟩

/-- Two distinct ghost points have disjoint `CrossF` fibers. -/
theorem fiber_disjoint {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {z₁ z₂ : ℝ²} (hz₁ : z₁ ∈ GhostF S B) (hz₂ : z₂ ∈ GhostF S B)
    (hne : z₁ ≠ z₂) : Disjoint (fiber S B z₁) (fiber S B z₂) := by
  classical
  rw [Finset.disjoint_left]
  intro lm h1 h2
  obtain ⟨_, hg1⟩ := (mem_fiber hB hz₁).mp h1
  obtain ⟨_, hg2⟩ := (mem_fiber hB hz₂).mp h2
  exact hne (hg1.symm.trans hg2)

/-- Cardinality of a ghost fiber: `deg_B(z) * (deg_B(z) - 1)`. -/
theorem card_fiber {S : Finset ℝ²} {B : Finset A} {z : ℝ²} :
    (fiber S B z).card = (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card *
      ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card - 1) := by
  classical
  set D : Finset A := B.filter (fun (L : A) => z ∈ (L : Set ℝ²)) with hDdef
  have hfiber : fiber S B z = (D ×ˢ D).filter (fun lm => lm.1 ≠ lm.2) := rfl
  have hdecomp : (D ×ˢ D).filter (fun lm => lm.1 ≠ lm.2) =
      D.biUnion (fun x => (D.erase x).image (fun y => (x, y))) := by
    apply Finset.ext
    intro p
    obtain ⟨x, y⟩ := p
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp h
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have hyE : y ∈ D.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hy⟩
      refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
      rw [Finset.mem_image]
      exact ⟨y, hyE, rfl⟩
    · obtain ⟨x', hx', hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨y', hy', hEq⟩ := Finset.mem_image.mp hp
      obtain ⟨hyne, hyD⟩ := Finset.mem_erase.mp hy'
      obtain ⟨rfl, rfl⟩ := hEq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx', hyD⟩, Ne.symm hyne⟩
  have hpieces : (D : Set A).PairwiseDisjoint
      (fun x => (D.erase x).image (fun y => (x, y))) := by
    intro x hx y hy hxy
    show Disjoint ((D.erase x).image (fun y => (x, y))) ((D.erase y).image (fun b => (y, b)))
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, _, hEq1⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, hEq2⟩ := Finset.mem_image.mp hp2
    exact hxy (congrArg Prod.fst (hEq1.trans hEq2.symm))
  have hcards : ∀ x ∈ D, ((D.erase x).image (fun y => (x, y))).card = D.card - 1 := by
    intro x hx
    have hcardimg : ((D.erase x).image (fun y => (x, y))).card = (D.erase x).card :=
      Finset.card_image_of_injOn (fun u _ v _ h => by simpa using h)
    rw [hcardimg, Finset.card_erase_of_mem hx]
  calc (fiber S B z).card
      = ((D ×ˢ D).filter (fun lm => lm.1 ≠ lm.2)).card := by rw [hfiber]
    _ = (D.biUnion (fun x => (D.erase x).image (fun y => (x, y)))).card := by rw [hdecomp]
    _ = ∑ x ∈ D, ((D.erase x).image (fun y => (x, y))).card := Finset.card_biUnion hpieces
    _ = ∑ x ∈ D, (D.card - 1) := Finset.sum_congr rfl hcards
    _ = D.card * (D.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Ghost degrees in terms of fiber cardinalities. -/
theorem ghost_deg2 {S : Finset ℝ²} {B : Finset A} {z : ℝ²} :
    (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card *
      ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card - 1) =
      (fiber S B z).card := (card_fiber).symm

/-- `H1` conjunct 5: every ghost point lies on at least two `B`-lines. -/
theorem ghost_min2 {S : Finset ℝ²} {B : Finset A}
    {z : ℝ²} (hz : z ∈ GhostF S B) :
    2 ≤ (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card := by
  classical
  obtain ⟨lm, hlm, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hprod, hne, _, _⟩ := mem_CrossF hlm
  obtain hmeet : gF lm ∈ (lm.1 : Set ℝ²) ∧ gF lm ∈ (lm.2 : Set ℝ²) := gF_mem hlm
  have h1m : lm.1 ∈ B.filter (fun (L : A) => gF lm ∈ (L : Set ℝ²)) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hmeet.1⟩
  have h2m : lm.2 ∈ B.filter (fun (L : A) => gF lm ∈ (L : Set ℝ²)) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hmeet.2⟩
  have hsub : ({lm.1, lm.2} : Finset A) ⊆ B.filter (fun (L : A) => gF lm ∈ (L : Set ℝ²)) := by
    intro L hL
    obtain h1 | h2 := Finset.mem_insert.mp hL
    · subst h1
      exact h1m
    · rw [Finset.mem_singleton] at h2
      subst h2
      exact h2m
  calc 2 = ({lm.1, lm.2} : Finset A).card := (Finset.card_pair hne).symm
    _ ≤ (B.filter (fun (L : A) => gF lm ∈ (L : Set ℝ²))).card :=
      Finset.card_le_card hsub

/-- Row membership: `L₂` is a `CrossF`-crossing partner of `L₁`. -/
theorem mem_R_iff {S : Finset ℝ²} {B : Finset A} {L₁ L₂ : A}
    (hL₁ : L₁ ∈ B) :
    L₂ ∈ B.filter (fun (K : A) => (L₁, K) ∈ CrossF S B) ↔
      (L₂ ∈ B.erase L₁ ∧ ((L₁ ⊓ L₂ : A) : Set ℝ²).Nonempty ∧
        Disjoint ((L₁ ⊓ L₂ : A) : Set ℝ²) (S : Set ℝ²)) := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hB2, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hprod, hne, hnon, hD⟩ := Finset.mem_filter.mp hc
    exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hne, hB2⟩, hnon, hD⟩
  · obtain ⟨hE, hnon, hD⟩ := h
    obtain ⟨hne1, hB2⟩ := Finset.mem_erase.mp hE
    exact Finset.mem_filter.mpr ⟨hB2, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hL₁, hB2⟩, ⟨Ne.symm hne1, hnon, hD⟩⟩⟩

/-- Partition of `B.erase L₁` around `L₁ ∈ B` into the two families packed below
(lines disjoint from `L₁`, and lines meeting `L₁` at a point of `S`) plus
the `CrossF` row of `L₁` (lines meeting `L₁` off `S`). -/
theorem cover_partition {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {L₁ : A} (hL₁ : L₁ ∈ B) :
    ((B.erase L₁).filter (fun L => ((L ⊓ L₁ : A) : Set ℝ²) = ∅)).card +
      ((B.erase L₁).filter (fun L => ∃ p ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
        ((L₁ ⊓ L : A) : Set ℝ²) = {p})).card +
      (B.filter (fun (L₂ : A) => (L₁, L₂) ∈ CrossF S B)).card = B.card - 1 := by
  classical
  set P₁ : Finset A := (B.erase L₁).filter (fun L => ((L ⊓ L₁ : A) : Set ℝ²) = ∅) with hP₁def
  set P₂ : Finset A := (B.erase L₁).filter
    (fun L => ∃ p ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
      ((L₁ ⊓ L : A) : Set ℝ²) = {p}) with hP₂def
  set Rr : Finset A := B.filter (fun (L₂ : A) => (L₁, L₂) ∈ CrossF S B) with hRdef
  have hcov : P₁ ∪ P₂ ∪ Rr = B.erase L₁ := by
    apply Finset.ext
    intro L
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Finset.mem_union, Finset.mem_union] at h
      obtain (h1 | h2) | h3 := h
      · obtain ⟨hE1, _⟩ := Finset.mem_filter.mp h1
        exact hE1
      · obtain ⟨hE2, _⟩ := Finset.mem_filter.mp h2
        exact hE2
      · obtain ⟨hB2, hc⟩ := Finset.mem_filter.mp h3
        obtain ⟨hprod, hne, _, _⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_erase.mpr ⟨Ne.symm hne, hB2⟩
    · rw [hP₁def, hP₂def, hRdef, Finset.mem_union, Finset.mem_union]
      obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp h
      obtain hsplit := inf_cases (hB L₁ hL₁) (hB L hmem) (Ne.symm hne1)
      rcases hsplit with h0 | ⟨p, hp⟩
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨h, inf_comm L₁ L ▸ h0⟩))
      · have hpin : p ∈ ((L₁ ⊓ L : A) : Set ℝ²) := by
          rw [hp]
          exact Set.mem_singleton_iff.mpr rfl
        rw [coe_inf_eq] at hpin
        obtain ⟨hpL1, hpL⟩ := hpin
        have hpin : p ∈ ((L₁ ⊓ L : A) : Set ℝ²) := by
          rw [coe_inf_eq]
          exact ⟨hpL1, hpL⟩
        by_cases hpS : p ∈ (S : Set ℝ²)
        · have hpmemT : p ∈ ((S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Finset ℝ²) : Set ℝ²) :=
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hpS, hpL1⟩)
          exact Or.inl (Or.inr ((@Finset.mem_filter A
              (fun K => ∃ q ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
                ((L₁ ⊓ K : A) : Set ℝ²) = {q}) inferInstance (B.erase L₁) L).mpr
            ⟨h, ⟨p, hpmemT, hp⟩⟩))
        · exact Or.inr ((mem_R_iff hL₁).mpr ⟨Finset.mem_erase.mpr ⟨hne1, hmem⟩,
            ⟨p, hpin⟩, Set.disjoint_iff_inter_eq_empty.mpr
              (Set.eq_empty_iff_forall_notMem.mpr fun q hq => by
                obtain ⟨hqinf, hqS⟩ := hq
                obtain hqp : q = p := Set.mem_singleton_iff.mp (hp ▸ hqinf)
                rw [hqp] at hqS
                exact absurd hqS hpS)⟩)
  have hx12 : ∀ L, L ∈ P₁ → L ∈ P₂ → False := by
    intro L h1 h2
    obtain ⟨_, h0⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, ⟨p, _, hp⟩⟩ := Finset.mem_filter.mp h2
    rw [inf_comm L L₁] at h0
    rw [hp] at h0
    exact absurd h0 (Set.singleton_ne_empty p)
  have hx1R : ∀ L, L ∈ P₁ → L ∈ Rr → False := by
    intro L h1 hR
    obtain ⟨_, h0⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hc⟩ := Finset.mem_filter.mp hR
    obtain ⟨_, _, hnon, _⟩ := Finset.mem_filter.mp hc
    rw [inf_comm L L₁] at h0
    rw [h0] at hnon
    obtain ⟨q, hq⟩ := hnon
    exact (Set.mem_empty_iff_false q).mp hq
  have hx2R : ∀ L, L ∈ P₂ → L ∈ Rr → False := by
    intro L h2 hR
    obtain ⟨_, ⟨p, hpT, hp⟩⟩ := Finset.mem_filter.mp h2
    obtain ⟨_, hc⟩ := Finset.mem_filter.mp hR
    obtain ⟨_, _, _, hD⟩ := Finset.mem_filter.mp hc
    obtain ⟨hpS, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hpT)
    rw [Set.disjoint_iff_inter_eq_empty] at hD
    rw [hp] at hD
    have hmem : p ∈ ({p} : Set ℝ²) ∩ (S : Set ℝ²) :=
      Set.mem_inter (Set.mem_singleton_iff.mpr rfl) hpS
    rw [hD] at hmem
    exact (Set.mem_empty_iff_false p).mp hmem
  have hdisj12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    exact fun L h1 h2 => hx12 L h1 h2
  have hdisjU : Disjoint (P₁ ∪ P₂) Rr := by
    rw [Finset.disjoint_left]
    intro L hL hR
    obtain h1 | h2 := Finset.mem_union.mp hL
    · exact hx1R L h1 hR
    · exact hx2R L h2 hR
  have hcard : P₁.card + P₂.card + Rr.card = B.card - 1 := by
    have hU1 : (P₁ ∪ P₂).card = P₁.card + P₂.card := Finset.card_union_of_disjoint hdisj12
    have hU2 : (P₁ ∪ P₂ ∪ Rr).card = (P₁ ∪ P₂).card + Rr.card :=
      Finset.card_union_of_disjoint hdisjU
    rw [hcov] at hU2
    rw [Finset.card_erase_of_mem hL₁] at hU2
    rw [hU1] at hU2
    exact hU2.symm
  exact hcard

/-- Both packing bounds, instantiated on the two covering
families around `L₁`. -/
theorem packing_combined {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {L₁ : A} (hL₁ : L₁ ∈ B) :
    4 * ((B.erase L₁).filter (fun L => ((L ⊓ L₁ : A) : Set ℝ²) = ∅)).card ≤ S.card - 4 ∧
      3 * ((B.erase L₁).filter (fun L => ∃ p ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
        ((L₁ ⊓ L : A) : Set ℝ²) = {p})).card ≤ 4 * (S.card - 4) := by
  classical
  have hP₁ : ((B.erase L₁).filter (fun L => ((L ⊓ L₁ : A) : Set ℝ²) = ∅)) ⊆ B.erase L₁ :=
    Finset.filter_subset (p := fun L => ((L ⊓ L₁ : A) : Set ℝ²) = ∅) (s := B.erase L₁)
  have hP₂ : ((B.erase L₁).filter (fun L => ∃ p ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
      ((L₁ ⊓ L : A) : Set ℝ²) = {p})) ⊆ B.erase L₁ :=
    Finset.filter_subset (p := fun L => ∃ p ∈ (S.filter (fun x => x ∈ (L₁ : Set ℝ²)) : Set ℝ²),
      ((L₁ ⊓ L : A) : Set ℝ²) = {p}) (s := B.erase L₁)
  refine ⟨pack_par hB hL₁ hP₁ ?_, pack_onS hL₁ hB hP₂ ?_⟩
  · intro L hL
    exact (Finset.mem_filter.mp hL).2
  · intro L hL
    exact (Finset.mem_filter.mp hL).2

/-- Row inequality (`H1` conjunct 4 in arithmetic form): combining the cover of
`B.erase L₁` with `pack_par` and `pack_onS` gives
`12 * B.card + 64 ≤ 19 * S.card + 12 * |Cross-row of L₁|`. -/
theorem row_goal {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {L₁ : A} (hL₁ : L₁ ∈ B) :
    12 * B.card + 64 ≤ 19 * S.card + 12 * (B.filter (fun (L₂ : A) => (L₁, L₂) ∈ CrossF S B)).card := by
  classical
  obtain ⟨hp1, hp2⟩ := packing_combined hB hL₁
  obtain hcover := cover_partition hB hL₁
  have hS4 : 4 ≤ S.card := by
    calc (4 : ℕ) = (S.filter (fun x => x ∈ (L₁ : Set ℝ²))).card := (four_points (hB L₁ hL₁)).symm
      _ ≤ S.card := Finset.card_le_card
        (Finset.filter_subset (p := fun x => x ∈ (L₁ : Set ℝ²)) (s := S))
  omega

/-- The multiplicity identity: the sum of ghost fiber cardinalities is `CrossF.card`. -/
theorem ghost_sum {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∑ z ∈ GhostF S B, (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card *
        ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card - 1) =
      (CrossF S B).card := by
  classical
  calc (∑ z ∈ GhostF S B, (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card *
          ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card - 1))
      = ∑ z ∈ GhostF S B, (fiber S B z).card := Finset.sum_congr rfl (fun z _ => ghost_deg2)
    _ = (Finset.biUnion (GhostF S B) (fiber S B)).card := by
        symm
        refine Finset.card_biUnion ?_
        show Set.PairwiseDisjoint (GhostF S B : Set ℝ²) (fiber S B)
        intro z hz w hw hne
        show Disjoint (fiber S B z) (fiber S B w)
        exact fiber_disjoint hB hz hw hne
    _ = (CrossF S B).card := congrArg Finset.card (biUnion_fibers hB)

/-- `H1` conjunct 6 (the phantom multiplicity identity, arithmetic form). -/
theorem ghost_identity {S : Finset ℝ²} {B : Finset A}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∑ z ∈ GhostF S B, (B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card *
        ((B.filter (fun (L : A) => z ∈ (L : Set ℝ²))).card - 1) =
      (CrossF S B).card := ghost_sum hB

theorem oma_h1 : OMA.R_Erdos101_erdos_101_R30.H1 := by
  intro S B hB
  refine ⟨CrossF S B, gF, GhostF S B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CrossF_subset
  · rw [Finset.disjoint_iff_inter_eq_empty, Finset.ext_iff]
    intro z
    rw [Finset.mem_inter]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hzg, hzS⟩ := h
      exfalso
      exact absurd (Finset.mem_coe.mpr hzS) (ghost_disjoint hzg)
    · exfalso
      simp at h
  · exact fun lm hlm => cross_spec hB hlm
  · exact fun L₁ hL₁ => row_goal hB hL₁
  · exact fun z hz => ghost_min2 hz
  · exact ghost_sum hB

end OMASub3e

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R30.H1 := OMASub3e.oma_h1
