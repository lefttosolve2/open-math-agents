import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1

/-! Count incidences by point and by line multiplicity. -/
namespace OMA.Incidence101

open EuclideanGeometry
open scoped Classical

open scoped Classical in
/-- Distinct lines containing two distinct points of the configuration (as upstream). -/
noncomputable def determinedLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

/-- Membership means that two distinct points of the configuration generate the line (as upstream). -/
theorem mem_determinedLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ determinedLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [determinedLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

/-- A span of two distinct points is a geometric line (as upstream). -/
theorem isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- Two distinct points on a geometric line span the whole line (as upstream). -/
theorem line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

lemma ncard_inter_eq (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = (T.filter fun p => p ∈ L).card := by
  have h : ((L : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

lemma mem_lines_iff (k : ℕ) (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ linesWithPointsFor k (T : Set ℝ²) ↔
      L ∈ determinedLines T ∧ (T.filter fun p => p ∈ L).card = k := by
  rw [← ncard_inter_eq]
  constructor
  · intro h
    dsimp only [linesWithPointsFor] at h
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩ := h
    exact ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩, hk⟩
  · rintro ⟨h, hk⟩
    have h' : L ∈ T.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2] := h
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp h'
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    dsimp only [linesWithPointsFor]
    exact ⟨⟨p, hp, q, hq, hne, rfl⟩, hk⟩

lemma two_le_count {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ determinedLines T) :
    2 ≤ (T.filter fun p => p ∈ L).card := by
  have h' : L ∈ T.offDiag.image fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2] := h
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp h'
  obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
  have hsub : ({p, q} : Finset ℝ²) ⊆ T.filter fun x => x ∈ line[ℝ, p, q] := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ _ _⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ _ _⟩
  calc 2 = ({p, q} : Finset ℝ²).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma collinear_of_isLine {L : AffineSubspace ℝ ℝ²} (h : IsLine L) : Collinear ℝ (L : Set ℝ²) := by
  rw [collinear_iff_finrank_le_one]
  have e : vectorSpan ℝ (L : Set ℝ²) = L.direction := (AffineSubspace.direction_eq_vectorSpan L).symm
  rw [e]
  exact le_of_eq h

end OMA.Incidence101

open EuclideanGeometry OMA.Incidence101 Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R1_H1_R1_H2_R1.H3 := by
  intro T _ h5
  let D := determinedLines T
  let m := fun L : AffineSubspace ℝ ℝ² => (T.filter fun p => p ∈ L).card
  have row (p : ℝ²) (hp : p ∈ T) :
      (T.erase p).image (fun q => line[ℝ, p, q]) = D.filter (fun L => p ∈ L) := by
    ext L
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨mem_determinedLines.mpr ⟨p, hp, q, hq, hne.symm, rfl⟩,
        left_mem_affineSpan_pair ..⟩
    · intro h
      obtain ⟨hd, hpL⟩ := mem_filter.mp h
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_determinedLines.mp hd
      have hl := isLine_pair hab
      by_cases e : p = a
      · subst p
        exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hb⟩, rfl⟩
      · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨Ne.symm e, ha⟩,
          line_pair_eq hl hpL (left_mem_affineSpan_pair ..) e⟩
  have count (k : ℕ) : (linesWithPointsFor k (T : Set ℝ²)).ncard =
      (D.filter (fun L => m L = k)).card := by
    have eq : linesWithPointsFor k (T : Set ℝ²) = ↑(D.filter (fun L => m L = k)) := by
      ext L
      rw [mem_lines_iff, mem_coe, mem_filter]
    rw [eq, Set.ncard_coe_finset]
  dsimp only
  simp_rw [count]
  calc
    _ = ∑ p ∈ T, (D.filter (fun L => p ∈ L)).card := sum_congr rfl fun p hp => congrArg card (row p hp)
    _ = ∑ L ∈ D, m L := by simp only [m, card_filter]; rw [sum_comm]
    _ = ∑ L ∈ D, ((if m L = 2 then 2 else 0) + (if m L = 3 then 3 else 0) +
        (if m L = 4 then 4 else 0)) := by
      apply sum_congr rfl
      intro L hL
      have lo : 2 ≤ m L := two_le_count hL
      have hi : m L ≤ 4 := by
        by_contra! h
        obtain ⟨U, sub, five⟩ := exists_subset_card_eq (show 5 ≤ (T.filter fun p => p ∈ L).card from h)
        apply h5 (U : Set ℝ²) (coe_subset.mpr (sub.trans (filter_subset ..)))
          U.finite_toSet (by simpa using five)
        obtain ⟨a, _, b, _, hab, he⟩ := mem_determinedLines.mp hL
        exact (collinear_of_isLine (he ▸ isLine_pair hab)).subset
          (fun p hp => (mem_filter.mp (sub hp)).2)
      split_ifs <;> omega
    _ = _ := by simp [sum_add_distrib, ← sum_filter, Nat.mul_comm]
