import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3.H4.R1.H2.R1
-- Credit: @Asynonymous
--
-- Pair counting. A member of linesWithPointsFor 4 S is a line affineSpan Real {p, q} with
-- p, q distinct points of S, containing exactly four points of S. Each such line therefore
-- contains at least twelve ordered pairs (u, v) of distinct points of S, two distinct
-- determined lines share no such pair (two distinct points generate their line), and S has
-- only S.card * (S.card - 1) ordered pairs of distinct points.

open scoped EuclideanGeometry

namespace OMA.Pack634

open EuclideanGeometry
open scoped Classical

/-- Distinct lines through pairs of configuration points (as upstream). -/
noncomputable def detLines (s : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  s.offDiag.image fun p => line[ℝ, p.1, p.2]

theorem mem_detLines {s : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L ∈ detLines s ↔ ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L := by
  classical
  simp only [detLines, Finset.mem_image, Finset.mem_offDiag]
  aesop

lemma ncard_inter_eq (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = (T.filter fun p => p ∈ L).card := by
  have h : ((L : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter fun p => p ∈ L : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

lemma mem_lines_iff (k : ℕ) (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ linesWithPointsFor k (T : Set ℝ²) ↔
      L ∈ detLines T ∧ (T.filter fun p => p ∈ L).card = k := by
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

end OMA.Pack634

open OMA.Pack634 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R1.H1 := by
  classical
  intro S D hD
  have hdisj : (D : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      fun L => (S.filter fun p => p ∈ L).offDiag := by
    intro L₁ hL₁ L₂ hL₂ hne
    show Disjoint ((S.filter fun p => p ∈ L₁).offDiag) ((S.filter fun p => p ∈ L₂).offDiag)
    rw [Finset.disjoint_right]
    intro x hx₂ hx₁
    obtain ⟨hpf₁, hqf₁, hpq⟩ := Finset.mem_offDiag.mp hx₁
    obtain ⟨-, hpL₁⟩ := Finset.mem_filter.mp hpf₁
    obtain ⟨-, hqL₁⟩ := Finset.mem_filter.mp hqf₁
    obtain ⟨hpf₂, hqf₂, -⟩ := Finset.mem_offDiag.mp hx₂
    obtain ⟨-, hpL₂⟩ := Finset.mem_filter.mp hpf₂
    obtain ⟨-, hqL₂⟩ := Finset.mem_filter.mp hqf₂
    obtain ⟨a₁, -, b₁, -, -, rfl⟩ :=
      (mem_detLines.mp ((mem_lines_iff 4 S L₁).mp (hD L₁ hL₁)).1)
    obtain ⟨a₂, -, b₂, -, -, rfl⟩ :=
      (mem_detLines.mp ((mem_lines_iff 4 S L₂).mp (hD L₂ hL₂)).1)
    have e₁ : line[ℝ, x.1, x.2] = line[ℝ, a₁, b₁] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL₁ hqL₁ hpq
    have e₂ : line[ℝ, x.1, x.2] = line[ℝ, a₂, b₂] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL₂ hqL₂ hpq
    exact hne (e₁.symm.trans e₂)
  have hge : ∀ L ∈ D, 12 ≤ ((S.filter fun p => p ∈ L).offDiag).card := by
    intro L hL
    have h4eq : (S.filter fun p => p ∈ L).card = 4 :=
      ((mem_lines_iff 4 S L).mp (hD L hL)).2
    have h4 : 4 ≤ (S.filter fun p => p ∈ L).card := by omega
    have h3 : 3 ≤ (S.filter fun p => p ∈ L).card - 1 := by omega
    have hc := Finset.offDiag_card (s := S.filter fun p => p ∈ L)
    have hms : (S.filter fun p => p ∈ L).card * (S.filter fun p => p ∈ L).card -
        (S.filter fun p => p ∈ L).card = (S.filter fun p => p ∈ L).card *
        ((S.filter fun p => p ∈ L).card - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    calc 12
        = (4 : ℕ) * 3 := by norm_num
      _ ≤ (S.filter fun p => p ∈ L).card * ((S.filter fun p => p ∈ L).card - 1) :=
          Nat.mul_le_mul h4 h3
      _ = ((S.filter fun p => p ∈ L).offDiag).card := hms.symm ▸ hc.symm
  have hsubu : (D.biUnion fun L => (S.filter fun p => p ∈ L).offDiag) ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hpf, hqf, hpq⟩ := Finset.mem_offDiag.mp hxL
    have hpS : x.1 ∈ S := (Finset.mem_filter.mp hpf).1
    have hqS : x.2 ∈ S := (Finset.mem_filter.mp hqf).1
    exact Finset.mem_offDiag.mpr ⟨hpS, hqS, hpq⟩
  have hcard : (D.biUnion fun L => (S.filter fun p => p ∈ L).offDiag).card =
      ∑ L ∈ D, ((S.filter fun p => p ∈ L).offDiag).card :=
    Finset.card_biUnion hdisj
  have hsum : 12 * D.card ≤ ∑ L ∈ D, ((S.filter fun p => p ∈ L).offDiag).card := by
    have h₁ : ∑ L ∈ D, (12 : ℕ) ≤
        ∑ L ∈ D, ((S.filter fun p => p ∈ L).offDiag).card :=
      Finset.sum_le_sum fun L hL => hge L hL
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at h₁
  calc 12 * D.card
      ≤ ∑ L ∈ D, ((S.filter fun p => p ∈ L).offDiag).card := hsum
    _ = (D.biUnion fun L => (S.filter fun p => p ∈ L).offDiag).card := hcard.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsubu
    _ = S.card * (S.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
