import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2.H2: a four-point line through p is determined by
-- its three companions (two lines sharing p and a companion coincide).

open EuclideanGeometry
open scoped Classical

namespace E101Comp

lemma mem_lines4 {S : Finset ℝ²} {ℓ : AffineSubspace ℝ ℝ²}
    (h : ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ ℓ = line[ℝ, p, q]) ∧ (S.filter (· ∈ ℓ)).card = 4 := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨p, hp, q, hq, hpq, hl⟩, h4⟩ := h
  refine ⟨⟨p, q, hp, hq, hpq, hl.symm⟩, ?_⟩
  have : ((ℓ : Set ℝ²) ∩ (S : Set ℝ²)) = ↑(S.filter (· ∈ ℓ)) := by
    ext x; simp [and_comm]
  rw [this, Set.ncard_coe_finset] at h4
  exact h4

lemma line_eq_of_two {ℓ : AffineSubspace ℝ ℝ²} {p q z w : ℝ²} (hl : ℓ = line[ℝ, p, q])
    (hz : z ∈ ℓ) (hw : w ∈ ℓ) (hzw : z ≠ w) : line[ℝ, z, w] = ℓ := by
  subst hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hz hw hzw

end E101Comp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H2 := by
  intro V p hp
  simp only
  have hc3 : ∀ L ∈ (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
      (fun L => p ∈ L), ((V.filter (fun x => x ∈ L)).erase p).card = 3 := by
    intro L hL
    obtain ⟨hL4, hpL⟩ := Finset.mem_filter.1 hL
    rw [Set.Finite.mem_toFinset] at hL4
    obtain ⟨-, h4⟩ := E101Comp.mem_lines4 hL4
    rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hp, hpL⟩)]
    rw [show (V.filter (fun x => x ∈ L)) = V.filter (· ∈ L) from rfl, h4]
  refine ⟨?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro L1 h1 L2 h2 he
    have h1' := Finset.mem_coe.1 h1
    have h2' := Finset.mem_coe.1 h2
    obtain ⟨hL1, hp1⟩ := Finset.mem_filter.1 h1'
    obtain ⟨hL2, hp2⟩ := Finset.mem_filter.1 h2'
    rw [Set.Finite.mem_toFinset] at hL1 hL2
    have hne : ((V.filter (fun x => x ∈ L1)).erase p).Nonempty := by
      rw [← Finset.card_pos, hc3 L1 h1']; norm_num
    obtain ⟨q, hq⟩ := hne
    have hq2 : q ∈ (V.filter (fun x => x ∈ L2)).erase p := by
      simp only at he; rw [← he]; exact hq
    obtain ⟨hqp, hq1⟩ := Finset.mem_erase.1 hq
    obtain ⟨-, hq2⟩ := Finset.mem_erase.1 hq2
    obtain ⟨⟨a1, b1, -, -, -, hl1⟩, -⟩ := E101Comp.mem_lines4 hL1
    obtain ⟨⟨a2, b2, -, -, -, hl2⟩, -⟩ := E101Comp.mem_lines4 hL2
    have e1 := E101Comp.line_eq_of_two hl1 hp1 (Finset.mem_filter.1 hq1).2 (Ne.symm hqp)
    have e2 := E101Comp.line_eq_of_two hl2 hp2 (Finset.mem_filter.1 hq2).2 (Ne.symm hqp)
    exact e1.symm.trans e2
  · intro T hT
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hT
    exact hc3 L hL
