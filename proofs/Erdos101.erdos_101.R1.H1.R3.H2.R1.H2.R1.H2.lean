import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1
-- Credit: @alecsadl3r-eng

open EuclideanGeometry
open scoped Classical

namespace W3Aux

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 := h.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at h2
  exact h2

lemma mem_line_of_form (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : a * p 0 + b * p 1 = a * q 0 + b * q 1)
    (h2 : a * r 0 + b * r 1 = a * p 0 + b * p 1) : r ∈ line[ℝ, p, q] := by
  have hd : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hpq
    ext i
    fin_cases i
    · simp; linarith [hcon.1]
    · simp; linarith [hcon.2]
  have hcross : (r 0 - p 0) * (q 1 - p 1) = (r 1 - p 1) * (q 0 - p 0) := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (q 1 - p 1) * h2 + (r 1 - p 1) * h1
    · apply mul_left_cancel₀ hb
      linear_combination (-(q 0 - p 0)) * h2 - (r 0 - p 0) * h1
  have key : ∃ t : ℝ, r 0 = p 0 + t * (q 0 - p 0) ∧ r 1 = p 1 + t * (q 1 - p 1) := by
    rcases hd with h0 | h1'
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_, ?_⟩
      · field_simp; ring
      · field_simp; linear_combination (-1 : ℝ) * hcross
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_, ?_⟩
      · field_simp; linear_combination hcross
      · field_simp; ring
  obtain ⟨t, ht0, ht1⟩ := key
  have hr : r = AffineMap.lineMap p q t := by
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]; linarith
    · simp [AffineMap.lineMap_apply]; linarith
  rw [hr]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

lemma ray_cap (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (S W : Finset ℝ²) (hWS : W ⊆ S) (q : ℝ²)
    (hqS : q ∈ S)
    (hq : ∀ p ∈ W, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)).card ≤ 3 := by
  rcases Finset.eq_empty_or_nonempty
    (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)) with h | ⟨p0, hp0⟩
  · rw [h]; simp
  · rw [Finset.mem_filter] at hp0
    have h4 := card_filter_four (hq p0 hp0.1).2
    have hqL : q ∈ S.filter (fun x => x ∈ line[ℝ, q, p0]) :=
      Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p0⟩
    calc (W.filter (fun p => a * p 0 + b * p 1 = a * q 0 + b * q 1)).card
        ≤ ((S.filter (fun x => x ∈ line[ℝ, q, p0])).erase q).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase, Finset.mem_filter]
          exact ⟨(hq p hp.1).1, hWS hp.1,
            mem_line_of_form a b hab (Ne.symm (hq p0 hp0.1).1) (by linarith [hp0.2])
              (by linarith [hp.2])⟩
      _ = 3 := by rw [Finset.card_erase_of_mem hqL, h4]

end W3Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro S W hWS hNC q1 q2 q3 h1 h2 h3 hncol hW
  have c1 : (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q1 0 + (-1) * q1 1)).card ≤ 3 :=
    W3Aux.ray_cap 1 (-1) (Or.inl one_ne_zero) S W hWS q1 h1
      (fun p hp => ⟨fun h => (hW p hp).1 (by rw [h]; exact left_mem_affineSpan_pair ℝ q1 q2),
        (hW p hp).2.2.2.1⟩)
  have c2 : (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q2 0 + (-1) * q2 1)).card ≤ 3 :=
    W3Aux.ray_cap 1 (-1) (Or.inl one_ne_zero) S W hWS q2 h2
      (fun p hp => ⟨fun h => (hW p hp).2.1 (by rw [h]; exact left_mem_affineSpan_pair ℝ q2 q3),
        (hW p hp).2.2.2.2.1⟩)
  have c3 : (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q3 0 + (-1) * q3 1)).card ≤ 3 :=
    W3Aux.ray_cap 1 (-1) (Or.inl one_ne_zero) S W hWS q3 h3
      (fun p hp => ⟨fun h => (hW p hp).2.2.1 (by rw [h]; exact left_mem_affineSpan_pair ℝ q3 q1),
        (hW p hp).2.2.2.2.2⟩)
  refine le_trans (Finset.card_le_card
    (t := (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q1 0 + (-1) * q1 1) ∪
      W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q2 0 + (-1) * q2 1)) ∪
      W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q3 0 + (-1) * q3 1)) ?_) ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hp.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hp.1, by linarith⟩)
    · exact Or.inl (Or.inr ⟨hp.1, by linarith⟩)
    · exact Or.inr ⟨hp.1, by linarith⟩
  · have hu := Finset.card_union_le
      (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q1 0 + (-1) * q1 1) ∪
        W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q2 0 + (-1) * q2 1))
      (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q3 0 + (-1) * q3 1))
    have hu' := Finset.card_union_le
      (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q1 0 + (-1) * q1 1))
      (W.filter (fun p => 1 * p 0 + (-1) * p 1 = 1 * q2 0 + (-1) * q2 1))
    omega
