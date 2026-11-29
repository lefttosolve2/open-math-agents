import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H2.R2.H1
-- Credit: @dogaozden
-- At most one of the lines through p is vertical; dropping it keeps half of them once tau*|S| >= 2.

open EuclideanGeometry MvPolynomial
open scoped Classical

namespace OMAProofC101V

lemma line_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  have hd := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd ⊢
  apply Submodule.eq_of_le_of_finrank_eq hd
  rw [finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

lemma line_rep {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := h
  exact line_eq_of_mem hab hpq hp hq

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun x => x ∈ L)).card = 4 := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  have e : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← Set.ncard_coe_finset, e]
  exact h.2

lemma coord1 {p q r : ℝ²} (h1 : p 1 = q 1) (hr : r ∈ line[ℝ, p, q]) : r 1 = p 1 := by
  have hd : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hd
  obtain ⟨a, ha⟩ := hd
  have h := congrArg (fun v : ℝ² => v 1) ha
  simp only [PiLp.smul_apply, PiLp.sub_apply, vsub_eq_sub, smul_eq_mul] at h
  rw [h1, sub_self, mul_zero] at h
  linarith

lemma horiz_mem {p q q' : ℝ²} (hpq : p ≠ q) (h1 : p 1 = q 1) (h1' : p 1 = q' 1) :
    q' ∈ line[ℝ, p, q] := by
  have h0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · show p 0 = q 0
      linarith
    · show p 1 = q 1
      exact h1
  have hv : q' = ((q' 0 - p 0) / (q 0 - p 0)) • (q - p) + p := by
    ext i
    fin_cases i
    · show q' 0 = (((q' 0 - p 0) / (q 0 - p 0)) • (q - p) + p) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
      ring
    · show q' 1 = (((q' 0 - p 0) / (q 0 - p 0)) • (q - p) + p) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← h1, ← h1']
      ring
  rw [hv, ← AffineMap.lineMap_apply_module']
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _


lemma vert_mem {p q q' : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) (h0' : p 0 = q' 0) :
    q' ∈ line[ℝ, p, q] := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · show p 0 = q 0
      exact h0
    · show p 1 = q 1
      linarith
  have hv : q' = ((q' 1 - p 1) / (q 1 - p 1)) • (q - p) + p := by
    ext i
    fin_cases i
    · show q' 0 = (((q' 1 - p 1) / (q 1 - p 1)) • (q - p) + p) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← h0, ← h0']
      ring
    · show q' 1 = (((q' 1 - p 1) / (q 1 - p 1)) • (q - p) + p) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
      ring
  rw [hv, ← AffineMap.lineMap_apply_module']
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end OMAProofC101V

open OMAProofC101V

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro τ hτ
  refine ⟨⌈2 / τ⌉₊, fun S T hN hT F hF p hp => ?_⟩
  obtain ⟨A, hAc, hA⟩ := hF p hp
  refine ⟨A.filter (fun L => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0), ?_, ?_⟩
  · have hbad : (A.filter (fun L => ¬ ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro L1 h1 L2 h2
      obtain ⟨hL1A, hL1⟩ := Finset.mem_filter.mp h1
      obtain ⟨hL2A, hL2⟩ := Finset.mem_filter.mp h2
      push_neg at hL1 hL2
      obtain ⟨x1, hx1L, hx1p, hx10⟩ := hL1
      obtain ⟨x2, hx2L, hx2p, hx20⟩ := hL2
      obtain ⟨hp1, hl1, -⟩ := hA L1 hL1A
      obtain ⟨hp2, hl2, -⟩ := hA L2 hL2A
      have e1 : line[ℝ, p, x1] = L1 := line_rep hl1 hp1 hx1L (Ne.symm hx1p)
      have e2 : line[ℝ, p, x2] = L2 := line_rep hl2 hp2 hx2L (Ne.symm hx2p)
      have hx2m : x2 ∈ line[ℝ, p, x1] := vert_mem (Ne.symm hx1p) hx10.symm hx20.symm
      rw [← e1, ← e2]
      exact (line_eq_of_mem (Ne.symm hx1p) (Ne.symm hx2p) (left_mem_affineSpan_pair ℝ p x1) hx2m).symm
    have hsplit := Finset.card_filter_add_card_filter_not (s := A)
      (fun L : AffineSubspace ℝ ℝ² => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)
    have hsplitR : ((A.filter (fun L => ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card : ℝ) +
        ((A.filter (fun L => ¬ ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card : ℝ) = A.card := by
      exact_mod_cast hsplit
    have hbadR : ((A.filter (fun L => ¬ ∀ x ∈ L, x ≠ p → x 0 ≠ p 0)).card : ℝ) ≤ 1 := by
      exact_mod_cast hbad
    have hS : (2 : ℝ) ≤ τ * S.card := by
      have h1 : 2 / τ ≤ (S.card : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      rw [div_le_iff₀ hτ] at h1
      linarith
    linarith
  · intro L hL
    obtain ⟨hLA, hgood⟩ := Finset.mem_filter.mp hL
    obtain ⟨h1, h2, h3⟩ := hA L hLA
    exact ⟨h1, h2, h3, hgood⟩
