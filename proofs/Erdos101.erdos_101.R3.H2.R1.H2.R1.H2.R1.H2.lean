import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- Distinct horizontal four-point lines are disjoint, and each holds four points of S.

open EuclideanGeometry
open scoped Classical

namespace OMAProofC101K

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

end OMAProofC101K

open OMAProofC101K

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro S A hA
  let t : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L)
  have ht : ∀ L ∈ A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1),
      (t L).card = 4 := fun L hL => card_filter_four (hA L (Finset.mem_filter.mp hL).1)
  have hdisj : ((A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1) :
      Finset _) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint t := by
    intro L hL L' hL' hne
    show Disjoint (t L) (t L')
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [t, Finset.mem_filter] at hr hr'
    obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
    obtain ⟨hLA', p', hp', q', hq', hpL', hqL', hpq', h1'⟩ :=
      Finset.mem_filter.mp (Finset.mem_coe.mp hL')
    have hLe : line[ℝ, p, q] = L := line_rep (hA L hLA) hpL hqL hpq
    have hLe' : line[ℝ, p', q'] = L' := line_rep (hA L' hLA') hpL' hqL' hpq'
    have hr1 : r 1 = p 1 := coord1 h1 (by rw [hLe]; exact hr.2)
    have hr1' : r 1 = p' 1 := coord1 h1' (by rw [hLe']; exact hr'.2)
    apply hne
    rw [← hLe, ← hLe']
    have hp'm : p' ∈ line[ℝ, p, q] := horiz_mem hpq h1 (by linarith)
    have hq'm : q' ∈ line[ℝ, p, q] := horiz_mem hpq h1 (by linarith)
    exact (line_eq_of_mem hpq hpq' hp'm hq'm).symm
  have hsub : (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).biUnion t
      ⊆ S := by
    intro x hx
    simp only [Finset.mem_biUnion, t, Finset.mem_filter] at hx
    obtain ⟨_, _, hxS, _⟩ := hx
    exact hxS
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul] at h
  omega
