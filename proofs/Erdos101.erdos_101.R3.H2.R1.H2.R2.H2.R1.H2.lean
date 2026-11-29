import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1
-- Credit: @dogaozden
-- Each counted line is the horizontal line through its chosen point of S0, so choosing that point is injective.

open EuclideanGeometry
open scoped Classical

namespace OMAProofC101H

lemma line_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  have hd := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd ⊢
  apply Submodule.eq_of_le_of_finrank_eq hd
  rw [finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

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

end OMAProofC101H

open OMAProofC101H

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro S0 S1 hdisj A
  have key : ∀ L ∈ A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1),
      ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1 :=
    fun L hL => (Finset.mem_filter.mp hL).2
  choose! f hf using key
  apply Finset.card_le_card_of_injOn f
  · intro L hL
    exact (hf L hL).1
  · intro L hL L' hL' heq
    obtain ⟨hp, q, hq, hLq, h1⟩ := hf L hL
    obtain ⟨hp', q', hq', hLq', h1'⟩ := hf L' hL'
    rw [hLq, hLq', ← heq]
    rw [← heq] at h1'
    have hpq : f L ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq)
    have hpq' : f L ≠ q' := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq')
    exact (line_eq_of_mem hpq hpq' (left_mem_affineSpan_pair ℝ (f L) q)
      (horiz_mem hpq h1 h1')).symm
