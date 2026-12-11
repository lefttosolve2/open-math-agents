import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Powerset

/-!
Step H3 of layout 13 in the Lam–Thiel–Swiercz elimination of the projective plane of order 10
(Erdős Problem 723, `n ≤ 11`).

Every pairwise-disjoint triple among the first nine columns of `layout` is either `{3, 6, 8}` or
`{4, 5, 8}`, and no fourth column is disjoint from all three.
-/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3
  intro s hdisj hcard
  have htriple : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p < q → q < r →
      (p = 3 ∧ q = 6 ∧ r = 8) ∨ (p = 4 ∧ q = 5 ∧ r = 8) := by
    intro p hp q hq r hr hpq hqr
    have hpq' := hdisj p hp q hq hpq.ne
    have hpr' := hdisj p hp r hr (hpq.trans hqr).ne
    have hqr' := hdisj q hq r hr hqr.ne
    fin_cases p <;> fin_cases q <;> fin_cases r <;>
      first
      | exact absurd hpq (by decide)
      | exact absurd hqr (by decide)
      | (left; decide)
      | (right; decide)
      | (exfalso; revert hpq'; decide)
      | (exfalso; revert hpr'; decide)
      | (exfalso; revert hqr'; decide)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
  have h3 : ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s, p < q ∧ q < r := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact ⟨a, ha, b, hb, c, hc, h1, h3⟩
    · exact ⟨a, ha, c, hc, b, hb, h2, h3⟩
    · exact absurd (h1.trans h3) h2.asymm
    · exact ⟨c, hc, a, ha, b, hb, h2, h1⟩
    · exact ⟨b, hb, a, ha, c, hc, h1, h2⟩
    · exact absurd (h1.trans h2) h3.asymm
    · exact ⟨b, hb, c, hc, a, ha, h3, h2⟩
    · exact ⟨c, hc, b, hb, a, ha, h3, h1⟩
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr⟩ := h3
  rcases htriple p hp q hq r hr hpq hqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => by rcases hx with rfl | rfl | rfl <;> assumption⟩
    by_contra hnot
    push Not at hnot
    have h3 := hdisj 3 hp x hx (Ne.symm hnot.1)
    have h6 := hdisj 6 hq x hx (Ne.symm hnot.2.1)
    have h8 := hdisj 8 hr x hx (Ne.symm hnot.2.2)
    fin_cases x <;> first | (revert h3; decide) | (revert h6; decide) | (revert h8; decide)
  · right
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => by rcases hx with rfl | rfl | rfl <;> assumption⟩
    by_contra hnot
    push Not at hnot
    have h4 := hdisj 4 hp x hx (Ne.symm hnot.1)
    have h5 := hdisj 5 hq x hx (Ne.symm hnot.2.1)
    have h8 := hdisj 8 hr x hx (Ne.symm hnot.2.2)
    fin_cases x <;> first | (revert h4; decide) | (revert h5; decide) | (revert h8; decide)
