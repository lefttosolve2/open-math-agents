import OMAReductions.R_Erdos101_erdos_101_R22_H2_R4

-- Step Erdos101.erdos_101.R22.H2.R4.H2
-- Two points with distinct abscissas determine the slope and the intercept. For a point u, the
-- four-point lines through u give pairwise disjoint three-element sets of other points of P.

namespace A9Erdos101StarCap

open Finset

lemma uniq (P L₄ : Finset (ℝ × ℝ)) (hinj : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → u.1 ≠ v.1) :
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ∀ l1 ∈ L₄, ∀ l2 ∈ L₄,
        u.2 = l1.1 * u.1 + l1.2 → v.2 = l1.1 * v.1 + l1.2 →
        u.2 = l2.1 * u.1 + l2.2 → v.2 = l2.1 * v.1 + l2.2 → l1 = l2 := by
  intro u hu v hv huv l1 _ l2 _ h1 h2 h3 h4
  have hx : u.1 - v.1 ≠ 0 := sub_ne_zero.mpr (hinj u hu v hv huv)
  have hm : l1.1 = l2.1 := by
    have : l1.1 * (u.1 - v.1) = l2.1 * (u.1 - v.1) := by linear_combination h2 - h1 + h3 - h4
    exact mul_right_cancel₀ hx this
  have hb : l1.2 = l2.2 := by
    rw [hm] at h1
    linarith
  exact Prod.ext hm hb

end A9Erdos101StarCap

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R4.H2 := by
  intro P L₄ hinj hcard
  have hU := A9Erdos101StarCap.uniq P L₄ hinj
  refine ⟨hU, ?_⟩
  intro u hu
  set D := L₄.filter (fun l => u.2 = l.1 * u.1 + l.2) with hD
  let A : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => (P.filter (fun w => w.2 = l.1 * w.1 + l.2)).erase u
  have hA3 : ∀ l ∈ D, (A l).card = 3 := by
    intro l hl
    rw [Finset.mem_filter] at hl
    have hmem : u ∈ P.filter (fun w => w.2 = l.1 * w.1 + l.2) := Finset.mem_filter.2 ⟨hu, hl.2⟩
    have := Finset.card_erase_of_mem hmem
    rw [hcard l hl.1] at this
    simpa [A] using this
  have hdisj : (D : Set (ℝ × ℝ)).PairwiseDisjoint A := by
    intro l1 hl1 l2 hl2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [A, Finset.mem_erase, Finset.mem_filter] at hv1 hv2
    have hl1' := Finset.mem_filter.1 (Finset.mem_coe.1 hl1)
    have hl2' := Finset.mem_filter.1 (Finset.mem_coe.1 hl2)
    exact hne (hU u hu v hv1.2.1 (Ne.symm hv1.1) l1 hl1'.1 l2 hl2'.1 hl1'.2 hv1.2.2 hl2'.2 hv2.2.2)
  have hsub : D.biUnion A ⊆ P.erase u := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨l, _, hv⟩ := hv
    simp only [A, Finset.mem_erase, Finset.mem_filter] at hv
    exact Finset.mem_erase.2 ⟨hv.1, hv.2.1⟩
  have h1 : (D.biUnion A).card = ∑ l ∈ D, (A l).card := Finset.card_biUnion hdisj
  have h2 : ∑ l ∈ D, (A l).card = ∑ _l ∈ D, 3 := Finset.sum_congr rfl hA3
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hu] at h3
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega
