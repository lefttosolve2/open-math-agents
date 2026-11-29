import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3
-- Credit: @heftystepon123-bit

open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H1 := by
  intro B p a b c₁ d hp ha hb hc hd hab hcd hne hp1 hp2
  have hdisj : ∀ {x : ℝ²}, x ∈ B → x ∈ line[ℝ, a, b] → x ∈ line[ℝ, c₁, d] → False :=
    fun hx hx1 hx2 => hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hx1 (fun h => hp (h ▸ hx))).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hx2 (fun h => hp (h ▸ hx))))
  have hac : a ≠ c₁ := fun h => hdisj ha (left_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have had : a ≠ d := fun h => hdisj ha (left_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  have hbc : b ≠ c₁ := fun h => hdisj hb (right_mem_affineSpan_pair ℝ a b) (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have hbd : b ≠ d := fun h => hdisj hb (right_mem_affineSpan_pair ℝ a b) (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  simp [card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
