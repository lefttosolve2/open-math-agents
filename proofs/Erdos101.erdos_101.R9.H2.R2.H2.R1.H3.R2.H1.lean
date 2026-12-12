import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2
open Finset

-- Step Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R2.H2.R1.H3.R2

/-! Greedy argument by induction on the size of T. Pick x in T. At most 25 points of T are x or share a neighbour with x, by the degree bound 5 (applied twice) and symmetry. Delete them, recurse, and add x. -/

open scoped Classical in
theorem OMA.p7_main {α : Type} (V : Finset α) (R : α → α → Prop)
    (hS : ∀ x ∈ V, ∀ y ∈ V, R x y → R y x)
    (hD : ∀ x ∈ V, (V.filter (R x)).card ≤ 5) :
    ∀ N : ℕ, ∀ T : Finset α, T.card ≤ N → T ⊆ V →
    ∃ U ⊆ T, T.card ≤ 25 * U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ z ∈ V, R x z → ¬ R y z := by
  intro N
  induction N with
  | zero =>
    intro T hT _
    have hT0 : T = ∅ := card_eq_zero.1 (Nat.le_zero.1 hT)
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp [hT0]
    · simp
  | succ n ih =>
    intro T hT hTV
    rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨∅, empty_subset _, by simp [h], by simp⟩
    have hxB : x ∈ T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z) :=
      mem_filter.2 ⟨hx, Or.inl rfl⟩
    have hBc : (T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z)).card ≤ 25 := by
      rcases (V.filter (R x)).eq_empty_or_nonempty with h0 | ⟨z0, hz0⟩
      · have hsub : T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z) ⊆ {x} := by
          intro y hy
          rcases (mem_filter.1 hy).2 with h | ⟨z, hz, hxz, _⟩
          · simp [h]
          · exfalso
            have hm : z ∈ V.filter (R x) := mem_filter.2 ⟨hz, hxz⟩
            rw [h0] at hm
            simp at hm
        calc _ ≤ ({x} : Finset α).card := card_le_card hsub
          _ ≤ 25 := by simp
      · have hz0' := mem_filter.1 hz0
        have hsub : T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z) ⊆
            (V.filter (R x)).biUnion (fun z => V.filter (R z)) := by
          intro y hy
          rw [mem_biUnion]
          rcases mem_filter.1 hy with ⟨hyT, h | ⟨z, hz, hxz, hyz⟩⟩
          · refine ⟨z0, hz0, mem_filter.2 ⟨hTV hyT, ?_⟩⟩
            rw [h]
            exact hS x (hTV hx) z0 hz0'.1 hz0'.2
          · exact ⟨z, mem_filter.2 ⟨hz, hxz⟩,
              mem_filter.2 ⟨hTV hyT, hS y (hTV hyT) z hz hyz⟩⟩
        calc _ ≤ _ := card_le_card hsub
          _ ≤ ∑ z ∈ V.filter (R x), (V.filter (R z)).card := card_biUnion_le
          _ ≤ (V.filter (R x)).card • 5 := by
              apply sum_le_card_nsmul
              intro z hz
              exact hD z (mem_filter.1 hz).1
          _ ≤ 5 * 5 := by
              rw [smul_eq_mul]
              exact Nat.mul_le_mul_right 5 (hD x (hTV hx))
          _ = 25 := by norm_num
    have hBT : T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z) ⊆ T := filter_subset _ _
    have hsplit := card_sdiff_add_card_eq_card hBT
    have hBpos : 0 < (T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z)).card :=
      card_pos.2 ⟨x, hxB⟩
    obtain ⟨U', hU'sub, hcard, hdisj⟩ :=
      ih (T \ T.filter (fun y => y = x ∨ ∃ z ∈ V, R x z ∧ R y z)) (by omega)
        (sdiff_subset.trans hTV)
    have hxU' : x ∉ U' := by
      intro h
      exact (mem_sdiff.1 (hU'sub h)).2 hxB
    refine ⟨insert x U', insert_subset hx (hU'sub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hxU']
      omega
    · intro a ha b hb hab z hz hraz hrbz
      rw [mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hab (ha.trans hb.symm)
      · rw [ha] at hraz
        have hb' := mem_sdiff.1 (hU'sub hb)
        exact hb'.2 (mem_filter.2 ⟨hb'.1, Or.inr ⟨z, hz, hraz, hrbz⟩⟩)
      · rw [hb] at hrbz
        have ha' := mem_sdiff.1 (hU'sub ha)
        exact ha'.2 (mem_filter.2 ⟨ha'.1, Or.inr ⟨z, hz, hrbz, hraz⟩⟩)
      · exact hdisj a ha b hb hab z hz hraz hrbz

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R1_H3_R2.H1 := by
  intro α V T R hTV hS hD
  exact OMA.p7_main V R hS hD T.card T le_rfl hTV
