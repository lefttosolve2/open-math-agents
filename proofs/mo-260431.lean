import OMAStatements.S_mo_260431

/-!
# Proof for `mo-260431`

We prove that the VC dimension of the family `D` of subintervals of `[0, 1]`
and their complements in `[0, 1]` is `3`:
- `{0, 1/2, 1}` is shattered by `D`.
- No `4`-element subset `P ⊆ [0, 1]` is shattered by `D`, because ordering four
  elements `x₀ < x₁ < x₂ < x₃` in `P` and taking `Q = {x₀, x₂}` violates order
  convexity of both `s` (at `x₁`) and `[0, 1] \ s` (at `x₂`).
-/

namespace OMA.P_mo_260431

open OMA.S_mo_260431

private lemma icc_mem_D {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : Set.Icc a b ∈ D := by
  refine ⟨fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩, Or.inl Set.ordConnected_Icc⟩

private lemma singleton_mem_D {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : ({a} : Set ℝ) ∈ D := by
  refine ⟨Set.singleton_subset_iff.mpr ha, Or.inl Set.ordConnected_singleton⟩

private lemma four_ordered_of_card_ge_four {P : Finset ℝ} (hcard : 4 ≤ P.card) :
    ∃ x₀ x₁ x₂ x₃ : ℝ, x₀ ∈ P ∧ x₁ ∈ P ∧ x₂ ∈ P ∧ x₃ ∈ P ∧
      x₀ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ := by
  have h1 : 0 < P.card := Nat.lt_of_lt_of_le (by decide) hcard
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (P.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp h2
  have hb : b ∈ P := (Finset.mem_erase.mp hb').2
  have hba : b ≠ a := (Finset.mem_erase.mp hb').1
  have h3 : 0 < ((P.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp h3
  have hc_erase_a : c ∈ P.erase a := (Finset.mem_erase.mp hc').2
  have hc : c ∈ P := (Finset.mem_erase.mp hc_erase_a).2
  have hca : c ≠ a := (Finset.mem_erase.mp hc_erase_a).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
  have h4 : 0 < (((P.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc', Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd'⟩ := Finset.card_pos.mp h4
  have hd_erase_b : d ∈ (P.erase a).erase b := (Finset.mem_erase.mp hd').2
  have hd_erase_a : d ∈ P.erase a := (Finset.mem_erase.mp hd_erase_b).2
  have hd : d ∈ P := (Finset.mem_erase.mp hd_erase_a).2
  have hda : d ≠ a := (Finset.mem_erase.mp hd_erase_a).1
  have hdb : d ≠ b := (Finset.mem_erase.mp hd_erase_b).1
  have hdc : d ≠ c := (Finset.mem_erase.mp hd').1
  have two : ∃ u v, u ∈ P ∧ v ∈ P ∧ u < v ∧ (c ≠ u ∧ c ≠ v) ∧ (d ≠ u ∧ d ≠ v) := by
    rcases lt_or_gt_of_ne hba.symm with hab | hab
    · exact ⟨a, b, ha, hb, hab, ⟨hca, hcb⟩, ⟨hda, hdb⟩⟩
    · exact ⟨b, a, hb, ha, hab, ⟨hcb, hca⟩, ⟨hdb, hda⟩⟩
  rcases two with ⟨u, v, hu, hv, huv, ⟨hcu, hcv⟩, ⟨hdu, hdv⟩⟩
  have three : ∃ x y z, x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ x < y ∧ y < z ∧
      d ≠ x ∧ d ≠ y ∧ d ≠ z := by
    rcases lt_or_gt_of_ne hcu with hcu_lt | huc_lt
    · exact ⟨c, u, v, hc, hu, hv, hcu_lt, huv, hdc, hdu, hdv⟩
    · rcases lt_or_gt_of_ne hcv with hcv_lt | hvc_lt
      · exact ⟨u, c, v, hu, hc, hv, huc_lt, hcv_lt, hdu, hdc, hdv⟩
      · exact ⟨u, v, c, hu, hv, hc, huv, hvc_lt, hdu, hdv, hdc⟩
  rcases three with ⟨x, y, z, hx, hy, hz, hxy, hyz, hdx, hdy, hdz⟩
  rcases lt_or_gt_of_ne hdx with hdx_lt | hxd_lt
  · exact ⟨d, x, y, z, hd, hx, hy, hz, hdx_lt, hxy, hyz⟩
  · rcases lt_or_gt_of_ne hdy with hdy_lt | hyd_lt
    · exact ⟨x, d, y, z, hx, hd, hy, hz, hxd_lt, hdy_lt, hyz⟩
    · rcases lt_or_gt_of_ne hdz with hdz_lt | hzd_lt
      · exact ⟨x, y, d, z, hx, hy, hd, hz, hxy, hyd_lt, hdz_lt⟩
      · exact ⟨x, y, z, d, hx, hy, hz, hd, hxy, hyz, hzd_lt⟩

theorem solution_proof : type_of% @OMA.S_mo_260431.main := by
  have h01 : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one two_pos
  have h12 : (1 / 2 : ℝ) < 1 := div_lt_self zero_lt_one one_lt_two
  have h02 : (0 : ℝ) < 1 := zero_lt_one
  constructor
  · refine ⟨{0, 1 / 2, 1}, ?_, ?_, ?_⟩
    · have ha : (0 : ℝ) ∉ ({1 / 2, 1} : Finset ℝ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01.ne, h02.ne⟩
      have hb : (1 / 2 : ℝ) ∉ ({1} : Finset ℝ) := by
        simp only [Finset.mem_singleton]
        exact h12.ne
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton]
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨le_rfl, h02.le⟩
      · exact ⟨h01.le, h12.le⟩
      · exact ⟨h02.le, le_rfl⟩
    · intro Q hQP
      have hQ_sub : ∀ x ∈ Q, x = (0 : ℝ) ∨ x = 1 / 2 ∨ x = 1 := by
        intro x hx
        have hxP := hQP hx
        simpa only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] using hxP
      by_cases q0 : (0 : ℝ) ∈ Q <;> by_cases q1 : (1 / 2 : ℝ) ∈ Q <;> by_cases q2 : (1 : ℝ) ∈ Q
      · refine ⟨Set.Icc 0 1, icc_mem_D le_rfl le_rfl, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl | rfl⟩ <;> assumption
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact ⟨⟨le_rfl, h02.le⟩, Or.inl rfl⟩
          · exact ⟨⟨h01.le, h12.le⟩, Or.inr (Or.inl rfl)⟩
          · exact ⟨⟨h02.le, le_rfl⟩, Or.inr (Or.inr rfl)⟩
      · refine ⟨Set.Icc 0 (1 / 2), icc_mem_D le_rfl h12.le, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxI, rfl | rfl | rfl⟩
          · exact q0
          · exact q1
          · exact absurd hxI.2 (not_le_of_gt h12)
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact ⟨⟨le_rfl, h01.le⟩, Or.inl rfl⟩
          · exact ⟨⟨h01.le, le_rfl⟩, Or.inr (Or.inl rfl)⟩
          · exact absurd hx q2
      · refine ⟨Set.Icc 0 1 \ {1 / 2}, ?_, ?_⟩
        · refine ⟨fun x hx => hx.1, Or.inr ?_⟩
          have : Set.Icc (0 : ℝ) 1 \ (Set.Icc 0 1 \ {1 / 2}) = {1 / 2} := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hx, hnot⟩
              by_contra hne
              exact hnot ⟨hx, hne⟩
            · rintro rfl
              exact ⟨⟨h01.le, h12.le⟩, fun h => h.2 rfl⟩
          rw [this]
          exact Set.ordConnected_singleton
        · ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨_, hne⟩, rfl | rfl | rfl⟩
            · exact q0
            · exact absurd rfl hne
            · exact q2
          · intro hx
            rcases hQ_sub x hx with rfl | rfl | rfl
            · exact ⟨⟨⟨le_rfl, h02.le⟩, h01.ne⟩, Or.inl rfl⟩
            · exact absurd hx q1
            · exact ⟨⟨⟨h02.le, le_rfl⟩, h12.ne'⟩, Or.inr (Or.inr rfl)⟩
      · refine ⟨{0}, singleton_mem_D ⟨le_rfl, h02.le⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; exact q0
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact ⟨rfl, Or.inl rfl⟩
          · exact absurd hx q1
          · exact absurd hx q2
      · refine ⟨Set.Icc (1 / 2) 1, icc_mem_D h01.le le_rfl, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxI, rfl | rfl | rfl⟩
          · exact absurd hxI.1 (not_le_of_gt h01)
          · exact q1
          · exact q2
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact absurd hx q0
          · exact ⟨⟨le_rfl, h12.le⟩, Or.inr (Or.inl rfl)⟩
          · exact ⟨⟨h12.le, le_rfl⟩, Or.inr (Or.inr rfl)⟩
      · refine ⟨{1 / 2}, singleton_mem_D ⟨h01.le, h12.le⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; exact q1
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact absurd hx q0
          · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
          · exact absurd hx q2
      · refine ⟨{1}, singleton_mem_D ⟨h02.le, le_rfl⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; exact q2
        · intro hx
          rcases hQ_sub x hx with rfl | rfl | rfl
          · exact absurd hx q0
          · exact absurd hx q1
          · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
      · refine ⟨∅, ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, false_and, false_iff]
        intro hx
        rcases hQ_sub x hx with rfl | rfl | rfl
        · exact q0 hx
        · exact q1 hx
        · exact q2 hx
  · intro P hcard hsub hsh
    obtain ⟨x₀, x₁, x₂, x₃, hx0, hx1, hx2, hx3, h01', h12', h23'⟩ :=
      four_ordered_of_card_ge_four hcard
    have hQsub : ({x₀, x₂} : Set ℝ) ⊆ (P : Set ℝ) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hx0
      · exact hx2
    obtain ⟨s, hsD, hs_inter⟩ := hsh {x₀, x₂} hQsub
    have hx0_s : x₀ ∈ s := by
      have : x₀ ∈ s ∩ (P : Set ℝ) := by rw [hs_inter]; exact Set.mem_insert x₀ {x₂}
      exact this.1
    have hx2_s : x₂ ∈ s := by
      have : x₂ ∈ s ∩ (P : Set ℝ) := by
        rw [hs_inter]; exact Set.mem_insert_of_mem x₀ rfl
      exact this.1
    have hx1_ns : x₁ ∉ s := by
      intro hmem
      have : x₁ ∈ ({x₀, x₂} : Set ℝ) := by
        rw [← hs_inter]; exact ⟨hmem, hx1⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h
      · exact h01'.ne' h
      · exact h12'.ne h
    have hx3_ns : x₃ ∉ s := by
      intro hmem
      have : x₃ ∈ ({x₀, x₂} : Set ℝ) := by
        rw [← hs_inter]; exact ⟨hmem, hx3⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h
      · exact (h01'.trans (h12'.trans h23')).ne' h
      · exact h23'.ne' h
    rcases hsD.2 with hs_ord | hc_ord
    · exact hx1_ns (hs_ord.out hx0_s hx2_s ⟨h01'.le, h12'.le⟩)
    · have hx1_c : x₁ ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub hx1, hx1_ns⟩
      have hx3_c : x₃ ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub hx3, hx3_ns⟩
      exact (hc_ord.out hx1_c hx3_c ⟨h12'.le, h23'.le⟩).2 hx2_s

end OMA.P_mo_260431

theorem OMA.solution : type_of% @OMA.S_mo_260431.main :=
  OMA.P_mo_260431.solution_proof
