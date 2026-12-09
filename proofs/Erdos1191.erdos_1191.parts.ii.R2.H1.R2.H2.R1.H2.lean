import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1

/-! Turan thinning proof for Erdos1191.erdos_1191.parts.ii.R2.H1.R2.H2.R1.H2. -/

private lemma turan_weighted (adj : ℕ → ℕ → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) :
    ∀ n : ℕ, ∀ W : Finset ℕ, W.card = n →
      ∃ T ⊆ W, (∀ a ∈ T, ∀ b ∈ T, ¬ adj a b) ∧
        W.card ^ 2 ≤ T.card * ∑ x ∈ W, ((W.filter (adj x)).card + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hn
    rcases W.eq_empty_or_nonempty with rfl | hW
    · refine ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨v, hvW, hvmin⟩ := W.exists_min_image (fun x => (W.filter (adj x)).card + 1) hW
      let B := insert v (W.filter (adj v))
      let s := B.card
      let W' := W \ B
      have hB_sub : B ⊆ W := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hvW
        · exact (Finset.mem_filter.mp hu).1
      have hv_not_N : v ∉ W.filter (adj v) := by
        intro hvN
        exact hirr v (Finset.mem_filter.mp hvN).2
      have hs_eq : s = (W.filter (adj v)).card + 1 :=
        Finset.card_insert_of_notMem hv_not_N
      have hs_pos : 0 < s := by omega
      have hW_card : W'.card + s = W.card :=
        Finset.card_sdiff_add_card_eq_card hB_sub
      have hB_min : ∀ u ∈ B, s ≤ (W.filter (adj u)).card + 1 := by
        intro u hu
        rw [hs_eq]
        exact hvmin u (hB_sub hu)
      have hsumB : s * s ≤ ∑ u ∈ B, ((W.filter (adj u)).card + 1) := by
        calc s * s = ∑ _u ∈ B, s := (Finset.sum_const_nat (fun _ _ => rfl)).symm
          _ ≤ ∑ u ∈ B, ((W.filter (adj u)).card + 1) := Finset.sum_le_sum hB_min
      have hsplit : (∑ u ∈ W', ((W.filter (adj u)).card + 1)) +
          ∑ u ∈ B, ((W.filter (adj u)).card + 1) =
          ∑ u ∈ W, ((W.filter (adj u)).card + 1) :=
        Finset.sum_sdiff hB_sub
      rcases W'.eq_empty_or_nonempty with hW'empty | hW'ne
      · have hs_full : s = W.card := by
          rw [hW'empty, Finset.card_empty, zero_add] at hW_card
          exact hW_card
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hvW, ?_, ?_⟩
        · intro a ha b hb
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact hirr v
        · simp only [Finset.card_singleton, one_mul]
          calc W.card ^ 2 = s * s := by rw [← hs_full, sq]
            _ ≤ ∑ u ∈ B, ((W.filter (adj u)).card + 1) := hsumB
            _ ≤ ∑ u ∈ W, ((W.filter (adj u)).card + 1) := by omega
      · have hW'_lt : W'.card < n := by omega
        obtain ⟨T', hT'sub, hT'ind, hT'sq⟩ := ih W'.card hW'_lt W' rfl
        have hW'sub : W' ⊆ W := Finset.sdiff_subset
        have hdrop : ∑ u ∈ W', ((W'.filter (adj u)).card + 1) ≤
            ∑ u ∈ W', ((W.filter (adj u)).card + 1) := by
          refine Finset.sum_le_sum fun u _ => Nat.succ_le_succ ?_
          exact Finset.card_le_card (Finset.filter_subset_filter _ hW'sub)
        let D' := ∑ u ∈ W', ((W'.filter (adj u)).card + 1)
        let D := ∑ u ∈ W, ((W.filter (adj u)).card + 1)
        have hD'_pos : 1 ≤ D' := by
          obtain ⟨w, hw⟩ := hW'ne
          have h1 : 1 ≤ (W'.filter (adj w)).card + 1 := by omega
          have h2 : (W'.filter (adj w)).card + 1 ≤ ∑ u ∈ W', ((W'.filter (adj u)).card + 1) :=
            Finset.single_le_sum (f := fun u => (W'.filter (adj u)).card + 1)
              (fun _ _ => Nat.zero_le _) hw
          dsimp only [D']
          exact h1.trans h2
        have hD_step : D' + s * s ≤ D := by
          dsimp only [D', D]
          omega
        have hv_not_W' : v ∉ W' := by
          intro hvW'
          exact (Finset.mem_sdiff.mp hvW').2 (Finset.mem_insert_self v _)
        have hv_not_T' : v ∉ T' := fun hvT' => hv_not_W' (hT'sub hvT')
        let T := insert v T'
        refine ⟨T, Finset.insert_subset_iff.mpr ⟨hvW, hT'sub.trans hW'sub⟩, ?_, ?_⟩
        · intro a ha b hb
          have hno : ∀ x ∈ T', ¬ adj v x := by
            intro x hx hadj
            have hxW' : x ∈ W' := hT'sub hx
            have hxW : x ∈ W := hW'sub hxW'
            exact (Finset.mem_sdiff.mp hxW').2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxW, hadj⟩))
          rcases Finset.mem_insert.mp ha with ha_eq | ha' <;>
            rcases Finset.mem_insert.mp hb with hb_eq | hb'
          · rw [ha_eq, hb_eq]; exact hirr v
          · rw [ha_eq]; exact hno b hb'
          · rw [hb_eq]; intro hadj; exact hno a ha' (hsym a v hadj)
          · exact hT'ind a ha' b hb'
        · let d := D - s * s
          have hd_pos : 0 < d := by omega
          have hd_eq : d + s * s = D := by omega
          have hD'_le : D' ≤ d := by omega
          have hT_card : T.card = T'.card + 1 :=
            Finset.card_insert_of_notMem hv_not_T'
          have h1 : W'.card ^ 2 ≤ T'.card * d :=
            hT'sq.trans (Nat.mul_le_mul_left _ hD'_le)
          have hmul : d * W.card ^ 2 ≤ d * (T.card * D) := by
            have h1z : (W'.card : ℤ) ^ 2 ≤ (T'.card : ℤ) * (d : ℤ) := by
              exact_mod_cast h1
            have hDz : (d : ℤ) + (s : ℤ) * (s : ℤ) = (D : ℤ) := by
              exact_mod_cast hd_eq
            have hWz : (W.card : ℤ) = (W'.card : ℤ) + (s : ℤ) := by
              exact_mod_cast hW_card.symm
            have hTz : (T.card : ℤ) = (T'.card : ℤ) + 1 := by
              exact_mod_cast hT_card
            have hprod : 0 ≤ (D : ℤ) * ((T'.card : ℤ) * (d : ℤ) - (W'.card : ℤ) ^ 2) :=
              mul_nonneg (Int.natCast_nonneg D) (sub_nonneg.mpr h1z)
            have hsq : 0 ≤ ((d : ℤ) - (W'.card : ℤ) * (s : ℤ)) ^ 2 := sq_nonneg _
            have hid : (d : ℤ) * ((T.card : ℤ) * (D : ℤ)) - (d : ℤ) * (W.card : ℤ) ^ 2 =
                (D : ℤ) * ((T'.card : ℤ) * (d : ℤ) - (W'.card : ℤ) ^ 2) +
                ((d : ℤ) - (W'.card : ℤ) * (s : ℤ)) ^ 2 := by
              rw [hWz, hTz, ← hDz]
              ring
            zify
            linarith
          exact Nat.le_of_mul_le_mul_left hmul hd_pos

private abbrev diffConflict (F : Finset ℕ) (u v : ℕ) : Prop :=
  (u < v ∧ v - u ∈ F) ∨ (v < u ∧ u - v ∈ F)

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2_H2_R1.H2 := by
  intro S F k hSidon hF
  have hsym : ∀ x y, diffConflict F x y → diffConflict F y x := by
    intro x y h
    dsimp only [diffConflict] at h ⊢
    tauto
  have hirr : ∀ x, ¬ diffConflict F x x := by
    intro x h
    dsimp only [diffConflict] at h
    omega
  obtain ⟨T, hTsub, hTind, hTsq⟩ := turan_weighted (diffConflict F) hsym hirr S.card S rfl
  let E := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.1 - p.2 ∈ F)
  have hE_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) E := by
    intro ⟨a, b⟩ hab ⟨u, v⟩ huv heq
    dsimp only [E] at hab huv
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab huv
    rcases hab with ⟨⟨ha, hb⟩, hba, -⟩
    rcases huv with ⟨⟨hu, hv⟩, hvu, -⟩
    have hsum : a + v = u + b := by omega
    rcases hSidon a ha v hv u hu b hb hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  have hE_img : E.image (fun p : ℕ × ℕ => p.1 - p.2) ⊆ F := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
    exact (Finset.mem_filter.mp hab).2.2
  have hE_le : E.card ≤ F.card := by
    calc E.card = (E.image (fun p : ℕ × ℕ => p.1 - p.2)).card :=
          (Finset.card_image_of_injOn hE_inj).symm
      _ ≤ F.card := Finset.card_le_card hE_img
  have hE_card_sum : E.card = ∑ x ∈ S, ∑ y ∈ S, if y < x ∧ x - y ∈ F then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
  have hflip_sum : (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ y - x ∈ F then 1 else 0) = E.card := by
    rw [Finset.sum_comm, hE_card_sum]
  have hdeg_split : ∀ x ∈ S, (S.filter (diffConflict F x)).card =
      (∑ y ∈ S, if x < y ∧ y - x ∈ F then 1 else 0) +
        ∑ y ∈ S, if y < x ∧ x - y ∈ F then 1 else 0 := by
    intro x _
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [diffConflict]
    by_cases h1 : x < y ∧ y - x ∈ F <;> by_cases h2 : y < x ∧ x - y ∈ F
    · omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hdeg_sum : ∑ x ∈ S, (S.filter (diffConflict F x)).card = 2 * E.card := by
    calc ∑ x ∈ S, (S.filter (diffConflict F x)).card
        = ∑ x ∈ S, ((∑ y ∈ S, if x < y ∧ y - x ∈ F then 1 else 0) +
            ∑ y ∈ S, if y < x ∧ x - y ∈ F then 1 else 0) :=
          Finset.sum_congr rfl hdeg_split
      _ = (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ y - x ∈ F then 1 else 0) +
            ∑ x ∈ S, ∑ y ∈ S, if y < x ∧ x - y ∈ F then 1 else 0 :=
          Finset.sum_add_distrib
      _ = E.card + E.card := by rw [hflip_sum, hE_card_sum]
      _ = 2 * E.card := by ring
  have hD_eq : ∑ x ∈ S, ((S.filter (diffConflict F x)).card + 1) = 2 * E.card + S.card := by
    rw [Finset.sum_add_distrib, hdeg_sum]
    simp
  have hD_le : ∑ x ∈ S, ((S.filter (diffConflict F x)).card + 1) ≤ S.card * (2 * k + 1) := by
    rw [hD_eq]
    nlinarith
  refine ⟨T, hTsub, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · omega
    · have hmul : S.card * S.card ≤ (T.card * (2 * k + 1)) * S.card := by
        calc S.card * S.card = S.card ^ 2 := (sq S.card).symm
          _ ≤ T.card * ∑ x ∈ S, ((S.filter (diffConflict F x)).card + 1) := hTsq
          _ ≤ T.card * (S.card * (2 * k + 1)) := Nat.mul_le_mul_left _ hD_le
          _ = (T.card * (2 * k + 1)) * S.card := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
  · intro a ha b hb hba hmem
    exact hTind a ha b hb (Or.inr ⟨hba, hmem⟩)
