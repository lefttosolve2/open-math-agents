import OMAReductions.R_Erdos20_erdos_20_R2

-- Step Erdos20.erdos_20.R2.H1
-- Credit: @xor2k

open scoped Classical

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2.H1 := by
  intro α n r F hn hr hunif hcard
  have hr_pos : 0 < r := by omega
  let U : Finset α := F.biUnion id
  let score : Finset α → ℕ := fun S => r ^ S.card * (F.filter (fun A => S ⊆ A)).card
  let cand : Finset (Finset α) := U.powerset
  have hcand_ne : cand.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset U)⟩
  let maxScore : ℕ := (cand.image score).max' (hcand_ne.image score)
  let top : Finset (Finset α) := cand.filter (fun S => score S = maxScore)
  have htop_ne : top.Nonempty := by
    obtain ⟨S, hSc, hSmax⟩ := Finset.mem_image.mp (Finset.max'_mem (cand.image score) (hcand_ne.image score))
    exact ⟨S, Finset.mem_filter.mpr ⟨hSc, hSmax⟩⟩
  let maxCard : ℕ := (top.image Finset.card).max' (htop_ne.image Finset.card)
  obtain ⟨S, hStop, hScard_max⟩ := Finset.mem_image.mp
    (Finset.max'_mem (top.image Finset.card) (htop_ne.image Finset.card))
  obtain ⟨hScand, hSscore⟩ := Finset.mem_filter.mp hStop
  have hscore_le : ∀ S' ∈ cand, score S' ≤ score S := fun S' hS' => by
    rw [hSscore]
    exact Finset.le_max' (cand.image score) _ (Finset.mem_image_of_mem score hS')
  have hcard_le : ∀ S' ∈ cand, score S' = score S → S'.card ≤ S.card := fun S' hS' heq => by
    rw [hScard_max]
    exact Finset.le_max' (top.image Finset.card) _
      (Finset.mem_image_of_mem Finset.card (Finset.mem_filter.mpr ⟨hS', heq.trans hSscore⟩))
  have hS_gt : r ^ n < score S := by
    have h0 : score ∅ ≤ score S := hscore_le ∅ (Finset.mem_powerset.mpr (Finset.empty_subset U))
    have h0eq : score ∅ = F.card := by simp [score]
    omega
  set F_S : Finset (Finset α) := F.filter (fun A => S ⊆ A)
  have hS_lt_n : S.card < n := by
    by_contra hge
    have hge' : n ≤ S.card := by omega
    have hFS_le1 : F_S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBF, hSB⟩ := Finset.mem_filter.mp hB
      have hAe : S = A := Finset.eq_of_subset_of_card_le hSA (by rw [hunif A hAF]; omega)
      have hBe : S = B := Finset.eq_of_subset_of_card_le hSB (by rw [hunif B hBF]; omega)
      exact hAe.symm.trans hBe
    have hF_S_pos : 0 < F_S.card := by
      by_contra h0
      have h0' : F_S.card = 0 := by omega
      have : score S = 0 := by dsimp only [score]; rw [show F.filter (fun A => S ⊆ A) = F_S from rfl, h0']; simp
      omega
    obtain ⟨A, hAF_S⟩ := Finset.card_pos.mp hF_S_pos
    obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hAF_S
    have hSle : S.card ≤ n := (Finset.card_le_card hSA).trans (hunif A hAF).le
    have hSeq : S.card = n := by omega
    have hsc_le : score S ≤ r ^ n := by
      calc score S = r ^ S.card * F_S.card := rfl
        _ ≤ r ^ n * 1 := by rw [hSeq]; exact Nat.mul_le_mul_left _ hFS_le1
        _ = r ^ n := mul_one _
    omega
  set G : Finset (Finset α) := F_S.image (fun A => A \ S)
  have hinj_sdiff : Set.InjOn (fun A : Finset α => A \ S) (F_S : Set (Finset α)) := by
    intro A hA B hB heq
    have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
    have hSB : S ⊆ B := (Finset.mem_filter.mp hB).2
    dsimp only at heq
    rw [← Finset.sdiff_union_of_subset hSA, ← Finset.sdiff_union_of_subset hSB, heq]
  have hG_card : G.card = F_S.card := Finset.card_image_of_injOn hinj_sdiff
  refine ⟨S, hS_lt_n, ?_, ?_, ?_⟩
  · have hpow_split : r ^ n = r ^ S.card * r ^ (n - S.card) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hS_lt_n)]
    have hmul_lt : r ^ S.card * r ^ (n - S.card) < r ^ S.card * G.card := by
      rw [← hpow_split, hG_card]; exact hS_gt
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  · intro B hB
    obtain ⟨A, hAF_S, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hAF_S
    exact ⟨by rw [Finset.card_sdiff_of_subset hSA, hunif A hAF], Finset.disjoint_sdiff⟩
  · intro T hT
    by_cases hdisj : Disjoint S T
    · have hfilter_eq : (G.filter (fun B => T ⊆ B)).card = (F.filter (fun A => S ∪ T ⊆ A)).card := by
        refine Finset.card_bij (fun B _ => B ∪ S) ?_ ?_ ?_
        · intro B hB
          obtain ⟨hBG, hTB⟩ := Finset.mem_filter.mp hB
          obtain ⟨A, hAF_S, rfl⟩ := Finset.mem_image.mp hBG
          obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hAF_S
          rw [Finset.sdiff_union_of_subset hSA]
          exact Finset.mem_filter.mpr ⟨hAF, Finset.union_subset hSA (hTB.trans Finset.sdiff_subset)⟩
        · intro B₁ hB₁ B₂ hB₂ heq
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB₁).1
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB₂).1
          have h1 : (A₁ \ S ∪ S) \ S = A₁ \ S := Finset.union_sdiff_cancel_right Finset.disjoint_sdiff.symm
          have h2 : (A₂ \ S ∪ S) \ S = A₂ \ S := Finset.union_sdiff_cancel_right Finset.disjoint_sdiff.symm
          rw [← h1, ← h2, heq]
        · intro A hA
          obtain ⟨hAF, hSTA⟩ := Finset.mem_filter.mp hA
          have hSA : S ⊆ A := Finset.subset_union_left.trans hSTA
          have hTA : T ⊆ A := Finset.subset_union_right.trans hSTA
          refine ⟨A \ S, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hAF, hSA⟩), ?_⟩,
            Finset.sdiff_union_of_subset hSA⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hTA hx, fun hxS => Finset.disjoint_left.mp hdisj hxS hx⟩
      by_cases hST_empty : (F.filter (fun A => S ∪ T ⊆ A)).card = 0
      · rw [hfilter_eq, hST_empty, mul_zero, hG_card]
        by_contra h0; have h0' : F_S.card = 0 := by omega
        have : score S = 0 := by dsimp only [score]; rw [show F.filter (fun A => S ⊆ A) = F_S from rfl, h0']; simp
        omega
      · obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hST_empty)
        obtain ⟨hA₀F, hSTA₀⟩ := Finset.mem_filter.mp hA₀
        have hST_cand : S ∪ T ∈ cand := by
          rw [Finset.mem_powerset]
          exact hSTA₀.trans (Finset.subset_biUnion_of_mem id hA₀F)
        have hST_card : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
        have hT_pos : 0 < T.card := Finset.card_pos.mpr hT
        have hST_lt : score (S ∪ T) < score S := by
          have hle := hscore_le (S ∪ T) hST_cand
          have hne : score (S ∪ T) ≠ score S := fun heq => by
            have := hcard_le (S ∪ T) hST_cand heq
            omega
          omega
        have hmul_lt : r ^ S.card * (r ^ T.card * (G.filter (fun B => T ⊆ B)).card) < r ^ S.card * G.card := by
          calc r ^ S.card * (r ^ T.card * (G.filter (fun B => T ⊆ B)).card)
              = r ^ (S.card + T.card) * (F.filter (fun A => S ∪ T ⊆ A)).card := by
                rw [pow_add, mul_assoc, hfilter_eq]
            _ = score (S ∪ T) := by dsimp only [score]; rw [hST_card]
            _ < score S := hST_lt
            _ = r ^ S.card * G.card := by dsimp only [score]; rw [hG_card]
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
    · have hemp : G.filter (fun B => T ⊆ B) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B hB hTB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
        exact hdisj (Finset.disjoint_of_subset_right hTB Finset.disjoint_sdiff)
      rw [hemp, Finset.card_empty, mul_zero, hG_card]
      by_contra h0; have h0' : F_S.card = 0 := by omega
      have : score S = 0 := by dsimp only [score]; rw [show F.filter (fun A => S ⊆ A) = F_S from rfl, h0']; simp
      omega
