import OMAReductions.R_Erdos20_erdos_20_R2

-- Credit: @Oceanswave
/-! Maximal-link `r`-spread decomposition (`Erdos20.erdos_20.R2.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2.H1 := by
  intro α n r F hn hr hunif hcard
  let U : Finset α := F.biUnion id
  let Good : Finset (Finset α) :=
    U.powerset.filter (fun S => F.card ≤ r ^ S.card * (F.filter (fun A => S ⊆ A)).card)
  have hEmpty : (∅ : Finset α) ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset U), ?_⟩
    simp
  obtain ⟨S, hSgood, hSmax⟩ := Good.exists_max_image Finset.card ⟨∅, hEmpty⟩
  obtain ⟨hSU_pow, hSdens⟩ := Finset.mem_filter.mp hSgood
  have hSU : S ⊆ U := Finset.mem_powerset.mp hSU_pow
  have hSlt : S.card < n := by
    by_contra hge
    push Not at hge
    have hle1 : (F.filter (fun A => S ⊆ A)).card ≤ 1 := by
      refine (Finset.card_le_card (t := ({S} : Finset (Finset α))) ?_).trans (by simp)
      intro A hA
      obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
      have hAn : A.card = n := hunif A hAF
      exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hSA (by omega)).symm
    by_cases hgt : n < S.card
    · have hemp : F.filter (fun A => S ⊆ A) = ∅ := by
        ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hAF hSA
        have := Finset.card_le_card hSA
        have := hunif A hAF
        omega
      rw [hemp, Finset.card_empty, mul_zero] at hSdens
      have hpos : 0 < r ^ n := pow_pos (by omega) n
      omega
    · have hEq : S.card = n := by omega
      rw [hEq] at hSdens
      have : r ^ n * (F.filter (fun A => S ⊆ A)).card ≤ r ^ n := by
        calc r ^ n * (F.filter (fun A => S ⊆ A)).card ≤ r ^ n * 1 := Nat.mul_le_mul_left _ hle1
          _ = r ^ n := mul_one _
      omega
  let Fs := F.filter (fun A => S ⊆ A)
  let G := Fs.image (fun A => A \ S)
  have hinj : Set.InjOn (fun A : Finset α => A \ S) (Fs : Set (Finset α)) := by
    intro A1 hA1 A2 hA2 heq
    have h1 : S ⊆ A1 := (Finset.mem_filter.mp hA1).2
    have h2 : S ⊆ A2 := (Finset.mem_filter.mp hA2).2
    dsimp only at heq
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
  have hGcard : G.card = Fs.card := Finset.card_image_of_injOn hinj
  have hrSpos : 0 < r ^ S.card := pow_pos (by omega) S.card
  have hGgt : r ^ (n - S.card) < G.card := by
    have hmul : r ^ S.card * r ^ (n - S.card) < r ^ S.card * G.card := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hSlt), hGcard]
      exact lt_of_lt_of_le hcard hSdens
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hGunif : ∀ B ∈ G, B.card = n - S.card ∧ Disjoint S B := by
    intro B hB
    obtain ⟨A, hAFs, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hAFs
    exact ⟨by rw [Finset.card_sdiff_of_subset hSA, hunif A hAF], Finset.disjoint_sdiff⟩
  refine ⟨S, hSlt, hGgt, hGunif, fun T hTne => ?_⟩
  by_cases hdisj : Disjoint S T
  · by_cases hTU : T ⊆ U
    · have hST_pow : S ∪ T ∈ U.powerset := Finset.mem_powerset.mpr (Finset.union_subset hSU hTU)
      have hST_card : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
      have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
      have hnotGood : S ∪ T ∉ Good := by
        intro hmem
        have := hSmax (S ∪ T) hmem
        omega
      have hST_lt : r ^ (S ∪ T).card * (F.filter (fun A => S ∪ T ⊆ A)).card < F.card := by
        by_contra hge
        push Not at hge
        exact hnotGood (Finset.mem_filter.mpr ⟨hST_pow, hge⟩)
      have hfilt_eq : G.filter (fun B => T ⊆ B) =
          (F.filter (fun A => S ∪ T ⊆ A)).image (fun A => A \ S) := by
        ext B
        simp only [G, Fs, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨A, ⟨hAF, hSA⟩, rfl⟩, hTB⟩
          refine ⟨A, ⟨hAF, Finset.union_subset hSA (hTB.trans Finset.sdiff_subset)⟩, rfl⟩
        · rintro ⟨A, ⟨hAF, hSTA⟩, rfl⟩
          have hSA : S ⊆ A := Finset.subset_union_left.trans hSTA
          have hTA : T ⊆ A := Finset.subset_union_right.trans hSTA
          refine ⟨⟨A, ⟨hAF, hSA⟩, rfl⟩, fun x hxT => Finset.mem_sdiff.mpr ⟨hTA hxT, ?_⟩⟩
          exact fun hxS => Finset.disjoint_left.mp hdisj hxS hxT
      have hsub_Fs : (F.filter (fun A => S ∪ T ⊆ A) : Set (Finset α)) ⊆ (Fs : Set (Finset α)) :=
        fun A hA => by
          obtain ⟨hAF, hSTA⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_filter.mpr ⟨hAF, Finset.subset_union_left.trans hSTA⟩
      have hfilt_card : (G.filter (fun B => T ⊆ B)).card = (F.filter (fun A => S ∪ T ⊆ A)).card := by
        rw [hfilt_eq, Finset.card_image_of_injOn (hinj.mono hsub_Fs)]
      have hmul : r ^ S.card * (r ^ T.card * (G.filter (fun B => T ⊆ B)).card) <
          r ^ S.card * G.card := by
        rw [← mul_assoc, ← pow_add, ← hST_card, hfilt_card, hGcard]
        exact lt_of_lt_of_le hST_lt hSdens
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have hemp : G.filter (fun B => T ⊆ B) = ∅ := by
        ext B; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hBG hTB
        apply hTU
        obtain ⟨A, hAFs, rfl⟩ := Finset.mem_image.mp hBG
        have hAU : A ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨A, (Finset.mem_filter.mp hAFs).1, hx⟩
        exact hTB.trans (Finset.sdiff_subset.trans hAU)
      rw [hemp, Finset.card_empty, mul_zero]
      exact lt_of_le_of_lt (Nat.zero_le _) hGgt
  · have hemp : G.filter (fun B => T ⊆ B) = ∅ := by
      ext B; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hBG hTB
      exact hdisj ((hGunif B hBG).2.mono_right hTB)
    rw [hemp, Finset.card_empty, mul_zero]
    exact lt_of_le_of_lt (Nat.zero_le _) hGgt
