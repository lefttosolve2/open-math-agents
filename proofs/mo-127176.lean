import OMAStatements.S_mo_127176

/-!
# Hall's Marriage Theorem for Interval Preferences (MathOverflow 127176)

We prove that if `m` brides have acceptable groom intervals `[lo b, hi b] ⊆ [1, n]` and admit no
injective matching, then there is an interval `[x, y]` containing strictly fewer grooms in `[1, n]`
than the number of brides whose acceptable interval lies inside `[x, y]`.

The proof handles empty intervals directly and otherwise applies Hall's marriage theorem to obtain
a deficient family `S` whose union `U` satisfies `U.card < S.card`, followed by strong induction on
`U.card` splitting at any gap in `U`.
-/

namespace OMA.Mo127176

private lemma exists_interval_lt_card {m : ℕ} (lo hi : Fin m → ℕ) :
    ∀ k : ℕ, ∀ (U : Finset ℕ) (S : Finset (Fin m)),
      U.card = k →
      (∀ b ∈ S, lo b ≤ hi b ∧ Finset.Icc (lo b) (hi b) ⊆ U) →
      U.card < S.card →
      ∃ x y : ℕ, Finset.Icc x y ⊆ U ∧
        (Finset.Icc x y).card <
          (S.filter (fun b => Finset.Icc (lo b) (hi b) ⊆ Finset.Icc x y)).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U S hk hsub hlt
    have hSne : S.Nonempty := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hlt)
    obtain ⟨b₀, hb₀⟩ := hSne
    have hUne : U.Nonempty :=
      ⟨lo b₀, (hsub b₀ hb₀).2 (Finset.left_mem_Icc.mpr (hsub b₀ hb₀).1)⟩
    set a := U.min' hUne
    set c := U.max' hUne
    by_cases hcont : Finset.Icc a c ⊆ U
    · refine ⟨a, c, hcont, ?_⟩
      have hUeq : Finset.Icc a c = U := Finset.Subset.antisymm hcont fun z hz =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le U z hz, Finset.le_max' U z hz⟩
      rw [hUeq]
      have hfilt : S.filter (fun b => Finset.Icc (lo b) (hi b) ⊆ U) = S :=
        Finset.filter_true_of_mem fun b hb => (hsub b hb).2
      rwa [hfilt]
    · rw [Finset.subset_iff] at hcont
      push Not at hcont
      obtain ⟨g, hgIcc, hgU⟩ := hcont
      have hag : a < g := lt_of_le_of_ne (Finset.mem_Icc.mp hgIcc).1
        (by rintro rfl; exact hgU (Finset.min'_mem U hUne))
      have hgc : g < c := lt_of_le_of_ne (Finset.mem_Icc.mp hgIcc).2
        (by rintro rfl; exact hgU (Finset.max'_mem U hUne))
      set U₁ := U.filter (· < g)
      set U₂ := U.filter (g < ·)
      set S₁ := S.filter (fun b => hi b < g)
      set S₂ := S.filter (fun b => g < lo b)
      have hU_disj : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have h1 : z < g := (Finset.mem_filter.mp hz₁).2
        have h2 : g < z := (Finset.mem_filter.mp hz₂).2
        omega
      have hU_union : U₁ ∪ U₂ = U := by
        ext z
        simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          have hne : z ≠ g := fun h => hgU (h ▸ hz)
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr ⟨hz, h⟩
      have hU_card : U₁.card + U₂.card = U.card := by
        rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
      have hU₁_pos : 0 < U₁.card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.min'_mem U hUne, hag⟩⟩
      have hU₂_pos : 0 < U₂.card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.max'_mem U hUne, hgc⟩⟩
      have hS_sub : S ⊆ S₁ ∪ S₂ := by
        intro b hb
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        by_contra h
        push Not at h
        have hlo : lo b ≤ g := h.2 hb
        have hhi : g ≤ hi b := h.1 hb
        exact hgU ((hsub b hb).2 (Finset.mem_Icc.mpr ⟨hlo, hhi⟩))
      have hS_card : S.card ≤ S₁.card + S₂.card :=
        (Finset.card_le_card hS_sub).trans (Finset.card_union_le S₁ S₂)
      have hsub₁ : ∀ b ∈ S₁, lo b ≤ hi b ∧ Finset.Icc (lo b) (hi b) ⊆ U₁ := by
        intro b hb
        obtain ⟨hbS, hhi⟩ := Finset.mem_filter.mp hb
        refine ⟨(hsub b hbS).1, fun z hz => Finset.mem_filter.mpr ⟨(hsub b hbS).2 hz, ?_⟩⟩
        exact lt_of_le_of_lt (Finset.mem_Icc.mp hz).2 hhi
      have hsub₂ : ∀ b ∈ S₂, lo b ≤ hi b ∧ Finset.Icc (lo b) (hi b) ⊆ U₂ := by
        intro b hb
        obtain ⟨hbS, hlo⟩ := Finset.mem_filter.mp hb
        refine ⟨(hsub b hbS).1, fun z hz => Finset.mem_filter.mpr ⟨(hsub b hbS).2 hz, ?_⟩⟩
        exact lt_of_lt_of_le hlo (Finset.mem_Icc.mp hz).1
      have hbranch : U₁.card < S₁.card ∨ U₂.card < S₂.card := by omega
      rcases hbranch with h1 | h2
      · obtain ⟨x, y, hxyU₁, hcard⟩ := ih U₁.card (by omega) U₁ S₁ rfl hsub₁ h1
        refine ⟨x, y, hxyU₁.trans (Finset.filter_subset _ _), hcard.trans_le ?_⟩
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      · obtain ⟨x, y, hxyU₂, hcard⟩ := ih U₂.card (by omega) U₂ S₂ rfl hsub₂ h2
        refine ⟨x, y, hxyU₂.trans (Finset.filter_subset _ _), hcard.trans_le ?_⟩
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

end OMA.Mo127176

theorem OMA.solution : type_of% @OMA.S_mo_127176.main := by
  intro n m lo hi hbound hnomatch
  by_cases hempty : ∃ b : Fin m, hi b < lo b
  · obtain ⟨b₀, hb₀⟩ := hempty
    refine ⟨1, 0, ?_⟩
    have hIcc0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hIcc0, Finset.empty_inter, Finset.card_empty]
    refine Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.Icc_eq_empty_of_lt hb₀]
  · push Not at hempty
    have hhall :
        ¬ ∀ S : Finset (Fin m), S.card ≤ (S.biUnion fun b => Finset.Icc (lo b) (hi b)).card := by
      rwa [Finset.all_card_le_biUnion_card_iff_exists_injective]
    push Not at hhall
    obtain ⟨S, hS⟩ := hhall
    set U := S.biUnion fun b => Finset.Icc (lo b) (hi b)
    have hU_sub : U ⊆ Finset.Icc 1 n := by
      intro z hz
      obtain ⟨b, _, hzb⟩ := Finset.mem_biUnion.mp hz
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hzb
      have ⟨hlo, hhi⟩ := hbound b
      exact Finset.mem_Icc.mpr ⟨hlo.trans h1, h2.trans hhi⟩
    have hsub : ∀ b ∈ S, lo b ≤ hi b ∧ Finset.Icc (lo b) (hi b) ⊆ U := fun b hb =>
      ⟨hempty b, Finset.subset_biUnion_of_mem (fun b => Finset.Icc (lo b) (hi b)) hb⟩
    obtain ⟨x, y, hxyU, hcard⟩ :=
      OMA.Mo127176.exists_interval_lt_card lo hi U.card U S rfl hsub hS
    refine ⟨x, y, ?_⟩
    have hinter : Finset.Icc x y ∩ Finset.Icc 1 n = Finset.Icc x y :=
      Finset.inter_eq_left.mpr (hxyU.trans hU_sub)
    rw [hinter]
    exact hcard.trans_le
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
