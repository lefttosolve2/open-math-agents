import OMAStatements.S_mo_207083

namespace OMA.X_mo_207083
open Set

abbrev E := Fin 2 → ℝ

theorem split (C : Set E) (hC : Convex ℝ C) (hi : C.Infinite) :
    ∃ A B : Set E, A.Infinite ∧ B.Nonempty ∧ Convex ℝ A ∧ Convex ℝ B ∧ Disjoint A B ∧
      A ∪ B = C := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C, ∃ b ∈ C, a i < b i := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  set c := (a i + b i) / 2
  have hlin : IsLinearMap ℝ (fun z : E => z i) := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).isLinear
  refine ⟨C ∩ {z | z i < c}, C ∩ {z | c ≤ z i}, ?_, ⟨b, hb, ?_⟩, hC.inter (convex_halfSpace_lt hlin c),
    hC.inter (convex_halfSpace_ge hlin c), ?_, ?_⟩
  · have hne : b - a ≠ 0 := by
      intro h; have := congrFun h i; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a + (1 / ((n : ℝ) + 3)) • (b - a)) ?_ ?_
    · intro n m h
      simp only [add_right_inj] at h
      have := smul_left_injective ℝ hne h
      change (1 / ((n : ℝ) + 3)) = 1 / ((m : ℝ) + 3) at this
      have h3 : ((n : ℝ) + 3) = (m : ℝ) + 3 := by
        have hn : (0:ℝ) < (n : ℝ) + 3 := by positivity
        have hm : (0:ℝ) < (m : ℝ) + 3 := by positivity
        field_simp at this; linarith
      exact_mod_cast (by linarith : (n : ℝ) = m)
    · intro n
      have hn : (0:ℝ) < (n : ℝ) + 3 := by positivity
      refine ⟨hC.add_smul_sub_mem ha hb ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      · show a i + (1 / ((n : ℝ) + 3)) * (b i - a i) < c
        have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hn (by norm_num)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        have h2 : (1 / ((n : ℝ) + 3)) * (b i - a i) ≤ 1 / 3 * (b i - a i) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        simp only [c]; linarith
  · show c ≤ b i
    simp only [c]; linarith
  · rw [Set.disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    exact absurd (show c ≤ z i from hz2) (not_le.mpr hz1)
  · ext z
    simp only [mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge (z i) c with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩

theorem part (k : ℕ) : ∀ C : Set E, Convex ℝ C → C.Infinite →
    ∃ Q : Finset (Set E), Q.card = k + 1 ∧ (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ s ⊆ C) ∧
      (Q : Set (Set E)).PairwiseDisjoint id ∧ ⋃₀ (Q : Set (Set E)) = C := by
  classical
  induction k with
  | zero =>
    intro C hC hi
    refine ⟨{C}, by simp, ?_, by simp, by simp⟩
    intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    exact ⟨hi.nonempty, hC, le_rfl⟩
  | succ k ih =>
    intro C hC hi
    obtain ⟨A, B, hA, hB, cA, cB, dAB, hU⟩ := split C hC hi
    obtain ⟨Q, hQc, hQ, hQd, hQu⟩ := ih A cA hA
    have hBQ : B ∉ Q := by
      intro h
      obtain ⟨z, hz⟩ := hB
      exact Set.disjoint_left.mp dAB ((hQ B h).2.2 hz) hz
    refine ⟨insert B Q, by rw [Finset.card_insert_of_notMem hBQ, hQc], ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs
      · exact ⟨hB, cB, hU ▸ Set.subset_union_right⟩
      · obtain ⟨h1, h2, h3⟩ := hQ s hs
        exact ⟨h1, h2, h3.trans (hU ▸ Set.subset_union_left)⟩
    · rw [Finset.coe_insert]
      refine hQd.insert ?_
      intro t ht _
      exact (Set.disjoint_of_subset_right (hQ t ht).2.2 dAB.symm)
    · rw [Finset.coe_insert, Set.sUnion_insert, hQu, ← hU, Set.union_comm]

end OMA.X_mo_207083

open OMA.X_mo_207083 in
theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  classical
  intro n X Y P hXi hX hY hXY hP hPd hPY
  have hXU : X = ⋃ i, X ∩ P i := by
    rw [← Set.inter_iUnion, hPY]; exact (Set.inter_eq_left.mpr hXY).symm
  obtain ⟨i0, hi0⟩ : ∃ i, (X ∩ P i).Infinite := by
    by_contra h
    push Not at h
    apply hXi
    rw [hXU]
    exact Set.finite_iUnion fun i => h i
  let I := (Finset.univ : Finset (Fin n)).filter fun i => (X ∩ P i).Nonempty
  have hi0I : i0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.nonempty⟩
  have hk : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  have hk1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i0, hi0I⟩
  obtain ⟨Q0, hQ0c, hQ0, hQ0d, hQ0u⟩ := part (n - I.card) (X ∩ P i0) (hX.inter (hP i0).2) hi0
  let F := (I.erase i0).image fun i => X ∩ P i
  have hinj : Set.InjOn (fun i => X ∩ P i) ((I.erase i0 : Finset (Fin n)) : Set (Fin n)) := by
    intro i hi j hj h
    by_contra hij
    have hi' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    obtain ⟨z, hz⟩ := hi'
    have hz' : z ∈ X ∩ P j := by simp only at h; rw [← h]; exact hz
    exact Set.disjoint_left.mp (hPd hij) hz.2 hz'.2
  have hFc : F.card = I.card - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hi0I]
  have hdisj : Disjoint Q0 F := by
    rw [Finset.disjoint_left]
    intro s hs hsF
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsF
    have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
    obtain ⟨⟨z, hz⟩, _, hsub⟩ := hQ0 _ hs
    exact Set.disjoint_left.mp (hPd hj0) hz.2 (hsub hz).2
  refine ⟨Q0 ∪ F, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hQ0c, hFc]; omega
  · intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨h1, h2, h3⟩ := hQ0 s hs
      exact ⟨h1, h2, i0, h3.trans Set.inter_subset_right⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2, hX.inter (hP j).2, j,
        Set.inter_subset_right⟩
  · intro s hs t ht hst
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hs ht
    have piece : ∀ u, u ∈ Q0 ∨ u ∈ F → ∃ i, u ⊆ X ∩ P i ∧ (u ∈ Q0 → i = i0) ∧
        (u ∈ F → u = X ∩ P i ∧ i ≠ i0) := by
      intro u hu
      rcases hu with hu | hu
      · refine ⟨i0, (hQ0 u hu).2.2, fun _ => rfl, fun hF => ?_⟩
        exact absurd hF (Finset.disjoint_left.mp hdisj hu)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        refine ⟨j, le_rfl, fun h => absurd hu (Finset.disjoint_left.mp hdisj h), fun _ => ⟨rfl, Finset.ne_of_mem_erase hj⟩⟩
    obtain ⟨i, hsi, hs0, hsF⟩ := piece s hs
    obtain ⟨j, htj, ht0, htF⟩ := piece t ht
    by_cases hij : i = j
    · subst hij
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact hQ0d hs ht hst
      · exact absurd (hs0 hs) (htF ht).2
      · exact absurd (ht0 ht) (hsF hs).2
      · exact absurd ((hsF hs).1.trans (htF ht).1.symm) hst
    · exact Set.disjoint_of_subset hsi htj (Set.disjoint_of_subset Set.inter_subset_right
        Set.inter_subset_right (hPd hij))
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨s, hs, hzs⟩ := Set.mem_sUnion.mp hz
      rcases Finset.mem_union.mp hs with hs | hs
      · exact ((hQ0 s hs).2.2 hzs).1
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        exact hzs.1
    · intro z hz
      have hzU : z ∈ ⋃ i, X ∩ P i := hXU ▸ hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzU
      by_cases hj0 : j = i0
      · subst hj0
        rw [← hQ0u] at hj
        obtain ⟨s, hs, hzs⟩ := Set.mem_sUnion.mp hj
        exact Set.mem_sUnion.mpr ⟨s, by simp [hs], hzs⟩
      · refine Set.mem_sUnion.mpr ⟨X ∩ P j, ?_, hj⟩
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
        right
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨z, hj⟩⟩⟩, rfl⟩
