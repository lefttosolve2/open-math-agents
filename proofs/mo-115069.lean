import OMAStatements.S_mo_115069
import Mathlib

/-!
Erdos-Rado sunflower lemma, by induction on the uniformity `s`. Take a maximal pairwise
disjoint subfamily `D`. If it has at least `k` members, they form a sunflower with empty core.
Otherwise its union `U` has at most `(k-1)(s+1)` points and meets every set of `F`, so some
point `x` lies in more than `s! (k-1)^s` sets; removing `x` from them gives an `s`-uniform
family, to which the induction hypothesis applies, and adding `x` back gives the sunflower.
-/

theorem OMA.solution : type_of% @OMA.S_mo_115069.main := by
  intro α _ s k F hF hbig
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨∅, Finset.empty_subset _, rfl, ∅, by simp⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hbig
  clear hk
  induction s generalizing F with
  | zero =>
    exfalso
    have h1 : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (hF A hA)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_singleton] at h2
    rw [Nat.factorial_zero, pow_zero, one_mul] at hbig
    omega
  | succ s ih =>
    obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image
      (F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)) Finset.card
      ⟨∅, by simp⟩
    have hDF : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDP).1
    have hDdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hDP).2
    by_cases hDk : m + 1 ≤ D.card
    · obtain ⟨S, hSD, hSc⟩ := Finset.exists_subset_card_eq hDk
      refine ⟨S, hSD.trans hDF, hSc, ∅, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDdisj A (hSD hA) B (hSD hB) hAB)
    · have hDm : D.card ≤ m := by omega
      have hU : (D.biUnion id).card ≤ m * (s + 1) := by
        calc (D.biUnion id).card ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
          _ = ∑ _A ∈ D, (s + 1) := Finset.sum_congr rfl (fun A hA => hF A (hDF hA))
          _ = D.card * (s + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ m * (s + 1) := Nat.mul_le_mul_right _ hDm
      have hcover : ∀ A ∈ F, ∃ x ∈ D.biUnion id, x ∈ A := by
        intro A hA
        by_cases hAD : A ∈ D
        · have hpos : 0 < A.card := by rw [hF A hA]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAD, hx⟩, hx⟩
        · have hB : ∃ B ∈ D, ¬ Disjoint A B := by
            by_contra hcon
            have hall : ∀ B ∈ D, Disjoint A B := by
              intro B hB
              by_contra h
              exact hcon ⟨B, hB, h⟩
            have hmem : insert A D ∈
                F.powerset.filter (fun D => ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) := by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.insert_subset hA hDF), ?_⟩
              intro X hX Y hY hXY
              rcases Finset.mem_insert.mp hX with rfl | hX'
              · rcases Finset.mem_insert.mp hY with rfl | hY'
                · exact absurd rfl hXY
                · exact hall Y hY'
              · rcases Finset.mem_insert.mp hY with rfl | hY'
                · exact (hall X hX').symm
                · exact hDdisj X hX' Y hY' hXY
            have h3 := hDmax _ hmem
            rw [Finset.card_insert_of_notMem hAD] at h3
            omega
          obtain ⟨B, hBD, hAB⟩ := hB
          obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hAB
          exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBD, hxB⟩, hxA⟩
      have hpig : ∃ x ∈ D.biUnion id, s.factorial * m ^ s < (F.filter (fun A => x ∈ A)).card := by
        by_contra hcon
        have hle : ∀ x ∈ D.biUnion id, (F.filter (fun A => x ∈ A)).card ≤ s.factorial * m ^ s := by
          intro x hx
          by_contra h
          exact hcon ⟨x, hx, by omega⟩
        have hsub : F ⊆ (D.biUnion id).biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hA
          obtain ⟨x, hxU, hxA⟩ := hcover A hA
          exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have h1 : F.card ≤ (D.biUnion id).card * (s.factorial * m ^ s) :=
          calc F.card ≤ ((D.biUnion id).biUnion (fun x => F.filter (fun A => x ∈ A))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ x ∈ D.biUnion id, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
            _ ≤ (D.biUnion id).card • (s.factorial * m ^ s) := Finset.sum_le_card_nsmul _ _ _ hle
            _ = (D.biUnion id).card * (s.factorial * m ^ s) := smul_eq_mul _ _
        have h2 : (D.biUnion id).card * (s.factorial * m ^ s) ≤
            m * (s + 1) * (s.factorial * m ^ s) := Nat.mul_le_mul_right _ hU
        have h3 : m * (s + 1) * (s.factorial * m ^ s) = (s + 1).factorial * m ^ (s + 1) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        exact absurd (h1.trans (h2.trans h3.le)) (not_le.mpr hbig)
      obtain ⟨x, -, hx⟩ := hpig
      have hinj : Set.InjOn (fun A => A.erase x) ((F.filter (fun A => x ∈ A)) : Set (Finset α)) := by
        intro A hA B hB hAB
        have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        have hxB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
        calc A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
          _ = insert x (B.erase x) := congrArg (insert x) hAB
          _ = B := Finset.insert_erase hxB
      have hGcard : ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)).card =
          (F.filter (fun A => x ∈ A)).card := Finset.card_image_of_injOn hinj
      have hGs : ∀ B ∈ (F.filter (fun A => x ∈ A)).image (fun A => A.erase x), B.card = s := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        show (A.erase x).card = s
        have h1 := Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2
        have h2 := hF A (Finset.mem_filter.mp hA).1
        omega
      obtain ⟨S', hS'G, hS'c, Y', hY'⟩ := ih _ hGs (by rw [hGcard]; exact hx)
      have hS'x : ∀ B ∈ S', x ∉ B := by
        intro B hB
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (hS'G hB)
        exact Finset.notMem_erase x A
      have hinj2 : Set.InjOn (insert x) (S' : Set (Finset α)) := by
        intro B₁ h1 B₂ h2 h12
        calc B₁ = (insert x B₁).erase x := (Finset.erase_insert (hS'x B₁ h1)).symm
          _ = (insert x B₂).erase x := congrArg (fun C => C.erase x) h12
          _ = B₂ := Finset.erase_insert (hS'x B₂ h2)
      refine ⟨S'.image (insert x), ?_, ?_, insert x Y', ?_⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp (hS'G hB)
        show insert x (A'.erase x) ∈ F
        rw [Finset.insert_erase (Finset.mem_filter.mp hA').2]
        exact (Finset.mem_filter.mp hA').1
      · rw [Finset.card_image_of_injOn hinj2, hS'c]
      · intro A₁ h1 A₂ h2 h12
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h2
        have hne : B₁ ≠ B₂ := by
          rintro rfl
          exact h12 rfl
        rw [← Finset.insert_inter_distrib, hY' B₁ hB₁ B₂ hB₂ hne]
