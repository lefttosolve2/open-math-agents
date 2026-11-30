import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1
import Mathlib

/-! Minimal-member injection for intersection-closed families.
Take a nonempty member `A` of minimum size and `x ∈ A`. Every member not
containing `x` is disjoint from `A` (else its intersection with `A` would be
a smaller nonempty member), so `S ↦ S ∪ A` injects the members avoiding `x`
into the members containing `x`. -/

theorem OMA.solution : OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F hne hU _hS hI
  -- Pick a nonempty member `A` of minimum cardinality, via `Nat.find` on cards.
  obtain ⟨A₀, hA₀F, hA₀ne⟩ := hne
  have hex : ∃ n, ∃ A ∈ F, A.Nonempty ∧ A.card = n :=
    ⟨A₀.card, A₀, hA₀F, hA₀ne, rfl⟩
  obtain ⟨A, hAF, hAne, hAc⟩ := Nat.find_spec hex
  have hmin : ∀ B ∈ F, B.Nonempty → A.card ≤ B.card := by
    intro B hBF hBne
    rw [hAc]
    exact Nat.find_min' hex ⟨B, hBF, hBne, rfl⟩
  -- Dichotomy: every member either contains `A` or is disjoint from `A`.
  have hdich : ∀ B ∈ F, A ⊆ B ∨ B ∩ A = ∅ := by
    intro B hBF
    by_cases hempty : B ∩ A = ∅
    · exact Or.inr hempty
    · left
      have hne'' : (B ∩ A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hBA : B ∩ A ∈ F := hI B hBF A hAF
      have hle1 : A.card ≤ (B ∩ A).card := hmin _ hBA hne''
      have heq : B ∩ A = A :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle1
      exact Finset.inter_eq_right.mp heq
  obtain ⟨x, hxA⟩ := hAne
  refine ⟨x, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (x ∈ ·)
  have hinj : (F.filter (fun B => x ∉ B)).card ≤ (F.filter (fun B => x ∈ B)).card := by
    refine Finset.card_le_card_of_injOn (· ∪ A) (fun B hB => ?_) (fun B hB C hC h => ?_)
    · have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      exact Finset.mem_filter.mpr ⟨hU B hBF A hAF, Finset.mem_union_right B hxA⟩
    · have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
      have hCF : C ∈ F := (Finset.mem_filter.mp hC).1
      have hxB : x ∉ B := (Finset.mem_filter.mp hB).2
      have hxC : x ∉ C := (Finset.mem_filter.mp hC).2
      have hdB : B ∩ A = ∅ := by
        rcases hdich B hBF with hsub | hempty
        · exact absurd (hsub hxA) hxB
        · exact hempty
      have hdC : C ∩ A = ∅ := by
        rcases hdich C hCF with hsub | hempty
        · exact absurd (hsub hxA) hxC
        · exact hempty
      have h1 : (B ∪ A) \ A = B :=
        Finset.union_sdiff_cancel_right (Finset.disjoint_iff_inter_eq_empty.mpr hdB)
      have h2 : (C ∪ A) \ A = C :=
        Finset.union_sdiff_cancel_right (Finset.disjoint_iff_inter_eq_empty.mpr hdC)
      rw [← h1, ← h2]
      exact congrArg (· \ A) h
  omega
