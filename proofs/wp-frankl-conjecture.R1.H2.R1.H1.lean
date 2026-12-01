import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1

-- Step wp-frankl-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-frankl-conjecture.R1.H2.R1
-- Credit: @cee4rd
-- H1 := ∀ (α : Type) (F : Finset (Set α)),     (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →     (∃ A ∈ F, A.Nonempty) →     (∀ S ∈ F, ∀ x y : α, S ≠ {x, y}) →     (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →     ∃ a : α, F.card ≤ 2 * (F.filter (fun A : Set α => a ∈ A)).card

-- Take a minimal nonempty member M and a point a of M. By intersection-closure every member
-- either contains M or is disjoint from it, so A |-> A ∪ M injects the members avoiding a into
-- the members containing a.

open Classical in
theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1.H1 := by
  intro α F hU hne _ hI
  obtain ⟨A0, hA0, hA0ne⟩ := hne
  have hs : (F.filter (fun A : Set α => A.Nonempty)).Nonempty :=
    ⟨A0, Finset.mem_filter.mpr ⟨hA0, hA0ne⟩⟩
  obtain ⟨M, hMs, hMmin⟩ := Finset.exists_min_image (F.filter (fun A : Set α => A.Nonempty))
    (fun M : Set α => ((F.filter (fun A : Set α => A.Nonempty)).filter (fun B : Set α => B ⊆ M)).card) hs
  have hMF : M ∈ F := (Finset.mem_filter.mp hMs).1
  have hMne : M.Nonempty := (Finset.mem_filter.mp hMs).2
  have hmin : ∀ B ∈ F, B.Nonempty → B ⊆ M → B = M := by
    intro B hB hBne hBM
    by_contra hne'
    have hBs : B ∈ F.filter (fun A : Set α => A.Nonempty) := Finset.mem_filter.mpr ⟨hB, hBne⟩
    have hsub : (F.filter (fun A : Set α => A.Nonempty)).filter (fun C : Set α => C ⊆ B) ⊆
        (F.filter (fun A : Set α => A.Nonempty)).filter (fun C : Set α => C ⊆ M) := by
      intro C hC
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2.trans hBM⟩
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨M, Finset.mem_filter.mpr ⟨hMs, subset_rfl⟩,
        fun h => hne' (Set.Subset.antisymm hBM (Finset.mem_filter.mp h).2)⟩)
    have hle := hMmin B hBs
    omega
  obtain ⟨a, ha⟩ := hMne
  refine ⟨a, ?_⟩
  have hdich : ∀ A ∈ F, a ∉ A → Disjoint A M := by
    intro A hA haA
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have hne2 : (A ∩ M).Nonempty := Set.nonempty_iff_ne_empty.mpr hne'
    have heq := hmin (A ∩ M) (hI A hA M hMF) hne2 Set.inter_subset_right
    have h' : a ∈ A ∩ M := by
      rw [heq]
      exact ha
    exact haA h'.1
  have hcard : (F.filter (fun A : Set α => ¬ a ∈ A)).card ≤ (F.filter (fun A : Set α => a ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A : Set α => A ∪ M)
    · intro A hA
      have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hU A hA'.1 M hMF, Or.inr ha⟩)
    · intro A hA B hB hAB
      have hA' := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      have hB' := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
      have eA : (A ∪ M) \ M = A := (hdich A hA'.1 hA'.2).sup_sdiff_cancel_right
      have eB : (B ∪ M) \ M = B := (hdich B hB'.1 hB'.2).sup_sdiff_cancel_right
      have hAB' : A ∪ M = B ∪ M := hAB
      calc A = (A ∪ M) \ M := eA.symm
        _ = (B ∪ M) \ M := by rw [hAB']
        _ = B := eB
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun A : Set α => a ∈ A)
  omega
