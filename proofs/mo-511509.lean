import OMAStatements.S_mo_511509

open OMA.S_mo_511509

namespace OMA.P_mo_511509

lemma frobSq_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_l11_le_suppSize_mul_frobSq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A := by
  unfold l11 frobSq suppSize
  set s := Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)
  have hl : ∑ p : Fin M × Fin M, |A p.1 p.2| = ∑ p ∈ s, |A p.1 p.2| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    simp [hp]
  have hf : ∑ p : Fin M × Fin M, (A p.1 p.2) ^ 2 = ∑ p ∈ s, |A p.1 p.2| ^ 2 := by
    calc ∑ p : Fin M × Fin M, (A p.1 p.2) ^ 2
        = ∑ p ∈ s, (A p.1 p.2) ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro p _ hp
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          simp [hp]
      _ = ∑ p ∈ s, |A p.1 p.2| ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sq_abs]
  rw [hl, hf]
  simpa using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun p => |A p.1 p.2|))

lemma suppSize_sub_coordProj_le {M K : ℕ} {P Q : Matrix (Fin M) (Fin M) ℝ}
    (hP : IsCoordProj K P) (hQ : IsCoordProj K Q) :
    suppSize (P - Q) ≤ 2 * K := by
  rcases hP with ⟨S, hScard, hP⟩
  rcases hQ with ⟨T, hTcard, hQ⟩
  unfold suppSize
  have hsub : Finset.univ.filter (fun p : Fin M × Fin M => (P - Q) p.1 p.2 ≠ 0) ⊆
      (S ∪ T).image (fun i => (i, i)) := by
    intro p hp
    have hne : (P - Q) p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [Matrix.sub_apply, hP, hQ] at hne
    by_cases h1 : p.1 = p.2
    · by_cases h2 : p.1 ∈ S ∨ p.1 ∈ T
      · refine Finset.mem_image.mpr ⟨p.1, Finset.mem_union.mpr h2, ?_⟩
        ext <;> simp [h1]
      · push_neg at h2
        simp [← h1, h2.1, h2.2] at hne
    · simp [h1] at hne
  calc (Finset.univ.filter (fun p : Fin M × Fin M => (P - Q) p.1 p.2 ≠ 0)).card
      ≤ ((S ∪ T).image (fun i => (i, i))).card := Finset.card_le_card hsub
    _ ≤ (S ∪ T).card := Finset.card_image_le
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ = 2 * K := by omega

end OMA.P_mo_511509

theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  intro M
  refine ⟨OMA.P_mo_511509.sq_l11_le_suppSize_mul_frobSq, ?_, ?_⟩
  · intro A
    calc (l11 A) ^ 2
        ≤ (suppSize A : ℝ) * frobSq A := OMA.P_mo_511509.sq_l11_le_suppSize_mul_frobSq A
      _ ≤ ((M : ℝ) * M) * frobSq A := by
          refine mul_le_mul_of_nonneg_right ?_ (OMA.P_mo_511509.frobSq_nonneg A)
          have hle : suppSize A ≤ M * M := by
            unfold suppSize
            calc (Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)).card
                ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_filter_le _ _
              _ = M * M := by simp
          exact_mod_cast hle
  · intro K P Q hP hQ
    calc (l11 (P - Q)) ^ 2
        ≤ (suppSize (P - Q) : ℝ) * frobSq (P - Q) :=
          OMA.P_mo_511509.sq_l11_le_suppSize_mul_frobSq (P - Q)
      _ ≤ (2 * (K : ℝ)) * frobSq (P - Q) := by
          refine mul_le_mul_of_nonneg_right ?_ (OMA.P_mo_511509.frobSq_nonneg (P - Q))
          exact_mod_cast OMA.P_mo_511509.suppSize_sub_coordProj_le hP hQ
