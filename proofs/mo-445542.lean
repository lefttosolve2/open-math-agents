import OMAStatements.S_mo_445542

/-!
# Proof for MO 445542

1. `inducedGirth M` is antitone because enlarging the ambient `Finset` enlarges
   the subtype of dependent subsets over which the infimum is taken.
2. For `M = U_{2,3} ⊕ U_{1,2}` on `Fin 3 ⊕ Fin 2`, the dependent subsets are
   precisely those containing `L = inl '' univ` (size 3) or `R = inr '' univ`
   (size 2). Thus `A = R`, `B = L` violates submodularity and
   `C = insert (inr 0) L`, `D = insert (inr 1) L` violates supermodularity.
-/

private def unifMatroid (n k : ℕ) : Matroid (Fin n) :=
  (IndepMatroid.ofFinset Set.univ (fun I : Finset (Fin n) => I.card ≤ k)
    (by simp)
    (fun _ _ hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (fun I J _ _ hIJ => by
      have hnot : ¬ J ⊆ I := fun hsub => by
        have hle := Finset.card_le_card hsub
        omega
      rw [Finset.subset_iff] at hnot
      push Not at hnot
      obtain ⟨e, heJ, heI⟩ := hnot
      exact ⟨e, heJ, heI, by
        have hcard : (insert e I).card = I.card + 1 := by simp [heI]
        omega⟩)
    (fun _ _ => Set.subset_univ _)).matroid

private lemma unif_succ_indep_iff (n : ℕ) {X : Set (Fin (n + 1))} :
    (unifMatroid (n + 1) n).Indep X ↔ ¬ ∀ x : Fin (n + 1), x ∈ X := by
  simp only [unifMatroid, IndepMatroid.matroid_indep_iff]
  constructor
  · intro h hall
    have hcard := h Finset.univ (fun x _ => hall x)
    simp at hcard
  · intro h J hJ
    push Not at h
    obtain ⟨x₀, hx₀⟩ := h
    have hx₀J : x₀ ∉ J := fun hx => hx₀ (hJ hx)
    have hsub : J ⊆ Finset.univ.erase x₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hx₀J (heq ▸ hx), Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_fin] at hle
    simpa using hle

theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  constructor
  · intro E M S₁ S₂ hsub
    unfold OMA.S_mo_445542.inducedGirth
    exact le_iInf fun D => iInf_le_of_le ⟨D.val, D.prop.1.trans hsub, D.prop.2⟩ le_rfl
  · let M : Matroid (Fin 3 ⊕ Fin 2) := (unifMatroid 3 2).sum (unifMatroid 2 1)
    have hE : M.E = Set.univ := by
      have hE3 : (unifMatroid 3 2).E = Set.univ := rfl
      have hE2 : (unifMatroid 2 1).E = Set.univ := rfl
      rw [Matroid.sum_ground, hE3, hE2]
      ext x
      cases x <;> simp
    have hdep : ∀ S : Finset (Fin 3 ⊕ Fin 2),
        ¬ M.Indep (S : Set (Fin 3 ⊕ Fin 2)) ↔
          (∀ x : Fin 3, Sum.inl x ∈ S) ∨ (∀ y : Fin 2, Sum.inr y ∈ S) := by
      intro S
      simp only [M, Matroid.sum_indep_iff, unif_succ_indep_iff, Set.mem_preimage, Finset.mem_coe]
      tauto
    let L : Finset (Fin 3 ⊕ Fin 2) := Finset.univ.image Sum.inl
    let R : Finset (Fin 3 ⊕ Fin 2) := Finset.univ.image Sum.inr
    have hL_card : L.card = 3 := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    have hR_card : R.card = 2 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    have hL_dep : ¬ M.Indep (L : Set (Fin 3 ⊕ Fin 2)) :=
      (hdep L).mpr (Or.inl fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hR_dep : ¬ M.Indep (R : Set (Fin 3 ⊕ Fin 2)) :=
      (hdep R).mpr (Or.inr fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y))
    let A : Finset (Fin 3 ⊕ Fin 2) := R
    let B : Finset (Fin 3 ⊕ Fin 2) := L
    let C : Finset (Fin 3 ⊕ Fin 2) := insert (Sum.inr 0) L
    let D : Finset (Fin 3 ⊕ Fin 2) := insert (Sum.inr 1) L
    refine ⟨M, hE, A, B, C, D, ?_, ?_⟩
    · have hA_le : OMA.S_mo_445542.inducedGirth M A ≤ 2 :=
        (iInf_le _ ⟨R, Finset.Subset.rfl, hR_dep⟩).trans_eq (by simp [hR_card])
      have hB_le : OMA.S_mo_445542.inducedGirth M B ≤ 3 :=
        (iInf_le _ ⟨L, Finset.Subset.rfl, hL_dep⟩).trans_eq (by simp [hL_card])
      have hAB_lhs :
          OMA.S_mo_445542.inducedGirth M A + OMA.S_mo_445542.inducedGirth M B ≤ (5 : ℕ∞) :=
        (add_le_add hA_le hB_le).trans_eq (by norm_num)
      have hAB_top : OMA.S_mo_445542.inducedGirth M (A ∩ B) = ⊤ := by
        refine eq_top_iff.mpr (le_iInf fun ⟨E, hEsub, hEdep⟩ => ?_)
        exfalso
        rcases (hdep E).mp hEdep with hL | hR
        · have hmem : Sum.inl 0 ∈ A ∩ B := hEsub (hL 0)
          simp [A, R] at hmem
        · have hmem : Sum.inr 0 ∈ A ∩ B := hEsub (hR 0)
          simp [B, L] at hmem
      rw [hAB_top, add_top]
      exact lt_of_le_of_lt hAB_lhs (WithTop.coe_lt_top 5)
    · have hR_sub_CD : R ⊆ C ∪ D := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨y, -, rfl⟩ := hz
        fin_cases y
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have hL_sub_CD : L ⊆ C ∩ D :=
        Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      have hCD_union_le : OMA.S_mo_445542.inducedGirth M (C ∪ D) ≤ 2 :=
        (iInf_le _ ⟨R, hR_sub_CD, hR_dep⟩).trans_eq (by simp [hR_card])
      have hCD_inter_le : OMA.S_mo_445542.inducedGirth M (C ∩ D) ≤ 3 :=
        (iInf_le _ ⟨L, hL_sub_CD, hL_dep⟩).trans_eq (by simp [hL_card])
      have h_ins_ge : ∀ i j : Fin 2, i ≠ j →
          (3 : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M (insert (Sum.inr i) L) := by
        intro i j hij
        refine le_iInf fun ⟨E, hEsub, hEdep⟩ => ?_
        have hL_E : L ⊆ E := by
          rcases (hdep E).mp hEdep with hL | hR
          · intro z hz
            rw [Finset.mem_image] at hz
            obtain ⟨x, -, rfl⟩ := hz
            exact hL x
          · have hmem : Sum.inr j ∈ insert (Sum.inr i) L := hEsub (hR j)
            simp [L, hij.symm] at hmem
        have hcard := Finset.card_le_card hL_E
        rw [hL_card] at hcard
        exact_mod_cast hcard
      have hC_ge : (3 : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M C :=
        h_ins_ge 0 1 (by decide)
      have hD_ge : (3 : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M D :=
        h_ins_ge 1 0 (by decide)
      have hCD_lhs :
          OMA.S_mo_445542.inducedGirth M (C ∪ D) + OMA.S_mo_445542.inducedGirth M (C ∩ D) ≤ 5 :=
        (add_le_add hCD_union_le hCD_inter_le).trans_eq (by norm_num)
      have hCD_rhs :
          (6 : ℕ∞) ≤ OMA.S_mo_445542.inducedGirth M C + OMA.S_mo_445542.inducedGirth M D :=
        (add_le_add hC_ge hD_ge).trans_eq' (by norm_num)
      exact lt_of_le_of_lt hCD_lhs (lt_of_lt_of_le (by norm_num) hCD_rhs)
