import OMAStatements.S_mo_445542
import Mathlib

namespace OMA.P445542

open Set

/-- The uniform matroid of rank `k` on a finite type. -/
noncomputable def unif (α : Type) [Finite α] (k : ℕ) : Matroid α :=
  (IndepMatroid.ofFinite Set.finite_univ (fun I : Set α => I.ncard ≤ k) (by simp)
    (fun _ _ hJ hIJ => (ncard_le_ncard hIJ).trans hJ)
    (fun I J _ hJ hlt => by
      obtain ⟨e, heJ, heI⟩ := exists_mem_notMem_of_ncard_lt_ncard hlt
      refine ⟨e, heJ, heI, ?_⟩
      rw [ncard_insert_of_notMem heI]
      omega)
    (fun _ _ => subset_univ _)).matroid

lemma unif_indep (α : Type) [Finite α] (k : ℕ) (I : Set α) :
    (unif α k).Indep I ↔ I.ncard ≤ k := Iff.rfl

lemma unif_E (α : Type) [Finite α] (k : ℕ) : (unif α k).E = univ := rfl

noncomputable def M : Matroid (Fin 3 ⊕ Fin 2) := (unif (Fin 3) 2).sum (unif (Fin 2) 1)

lemma M_E : M.E = univ := by
  ext x
  rcases x with a | b <;> simp [M, unif_E]

lemma M_indep (D : Finset (Fin 3 ⊕ Fin 2)) :
    M.Indep (D : Set (Fin 3 ⊕ Fin 2)) ↔ D.toLeft.card ≤ 2 ∧ D.toRight.card ≤ 1 := by
  rw [M, Matroid.sum_indep_iff, unif_indep, unif_indep]
  have h1 : (Sum.inl ⁻¹' (D : Set (Fin 3 ⊕ Fin 2))) = ((D.toLeft : Finset (Fin 3)) : Set (Fin 3)) := by
    ext; simp
  have h2 : (Sum.inr ⁻¹' (D : Set (Fin 3 ⊕ Fin 2))) = ((D.toRight : Finset (Fin 2)) : Set (Fin 2)) := by
    ext; simp
  rw [h1, h2, ncard_coe_finset, ncard_coe_finset]

open OMA.S_mo_445542

lemma g_le (S D : Finset (Fin 3 ⊕ Fin 2)) (hD : D ⊆ S) (hdep : ¬ M.Indep (D : Set _)) :
    inducedGirth M S ≤ (D.card : ℕ∞) := by
  unfold inducedGirth
  exact iInf_le (fun D : {D : Finset (Fin 3 ⊕ Fin 2) // D ⊆ S ∧ ¬ M.Indep (D : Set _)} =>
    ((D.val.card : ℕ) : ℕ∞)) ⟨D, hD, hdep⟩

lemma g_ge (S : Finset (Fin 3 ⊕ Fin 2)) (n : ℕ)
    (h : ∀ D ∈ S.powerset, D.card < n → D.toLeft.card ≤ 2 ∧ D.toRight.card ≤ 1) :
    (n : ℕ∞) ≤ inducedGirth M S := by
  refine le_iInf fun D => ?_
  obtain ⟨D, hDS, hdep⟩ := D
  by_contra hlt
  push Not at hlt
  have hlt' : D.card < n := by exact_mod_cast hlt
  exact hdep ((M_indep D).mpr (h D (Finset.mem_powerset.mpr hDS) hlt'))

lemma g_empty : inducedGirth M ∅ = ⊤ := by
  refine top_le_iff.mp (le_iInf fun D => ?_)
  obtain ⟨D, hDS, hdep⟩ := D
  exfalso
  apply hdep
  rw [Finset.subset_empty.mp hDS, Finset.coe_empty]
  exact M.empty_indep

def A : Finset (Fin 3 ⊕ Fin 2) := {.inl 0, .inl 1, .inl 2}
def B : Finset (Fin 3 ⊕ Fin 2) := {.inr 0, .inr 1}
def C : Finset (Fin 3 ⊕ Fin 2) := {.inl 0, .inl 1, .inl 2, .inr 0}
def D' : Finset (Fin 3 ⊕ Fin 2) := {.inl 0, .inl 1, .inl 2, .inr 1}

lemma A_dep : ¬ M.Indep (A : Set _) := by
  rw [M_indep]; decide

lemma B_dep : ¬ M.Indep (B : Set _) := by
  rw [M_indep]; decide

lemma AB_inter : A ∩ B = ∅ := by decide

lemma C_ge : (3 : ℕ∞) ≤ inducedGirth M C := by
  exact_mod_cast g_ge C 3 (by decide)

lemma D_ge : (3 : ℕ∞) ≤ inducedGirth M D' := by
  exact_mod_cast g_ge D' 3 (by decide)

end OMA.P445542

open OMA.P445542 OMA.S_mo_445542 in
theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨?_, ?_⟩
  · intro E M S T hST
    refine le_iInf fun D => ?_
    obtain ⟨D, hDS, hdep⟩ := D
    exact iInf_le (fun D : {D : Finset E // D ⊆ T ∧ ¬ M.Indep (D : Set E)} =>
      ((D.val.card : ℕ) : ℕ∞)) ⟨D, hDS.trans hST, hdep⟩
  · refine ⟨OMA.P445542.M, M_E, A, B, C, D', ?_, ?_⟩
    · have hA : inducedGirth OMA.P445542.M A ≤ 3 := g_le A A le_rfl A_dep
      have hB : inducedGirth OMA.P445542.M B ≤ 2 := g_le B B le_rfl B_dep
      rw [AB_inter, g_empty, add_top]
      calc inducedGirth OMA.P445542.M A + inducedGirth OMA.P445542.M B ≤ 3 + 2 :=
            add_le_add hA hB
        _ < ⊤ := by decide
    · have h1 : inducedGirth OMA.P445542.M (C ∪ D') ≤ 2 := g_le _ B (by decide) B_dep
      have h2 : inducedGirth OMA.P445542.M (C ∩ D') ≤ 3 := g_le _ A (by decide) A_dep
      calc inducedGirth OMA.P445542.M (C ∪ D') + inducedGirth OMA.P445542.M (C ∩ D')
          ≤ 2 + 3 := add_le_add h1 h2
        _ < 3 + 3 := by decide
        _ ≤ inducedGirth OMA.P445542.M C + inducedGirth OMA.P445542.M D' := add_le_add C_ge D_ge
