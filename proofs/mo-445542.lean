import OMAStatements.S_mo_445542
import Mathlib

namespace OMA.Aux445542

open OMA.S_mo_445542

/-- The triangle (the U(2,3) part). -/
abbrev T : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
/-- The parallel pair (the U(1,2) part). -/
abbrev P : Finset (Fin 3 ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}

/-- Independent sets of U(2,3) ⊕ U(1,2): those containing neither circuit. -/
def indepF (I : Finset (Fin 3 ⊕ Fin 2)) : Prop := ¬ (T ⊆ I) ∧ ¬ (P ⊆ I)

instance indepFDec (I : Finset (Fin 3 ⊕ Fin 2)) : Decidable (indepF I) :=
  inferInstanceAs (Decidable (¬ (T ⊆ I) ∧ ¬ (P ⊆ I)))

def augOK (I J : Finset (Fin 3 ⊕ Fin 2)) : Prop :=
  indepF I → indepF J → I.card < J.card → ∃ e ∈ J, e ∉ I ∧ indepF (insert e I)

instance augOKDec (I J : Finset (Fin 3 ⊕ Fin 2)) : Decidable (augOK I J) :=
  inferInstanceAs (Decidable (indepF I → indepF J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ indepF (insert e I)))

theorem indepF_aug : ∀ I J : Finset (Fin 3 ⊕ Fin 2), augOK I J := by
  decide +kernel

theorem indepF_empty : indepF ∅ := by decide

theorem indepF_subset : ∀ ⦃I J : Finset (Fin 3 ⊕ Fin 2)⦄, indepF J → I ⊆ J → indepF I :=
  fun _ _ hJ hIJ => ⟨fun h => hJ.1 (h.trans hIJ), fun h => hJ.2 (h.trans hIJ)⟩

theorem indepF_aug' : ∀ ⦃I J : Finset (Fin 3 ⊕ Fin 2)⦄, indepF I → indepF J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ indepF (insert e I) :=
  fun I J hI hJ h => indepF_aug I J hI hJ h

theorem indepF_ground : ∀ ⦃I : Finset (Fin 3 ⊕ Fin 2)⦄, indepF I →
    (I : Set (Fin 3 ⊕ Fin 2)) ⊆ Set.univ :=
  fun _ _ => Set.subset_univ _

noncomputable def M : Matroid (Fin 3 ⊕ Fin 2) :=
  (IndepMatroid.ofFinset Set.univ indepF indepF_empty indepF_subset indepF_aug'
    indepF_ground).matroid

theorem M_indep (D : Finset (Fin 3 ⊕ Fin 2)) : M.Indep (D : Set _) ↔ indepF D := by
  rw [M, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

theorem girth_le {E : Type*} (N : Matroid E) {S D : Finset E} (hD : D ⊆ S)
    (hd : ¬ N.Indep (D : Set E)) : inducedGirth N S ≤ D.card :=
  iInf_le (fun D : {D : Finset E // D ⊆ S ∧ ¬ N.Indep (D : Set E)} => (D.val.card : ℕ∞))
    ⟨D, hD, hd⟩

theorem low : ∀ (S D : Finset (Fin 3 ⊕ Fin 2)), ¬ P ⊆ S → D ⊆ S → ¬ indepF D → 3 ≤ D.card := by
  decide +kernel

theorem three_le {S : Finset (Fin 3 ⊕ Fin 2)} (hS : ¬ P ⊆ S) : 3 ≤ inducedGirth M S := by
  refine le_iInf fun ⟨D, hDS, hD⟩ => ?_
  rw [M_indep] at hD
  exact_mod_cast low S D hS hDS hD

end OMA.Aux445542

open OMA.S_mo_445542 OMA.Aux445542 in
theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  refine ⟨?_, M, rfl, T, P, T ∪ {Sum.inr 0}, T ∪ {Sum.inr 1}, ?_, ?_⟩
  · intro E N S S' hSS'
    exact le_iInf fun ⟨D, hD, hd⟩ => girth_le N (hD.trans hSS') hd
  · have h1 : inducedGirth M T ≤ 3 :=
      girth_le M (D := T) subset_rfl (by rw [M_indep]; decide)
    have h2 : inducedGirth M P ≤ 2 :=
      girth_le M (D := P) subset_rfl (by rw [M_indep]; decide)
    have h3 : inducedGirth M (T ∩ P) = ⊤ := by
      refine top_le_iff.mp (le_iInf fun ⟨D, hDS, hD⟩ => ?_)
      rw [M_indep] at hD
      have hTP : T ∩ P = ∅ := by decide
      rw [hTP, Finset.subset_empty] at hDS
      subst hDS
      exact absurd (by decide) hD
    rw [h3, add_top]
    exact lt_of_le_of_lt (add_le_add h1 h2) (ENat.natCast_lt_top 5)
  · have h1 : inducedGirth M ((T ∪ {Sum.inr 0}) ∪ (T ∪ {Sum.inr 1})) ≤ 2 :=
      girth_le M (D := P) (by decide) (by rw [M_indep]; decide)
    have h2 : inducedGirth M ((T ∪ {Sum.inr 0}) ∩ (T ∪ {Sum.inr 1})) ≤ 3 :=
      girth_le M (D := T) (by decide) (by rw [M_indep]; decide)
    have h3 : 3 ≤ inducedGirth M (T ∪ {Sum.inr 0}) := three_le (by decide)
    have h4 : 3 ≤ inducedGirth M (T ∪ {Sum.inr 1}) := three_le (by decide)
    calc inducedGirth M ((T ∪ {Sum.inr 0}) ∪ (T ∪ {Sum.inr 1})) +
          inducedGirth M ((T ∪ {Sum.inr 0}) ∩ (T ∪ {Sum.inr 1})) ≤ 2 + 3 := add_le_add h1 h2
      _ < 3 + 3 := by norm_num
      _ ≤ _ := add_le_add h3 h4
