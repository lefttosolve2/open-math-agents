import OMAStatements.S_mo_445542

open OMA.S_mo_445542 Finset
namespace OMA.X_mo_445542

abbrev E := Fin 3 ⊕ Fin 2
def L : Finset E := {Sum.inl 0,Sum.inl 1,Sum.inl 2}
def R : Finset E := {Sum.inr 0,Sum.inr 1}
def ok (I : Finset E) : Prop := ¬ L ⊆ I ∧ ¬ R ⊆ I

theorem hereditary {I J : Finset E} (h : ok J) (hIJ : I ⊆ J) : ok I :=
  ⟨fun e => h.1 (e.trans hIJ),fun e => h.2 (e.trans hIJ)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2000 in
theorem exchange : ∀ I J : Finset E, ok I → ok J → I.card < J.card →
    ∃ e ∈ J, e ∉ I ∧ ok (insert e I) := by
  unfold ok L R
  decide

noncomputable def model := (IndepMatroid.ofFinset Set.univ ok
  (by unfold ok L R; decide) (fun {_ _} => hereditary) (fun {_ _} => exchange _ _) (fun {_} _ => Set.subset_univ _)).matroid

theorem indep_iff (I : Finset E) : model.Indep (I : Set E) ↔ ok I := by
  unfold model
  rw [IndepMatroid.matroid_indep_iff,IndepMatroid.ofFinset_indep]

theorem girth (S : Finset E) : inducedGirth model S = if R ⊆ S then 2 else if L ⊆ S then 3 else ⊤ := by
  have hL : L.card=3 := by decide
  have hR : R.card=2 := by decide
  have dep (D : Finset E) : ¬model.Indep (D : Set E) ↔ L⊆D ∨ R⊆D := by rw [indep_iff]; unfold ok; tauto
  have lower {b : ℕ∞} (h : ∀ D : Finset E, D⊆S → (L⊆D ∨ R⊆D) → b ≤ D.card) : b ≤ inducedGirth model S :=
    le_iInf (fun D => h _ D.2.1 ((dep _).mp D.2.2))
  have upper (D : Finset E) (h : D⊆S) (hd : L⊆D ∨ R⊆D) : inducedGirth model S ≤ D.card :=
    iInf_le_of_le ⟨D,h,(dep _).mpr hd⟩ le_rfl
  by_cases hr : R⊆S
  · rw [if_pos hr]
    apply le_antisymm
    · simpa [hR] using upper R hr (Or.inr (Subset.rfl))
    · apply lower
      intro D _ hd
      rcases hd with hl|hr
      · exact_mod_cast (show 2≤D.card by have := card_le_card hl; omega)
      · exact_mod_cast (show 2≤D.card by have := card_le_card hr; omega)
  · rw [if_neg hr]
    by_cases hl : L⊆S
    · rw [if_pos hl]
      apply le_antisymm
      · simpa [hL] using upper L hl (Or.inl (Subset.rfl))
      · apply lower
        intro D hD hd
        rcases hd with h|h
        · exact_mod_cast (show 3≤D.card by have := card_le_card h; omega)
        · exact (hr (h.trans hD)).elim
    · rw [if_neg hl]
      apply top_unique
      apply lower
      intro D hD hd
      exact hd.elim (fun h => (hl (h.trans hD)).elim) (fun h => (hr (h.trans hD)).elim)

end OMA.X_mo_445542

open OMA.X_mo_445542 in
theorem OMA.solution : type_of% @OMA.S_mo_445542.main := by
  constructor
  · intro E M S T h
    apply le_iInf
    intro D
    exact iInf_le_of_le ⟨D.val,D.2.1.trans h,D.2.2⟩ le_rfl
  · refine ⟨model,rfl,L,R,L ∪ {Sum.inr 0},L ∪ {Sum.inr 1},?_,?_⟩
    all_goals simp only [girth]
    all_goals norm_num [L,R,Finset.subset_iff,Finset.mem_insert,Finset.mem_singleton] <;> decide
