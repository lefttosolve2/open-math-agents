import OMAStatements.S_arxiv_2302_04976
import Mathlib

namespace OMA.S_arxiv_2302_04976

theorem aux {α : Type} [Fintype α] [PartialOrder α] :
    ∃ f : α ≃ Fin (Fintype.card α), StrictMono f := by
  let _ : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e := Fintype.orderIsoFinOfCardEq (LinearExtension α)
    (rfl : Fintype.card (LinearExtension α) = Fintype.card α)
  refine ⟨e.symm.toEquiv, ?_⟩
  intro a b hab
  have h1 : toLinearExtension a < toLinearExtension b :=
    toLinearExtension.monotone.strictMono_of_injective (fun x y h => h) hab
  exact e.symm.strictMono h1

theorem mainP : ∀ (n : ℕ) (R P : Fin n → Fin n → Prop),
    RootClosed R → RootClosed P →
    (∀ ⦃i j⦄, R i j → ¬ R j i) →
    (∀ ⦃i j⦄, i ≠ j → P i j ∨ P j i) →
    (∀ ⦃i j⦄, R i j → P i j) →
    ∃ w : Equiv.Perm (Fin n),
      (∀ ⦃i j⦄, R i j → w i < w j) ∧
      (∀ ⦃i j⦄, w i < w j → P i j) := by
  intro n R P hR hP hasym htot hRP
  obtain ⟨_, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  let Q : Fin n → Fin n → Prop := fun i j => P i j ∧ (¬ P j i ∨ R i j)
  have Qirr : ∀ i, ¬ Q i i := fun i h => hPirr i h.1
  have Qasym : ∀ i j, Q i j → Q j i → False := by
    rintro i j ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases h2 with h2 | h2
    · exact h2 h3
    rcases h4 with h4 | h4
    · exact h4 h1
    · exact hasym h2 h4
  have Qtr : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k hij hjk
    have hik : i ≠ k := by rintro rfl; exact Qasym _ _ hij hjk
    have hij' : i ≠ j := by rintro rfl; exact Qirr _ hij
    have hjk' : j ≠ k := by rintro rfl; exact Qirr _ hjk
    obtain ⟨p1, q1⟩ := hij
    obtain ⟨p2, q2⟩ := hjk
    refine ⟨hPtr hik p1 p2, ?_⟩
    by_cases hpji : P j i
    · have hRij : R i j := q1.resolve_left (not_not.mpr hpji)
      rcases q2 with q2 | q2
      · left; intro hki; exact q2 (hPtr hjk'.symm hki p1)
      · right; exact hRtr hik hRij q2
    · left; intro hki; exact hpji (hPtr hij'.symm p2 hki)
  let PO : PartialOrder (Fin n) :=
    { le := fun i j => i = j ∨ Q i j
      le_refl := fun i => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (Qtr _ _ _ h1 h2)
      lt := fun i j => (i = j ∨ Q i j) ∧ ¬ (j = i ∨ Q j i)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := by
        intro a b h1 h2
        rcases h1 with h1 | h1
        · exact h1
        rcases h2 with h2 | h2
        · exact h2.symm
        · exact (Qasym _ _ h1 h2).elim }
  obtain ⟨f, hf⟩ := @aux (Fin n) _ PO
  let w : Equiv.Perm (Fin n) := f.trans (finCongr (Fintype.card_fin n))
  have hlt : ∀ i j, Q i j → w i < w j := by
    intro i j hq
    have h1 : @LT.lt (Fin n) PO.toLT i j := by
      show (i = j ∨ Q i j) ∧ ¬ (j = i ∨ Q j i)
      refine ⟨Or.inr hq, ?_⟩
      rintro (h | h)
      · subst h; exact Qirr _ hq
      · exact Qasym _ _ hq h
    have h2 := hf h1
    rw [Fin.lt_def] at h2 ⊢
    simpa [w] using h2
  clear hf
  clear PO
  refine ⟨w, fun i j hRij => hlt i j ⟨hRP hRij, Or.inr hRij⟩, fun i j hw => ?_⟩
  by_contra hn
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hw
  have hpji : P j i := (htot hij).resolve_left hn
  exact absurd (hlt j i ⟨hpji, Or.inl hn⟩) (not_lt.mpr hw.le)

end OMA.S_arxiv_2302_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main :=
  OMA.S_arxiv_2302_04976.mainP
