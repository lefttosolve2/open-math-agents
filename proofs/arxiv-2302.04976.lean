import OMAStatements.S_arxiv_2302_04976

namespace OMA.S_arxiv_2302_04976

def Coordinates (n : ℕ) := Fin n

lemma exists_ordering {n : ℕ} (s : Fin n → Fin n → Prop)
    (hsTrans : ∀ ⦃i j k⦄, s i j → s j k → s i k)
    (hsAsymm : ∀ ⦃i j⦄, s i j → ¬ s j i) :
    ∃ w : Equiv.Perm (Fin n), ∀ ⦃i j⦄, s i j → w i < w j := by
  classical
  let order : PartialOrder (Coordinates n) := {
    le i j := i = j ∨ s i j
    le_refl i := Or.inl rfl
    le_trans := by
      rintro i j k (rfl | hij) hjk
      · exact hjk
      rcases hjk with rfl | hjk
      · exact Or.inr hij
      · exact Or.inr (hsTrans hij hjk)
    le_antisymm := by
      rintro i j (rfl | hij) hji
      · rfl
      rcases hji with hji | hji
      · exact hji.symm
      · exact (hsAsymm hij hji).elim }
  let e : Fin n ≃ LinearExtension (Coordinates n) := Equiv.refl (Fin n)
  let _ : Fintype (LinearExtension (Coordinates n)) := Fintype.ofEquiv (Fin n) e
  have hc : Fintype.card (LinearExtension (Coordinates n)) = n :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin n)
  let f := (Fintype.orderIsoFinOfCardEq _ hc).symm
  refine ⟨e.trans f.toEquiv, ?_⟩
  intro i j hij
  have hle : @LE.le (Coordinates n) order.toLE i j := Or.inr hij
  have he : e i ≤ e j :=
    (toLinearExtension : Coordinates n →o LinearExtension (Coordinates n)).monotone hle
  have hne : i ≠ j := by
    rintro rfl
    exact hsAsymm hij hij
  exact f.strictMono (lt_of_le_of_ne he (fun h => hne (e.injective h)))

end OMA.S_arxiv_2302_04976

open OMA.S_arxiv_2302_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  classical
  intro n R P hR hP hRAsymm hPTotal hRP
  let p (i j : Fin n) : Prop := i = j ∨ P i j
  have pTrans : ∀ ⦃i j k⦄, p i j → p j k → p i k := by
    rintro i j k (rfl | hij) hjk
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    by_cases hik : i = k
    · exact Or.inl hik
    · exact Or.inr (hP.2 hik hij hjk)
  let s (i j : Fin n) : Prop := R i j ∨ (p i j ∧ ¬ p j i)
  have sToP : ∀ ⦃i j⦄, s i j → p i j := by
    rintro i j (hij | hij)
    · exact Or.inr (hRP hij)
    · exact hij.1
  have sAsymm : ∀ ⦃i j⦄, s i j → ¬ s j i := by
    intro i j hij hji
    have pij := sToP hij
    have pji := sToP hji
    rcases hij with hij | hij
    · rcases hji with hji | hji
      · exact hRAsymm hij hji
      · exact hji.2 pij
    · exact hij.2 pji
  have sTrans : ∀ ⦃i j k⦄, s i j → s j k → s i k := by
    intro i j k hij hjk
    have hik := pTrans (sToP hij) (sToP hjk)
    rcases hij with hij | hij
    · rcases hjk with hjk | hjk
      · have hne : i ≠ k := by
          rintro rfl
          exact hRAsymm hij hjk
        exact Or.inl (hR.2 hne hij hjk)
      · exact Or.inr ⟨hik, fun hki => hjk.2 (pTrans hki (Or.inr (hRP hij)))⟩
    · exact Or.inr ⟨hik, fun hki => hij.2 (pTrans (sToP hjk) hki)⟩
  obtain ⟨w, hw⟩ := exists_ordering s sTrans sAsymm
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    exact hw (Or.inl hij)
  intro i j hij
  by_contra h
  have hne : i ≠ j := fun heq => (ne_of_lt hij) (congrArg w heq)
  have hji : P j i := (hPTotal hne).resolve_left h
  have hp : ¬ p i j := by
    rintro (heq | hp)
    · exact hne heq
    · exact h hp
  exact (not_lt_of_gt hij) (hw (Or.inr ⟨Or.inr hji, hp⟩))
