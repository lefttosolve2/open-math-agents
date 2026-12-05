import OMAStatements.S_mo_348158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    classical
    let color : OMA.S_mo_348158.EdgeColoring G n :=
      fun u v h => ((hf u v).mp h).exists.choose
    have hcol : ∀ u v (h : G.Adj u v), f u (color h) ≠ f v (color h) ∧
        ∀ j, f u j ≠ f v j → j = color h := by
      intro u v h
      refine ⟨((hf u v).mp h).exists.choose_spec, fun j hj => ?_⟩
      exact ((hf u v).mp h).unique hj ((hf u v).mp h).exists.choose_spec
    have hrel : ∀ i u v, (OMA.S_mo_348158.deleteColor color i).r u v → f u i = f v i := by
      intro i u v h
      have h' : Relation.EqvGen (fun u v => ∃ h : G.Adj u v, color h ≠ i) u v := h
      induction h' with
      | rel a b hab =>
        obtain ⟨h, hne⟩ := hab
        by_contra hcon
        exact hne ((hcol a b h).2 i hcon).symm
      | refl a => rfl
      | symm a b _ ih => exact (ih ‹_›).symm
      | trans a b c _ _ ih1 ih2 => exact (ih1 ‹_›).trans (ih2 ‹_›)
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      exact (hcol u v h).2 (color h.symm) (fun e => (hcol v u h.symm).1 e.symm)
    · intro u v h
      apply f.injective
      funext i
      exact hrel i u v (h i)
    · intro u v
      constructor
      · intro h
        refine ⟨color h, fun hr => (hcol u v h).1 (hrel _ u v hr), ?_⟩
        intro j hj
        by_contra hne
        exact hj (Relation.EqvGen.rel _ _ ⟨h, fun e => hne e.symm⟩)
      · rintro ⟨i, hi, huniq⟩
        rw [hf]
        have hne : f u ≠ f v := by
          intro e
          apply hi
          have : u = v := f.injective e
          subst this
          exact Relation.EqvGen.refl _
        refine ⟨i, ?_, ?_⟩
        · intro e
          apply hne
          funext j
          by_cases hj : j = i
          · subst hj; exact e
          · by_contra hc
            exact hj (huniq j (fun hr => hc (hrel j u v hr)))
        · intro j hj
          exact huniq j (fun hr => hj (hrel j u v hr))
  · rintro ⟨color, -, h2, h3⟩
    classical
    let f : V → Fin n → ℕ := fun u i =>
      ((Finite.equivFin (Quotient (OMA.S_mo_348158.deleteColor color i)))
        (Quotient.mk _ u)).val
    have hfi : ∀ i u v, f u i = f v i ↔ (OMA.S_mo_348158.deleteColor color i).r u v := by
      intro i u v
      constructor
      · intro h
        have h1 := (Finite.equivFin (Quotient (OMA.S_mo_348158.deleteColor color i))).injective
          (Fin.val_injective h)
        exact Quotient.exact h1
      · intro h
        have h1 : Quotient.mk (OMA.S_mo_348158.deleteColor color i) u =
            Quotient.mk (OMA.S_mo_348158.deleteColor color i) v := Quotient.sound h
        simp only [f, h1]
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro u v h
      apply h2
      intro i
      exact (hfi i u v).mp (congrFun h i)
    · intro u v
      rw [h3]
      exact existsUnique_congr (fun i => not_congr (hfi i u v).symm)
