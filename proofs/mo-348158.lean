import OMAStatements.S_mo_348158
import Mathlib

open OMA.S_mo_348158 in
theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  classical
  constructor
  · rintro ⟨f, hf⟩
    let color : EdgeColoring G n := fun u v h => Classical.choose ((hf u v).mp h).exists
    have hspec : ∀ u v (h : G.Adj u v), f u (color h) ≠ f v (color h) :=
      fun u v h => Classical.choose_spec ((hf u v).mp h).exists
    have huniq : ∀ u v (h : G.Adj u v) (i : Fin n), f u i ≠ f v i → i = color h :=
      fun u v h i hi => ((hf u v).mp h).unique hi (hspec u v h)
    have hinv : ∀ (i : Fin n) (x y : V), (deleteColor color i).r x y → f x i = f y i := by
      intro i x y hxy
      have hxy' : Relation.EqvGen (fun u v => ∃ h : G.Adj u v, color h ≠ i) x y := hxy
      clear hxy
      induction hxy' with
      | rel a b hab =>
          obtain ⟨h, hc⟩ := hab
          by_contra hne
          exact hc (huniq a b h i hne).symm
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      exact huniq u v h (color h.symm) (Ne.symm (hspec v u h.symm))
    · intro u v hall
      apply f.injective
      funext i
      exact hinv i u v (hall i)
    · intro u v
      constructor
      · intro h
        refine ⟨color h, ?_, ?_⟩
        · intro hr
          exact hspec u v h (hinv _ u v hr)
        · intro j hj
          by_contra hne
          apply hj
          exact Relation.EqvGen.rel _ _ ⟨h, fun e => hne e.symm⟩
      · rintro ⟨i, hi, huni⟩
        apply (hf u v).mpr
        have hoth : ∀ j, j ≠ i → f u j = f v j := by
          intro j hj
          apply hinv j u v
          by_contra hr
          exact hj (huni j hr)
        refine ⟨i, ?_, ?_⟩
        · intro heq
          have huv : u = v := by
            apply f.injective
            funext j
            by_cases hj : j = i
            · subst hj; exact heq
            · exact hoth j hj
          subst huv
          exact hi (Relation.EqvGen.refl _)
        · intro j hj
          by_contra hne
          exact hj (hoth j hne)
  · rintro ⟨color, _hsym, hsep, hadj⟩
    choose g hg using fun i => exists_injective_nat (Quotient (deleteColor color i))
    let F : V → Fin n → ℕ := fun u i => g i (Quotient.mk _ u)
    have key : ∀ u v i, F u i = F v i ↔ (deleteColor color i).r u v := by
      intro u v i
      constructor
      · intro h
        exact Quotient.exact (hg i h)
      · intro h
        exact congrArg (g i) (Quotient.sound h)
    have hinj : Function.Injective F := by
      intro u v h
      apply hsep
      intro i
      exact (key u v i).mp (congrFun h i)
    refine ⟨⟨F, hinj⟩, ?_⟩
    intro u v
    rw [hadj u v]
    have hiff : ∀ i, (¬ (deleteColor color i).r u v ↔ F u i ≠ F v i) :=
      fun i => not_congr (key u v i).symm
    exact existsUnique_congr hiff
