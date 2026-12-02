import OMAStatements.S_mo_408116
import Mathlib

namespace OMA.W270c

open Classical in
noncomputable def lift {S : Type} (f₂ : S → S) (p : (S → S) × (S → S)) : (S → S) × (S → S) :=
  (fun y => if hy : ∃ x, p.2 x = y then f₂ (Classical.choose hy) else p.1 y, p.2)

theorem mono (S : Type) [Finite S] (f₁ f₂ : S → S)
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y) :
    OMA.S_mo_408116.numFact f₁ ≤ OMA.S_mo_408116.numFact f₂ := by
  classical
  have hmap : ∀ p : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁}, (lift f₂ p.1).1 ∘ (lift f₂ p.1).2 = f₂ := by
    rintro ⟨⟨g, h⟩, hp⟩
    funext x
    have hy : ∃ x', h x' = h x := ⟨x, rfl⟩
    simp only [lift, Function.comp_apply, dif_pos hy]
    apply hf
    have e1 := congrFun hp (Classical.choose hy)
    have e2 := congrFun hp x
    simp only [Function.comp_apply] at e1 e2
    rw [← e1, ← e2, Classical.choose_spec hy]
  let Φ : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁} → {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₂} :=
    fun p => ⟨lift f₂ p.1, hmap p⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨g, h⟩, hp⟩ ⟨⟨g', h'⟩, hp'⟩ heq
    have heq' := congrArg Subtype.val heq
    simp only [Φ, lift, Prod.mk.injEq] at heq'
    obtain ⟨hg, hh⟩ := heq'
    subst hh
    have : g = g' := by
      funext y
      by_cases hy : ∃ x, h x = y
      · obtain ⟨x, rfl⟩ := hy
        have e1 := congrFun hp x
        have e2 := congrFun hp' x
        simp only [Function.comp_apply] at e1 e2
        rw [e1, e2]
      · have := congrFun hg y
        simp only [dif_neg hy] at this
        exact this
    subst this
    rfl
  exact Nat.card_le_card_of_injective Φ hinj

end OMA.W270c

theorem OMA.solution : type_of% @OMA.S_mo_408116.main := by
  refine ⟨fun S _ f₁ f₂ hf => OMA.W270c.mono S f₁ f₂ hf, fun S _ f c => ?_⟩
  exact OMA.W270c.mono S f (fun _ => c) (fun _ _ _ => rfl)

