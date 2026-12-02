import OMAStatements.S_mo_348158
import Mathlib

namespace OMA.W245

open OMA.S_mo_348158

theorem r_iff {V : Type} {G : SimpleGraph V} {n : ℕ} (color : EdgeColoring G n) (i : Fin n)
    (u v : V) : (deleteColor color i).r u v ↔
      Relation.EqvGen (fun u v => ∃ h : G.Adj u v, color h ≠ i) u v := Iff.rfl

theorem fwd {V : Type} (n : ℕ) (G : SimpleGraph V) (f : V ↪ (Fin n → ℕ))
    (hf : ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i) :
    ∃ color : EdgeColoring G n,
        (∀ u v (h : G.Adj u v), color h.symm = color h) ∧
        (∀ u v, (∀ i, (deleteColor color i).r u v) → u = v) ∧
        (∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) := by
  classical
  let color : EdgeColoring G n := fun u v h => ((hf u v).1 h).exists.choose
  have hc1 : ∀ u v (h : G.Adj u v), f u (color h) ≠ f v (color h) := fun u v h =>
    ((hf u v).1 h).exists.choose_spec
  have hc2 : ∀ u v (h : G.Adj u v) j, f u j ≠ f v j → j = color h := fun u v h j hj =>
    ((hf u v).1 h).unique hj (hc1 u v h)
  have L : ∀ i u v, (deleteColor color i).r u v → f u i = f v i := by
    intro i u v huv
    rw [r_iff] at huv
    induction huv with
    | rel x y hxy =>
      obtain ⟨h, hne⟩ := hxy
      by_contra hc
      exact hne (hc2 x y h i hc).symm
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have Rr : ∀ i u v (h : G.Adj u v), color h ≠ i → (deleteColor color i).r u v := by
    intro i u v h hne
    rw [r_iff]
    exact Relation.EqvGen.rel _ _ ⟨h, hne⟩
  refine ⟨color, ?_, ?_, ?_⟩
  · intro u v h
    exact hc2 u v h _ (fun e => hc1 v u h.symm e.symm)
  · intro u v huv
    apply f.injective
    funext i
    exact L i u v (huv i)
  · intro u v
    constructor
    · intro h
      refine ⟨color h, fun hr => hc1 u v h (L _ u v hr), ?_⟩
      intro j hj
      by_contra hne
      exact hj (Rr j u v h (Ne.symm hne))
    · rintro ⟨i, hi, huniq⟩
      have hj : ∀ j, j ≠ i → f u j = f v j := by
        intro j hji
        by_contra hc
        apply hji
        apply huniq
        intro hr
        exact hc (L j u v hr)
      rw [hf]
      refine ⟨i, ?_, ?_⟩
      · intro he
        apply hi
        have : u = v := by
          apply f.injective
          funext j
          by_cases hji : j = i
          · subst hji; exact he
          · exact hj j hji
        subst this
        exact (deleteColor color i).iseqv.refl u
      · intro j hne
        by_contra hji
        exact hne (hj j hji)

theorem bwd {V : Type} [Finite V] (n : ℕ) (G : SimpleGraph V) (color : EdgeColoring G n)
    (h2 : ∀ u v, (∀ i, (deleteColor color i).r u v) → u = v)
    (h3 : ∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) :
    ∃ f : V ↪ (Fin n → ℕ), ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i := by
  have e : ∀ i : Fin n, ∃ g : Quotient (deleteColor color i) → ℕ, Function.Injective g :=
    fun i => exists_injective_nat _
  choose g hg using e
  have key : ∀ i u v, g i (Quotient.mk _ u) = g i (Quotient.mk _ v) ↔
      (deleteColor color i).r u v := by
    intro i u v
    rw [(hg i).eq_iff, Quotient.eq]
  let F : V → (Fin n → ℕ) := fun u i => g i (Quotient.mk _ u)
  have Finj : Function.Injective F := by
    intro u v huv
    apply h2
    intro i
    exact (key i u v).1 (congrFun huv i)
  refine ⟨⟨F, Finj⟩, ?_⟩
  intro u v
  rw [h3]
  apply existsUnique_congr
  intro i
  show ¬ _ ↔ ¬ (F u i = F v i)
  rw [key]

end OMA.W245

open OMA.W245 in
theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    exact fwd n G f hf
  · rintro ⟨color, -, h2, h3⟩
    exact bwd n G color h2 h3

