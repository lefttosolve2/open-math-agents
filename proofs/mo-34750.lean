import OMAStatements.S_mo_34750
import Mathlib

/-!
# Proof for `mo-34750`

Proves `OMA.S_mo_34750.main`:
* For a limit cone `c` of `X : Functor J (Type _)`, choosing `l x` to be the indexed infimum of
  `fun j => label j (c.π.app j x)` gives `l x ≤ label j (c.π.app j x)`, and for any labeled cone
  `(s, ls)` the unique mediating function `hc.lift s` preserves `ls x ≤ l (f x)` since `ls x` is
  a lower bound of the same range.
* Dually, for a colimit cocone `c`, choosing `l x` to be the indexed supremum of
  `{a | ∃ j y, c.ι.app j y = x ∧ label j y = a}` gives `label j y ≤ l (c.ι.app j y)`, and for any
  labeled cocone `(s, ls)` the unique mediating function `hc.desc s` satisfies `l x ≤ ls (f x)`
  since `ls (f x)` is an upper bound.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  refine ⟨?_, ?_⟩
  · intro c hc hglb
    choose l hl using hglb
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, fun s ls hls => ?_⟩
    refine ⟨hc.lift s, ⟨fun j x => ?_, fun x => ?_⟩, fun f hf => ?_⟩
    · exact ConcreteCategory.congr_hom (hc.fac s j) x
    · refine (hl (hc.lift s x)).2 ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hfac : c.π.app j (hc.lift s x) = s.π.app j x :=
        ConcreteCategory.congr_hom (hc.fac s j) x
      rw [hfac]
      exact hls j x
    · have hf_eq : TypeCat.ofHom f = hc.lift s := by
        apply hc.uniq s (TypeCat.ofHom f)
        intro j
        ext x
        exact hf.1 j x
      ext x
      exact ConcreteCategory.congr_hom hf_eq x
  · intro c hc hlub
    choose l hl using hlub
    refine ⟨l, fun j y => (hl (c.ι.app j y)).1 ⟨j, y, rfl, rfl⟩, fun s ls hls => ?_⟩
    refine ⟨hc.desc s, ⟨fun j y => ?_, fun x => ?_⟩, fun f hf => ?_⟩
    · exact ConcreteCategory.congr_hom (hc.fac s j) y
    · refine (hl x).2 ?_
      rintro a ⟨j, y, hyx, rfl⟩
      have hfac : hc.desc s (c.ι.app j y) = s.ι.app j y :=
        ConcreteCategory.congr_hom (hc.fac s j) y
      rw [← hyx, hfac]
      exact hls j y
    · have hf_eq : TypeCat.ofHom f = hc.desc s := by
        apply hc.uniq s (TypeCat.ofHom f)
        intro j
        ext y
        exact hf.1 j y
      ext y
      exact ConcreteCategory.congr_hom hf_eq y
