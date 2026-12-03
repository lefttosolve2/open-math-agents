import OMAStatements.S_arxiv_1904_04481
import Mathlib
open Finset
open scoped BigOperators
namespace Attempt
lemma split {α R : Type*} [DecidableEq α] [CommRing R] (s : Finset α) (x : α) (hx : x ∉ s) (f : Finset α → R) :
 (∑ b ∈ (insert x s).powerset, (-1:R)^((insert x s).card-b.card)*f b) =
 -(∑ b ∈ s.powerset, (-1:R)^(s.card-b.card)*f b) +
 (∑ b ∈ s.powerset, (-1:R)^(s.card-b.card)*f (insert x b)) := by
 have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
  simp only [disjoint_left, mem_powerset, mem_image]
  rintro a ha ⟨b, hb, rfl⟩
  exact hx (ha (mem_insert_self _ _))
 rw [powerset_insert, sum_union hd, sum_image]
 · rw [← sum_neg_distrib]
   congr 1
   · apply sum_congr rfl
     intro b hb
     have hb' := mem_powerset.mp hb
     rw [card_insert_of_notMem hx, show s.card + 1 - b.card = (s.card - b.card) + 1 by have := card_le_card hb'; omega, pow_succ]
     ring
   · apply sum_congr rfl
     intro b hb
     have hxb : x ∉ b := fun h => hx (mem_powerset.mp hb h)
     simp [card_insert_of_notMem hx, card_insert_of_notMem hxb]
 · intro a ha b hb hab
   have hxa : x ∉ a := fun h => hx (mem_powerset.mp ha h)
   have hxb : x ∉ b := fun h => hx (mem_powerset.mp hb h)
   simpa [hxa, hxb] using congrArg (erase · x) hab
lemma inv {α R : Type*} [DecidableEq α] [CommRing R] (s : Finset α) (f : Finset α → R) :
    (∑ a ∈ s.powerset, ∑ b ∈ a.powerset, (-1 : R)^(a.card-b.card)*f b) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x s hx ih =>
    have hd : Disjoint s.powerset (s.powerset.image (insert x)) := by
      simp only [disjoint_left, mem_powerset, mem_image]
      rintro a ha ⟨b, hb, rfl⟩
      exact hx (ha (mem_insert_self _ _))
    rw [powerset_insert, sum_union hd, sum_image]
    · have hs : ∀ a ∈ s.powerset, x ∉ a := fun a ha h => hx (mem_powerset.mp ha h)
      have he := sum_congr rfl (fun a ha => split a x (hs a ha) f)
      rw [he, sum_add_distrib, sum_neg_distrib, ih, ih]
      ring
    · intro a ha b hb hab
      have hxa : x ∉ a := fun h => hx (mem_powerset.mp ha h)
      have hxb : x ∉ b := fun h => hx (mem_powerset.mp hb h)
      simpa [hxa, hxb] using congrArg (erase · x) hab
lemma full (n : ℕ) : (OMA.S_arxiv_1904_04481.ofCuts n univ).blocks = List.replicate n 1 := by
  let c := Composition.ones n
  have hc : OMA.S_arxiv_1904_04481.ofCuts n univ = c := by
    apply (compositionEquiv n).injective
    simp only [OMA.S_arxiv_1904_04481.ofCuts, Equiv.trans_apply, Equiv.apply_symm_apply]
    ext i
    simp [c, compositionEquiv, compositionAsSetEquiv, Composition.toCompositionAsSet]
    simp [Composition.boundaries, Composition.boundary, Composition.ones]
    constructor
    · intro _
      refine ⟨⟨i.val, ?_⟩, mem_univ _, ?_⟩
      · simpa [Composition.length] using i.isLt
      · apply Fin.ext
        simp [Composition.sizeUpTo]
        omega
    · intro _
      by_cases h0 : i = 0
      · exact Or.inl h0
      by_cases hn : i = Fin.last n
      · exact Or.inr (Or.inl hn)
      have hi0 : i.val ≠ 0 := fun hh => h0 (Fin.ext hh)
      have hin : i.val ≠ n := fun hh => hn (Fin.ext hh)
      have hib := i.isLt
      refine Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, ?_⟩)
      simp only [Fin.val_mk]
      omega
  rw [hc]
  simp [c]
end Attempt
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04481.main := by
  intro R _ n h
  classical
  have hi := Attempt.inv (Finset.univ : Finset (Fin (n-1)))
    (fun b => ((OMA.S_arxiv_1904_04481.ofCuts n b).blocks.map h).prod)
  simpa [OMA.S_arxiv_1904_04481.ribbon, Attempt.full] using hi
