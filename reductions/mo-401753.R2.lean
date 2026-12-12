import OMAStatements.S_mo_401753
import Mathlib.Data.ZMod.Basic

-- Credit: @sunidhiashtekar. The elementary move and singleton/pair lemmas below
-- are adapted from @UlteriorAI's PR #157099 on divisibility chains.
namespace OMA.R_mo_401753_R2

open OMA.S_mo_401753 Multiset

private theorem singleton_loses {L : Set (Multiset ℕ)} (hL : IsPSet L) (a : ℕ) :
    a ::ₘ 0 ∈ L := by
  apply (hL _).2
  rintro q ⟨u, v, h, -⟩
  have := card_le_card h
  simp at this

/-- The game tests needed for this search start at three heaps. A compatible
pair has an entirely arithmetic witness involving four natural numbers. -/
def H1 : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧ (∀ x ∈ S, 0 < x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → ∃ g a b c d : ℕ, 0 < g ∧
      x = g*(a+b) ∧ y = g*(c+d) ∧ a*d = b*c+1 ∧
      (((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,1,0,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,0,1,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (0,1,1,0))) ∧
    ∀ L : Set (Multiset ℕ), OMA.S_mo_401753.IsPSet L →
      ∀ T : Finset ℕ, 3 ≤ T.card → (T : Set ℕ) ⊆ S → T.val ∈ L

/-- A pair is losing exactly when its row-sum certificate has odd permutation
parity modulo two. This covers arbitrary positive pairs. -/
def H2 : Prop :=
  ∀ L : Set (Multiset ℕ), OMA.S_mo_401753.IsPSet L → ∀ x y : ℕ, ∀ (_ : 0<x) (_ : 0<y),
    (x ::ₘ y ::ₘ 0 ∈ L) ↔ ∃ g a b c d : ℕ, 0<g ∧ x=g*(a+b) ∧ y=g*(c+d) ∧
      a*d=b*c+1 ∧ (((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,1,0,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (1,0,1,1) ∨
       ((a : ZMod 2), (b : ZMod 2), (c : ZMod 2), (d : ZMod 2)) = (0,1,1,0))

theorem main : H1 → H2 → type_of% @OMA.S_mo_401753.main := by
  rintro ⟨S,hi,hpos,hpairs,hmany⟩ classify
  refine ⟨S,hi,hpos,?_⟩
  intro L hL T hne hsub
  by_cases big : 3 ≤ T.card
  · exact hmany _ hL _ big hsub
  have hp := Finset.card_pos.mpr hne
  rcases (show T.card=1 ∨ T.card=2 by omega) with h|h
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    exact singleton_loses hL x
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h
    have hx : x ∈ S := hsub (by simp)
    have hy : y ∈ S := hsub (by simp)
    have pair {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (hlt : u<v) : u ::ₘ v ::ₘ 0 ∈ L := by
      exact (classify L hL u v (hpos u hu) (hpos v hv)).2 (hpairs u hu v hv hlt)
    have hval : (insert x ({y} : Finset ℕ)).val = x ::ₘ y ::ₘ 0 := by
      rw [Finset.insert_val_of_notMem (by simpa using hxy)]; rfl
    rw [hval]
    rcases lt_or_gt_of_ne hxy with h|h
    · exact pair hx hy h
    · rw [Multiset.cons_swap]; exact pair hy hx h

end OMA.R_mo_401753_R2
