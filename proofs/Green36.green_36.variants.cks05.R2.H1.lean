import OMAReductions.R_Green36_green_36_variants_cks05_R2
import Mathlib

/-! The square-index construction for Green's problem 36.
Credit: @bigdegenenergy
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R2.H1 := by
  classical
  intro m hm
  have hm₀ : NeZero m := ⟨by omega⟩
  have hm₂₀ : NeZero (m ^ 2) := ⟨pow_ne_zero _ hm₀.out⟩
  let decEqGroup : DecidableEq (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) := Classical.decEq _
  let c (i : Fin (m ^ 2)) : ZMod (m ^ 2) := (i.val : ZMod (m ^ 2))
  have hc : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    simpa only [c, ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
      using congrArg ZMod.val hij
  let A (i : Fin (m ^ 2)) : Finset (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) :=
    {c i} ×ˢ (Finset.univ ×ˢ {0})
  let B (i : Fin (m ^ 2)) : Finset (ZMod (m ^ 2) × ZMod m × ZMod (m ^ 2)) :=
    {c i} ×ˢ ({0} ×ˢ Finset.univ)
  have hcards (i : Fin (m ^ 2)) : (A i).card = m ∧ (B i).card = m ^ 2 := by
    simp [A, B, ZMod.card]
  -- A sum has fixed first coordinate, and the other two coordinates vary freely.
  have hsum (i j : Fin (m ^ 2)) : A i + B j =
      {c i + c j} ×ˢ ((Finset.univ : Finset (ZMod m)) ×ˢ
        (Finset.univ : Finset (ZMod (m ^ 2)))) := by
    ext x
    rw [Finset.mem_add]
    simp only [A, B, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      true_and, and_true]
    constructor
    · rintro ⟨a, ⟨ha, _⟩, b, ⟨hb, _⟩, hab⟩
      simpa only [Prod.fst_add, ha, hb] using (congrArg Prod.fst hab).symm
    · intro hx
      exact ⟨(c i, x.2.1, 0), ⟨rfl, rfl⟩, (c j, 0, x.2.2), ⟨rfl, rfl⟩,
        Prod.ext hx.symm (Prod.ext (add_zero _) (zero_add _))⟩
  refine ⟨A, B, hcards, ?_⟩
  constructor
  · intro i
    rw [hsum, (hcards i).1, (hcards i).2]
    simp [ZMod.card]
  · intro i j k hik
    rw [hsum, hsum, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hxij : x.1 = c i + c j := Finset.mem_singleton.mp (Finset.mem_product.mp hx₁).1
    have hxjk : x.1 = c j + c k := Finset.mem_singleton.mp (Finset.mem_product.mp hx₂).1
    rw [add_comm (c j) (c k)] at hxjk
    exact hik (hc (add_right_cancel (hxij.symm.trans hxjk)))
