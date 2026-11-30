import OMAStatements.S_mo_154721
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

-- Problem: the interpolating polynomial of x ↦ r^x on ZMod p has degree p - 1 (MathOverflow 154721)
-- Credit: @yhay81
-- Elkies' argument: g = f(X+1) - r f has deg ≤ deg f, vanishes at every x ≠ -1, and
-- g(-1) = 1 - r^p = 1 - r ≠ 0.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_154721.main := by
  intro p _ r hr f hdeg hf
  have hp := (Fact.out : p.Prime)
  have h1p : 1 < p := hp.one_lt
  haveI : Fact (1 < p) := ⟨h1p⟩
  set g : (ZMod p)[X] := f.comp (X + 1) - C r * f with hg
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hnegval : (-1 : ZMod p).val = p - 1 := by
    rw [ZMod.neg_val, if_neg one_ne_zero, hval1]
  have hroot : ∀ x : ZMod p, x ≠ -1 → g.eval x = 0 := by
    intro x hx
    have hlt : x.val + (1 : ZMod p).val < p := by
      rw [hval1]
      have := ZMod.val_lt x
      by_contra hc
      apply hx
      have hxv : x.val = p - 1 := by omega
      rw [← ZMod.natCast_zmod_val x, hxv, ← hnegval, ZMod.natCast_zmod_val]
    have hv := ZMod.val_add_of_lt hlt
    rw [hval1] at hv
    simp only [hg, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_mul, eval_C, hf, hv]
    ring
  have hgm1 : g.eval (-1) = 1 - r := by
    simp only [hg, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_mul, eval_C, hf]
    rw [neg_add_cancel, ZMod.val_zero, pow_zero, hnegval, ← pow_succ',
      Nat.sub_add_cancel h1p.le, ZMod.pow_card]
  have hg0 : g ≠ 0 := by
    intro h
    have := hgm1
    rw [h, eval_zero] at this
    exact hr (sub_eq_zero.1 this.symm).symm
  have hsub : (Finset.univ.erase (-1 : ZMod p)).val ⊆ g.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_erase] at hz
    rw [mem_roots hg0]
    exact hroot z hz.1
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  have hgdeg : g.natDegree ≤ f.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_comp]
      have : (X + 1 : (ZMod p)[X]).natDegree = 1 := by
        rw [← C_1, natDegree_X_add_C]
      rw [this, mul_one]
    · exact natDegree_C_mul_le _ _
  omega
