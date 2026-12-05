import OMAStatements.S_mo_269891
import Mathlib
namespace OMA.P269891

open Polynomial

theorem tp_eq (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) (k : ℕ) :
    OMA.S_mo_269891.trinomialPower n s hs a k = a ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    rw [OMA.S_mo_269891.trinomialPower]
    split_ifs with hk
    · rw [IH (k - n + s) (by omega), IH (k - n) (by omega)]
      have : k = (k - n) + n := by omega
      conv_rhs => rw [this, pow_add, ha]
      ring
    · rfl

theorem tri_monic (n s : ℕ) (hs : s < n) : ((X : ℂ[X]) ^ n - X ^ s - 1).Monic := by
  rw [sub_sub]
  apply Monic.sub_of_left (monic_X_pow n)
  rw [degree_X_pow]
  calc ((X : ℂ[X]) ^ s + 1).degree ≤ max (((X : ℂ[X]) ^ s).degree) ((1 : ℂ[X]).degree) :=
        degree_add_le _ _
    _ < n := by
        rw [degree_X_pow, degree_one]
        apply max_lt <;> exact_mod_cast (by omega)

theorem tri_deg (n s : ℕ) (hs : s < n) : ((X : ℂ[X]) ^ n - X ^ s - 1).natDegree = n := by
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  calc ((X : ℂ[X]) ^ s + 1).natDegree ≤ max (((X : ℂ[X]) ^ s).natDegree) ((1 : ℂ[X]).natDegree) :=
        natDegree_add_le _ _
    _ < n := by rw [natDegree_X_pow, natDegree_one]; omega

end OMA.P269891

open Polynomial OMA.P269891 in
theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  have hfm : f.Monic := tri_monic n s hs
  have hgm : g.Monic := tri_monic i j hj
  have hfd : f.natDegree = n := tri_deg n s hs
  have hgd : g.natDegree = i := tri_deg i j hj
  have hfs : f.Splits := IsAlgClosed.splits f
  have hgs : g.Splits := IsAlgClosed.splits g
  have hres : f.resultant g n i = f.resultant g := by rw [hfd, hgd]
  rw [hres, resultant_eq_prod_roots_sub f g hfm hgm hfs hgs, Multiset.prod_map_product_eq_prod_prod]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a ha
  have hroot : f.eval a = 0 := (mem_roots hfm.ne_zero).1 ha
  have ha' : a ^ n = a ^ s + 1 := by
    have : a ^ n - a ^ s - 1 = 0 := by simpa [f] using hroot
    linear_combination this
  rw [tp_eq n s hs a ha' i, tp_eq n s hs a ha' j]
  have := hgs.eval_eq_prod_roots_of_monic hgm a
  simp only [g, eval_sub, eval_pow, eval_X, eval_one] at this
  rw [this]
