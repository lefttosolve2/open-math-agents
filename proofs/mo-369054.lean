import OMAStatements.S_mo_369054
import Mathlib

open Matrix Finset OMA.S_mo_369054
open scoped Function

namespace OMA.X_mo_369054

private def P (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => (if i.val+1=j.val then 1 else 0) - if i=Fin.last n then 1 else 0

private theorem cmul (n : ℕ) : C (n+1) * P n = -(C (n+1)).transpose := by
  ext i j
  have hs : (∑ k : Fin (n+1), (if i≤k then 1 else 0)*(if k.val+1=j.val then 1 else 0) : ℤ) =
      if i<j then 1 else 0 := by
    refine Fin.cases ?_ (fun a => ?_) j
    · simp
    · have he (k : Fin (n+1)) : k.val+1=(Fin.succ a).val ↔ k=a.castSucc := by
        simp [Fin.ext_iff]
      simp_rw [he,mul_ite,mul_one,mul_zero]
      have hi : i ≤ a.castSucc ↔ i < a.succ := by
        change i.val ≤ a.val ↔ i.val < a.val+1
        omega
      rw [sum_eq_single a.castSucc]
      · simp [hi]
      · intro k _ hk
        simp [hk]
      · simp
  have ht : (∑ k : Fin (n+1), (if i≤k then 1 else 0)*(if k=Fin.last n then 1 else 0) : ℤ) = 1 := by
    have hi : i ≤ Fin.last n := Fin.le_last i
    rw [sum_eq_single (Fin.last n)]
    · simp [hi]
    · intro k _ hk
      simp [hk]
    · simp
  simp only [Matrix.mul_apply,C,P,transpose_apply,Matrix.neg_apply,mul_sub,sum_sub_distrib]
  rw [hs,ht]
  by_cases h : i<j
  · simp [h,not_le_of_gt h]
  · simp [h,le_of_not_gt h]

private theorem matrix_eq (n : ℕ) : M (n+1) = P n := by
  have htri : (C (n+1)).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [C,not_le_of_gt h]
  have hdet : (C (n+1)).det = 1 := by
    rw [det_of_isUpperTriangular htri]
    simp [C]
  calc
    _ = (C (n+1))⁻¹ * (-(C (n+1)).transpose) := by simp [M]
    _ = _ := by
      rw [← cmul,nonsing_inv_mul_cancel_left _ _ (by simp [hdet])]

private def extendVec {n : ℕ} (v : Fin (n+1) → ℤ) : Fin (n+2) → ℤ :=
  Fin.lastCases (-(∑ i, v i)) v

private theorem extend_injective (n : ℕ) : Function.Injective (extendVec (n := n)) := by
  intro u v h
  funext i
  simpa [extendVec] using congrFun h i.castSucc

private theorem extend_sum {n : ℕ} (v : Fin (n+1) → ℤ) :
    ∑ i, extendVec v i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [extendVec]

private theorem step {n : ℕ} (v : Fin (n+1) → ℤ) :
    extendVec (P n *ᵥ v) = fun i => extendVec v (finRotate (n+2) i) := by
  have hcast (i : Fin (n+1)) :
      extendVec (P n *ᵥ v) i.castSucc = extendVec v (finRotate (n+2) i.castSucc) := by
    have hrot : finRotate (n+2) i.castSucc = i.succ := by
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rfl
    rw [hrot]
    simp only [extendVec,Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun a => ?_) i
    · have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      rw [hlast]
      simp only [Fin.lastCases_last,mulVec,dotProduct]
      have he (j : Fin (n+1)) : P n (Fin.last n) j = -1 := by
        have hn : n+1 ≠ j.val := Nat.ne_of_gt j.isLt
        simp [P,hn]
      simp [he,← sum_neg_distrib]
    · have hsucc : a.castSucc.succ = a.succ.castSucc := Fin.ext rfl
      rw [hsucc,Fin.lastCases_castSucc]
      have hp (j : Fin (n+1)) : P n a.castSucc j = if j=a.succ then 1 else 0 := by
        have ha : a.castSucc ≠ Fin.last n := by
          intro h
          have hh := congrArg Fin.val h
          simp at hh
          omega
        have hb : a.val+1=j.val ↔ j=a.succ := by
          simp [Fin.ext_iff,eq_comm]
        simp [P,ha,hb]
      simp [mulVec,dotProduct,hp,ite_mul]
  have h₁ := extend_sum (P n *ᵥ v)
  have h₂ : ∑ i, extendVec v (finRotate (n+2) i) = 0 :=
    (Equiv.sum_comp (finRotate (n+2)) (extendVec v)).trans (extend_sum v)
  rw [Fin.sum_univ_castSucc] at h₁ h₂
  rw [sum_congr rfl (fun i _ => hcast i)] at h₁
  funext i
  refine Fin.lastCases ?_ hcast i
  linarith

private theorem iterate_val (N : ℕ) (i : Fin (N+2)) (k : ℕ) :
    (((finRotate (N+2))^[k]) i).val = (i.val+k)%(N+2) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply',finRotate_apply,Fin.val_add,ih]
    simp [Nat.mod_add_mod,Nat.add_assoc]

private theorem power_lift {n : ℕ} (v : Fin (n+1) → ℤ) (k : ℕ) :
    extendVec ((P n)^k *ᵥ v) = fun i => extendVec v (((finRotate (n+2))^[k]) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,step,ih]
    funext i
    rw [Function.iterate_succ_apply]

end OMA.X_mo_369054

open OMA.X_mo_369054

theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [matrix_eq]
  constructor
  · apply Matrix.mulVec_injective
    funext v
    rw [one_mulVec]
    apply extend_injective n
    rw [power_lift]
    funext i
    congr 1
    apply Fin.ext
    rw [iterate_val]
    have hi := i.isLt
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  · intro k hpos hlt hk
    let v : Fin (n+1) → ℤ := Pi.single 0 1
    have he := congrFun (power_lift v k) (0 : Fin (n+2))
    rw [hk,one_mulVec] at he
    have hv (i : Fin (n+2)) (h : extendVec v i = 1) : i=0 := by
      refine Fin.lastCases ?_ (fun a => ?_) i h
      · simp [extendVec,v]
      · intro ha
        have hh : v a = 1 := by simpa [extendVec] using ha
        by_cases h₀ : a=0
        · subst a
          rfl
        · simp [v,Pi.single_apply,h₀] at hh
    have h₁ : extendVec v (0 : Fin (n+2)) = 1 := by
      change extendVec v (Fin.castSucc (0 : Fin (n+1))) = 1
      simp only [extendVec,Fin.lastCases_castSucc,v,Pi.single_eq_same]
    rw [h₁] at he
    have hz := congrArg Fin.val (hv _ he.symm)
    rw [iterate_val] at hz
    simp only [Fin.val_zero,zero_add,Nat.mod_eq_of_lt (show k<n+2 by omega)] at hz
    omega
