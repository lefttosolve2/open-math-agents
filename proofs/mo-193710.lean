import OMAStatements.S_mo_193710
import Mathlib

namespace OMA.P_mo_193710

open Finset

lemma boole_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] [Decidable (∀ i, p i)] :
    (if ∀ i, p i then (1 : ℤ) else 0) = ∏ i, (if p i then (1 : ℤ) else 0) := by
  rw [Finset.prod_boole]
  simp

lemma key {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι → ℕ) (hab : ∀ i, a i ≤ b i) :
    (if ∀ i, a i ≤ c i ∧ c i < b i then (1 : ℤ) else 0) =
      ∑ t ∈ (univ : Finset ι).powerset, (-1 : ℤ) ^ t.card *
        (if ∀ i, c i < (if i ∈ t then a i else b i) then 1 else 0) := by
  rw [boole_eq]
  have h1 : ∀ i, (if a i ≤ c i ∧ c i < b i then (1 : ℤ) else 0) =
      (if c i < b i then 1 else 0) - (if c i < a i then 1 else 0) := by
    intro i
    have := hab i
    split_ifs <;> omega
  simp_rw [h1]
  rw [Finset.prod_sub]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [boole_eq, mul_assoc, ← Finset.prod_mul_prod_compl t, Finset.compl_eq_univ_sdiff, mul_comm
    (∏ i ∈ univ \ t, _)]
  congr 2
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_pos hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_sdiff] at hi
    rw [if_neg hi.2]

end OMA.P_mo_193710

open Finset OMA.P_mo_193710 in
theorem OMA.solution : type_of% @OMA.S_mo_193710.main := by
  intro m n k lower upper hlu
  refine Finset.sum_congr rfl fun s _ => ?_
  classical
  unfold OMA.S_mo_193710.fullRookCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := key (fun i : s => (lower i).val) (fun i : s => (upper i).val) (fun i => (r i).val)
    (fun i => hlu i)
  convert this using 1
  · congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; intro i; have := h1 i; split_ifs at this ⊢ <;> exact this
    · exfalso; apply h1; intro i; have := h2 i; split_ifs at this ⊢ <;> exact this
    · rfl
