import OMAStatements.S_mo_193710
import Mathlib

private lemma ind_prod {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [Decidable (∀ i, p i)] :
    (if ∀ i, p i then (1 : ℤ) else 0) = ∏ i, if p i then (1 : ℤ) else 0 := by
  split_ifs with h
  · exact (Finset.prod_eq_one fun i _ => if_pos (h i)).symm
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

private lemma key_ind {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (a b : ι → Fin (m + 1)) (x : ι → ℕ) (h : ∀ i, a i ≤ b i) :
    (if ∀ i, (a i).val ≤ x i ∧ x i < (b i).val then (1 : ℤ) else 0) =
      ∑ t ∈ (Finset.univ : Finset ι).powerset, (-1 : ℤ) ^ t.card *
        (if ∀ i, x i < (if i ∈ t then a i else b i).val then (1 : ℤ) else 0) := by
  have e : ∀ i, (if (a i).val ≤ x i ∧ x i < (b i).val then (1 : ℤ) else 0) =
      -(if x i < (a i).val then (1 : ℤ) else 0) + (if x i < (b i).val then (1 : ℤ) else 0) := by
    intro i
    have : (a i).val ≤ (b i).val := h i
    split_ifs <;> omega
  rw [ind_prod]
  simp only [e]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_neg, mul_assoc, ind_prod]
  congr 1
  rw [← Finset.prod_sdiff (Finset.subset_univ t), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_sdiff.mp hi).2]
  · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]

theorem OMA.solution : type_of% @OMA.S_mo_193710.main := by
  intro m n k lower upper h
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold OMA.S_mo_193710.fullRookCount
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  convert key_ind (fun i : s => lower i) (fun i : s => upper i) (fun i => (r i).val)
    (fun i => h i)
