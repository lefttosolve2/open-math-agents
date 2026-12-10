import OMAStatements.S_mo_339279
import Mathlib

open OMA.S_mo_339279
open scoped BigOperators

namespace OMA.P_mo_339279

lemma sum_range (n : Nat) (f : Nat → Int) :
    sumInt n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Finset.sum_range_succ]

lemma sum_fin (n : Nat) (f : Fin n → Int) :
    sumInt n (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) =
      ∑ k : Fin n, f k := by
  rw [sum_range, ← Fin.sum_univ_eq_sum_range]
  simp

lemma split_eq (n : Nat) (A : Fin n → Fin n → Int) (v : Fin n → Int)
    (i j : Fin n) :
    splitForm n (ogRow n A v i) (ogRow n A v j) = A i j + A j i := by
  unfold splitForm
  rw [sum_fin n (fun k => (ogRow n A v i).1 k * (ogRow n A v j).2.2 k +
    (ogRow n A v i).2.2 k * (ogRow n A v j).1 k)]
  simp [ogRow, Finset.sum_add_distrib, ite_mul, mul_ite]
  ring

lemma coeff_eq (n : Nat) (A : Fin n → Fin n → Int) (v : Fin n → Int)
    (c : Fin n → Int) (j : Fin n) :
    sumInt n (fun k => if hk : k < n then c ⟨k, hk⟩ *
      (ogRow n A v ⟨k, hk⟩).1 j else 0) = c j := by
  rw [sum_fin n (fun k => c k * (ogRow n A v k).1 j)]
  simp [ogRow, mul_ite, eq_comm]

end OMA.P_mo_339279

open OMA.P_mo_339279

theorem OMA.solution : type_of% @OMA.S_mo_339279.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n A v
    constructor
    · simp only [split_eq, IsSkewSymm]
    · intro c hc j
      simpa only [coeff_eq] using hc j
  · intro a01 a02 a12 v
    dsimp
    repeat' constructor <;>
      norm_num [det2, det3, sub2of3, matC3, skew3, augPfaff3, pfaff4] <;> ring
  · intro a01 a02 a03 a12 a13 a23 v
    norm_num [det4, det3, matC4, skew4, pfaff4] <;> ring
