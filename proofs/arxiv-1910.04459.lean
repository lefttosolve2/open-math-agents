import OMAStatements.S_arxiv_1910_04459
import Mathlib

open OMA.S_arxiv_1910_04459

namespace OMA.P_arxiv_1910_04459

theorem count_up (A B : Multiset ℤ) (n : ℤ) :
    (up A B).count n = (A.count n - B.count n) + min (A.count (n - 1)) (B.count (n - 1)) := by
  unfold up
  rw [Multiset.count_add, Multiset.count_sub]
  congr 1
  have h : n = (n - 1) + 1 := by ring
  conv_lhs => rw [h]
  rw [Multiset.count_map_eq_count' (fun x : ℤ => x + 1) _ (add_left_injective 1),
    Multiset.count_inter]

theorem count_down (A B : Multiset ℤ) (n : ℤ) :
    (down A B).count n = (A.count n - B.count n) + min (A.count (n + 1)) (B.count (n + 1)) := by
  unfold down
  rw [Multiset.count_add, Multiset.count_sub]
  congr 1
  have h : n = (n + 1) - 1 := by ring
  conv_lhs => rw [h]
  rw [Multiset.count_map_eq_count' (fun x : ℤ => x - 1) _ (sub_left_injective),
    Multiset.count_inter]

end OMA.P_arxiv_1910_04459

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  have cu := OMA.P_arxiv_1910_04459.count_up
  have cd := OMA.P_arxiv_1910_04459.count_down
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · ext n
      rw [cd, cu, cu, cu, cu, add_sub_cancel_right]
      omega
    · ext n
      rw [cd, cu, cu, cu, cu, add_sub_cancel_right]
      omega
  · rintro ⟨rfl, rfl⟩
    constructor
    · ext n
      rw [cu, cd, cd, cd, cd, sub_add_cancel]
      omega
    · ext n
      rw [cu, cd, cd, cd, cd, sub_add_cancel]
      omega
