import OMAStatements.S_arxiv_2608_15860
import Mathlib

open OMA.S_arxiv_2608_15860

namespace OMA.X_arxiv_2608_15860

theorem gen (a b c d : Vertex) (h : [a, b, c, d].Nodup) : edgeChange a b c d ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩

def e (s : Split) : Split → ℤ := Pi.single s 1 - Pi.single 0 1

theorem e_mem (s : Split) : e s ∈ realizable := by
  fin_cases s
  · show e 0 ∈ realizable
    have : e 0 = 0 := by unfold e; simp
    rw [this]; exact zero_mem _
  · show e 1 ∈ realizable
    have : e 1 = edgeChange 0 2 3 4 - edgeChange 1 3 2 5 := by decide
    rw [this]; exact sub_mem (gen _ _ _ _ (by decide)) (gen _ _ _ _ (by decide))
  · show e 2 ∈ realizable
    have : e 2 = edgeChange 0 1 3 5 := by decide
    rw [this]; exact gen _ _ _ _ (by decide)
  · show e 3 ∈ realizable
    have : e 3 = -edgeChange 0 2 3 5 - edgeChange 1 5 2 4 := by decide
    rw [this]; exact sub_mem (neg_mem (gen _ _ _ _ (by decide))) (gen _ _ _ _ (by decide))
  · show e 4 ∈ realizable
    have : e 4 = edgeChange 0 2 4 5 := by decide
    rw [this]; exact gen _ _ _ _ (by decide)
  · show e 5 ∈ realizable
    have : e 5 = -edgeChange 0 1 3 4 - edgeChange 1 5 2 4 := by decide
    rw [this]; exact sub_mem (neg_mem (gen _ _ _ _ (by decide))) (gen _ _ _ _ (by decide))
  · show e 6 ∈ realizable
    have : e 6 = edgeChange 0 2 3 4 := by decide
    rw [this]; exact gen _ _ _ _ (by decide)
  · show e 7 ∈ realizable
    have : e 7 = edgeChange 0 1 3 5 - edgeChange 0 4 2 5 := by decide
    rw [this]; exact sub_mem (gen _ _ _ _ (by decide)) (gen _ _ _ _ (by decide))
  · show e 8 ∈ realizable
    have : e 8 = edgeChange 1 2 3 5 := by decide
    rw [this]; exact gen _ _ _ _ (by decide)
  · show e 9 ∈ realizable
    have : e 9 = -edgeChange 0 1 3 4 - edgeChange 0 5 2 3 := by decide
    rw [this]; exact sub_mem (neg_mem (gen _ _ _ _ (by decide))) (gen _ _ _ _ (by decide))

theorem two_mem : (Pi.single 0 2 : Split → ℤ) ∈ realizable := by
  have : (Pi.single 0 2 : Split → ℤ) = edgeChange 0 1 2 3 - edgeChange 0 1 3 5 +
      (edgeChange 0 2 3 5 + edgeChange 1 5 2 4) := by decide
  rw [this]
  exact add_mem (sub_mem (gen _ _ _ _ (by decide)) (gen _ _ _ _ (by decide)))
    (add_mem (gen _ _ _ _ (by decide)) (gen _ _ _ _ (by decide)))

end OMA.X_arxiv_2608_15860

open OMA.X_arxiv_2608_15860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  have hf : f = ∑ s, f s • e s + k • (Pi.single 0 2 : Split → ℤ) := by
    funext j
    simp only [e, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hj : j = 0
    · simp only [hj, if_true]
      linarith
    · simp [hj]
  rw [hf]
  exact add_mem (sum_mem fun s _ => zsmul_mem (e_mem s) _) (zsmul_mem two_mem _)
