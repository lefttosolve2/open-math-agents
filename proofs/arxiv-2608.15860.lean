import OMAStatements.S_arxiv_2608_15860
import Mathlib

namespace OMA.S_arxiv_2608_15860

lemma gen_mem (a b c d : Vertex) (h : [a, b, c, d].Nodup) : edgeChange a b c d ∈ realizable :=
  AddSubgroup.subset_closure ⟨a, b, c, d, h, rfl⟩

def V (s : Split) : Split → ℤ := fun t => if t = 0 ∨ t = s then 1 else 0

def D : Split → ℤ := fun t => if t = 0 then 2 else 0

lemma V1 : V 1 = edgeChange 0 1 4 5 := by decide
lemma V2 : V 2 = -edgeChange 0 2 3 4 - edgeChange 1 4 2 5 := by decide
lemma V3 : V 3 = edgeChange 0 1 3 4 := by decide
lemma V4 : V 4 = edgeChange 0 1 3 4 - edgeChange 1 5 2 3 := by decide
lemma V5 : V 5 = edgeChange 0 2 3 5 := by decide
lemma V6 : V 6 = -edgeChange 0 1 3 5 - edgeChange 1 4 2 5 := by decide
lemma V7 : V 7 = edgeChange 1 2 3 4 := by decide
lemma V8 : V 8 = edgeChange 0 1 3 4 - edgeChange 0 5 2 4 := by decide
lemma V9 : V 9 = edgeChange 1 2 4 5 := by decide
lemma D_eq : D = edgeChange 0 1 4 5 + edgeChange 0 2 3 5 - edgeChange 1 3 2 4 := by decide

lemma V_mem (s : Split) (hs : s ≠ 0) : V s ∈ realizable := by
  fin_cases s
  · exact absurd rfl hs
  · show V 1 ∈ realizable; rw [V1]; exact gen_mem _ _ _ _ (by decide)
  · show V 2 ∈ realizable; rw [V2]; exact sub_mem (neg_mem (gen_mem _ _ _ _ (by decide))) (gen_mem _ _ _ _ (by decide))
  · show V 3 ∈ realizable; rw [V3]; exact gen_mem _ _ _ _ (by decide)
  · show V 4 ∈ realizable; rw [V4]; exact sub_mem (gen_mem _ _ _ _ (by decide)) (gen_mem _ _ _ _ (by decide))
  · show V 5 ∈ realizable; rw [V5]; exact gen_mem _ _ _ _ (by decide)
  · show V 6 ∈ realizable; rw [V6]; exact sub_mem (neg_mem (gen_mem _ _ _ _ (by decide))) (gen_mem _ _ _ _ (by decide))
  · show V 7 ∈ realizable; rw [V7]; exact gen_mem _ _ _ _ (by decide)
  · show V 8 ∈ realizable; rw [V8]; exact sub_mem (gen_mem _ _ _ _ (by decide)) (gen_mem _ _ _ _ (by decide))
  · show V 9 ∈ realizable; rw [V9]; exact gen_mem _ _ _ _ (by decide)

lemma D_mem : D ∈ realizable := by
  rw [D_eq]
  exact sub_mem (add_mem (gen_mem _ _ _ _ (by decide)) (gen_mem _ _ _ _ (by decide)))
    (gen_mem _ _ _ _ (by decide))

end OMA.S_arxiv_2608_15860

open OMA.S_arxiv_2608_15860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860.main := by
  intro f ⟨k, hk⟩
  have hsum : (∑ s, f s) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
    simp [Fin.sum_univ_succ]; ring
  set m : ℤ := k - (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9) with hm
  have hf : f = m • D + (f 1 • V 1 + f 2 • V 2 + f 3 • V 3 + f 4 • V 4 + f 5 • V 5 +
      f 6 • V 6 + f 7 • V 7 + f 8 • V 8 + f 9 • V 9) := by
    funext t
    fin_cases t <;> simp [V, D] <;> linarith
  rw [hf]
  refine add_mem (zsmul_mem D_mem _) ?_
  repeat' refine add_mem ?_ ?_
  all_goals first
    | exact zsmul_mem (V_mem _ (by decide)) _
