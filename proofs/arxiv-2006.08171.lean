import OMAStatements.S_arxiv_2006_08171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have h1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    have hiN : i ≤ N := (Finset.mem_Icc.1 hi).2
    have hL : ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k
        = ∑ k ∈ Finset.Icc 1 i, ∑ j ∈ Finset.Icc k i, a j k • z k :=
      Finset.sum_comm' (by
        intro j k
        simp only [Finset.mem_Icc]
        omega)
    have hR : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k
        = ∑ k ∈ Finset.Icc 1 i, ∑ n ∈ Finset.Icc 1 (i + 1 - k), a (n + k - 1) k • z k :=
      Finset.sum_comm' (by
        intro n k
        simp only [Finset.mem_Icc]
        omega)
    rw [hL, hR]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    refine Finset.sum_nbij' (fun j => j + 1 - k) (fun n => n + k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [show j + 1 - k + k - 1 = j by omega]
  refine ⟨h1, ?_⟩
  refine Finset.sup_le fun i hi => ?_
  rw [h1 i hi]
  refine (nnnorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
