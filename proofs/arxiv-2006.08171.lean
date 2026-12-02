import OMAStatements.S_arxiv_2006_08171
import Mathlib

namespace OMA.S_arxiv_2006_08171

private lemma decomp_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℕ → ℕ → ℂ) (z : ℕ → E) (N : ℕ) :
    ∀ i ≤ N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
  intro i
  induction i with
  | zero =>
    intro _
    have hL : Finset.Icc 1 0 = ∅ := by decide
    rw [hL, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have h0 : 0 + 1 - n = 0 := by omega
    rw [h0, hL, Finset.sum_empty]
  | succ i ih =>
    intro hiN
    have hi1 : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : i + 1 ∉ Finset.Icc 1 i := by simp
    rw [hi1, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hiN)]
    have hsplit : ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 + 1 - n), a (n + k - 1) k • z k =
        (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k) +
        (∑ n ∈ Finset.Icc 1 N, if n ≤ i + 1 then a (i + 1) (i + 2 - n) • z (i + 2 - n) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      by_cases hni : n ≤ i + 1
      · rw [if_pos hni]
        have hstep : i + 1 + 1 - n = (i + 1 - n) + 1 := by omega
        have hins : Finset.Icc 1 ((i + 1 - n) + 1) =
            insert ((i + 1 - n) + 1) (Finset.Icc 1 (i + 1 - n)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : (i + 1 - n) + 1 ∉ Finset.Icc 1 (i + 1 - n) := by simp
        rw [hstep, hins, Finset.sum_insert hnm, add_comm]
        congr 1
        have h1 : n + (i + 1 - n + 1) - 1 = i + 1 := by omega
        have h2 : i + 1 - n + 1 = i + 2 - n := by omega
        rw [h1, h2]
      · rw [if_neg hni, add_zero]
        have h1 : i + 1 + 1 - n = 0 := by omega
        have h2 : i + 1 - n = 0 := by omega
        rw [h1, h2]
    rw [hsplit, add_comm]
    congr 1
    have hfilt : ∑ n ∈ Finset.Icc 1 N, (if n ≤ i + 1 then a (i + 1) (i + 2 - n) • z (i + 2 - n) else 0) =
        ∑ n ∈ Finset.Icc 1 (i + 1), a (i + 1) (i + 2 - n) • z (i + 2 - n) := by
      rw [← Finset.sum_filter]
      have hfeq : (Finset.Icc 1 N).filter (fun n => n ≤ i + 1) = Finset.Icc 1 (i + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfeq]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => i + 2 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      exact ⟨i + 2 - n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hsub : i + 2 - (i + 2 - k) = k := by omega
      rw [hsub]

private theorem main_proof :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℕ → ℕ → ℂ) (z : ℕ → E) (N : ℕ),
      1 ≤ N →
      (∀ i ∈ Finset.Icc 1 N,
          ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
            ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k) ∧
      (Finset.Icc 1 N).sup (fun i => ‖∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k‖₊) ≤
        ∑ n ∈ Finset.Icc 1 N,
          (Finset.Icc 1 N).sup
            (fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) := by
  intro E _ _ a z N _
  have hdec : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k :=
    fun i hi => decomp_aux a z N i (Finset.mem_Icc.1 hi).2
  refine ⟨hdec, ?_⟩
  refine Finset.sup_le fun i hi => ?_
  rw [hdec i hi]
  calc ‖∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊ :=
        nnnorm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (Finset.Icc 1 N).sup
          (fun m => ‖∑ k ∈ Finset.Icc 1 (m + 1 - n), a (n + k - 1) k • z k‖₊) :=
        Finset.sum_le_sum fun n _ => Finset.le_sup (f := fun m =>
          ‖∑ k ∈ Finset.Icc 1 (m + 1 - n), a (n + k - 1) k • z k‖₊) hi

end OMA.S_arxiv_2006_08171

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := OMA.S_arxiv_2006_08171.main_proof
