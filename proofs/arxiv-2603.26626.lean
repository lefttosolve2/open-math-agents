import OMAStatements.S_arxiv_2603_26626
import Mathlib

theorem opus41_a2603_i {G : Type*} [Group G] (a b c : G) :
    OMA.S_arxiv_2603_26626.gcomm (a * b) c =
      OMA.S_arxiv_2603_26626.gconj a (OMA.S_arxiv_2603_26626.gcomm b c) *
        OMA.S_arxiv_2603_26626.gcomm a c := by
  simp only [OMA.S_arxiv_2603_26626.gcomm, OMA.S_arxiv_2603_26626.gconj]
  group

theorem opus41_a2603_ii {G : Type*} [Group G] (a c : G) : ∀ n : ℕ,
    OMA.S_arxiv_2603_26626.gcomm (a ^ n) c =
      ((List.range n).reverse.map (fun i => OMA.S_arxiv_2603_26626.gconj (a ^ i)
        (OMA.S_arxiv_2603_26626.gcomm a c))).prod := by
  intro n
  induction n with
  | zero => simp [OMA.S_arxiv_2603_26626.gcomm, OMA.S_arxiv_2603_26626.gconj]
  | succ n ih =>
    rw [pow_succ, opus41_a2603_i, ih, List.range_succ, List.reverse_append]
    simp [OMA.S_arxiv_2603_26626.gconj, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c _
  exact ⟨opus41_a2603_i a b c, opus41_a2603_ii a c n⟩
