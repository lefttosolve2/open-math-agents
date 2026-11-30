import OMAStatements.S_arxiv_2603_26626
import Mathlib

open OMA.S_arxiv_2603_26626

namespace OMA.P_arxiv_2603_26626

/-- Identity (i): `(ab, c) = ^a(b,c) · (a,c)`. -/
theorem comm_mul {G : Type*} [Group G] (a b c : G) :
    gcomm (a * b) c = gconj a (gcomm b c) * gcomm a c := by
  simp only [gcomm, gconj]
  group

/-- Identity (ii), for every `n` (including `n = 0`), by induction using (i) with
`a^(n+1) = a^n * a`. -/
theorem comm_pow {G : Type*} [Group G] (n : ℕ) (a c : G) :
    gcomm (a ^ n) c =
      ((List.range n).reverse.map (fun i => gconj (a ^ i) (gcomm a c))).prod := by
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih, pow_succ, comm_mul]

end OMA.P_arxiv_2603_26626

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c _
  exact ⟨OMA.P_arxiv_2603_26626.comm_mul a b c, OMA.P_arxiv_2603_26626.comm_pow n a c⟩
