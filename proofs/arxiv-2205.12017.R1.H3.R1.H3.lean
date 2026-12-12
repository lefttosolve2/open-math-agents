import OMAReductions.R_arxiv_2205_12017_R1_H3_R1

/-!
# Cutting at a marked term

Credit: @tyagishubham177
Source: Zexin Lin, Strong sequencings in finite abelian groups,
Theorem C, https://aixiv.online/abs/2611.03107 (aiXiv).

Every prefix sum after the cut equals a nonempty prefix sum of the
old list plus the same translation. The index map visits the old
indices in two disjoint intervals, including the old final index.
-/

namespace MarkedCut

lemma take_left {G : Type} (l r : List G) (i : ℕ) (h : i ≤ l.length) :
    (l ++ r).take i = l.take i := by
  induction l generalizing i with
  | nil =>
    have hi : i = 0 := by simpa using h
    simp [hi]
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.take_succ_cons, ih i (by omega)]

lemma take_right {G : Type} (l r : List G) (i : ℕ) :
    (l ++ r).take (l.length + i) = l ++ r.take i := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, show l.length + 1 + i = l.length + i + 1 by omega]
    simp only [List.cons_append, List.take_succ_cons, ih]

lemma shifted {G : Type} [AddCommGroup G] (u v : List G) (a : G)
    (hz : (u ++ a :: v).sum = 0) (i : ℕ) (hi : i ≤ (v ++ u).length) :
    ((v ++ u).take i).sum =
      ((u ++ a :: v).take (if i ≤ v.length then u.length + 1 + i else i - v.length)).sum
        + v.sum := by
  rw [List.length_append] at hi
  by_cases h : i ≤ v.length
  · rw [if_pos h, take_left v u i h, show u.length + 1 + i = u.length + (i + 1) by omega,
      take_right, List.take_succ_cons, List.sum_append, List.sum_cons]
    rw [List.sum_append, List.sum_cons] at hz
    calc
      _ = (v.take i).sum + (u.sum + (a + v.sum)) := by rw [hz, add_zero]
      _ = _ := by abel
  · rw [if_neg h, take_left u (a :: v) (i - v.length) (by omega)]
    have htake : (v ++ u).take i = v ++ u.take (i - v.length) := by
      have ht := take_right v u (i - v.length)
      rw [show v.length + (i - v.length) = i by omega] at ht
      exact ht
    rw [htake, List.sum_append, add_comm]

end MarkedCut

theorem OMA.solution : OMA.R_arxiv_2205_12017_R1_H3_R1.H3 := by
  intro G _ u v a hz distinct i j hi hj he
  let old := fun t : ℕ => if t ≤ v.length then u.length + 1 + t else t - v.length
  have bounds (t : ℕ) (ht : t ≤ (v ++ u).length) :
      0 < old t ∧ old t ≤ (u ++ a :: v).length := by
    rw [List.length_append] at ht
    rw [List.length_append, List.length_cons]
    dsimp only [old]
    split <;> omega
  rw [MarkedCut.shifted u v a hz i hi, MarkedCut.shifted u v a hz j hj] at he
  have eq : old i = old j := distinct (old i) (old j) (bounds i hi).1 (bounds i hi).2
    (bounds j hj).1 (bounds j hj).2 (add_right_cancel he)
  rw [List.length_append] at hi hj
  dsimp only [old] at eq
  split_ifs at eq <;> omega
