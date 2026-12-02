import OMAStatements.S_mo_509826
import Mathlib
open OMA.S_mo_509826
private def st (a : ℚ) (h : List ℚ) := match h.getLast? with
 | none => a
 | some q => if h.sum < 2*a then min (q/2) ((2*a-h.sum)/2) else q/2
private lemma sums (p : ℕ → ℚ) (n : ℕ) : ((List.range n).map p).sum = ∑ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
theorem OMA.solution : type_of% @OMA.S_mo_509826.main := by
  intro A a ha hA
  refine ⟨st a, ?_, ?_⟩
  · intro h hp
    cases e : h.getLast? with
    | none => simp [st, e, ha]
    | some q =>
      obtain ⟨ys,hy⟩ := List.getLast?_eq_some_iff.mp e
      have hq := hp q (by simp [hy])
      simp only [st, e, Option.mem_def, Option.some.injEq, forall_eq']
      split_ifs with hlt
      · exact ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left ..) (by linarith)⟩
      · constructor <;> linarith
  · intro p hp follow
    have h0 : p 0 = a := by simpa [st] using follow 0
    have bound (k : ℕ) : ∑ i ∈ Finset.range (2*k), p i < 2*a := by
      induction k with
      | zero => simp; linarith
      | succ k ih =>
        have hx : p (2*k) ≤ (2*a - ∑ i ∈ Finset.range (2*k), p i)/2 := by
          cases k with
          | zero => simp [h0]
          | succ j =>
            have hn : 2*(j+1) ≠ 0 := by omega
            exact (follow (j+1)).trans_le (by simpa [st, List.getLast?_map, List.getLast?_range, hn, sums, ih] using (min_le_right (p (2*(j+1)-1)/2) ((2*a - ∑ i ∈ Finset.range (2*(j+1)), p i)/2)))
        rw [show 2*(k+1) = (2*k+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [(hp (2*k)).2]
    let f := fun i : ℕ => (p i : ℝ)
    have pos (i) : 0 ≤ f i := by dsimp [f]; exact_mod_cast (hp i).1.le
    have ub (n) : ∑ i ∈ Finset.range n, f i ≤ 2*(a : ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (2*n)) (Finset.range_mono (by omega : n ≤ 2*n)) (fun i _ _ => pos i)) ?_
      dsimp [f]; exact_mod_cast (bound n).le
    have hs := summable_of_sum_range_le pos ub
    refine ⟨∑' i, f i, hA ⟨?_, hs.tsum_le_of_sum_range_le ub⟩, hs.hasSum⟩
    apply lt_of_lt_of_le _ (hs.sum_le_tsum (Finset.range 2) (fun i _ => pos i))
    simp [Finset.sum_range_succ, f, h0, (hp 1).1]
