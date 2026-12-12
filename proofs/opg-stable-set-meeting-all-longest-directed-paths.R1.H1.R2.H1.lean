import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R2
open OMA.S_opg_stable_set_meeting_all_longest_directed_paths
namespace LongestBlocks
variable {V : Type*} {D : Digraph V} {n : ℕ}

abbrev MaximalLength (D : Digraph V) (n : ℕ) :=
  ∀ (m : ℕ) (p : Fin (m + 1) → V), IsDirectedPath D p → m ≤ n

/-- Joining a prefix to a disjoint suffix by one arc forces an increase in rank. -/
theorem rank_rises {p q : Fin (n+1) → V} (hp : IsDirectedPath D p) (hq : IsDirectedPath D q)
    (hm : MaximalLength D n) (i j : Fin (n+1)) (ha : D.Adj (p i) (q j))
    (hdis : ∀ a ≤ i, ∀ b ≥ j, p a ≠ q b) : i < j := by
  let m := i.val + 1 + (n-j.val)
  let r (t : Fin (m+1)) := if h : t.val ≤ i.val then p ⟨t.val,by omega⟩
    else q ⟨j.val + t.val - (i.val+1),by dsimp [m] at *; omega⟩
  have hr : IsDirectedPath D r := by
    constructor
    · intro x y he
      dsimp [r] at he
      split at he <;> split at he
      · exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) (hp.1 he))
      · exact False.elim (hdis _ (by exact ‹x.val ≤ i.val›) _ (by change j.val ≤ j.val + y.val - (i.val+1); omega) he)
      · exact False.elim (hdis _ (by exact ‹y.val ≤ i.val›) _ (by change j.val ≤ j.val + x.val - (i.val+1); omega) he.symm)
      · have h := congrArg Fin.val (hq.1 he)
        apply Fin.ext
        dsimp at h
        omega
    · intro t
      dsimp [r]
      split <;> split
      · exact hp.2 ⟨t.val,by omega⟩
      · have ht : t.val = i.val := by omega
        convert ha using 2 <;> apply Fin.ext <;> dsimp <;> omega
      · omega
      · have hb : j.val + t.val - (i.val+1) < n := by dsimp [m] at *; omega
        convert hq.2 ⟨_,hb⟩ using 2
        · rfl
        · apply Fin.ext
          change j.val + (t.val+1) - (i.val+1) = (j.val+t.val-(i.val+1))+1
          omega
  have := hm m r hr
  change i.val < j.val
  dsimp [m] at this
  omega

end LongestBlocks
theorem OMA.solution : OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R2.H1 := fun _ _ _ _ _ => LongestBlocks.rank_rises
