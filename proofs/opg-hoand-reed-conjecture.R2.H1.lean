import OMAReductions.R_opg_hoand_reed_conjecture_R2
import Mathlib
open Function
open Fin

/-! Choose an out-neighbour `s v` of every vertex. The orbit of any vertex under `s` repeats, so it
contains a periodic point `x`. Its minimal period `p` is at least 2, since `G` has no loops; the
points `x, s x, ..., s^[p-1] x` are pairwise distinct, and each is adjacent to the next, the last
one to `s^[p] x = x`. With one cycle the overlap condition is empty. -/

namespace HoangReedBase

open OMA.S_opg_hoand_reed_conjecture

theorem rot_adj {V : Type} (G : Digraph V) (n : ℕ) (f : ℕ → V)
    (hf : ∀ k, G.Adj (f k) (f (k + 1))) (hper : f (n + 1) = f 0) (i : Fin (n + 1)) :
    G.Adj (f i) (f (finRotate (n + 1) i)) := by
  rw [finRotate_succ_apply]
  by_cases h : i = last n
  · subst h
    rw [last_add_one, val_zero, ← hper, val_last]
    exact hf n
  · rw [val_add_one_of_lt (lt_last_iff_ne_last.2 h)]
    exact hf i

theorem cycle_exists {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hno : ∀ v, ¬ G.Adj v v) (s : V → V) (hs : ∀ v, G.Adj v (s v)) :
    ∃ (ℓ : ℕ) (c : Fin ℓ → V), IsDirectedCycle G c := by
  have hper : ∃ x : V, ∃ m : ℕ, 0 < m ∧ s^[m] x = x := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => s^[n] (Classical.arbitrary V))
    have heq' : s^[i] (Classical.arbitrary V) = s^[j] (Classical.arbitrary V) := heq
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · refine ⟨s^[i] (Classical.arbitrary V), j - i, by omega, ?_⟩
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, heq']
    · refine ⟨s^[j] (Classical.arbitrary V), i - j, by omega, ?_⟩
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, heq']
  obtain ⟨x, m, hm, hmx⟩ := hper
  have hmem : x ∈ periodicPts s := mk_mem_periodicPts hm hmx
  have hppos : 0 < minimalPeriod s x :=
    minimalPeriod_pos_of_mem_periodicPts hmem
  have hpx : s^[minimalPeriod s x] x = x := isPeriodicPt_minimalPeriod s x
  have hp2 : 2 ≤ minimalPeriod s x := by
    by_contra hlt
    have h1 : minimalPeriod s x = 1 := by omega
    rw [h1, iterate_one] at hpx
    have hsx := hs x
    rw [hpx] at hsx
    exact hno x hsx
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod s x = n + 1 := ⟨minimalPeriod s x - 1, by omega⟩
  refine ⟨n + 1, fun t => s^[t.1] x, ?_⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro a b hab
    have ha : (a : ℕ) ∈ Set.Iio (minimalPeriod s x) := by
      rw [Set.mem_Iio, hn]; exact a.isLt
    have hb : (b : ℕ) ∈ Set.Iio (minimalPeriod s x) := by
      rw [Set.mem_Iio, hn]; exact b.isLt
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod ha hb hab)
  · apply rot_adj G n (fun k => s^[k] x)
    · intro k
      show G.Adj (s^[k] x) (s^[k + 1] x)
      rw [iterate_succ_apply']
      exact hs _
    · show s^[n + 1] x = s^[0] x
      rw [← hn]
      exact hpx

end HoangReedBase

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R2.H1 := by
  intro V _ _ G _ hno hdeg
  have hex : ∀ v, ∃ w, G.Adj v w := by
    intro v
    have h := hdeg v
    unfold OMA.S_opg_hoand_reed_conjecture.outdegree at h
    obtain ⟨w, hw⟩ := Finset.card_pos.1
      (show 0 < (Finset.univ.filter (fun w => G.Adj v w)).card by omega)
    exact ⟨w, (Finset.mem_filter.1 hw).2⟩
  choose s hs using hex
  obtain ⟨ℓ, c, hc⟩ := HoangReedBase.cycle_exists G hno s hs
  refine ⟨fun _ => ℓ, fun _ => c, fun _ => hc, ?_⟩
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp
