import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

-- Step opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R2.H1: hypothesis H1 of the reduction R2
-- Credit: @Greenwoodyy
-- k = 0 asks for no cycle. For k = 1 every vertex has an out-neighbour f v; on a finite set some
-- vertex w is periodic under f, and its orbit w, f w, ... of minimal period p is a directed cycle
-- (p is at least two since there are no loops).

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs in
theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2.H1 := by
  intro V _ _ _ G _ k hk hloop hout _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  · have hne : ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).Nonempty := fun v =>
      Finset.card_pos.mp (by rw [hout v]; norm_num)
    let f : V → V := fun v => (hne v).choose
    have hf : ∀ v, G.Adj v (f v) := fun v => by
      have := (hne v).choose_spec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨n, m, hnm, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] v0)
    -- a periodic point
    have key : ∀ a b : ℕ, a < b → f^[a] v0 = f^[b] v0 →
        ∃ w, ∃ q, 0 < q ∧ Function.IsPeriodicPt f q w := by
      intro a b hab h
      refine ⟨f^[a] v0, b - a, by omega, ?_⟩
      show f^[b - a] (f^[a] v0) = f^[a] v0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      exact h.symm
    obtain ⟨w, q, hq, hper⟩ : ∃ w, ∃ q, 0 < q ∧ Function.IsPeriodicPt f q w := by
      rcases Nat.lt_or_gt_of_ne hnm with h | h
      · exact key n m h heq
      · exact key m n h heq.symm
    set p := Function.minimalPeriod f w with hp
    have hp0 : 0 < p := hper.minimalPeriod_pos hq
    have hp2 : 2 ≤ p := by
      by_contra hlt
      have hp1 : p = 1 := by omega
      have hfix : f w = w := by
        have := Function.iterate_minimalPeriod (f := f) (x := w)
        rw [← hp, hp1] at this
        simpa using this
      have hw := hf w
      rw [hfix] at hw
      exact hloop w hw
    obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    let c : Fin p → V := fun i => f^[i.val] w
    have hcyc : IsDirectedCycle G c := by
      refine ⟨hp2, ?_, ?_⟩
      · intro i j hij
        have hi : i.val < Function.minimalPeriod f w := i.isLt
        have hj : j.val < Function.minimalPeriod f w := j.isLt
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := w)
          (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) hij)
      · intro i
        have hval : (finRotate p i).val = (i.val + 1) % p := by
          revert i
          rw [hr]
          intro i
          rw [finRotate_apply, Fin.val_add]
          simp only [Fin.val_one']
          rcases Nat.lt_or_ge (i.val + 1) (r + 1) with h | h
          · rw [Nat.mod_eq_of_lt (by omega : 1 < r + 1)]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < r + 1)]
        show G.Adj (f^[i.val] w) (f^[(finRotate p i).val] w)
        have e : ∀ t, f^[t % p] w = f^[t] w := fun t => Function.iterate_mod_minimalPeriod_eq
        rw [hval, e, Function.iterate_succ_apply']
        exact hf _
    refine ⟨fun _ => p, fun _ => c, fun _ => hcyc, ?_⟩
    intro i j hij
    have h1 : (1 + 1).choose 2 = 1 := by decide
    have hi : i.val < 1 := lt_of_lt_of_eq i.isLt h1
    have hj : j.val < 1 := lt_of_lt_of_eq j.isLt h1
    exact absurd (Fin.ext (by omega)) hij
