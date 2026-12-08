import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1

open Function

private theorem reversed_periodic_cycle {V : Type} [Finite V] [Nonempty V]
    (p : V → V) (noFixed : ∀ v, p v ≠ v) (noPair : ∀ v, p (p v) ≠ v) :
    ∃ (n : ℕ), 2 ≤ n ∧ ∃ f : Fin (n + 1) → V, Function.Injective f ∧
      (∀ i : Fin n, p (f i.succ) = f i.castSucc) ∧ p (f 0) = f (Fin.last n) := by
  let v₀ : V := Classical.choice inferInstance
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ p^[i] v₀ = p^[j] v₀ := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => p^[i] v₀)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  let x := p^[i] v₀
  have hx : Function.IsPeriodicPt p (j - i) x := by
    change p^[j - i] (p^[i] v₀) = p^[i] v₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have hpos := hx.minimalPeriod_pos (Nat.sub_pos_of_lt hij)
  have hperiod : p^[Function.minimalPeriod p x] x = x := Function.iterate_minimalPeriod
  have hthree : 3 ≤ Function.minimalPeriod p x := by
    by_contra! h
    have hsmall : Function.minimalPeriod p x = 1 ∨ Function.minimalPeriod p x = 2 := by omega
    rcases hsmall with h | h
    · rw [h] at hperiod
      exact noFixed x hperiod
    · rw [h] at hperiod
      exact noPair x hperiod
  let n := Function.minimalPeriod p x - 1
  have hn : n + 1 = Function.minimalPeriod p x := by dsimp [n]; omega
  let f (i : Fin (n + 1)) : V := p^[n - i.val] x
  refine ⟨n, by dsimp [n]; omega, f, ?_, ?_, ?_⟩
  · intro a b hab
    have ha : n - a.val < Function.minimalPeriod p x := by omega
    have hb : n - b.val < Function.minimalPeriod p x := by omega
    have he := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp hab
    exact Fin.ext (by omega)
  · intro a
    change p (p^[n - (a.val + 1)] x) = p^[n - a.val] x
    have he : n - (a.val + 1) + 1 = n - a.val := by omega
    rw [← Function.iterate_succ_apply' p (n - (a.val + 1)) x]
    exact congrArg (fun k : ℕ => p^[k] x) he
  · change p (p^[n - 0] x) = p^[n - n] x
    rw [Nat.sub_zero, Nat.sub_self, ← Function.iterate_succ_apply' p n x]
    change p^[n + 1] x = x
    rw [hn]
    exact hperiod

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G col tournament misses
  choose p pNe noReach using misses
  have arc (v : V) : G.Adj (p v) v := by
    apply (tournament.2 (p v) v (pNe v)).mpr
    intro h
    exact noReach v (col v (p v)) (Relation.TransGen.single ⟨h, rfl⟩)
  have noPair (v : V) (h : p (p v) = v) : False := by
    have rev := arc (p v)
    rw [h] at rev
    exact (tournament.2 (p v) v (pNe v)).mp (arc v) rev
  obtain ⟨n, hn, f, hf, edge, last⟩ := reversed_periodic_cycle p pNe noPair
  refine ⟨n, hn, f, hf, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [edge i] using arc (f i.succ)
  · simpa only [last] using arc (f 0)
  · intro i
    rintro ⟨k, hk⟩
    exact noReach (f i.succ) k (by rwa [edge i])
  · rintro ⟨k, hk⟩
    exact noReach (f 0) k (by rwa [last])
