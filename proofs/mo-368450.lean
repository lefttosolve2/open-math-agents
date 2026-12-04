import OMAStatements.S_mo_368450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368450.main := by
  intro p hp hs h₁
  set C := fun n => ∑ k ∈ Finset.range n, p k
  have hm : Monotone C := monotone_nat_of_le_succ fun n => by simp [C, Finset.sum_range_succ, hp n]
  have he (u : Set.Ico (0 : ℝ) 1) : ∃ n, (u : ℝ) < C (n + 1) :=
    let ⟨n, hn⟩ := ((h₁ ▸ hs.hasSum.tendsto_sum_nat).eventually (lt_mem_nhds u.2.2)).exists_forall_of_atTop
    ⟨n, hn _ n.le_succ⟩
  have key (u : Set.Ico (0 : ℝ) 1) n : Nat.find (he u) = n ↔ C n ≤ u ∧ (u : ℝ) < C (n + 1) := by
    rw [Nat.find_eq_iff]
    refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun m h => not_lt.2 ((hm h).trans h1)⟩⟩
    cases n with
    | zero => simpa [C] using u.2.1
    | succ k => exact not_lt.1 (h2 k k.lt_succ_self)
  have F n : {x : ℝ | ∃ u : Set.Ico (0 : ℝ) 1, (u : ℝ) = x ∧ Nat.find (he u) = n} = Set.Ico (C n) (C (n + 1)) := by
    ext x
    exact ⟨fun ⟨u, hu, h⟩ => hu ▸ (key u n).1 h, fun h => ⟨⟨x, by simpa [C] using (hm n.zero_le).trans h.1,
      h.2.trans_le (h₁ ▸ hs.sum_le_tsum _ fun i _ => hp i)⟩, rfl, (key _ n).2 h⟩⟩
  refine ⟨fun u => Nat.find (he u), fun n => by simp, fun u => ⟨Nat.find_spec (he u), fun m => Nat.find_min (he u)⟩, F, fun n => ?_⟩
  rw [F, Real.volume_Ico]
  simp [C, Finset.sum_range_succ]
