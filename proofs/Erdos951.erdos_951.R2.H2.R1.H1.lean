import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1
import Mathlib

/-!
# Transferring rational-cutoff counting bounds to real cutoffs

If `a : ℕ → ℝ` is bounded above, `{i | a i ≤ x}` is infinite for all sufficiently large `x`,
so its `Set.ncard` is `0 ≤ F ⌊x⌋₊`. Otherwise `{i | a i ≤ y}` is finite for every `y : ℚ`,
and for large `x : ℝ` picking `y : ℚ` with `x < y < ⌊x⌋₊ + 1` preserves `⌊y⌋₊ = ⌊x⌋₊` and
transfers the rational bound by monotonicity of `Set.ncard`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F hmono hrat
  by_cases hbdd : BddAbove (Set.range a)
  · obtain ⟨M, hM⟩ := hbdd
    filter_upwards [eventually_ge_atTop M] with x hx _
    have huniv : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (hM ⟨i, rfl⟩).trans hx
    rw [huniv, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
  · obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hrat
    filter_upwards [eventually_ge_atTop (max (y₀ : ℝ) 0)] with x hx hex
    have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
    have hxy₀ : (y₀ : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    obtain ⟨y, hxy, hy_lt⟩ := exists_rat_btwn (Nat.lt_floor_add_one x)
    have hy_ge : y₀ ≤ y := by
      have : (y₀ : ℝ) < (y : ℝ) := lt_of_le_of_lt hxy₀ hxy
      exact_mod_cast this.le
    have hfloor : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ := by
      rw [Nat.floor_eq_iff (le_trans hx0 hxy.le)]
      exact ⟨(Nat.floor_le hx0).trans hxy.le, hy_lt⟩
    have hfin : {i : ℕ | a i ≤ (y : ℝ)}.Finite := by
      have hex_gt : ∃ N : ℕ, (y : ℝ) < a N := by
        by_contra h
        push Not at h
        apply hbdd
        refine ⟨(y : ℝ), ?_⟩
        rintro _ ⟨i, rfl⟩
        exact h i
      obtain ⟨N, hN⟩ := hex_gt
      refine (Set.finite_lt_nat N).subset fun i hi => ?_
      change a i ≤ (y : ℝ) at hi
      by_contra hge
      have hle : N ≤ i := Nat.le_of_not_lt hge
      have := hmono.monotone hle
      linarith
    have hex_y : ∃ i, a i ≤ (y : ℝ) ∧ P ⌊(y : ℝ)⌋₊ i := by
      obtain ⟨i, hai, hPi⟩ := hex
      exact ⟨i, hai.trans hxy.le, hfloor.symm ▸ hPi⟩
    have hbound := hy₀ y hy_ge hex_y
    rw [hfloor] at hbound
    exact (Set.ncard_le_ncard (fun i hi => le_trans hi hxy.le) hfin).trans hbound
