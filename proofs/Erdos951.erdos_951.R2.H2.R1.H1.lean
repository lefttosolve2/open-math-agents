import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1
import Mathlib

/-!
Proof of `Erdos951.erdos_951.R2.H2.R1.H1`:
approximating real cutoffs from above by rationals without changing the floor or index set.
-/

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  intro a P F hmono hy
  by_cases hbdd : BddAbove (Set.range a)
  · rcases hbdd with ⟨M, hM⟩
    filter_upwards [Filter.eventually_ge_atTop M] with x hx _
    have huniv : {i : ℕ | a i ≤ x} = Set.univ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (hM (Set.mem_range_self i)).trans hx
    rw [huniv, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
  · rcases Filter.eventually_atTop.mp hy with ⟨y₀, hy₀⟩
    filter_upwards [Filter.eventually_ge_atTop (max 0 (y₀ : ℝ))] with x hx hex
    have hx0 : 0 ≤ x := le_of_max_le_left hx
    have hxy₀ : (y₀ : ℝ) ≤ x := le_of_max_le_right hx
    have hex_gt : ∃ K : ℕ, x < a K := by
      by_contra hall
      push_neg at hall
      exact hbdd ⟨x, by rintro _ ⟨i, rfl⟩; exact hall i⟩
    have hmin_gt : ∀ K : ℕ, x < a K → ∃ k₀ : ℕ, x < a k₀ ∧ ∀ j < k₀, a j ≤ x := by
      intro K
      induction K using Nat.strong_induction_on with
      | h K ih =>
        intro hK
        by_cases hall : ∀ j < K, a j ≤ x
        · exact ⟨K, hK, hall⟩
        · push_neg at hall
          rcases hall with ⟨j, hjK, hjx⟩
          exact ih j hjK hjx
    rcases hex_gt with ⟨K, hK⟩
    rcases hmin_gt K hK with ⟨k₀, hk₀_gt, hk₀_le⟩
    let m : ℝ := min ((⌊x⌋₊ : ℝ) + 1) (a k₀)
    have hxm : x < m := lt_min (Nat.lt_floor_add_one x) hk₀_gt
    rcases exists_rat_btwn hxm with ⟨y, hxy, hym⟩
    have hy_ge : y₀ ≤ y := by exact_mod_cast hxy₀.trans hxy.le
    have hfl_eq : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ := by
      rw [Nat.floor_eq_iff (hx0.trans hxy.le)]
      exact ⟨(Nat.floor_le hx0).trans hxy.le, hym.trans_le (min_le_left _ _)⟩
    have hset_eq : {i : ℕ | a i ≤ (y : ℝ)} = {i : ℕ | a i ≤ x} := by
      ext i
      simp only [Set.mem_setOf_eq]
      refine ⟨fun hiy => ?_, fun hix => hix.trans hxy.le⟩
      have hik₀ : i < k₀ := by
        by_contra hge
        have haki : a k₀ ≤ a i := hmono.monotone (Nat.le_of_not_lt hge)
        have hlt : (y : ℝ) < a k₀ := hym.trans_le (min_le_right _ _)
        linarith
      exact hk₀_le i hik₀
    rcases hex with ⟨i₀, hi₀_le, hi₀_P⟩
    have hres := hy₀ y hy_ge ⟨i₀, hi₀_le.trans hxy.le, hfl_eq.symm ▸ hi₀_P⟩
    rwa [hset_eq, hfl_eq] at hres
