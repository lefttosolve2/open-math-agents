import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1
import Mathlib

/-!
# Erdos951.erdos_951.R2.H2.R1.H1: rational cutoffs suffice

If {i | a i ≤ x} is infinite its ncard is 0. Otherwise some a i exceeds x; let i0 be the least such.
A rational y with x < y < min (a i0) (⌊x⌋₊ + 1) has the same floor and the same set {i | a i ≤ y}.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R2_H2_R1.H1 := by
  classical
  intro a P F hmono hev
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (max (Y0 : ℝ) 0)] with x hx hex
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxY : (Y0 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  by_cases hinf : {i | a i ≤ x}.Infinite
  · rw [hinf.ncard]; exact Nat.zero_le _
  have hex2 : ∃ i, x < a i := by
    by_contra hcon
    push_neg at hcon
    apply hinf
    have : {i | a i ≤ x} = Set.univ := Set.eq_univ_of_forall hcon
    rw [this]
    exact Set.infinite_univ
  have hi0 : x < a (Nat.find hex2) := Nat.find_spec hex2
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (lt_min hi0 (Nat.lt_floor_add_one x))
  have hyA : (y : ℝ) < a (Nat.find hex2) := lt_of_lt_of_le hy2 (min_le_left _ _)
  have hyF : (y : ℝ) < ⌊x⌋₊ + 1 := lt_of_lt_of_le hy2 (min_le_right _ _)
  have hyY : Y0 ≤ y := by exact_mod_cast le_trans hxY hy1.le
  have hfl : ⌊(y : ℝ)⌋₊ = ⌊x⌋₊ := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨le_trans (Nat.floor_le hx0) hy1.le, hyF⟩
  have hset : {i | a i ≤ (y : ℝ)} = {i | a i ≤ x} := by
    ext i
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have h1 : Nat.find hex2 ≤ i := Nat.find_min' hex2 hc
      have h2 := hmono.monotone h1
      linarith
    · intro h; linarith
  obtain ⟨i, hi, hp⟩ := hex
  have := hY0 y hyY ⟨i, le_trans hi hy1.le, by rw [hfl]; exact hp⟩
  rw [hset, hfl] at this
  exact this
