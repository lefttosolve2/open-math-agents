import OMAStatements.S_mo_201780
import Mathlib

open OMA.S_mo_201780

theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  have F1 : ∀ x : ℝ, g x ≤ 0 ↔ x ≤ 0 := by
    intro x
    unfold g
    constructor
    · intro h
      by_contra hx
      have hx' : 0 < x := not_le.1 hx
      have : 0 < x * ((x - 4)^2 + 6) := mul_pos hx' (by positivity)
      linarith
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  have Ffeas : ∀ x : ℝ, feasible x ↔ (-1 ≤ x ∧ x ≤ 0) := by
    intro x
    unfold feasible
    rw [F1]
  have P0 : penalized 0 = 0 := by
    simp [penalized, g]
  have Ppos : ∀ y : ℝ, y ≠ 0 → 0 < penalized y := by
    intro y hy
    unfold penalized
    rcases lt_or_gt_of_ne hy with h | h
    · have := le_max_left 0 (g y)
      linarith
    · have h1 := le_max_right 0 (g y)
      have h2 : -y + g y = y * ((y - 4)^2 + 5) := by unfold g; ring
      have h3 : 0 < y * ((y - 4)^2 + 5) := mul_pos h (by positivity)
      linarith
  have Pnn : ∀ y : ℝ, 0 ≤ penalized y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, P0]
    · exact (Ppos y hy).le
  have G0 : GlobalMin (fun t : ℝ => -t) feasible 0 := by
    refine ⟨(Ffeas 0).2 ⟨by norm_num, le_refl 0⟩, ?_⟩
    intro y hy
    have := ((Ffeas y).1 hy).2
    show -(0 : ℝ) ≤ -y
    linarith
  have GP0 : GlobalMin penalized (fun t : ℝ => -1 ≤ t) 0 := by
    refine ⟨show (-1 : ℝ) ≤ 0 by norm_num, ?_⟩
    intro y _
    rw [P0]
    exact Pnn y
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hfx, ε, hε, hmin⟩
    obtain ⟨hx1, hx0⟩ := (Ffeas x).1 hfx
    have hx : x = 0 := by
      by_contra hne
      have hlt : x < 0 := lt_of_le_of_ne hx0 hne
      have hy1 : x < min 0 (x + ε / 2) := lt_min hlt (by linarith)
      have hy2 : min 0 (x + ε / 2) ≤ 0 := min_le_left _ _
      have hy3 : min 0 (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
      have hfy : feasible (min 0 (x + ε / 2)) := (Ffeas _).2 ⟨by linarith, hy2⟩
      have habs : |min 0 (x + ε / 2) - x| < ε := by
        rw [abs_lt]
        constructor <;> linarith
      have h : -x ≤ -(min 0 (x + ε / 2)) := hmin _ hfy habs
      linarith
    rw [hx]
    exact G0
  · intro x
    constructor
    · rintro ⟨hfx, hmin⟩
      obtain ⟨hx1, hx0⟩ := (Ffeas x).1 hfx
      have h : -x ≤ -(0 : ℝ) := hmin 0 G0.1
      have hx : x = 0 := by linarith
      rw [hx]
      exact GP0
    · rintro ⟨hx1, hmin⟩
      have h : penalized x ≤ penalized 0 := hmin 0 (show (-1 : ℝ) ≤ 0 by norm_num)
      rw [P0] at h
      have hx : x = 0 := by
        by_contra hne
        have := Ppos x hne
        linarith
      rw [hx]
      exact G0
  · have hg3 : g 3 = 21 := by
      unfold g
      norm_num
    have P3 : penalized 3 = 18 := by
      unfold penalized
      rw [hg3, max_eq_right (by norm_num)]
      norm_num
    refine ⟨3, by norm_num, ?_, 1, one_pos, ?_⟩
    · rintro ⟨_, hmin⟩
      have h : penalized 3 ≤ penalized 0 := hmin 0 (show (-1 : ℝ) ≤ 0 by norm_num)
      rw [P3, P0] at h
      norm_num at h
    · intro y hy1 hy3 habs
      rw [abs_lt] at habs
      rw [P3]
      have h1 := le_max_right 0 (g y)
      have h2 : -y + g y = 18 + (y - 3)^2 * (y - 2) := by unfold g; ring
      have hsq : 0 < (y - 3)^2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hy3)))
      have h3 : 0 < (y - 3)^2 * (y - 2) := mul_pos hsq (by linarith)
      unfold penalized
      linarith
