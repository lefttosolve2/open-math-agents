import OMAStatements.S_mo_201780
import Mathlib

namespace OMA.S_mo_201780_Proof

open OMA.S_mo_201780

private lemma feasible_iff (x : ℝ) : feasible x ↔ -1 ≤ x ∧ x ≤ 0 := by
  unfold feasible g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hpos : (0 : ℝ) < (x - 4) ^ 2 + 6 := by nlinarith
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hpos : (0 : ℝ) ≤ (x - 4) ^ 2 + 6 := by nlinarith
    nlinarith

private lemma globalMin_feasible_iff (x : ℝ) : GlobalMin (fun t => -t) feasible x ↔ x = 0 := by
  unfold GlobalMin
  constructor
  · rintro ⟨hx, hmin⟩
    have hx' := (feasible_iff x).mp hx
    have h0 : feasible 0 := (feasible_iff 0).mpr ⟨by norm_num, le_refl 0⟩
    have hle := hmin 0 h0
    linarith
  · rintro rfl
    refine ⟨(feasible_iff 0).mpr ⟨by norm_num, le_refl 0⟩, fun y hy => ?_⟩
    have hy' := (feasible_iff y).mp hy
    linarith

private lemma penalized_nonneg (x : ℝ) : 0 ≤ penalized x := by
  unfold penalized g
  by_cases hx : x ≤ 0
  · have hmax : (0 : ℝ) ≤ max 0 (x * ((x - 4) ^ 2 + 6)) := le_max_left _ _
    linarith
  · push_neg at hx
    have hmax : x * ((x - 4) ^ 2 + 6) ≤ max 0 (x * ((x - 4) ^ 2 + 6)) := le_max_right _ _
    have hpos : 0 ≤ x * ((x - 4) ^ 2 + 5) := by
      have : 0 ≤ (x - 4) ^ 2 + 5 := by nlinarith
      nlinarith
    linarith

private lemma penalized_pos_of_ne_zero (x : ℝ) (hx : x ≠ 0) : 0 < penalized x := by
  unfold penalized g
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hmax : (0 : ℝ) ≤ max 0 (x * ((x - 4) ^ 2 + 6)) := le_max_left _ _
    linarith
  · have hmax : x * ((x - 4) ^ 2 + 6) ≤ max 0 (x * ((x - 4) ^ 2 + 6)) := le_max_right _ _
    have hpos : 0 < x * ((x - 4) ^ 2 + 5) := by
      have : 0 < (x - 4) ^ 2 + 5 := by nlinarith
      nlinarith
    linarith

private lemma penalized_zero : penalized 0 = 0 := by
  unfold penalized g
  norm_num

private lemma globalMin_penalized_iff (x : ℝ) :
    GlobalMin penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
  unfold GlobalMin
  constructor
  · rintro ⟨_, hmin⟩
    by_contra hx
    have hpos := penalized_pos_of_ne_zero x hx
    have hle := hmin 0 (by norm_num)
    rw [penalized_zero] at hle
    linarith
  · rintro rfl
    refine ⟨by norm_num, fun y _ => ?_⟩
    rw [penalized_zero]
    exact penalized_nonneg y

private lemma part1 (x : ℝ) (hloc : LocalMin (fun t => -t) feasible x) :
    GlobalMin (fun t => -t) feasible x := by
  rcases hloc with ⟨hx, ε, hε, hmin⟩
  have hx' := (feasible_iff x).mp hx
  rw [globalMin_feasible_iff]
  by_contra hne
  have hlt : x < 0 := lt_of_le_of_ne hx'.2 hne
  let y : ℝ := max (x + ε / 2) 0
  let z : ℝ := min 0 (x + ε / 2)
  have hz_feas : feasible z := by
    rw [feasible_iff]
    refine ⟨?_, min_le_left _ _⟩
    exact le_min (by norm_num) (by linarith)
  have hz_gt : x < z := lt_min hlt (by linarith)
  have hz_dist : |z - x| < ε := by
    rw [abs_of_pos (sub_pos.mpr hz_gt)]
    have : z ≤ x + ε / 2 := min_le_right _ _
    linarith
  have hle := hmin z hz_feas hz_dist
  linarith

private lemma part2 (x : ℝ) :
    GlobalMin (fun t => -t) feasible x ↔ GlobalMin penalized (fun t => -1 ≤ t) x := by
  rw [globalMin_feasible_iff, globalMin_penalized_iff]

private lemma part3 :
    ∃ x : ℝ, -1 ≤ x ∧ ¬ GlobalMin penalized (fun t => -1 ≤ t) x ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, -1 ≤ y → y ≠ x → |y - x| < ε → penalized x < penalized y := by
  refine ⟨3, by norm_num, ?_, 1, by norm_num, ?_⟩
  · rw [globalMin_penalized_iff]
    norm_num
  · intro y _ hne hdist
    rw [abs_lt] at hdist
    have hy2 : 2 < y := by linarith
    have hy_pos : 0 < y := by linarith
    have hg3 : 0 ≤ g 3 := by unfold g; norm_num
    have hgy : 0 ≤ g y := by
      unfold g
      have : 0 < (y - 4) ^ 2 + 6 := by nlinarith
      nlinarith
    have hp3 : penalized 3 = 18 := by
      unfold penalized
      rw [max_eq_right hg3]
      unfold g
      norm_num
    have hpy : penalized y = -y + g y := by
      unfold penalized
      rw [max_eq_right hgy]
    rw [hp3, hpy]
    unfold g
    have hsq : 0 < (y - 3) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hfact : -y + y * ((y - 4) ^ 2 + 6) - 18 = (y - 3) ^ 2 * (y - 2) := by ring
    have hprod : 0 < (y - 3) ^ 2 * (y - 2) := mul_pos hsq (by linarith)
    linarith

end OMA.S_mo_201780_Proof

theorem OMA.solution : type_of% @OMA.S_mo_201780.main :=
  ⟨OMA.S_mo_201780_Proof.part1, OMA.S_mo_201780_Proof.part2, OMA.S_mo_201780_Proof.part3⟩
