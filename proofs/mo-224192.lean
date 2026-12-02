import OMAStatements.S_mo_224192
import Mathlib

open OMA.S_mo_224192 in
theorem OMA.solution : type_of% @OMA.S_mo_224192.main := by
  intro h
  have ht : ∀ n : ℤ, (1/2 : ℝ) ≠ (n : ℝ) := by
    intro n hn
    have h1 : (0:ℝ) < n := by linarith
    have h2 : (n:ℝ) < 1 := by linarith
    have h3 : (0:ℤ) < n := by exact_mod_cast h1
    have h4 : n < (1:ℤ) := by exact_mod_cast h2
    omega
  have hI : (∫ x in (0:ℝ)..(1/2), Int.fract x * (⌊x⌋ : ℝ)) = 0 := by
    have : Set.EqOn (fun x : ℝ => Int.fract x * (⌊x⌋ : ℝ)) (fun _ => 0) (Set.uIcc (0:ℝ) (1/2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have : ⌊x⌋ = 0 := by
        rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith [hx.1, hx.2]
      simp [this]
    rw [intervalIntegral.integral_congr this]; simp
  have hD := h (1/2) ht
  rw [hI] at hD
  have hidx : ∀ j : ℕ, index j = ((j + 1 : ℕ) : ℝ) := by intro j; simp [index]
  have s1 : ∀ j : ℕ, Real.sin (2 * index j * Real.pi * (1/2)) = 0 := by
    intro j
    rw [show 2 * index j * Real.pi * (1/2) = ((j+1 : ℕ) : ℝ) * Real.pi by rw [hidx]; ring]
    exact Real.sin_nat_mul_pi _
  have s2 : ∀ j : ℕ, Real.sin (4 * Real.pi * index j * (1/2)) = 0 := by
    intro j
    rw [show 4 * Real.pi * index j * (1/2) = ((2*(j+1) : ℕ) : ℝ) * Real.pi by rw [hidx]; push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have s3 : ∀ p : ℕ × ℕ, pairTerm (1/2) (index p.1 + index p.2) (index p.1) = 0 := by
    intro p
    unfold pairTerm
    rw [show 2 * Real.pi * (index p.1 + index p.2 - index p.1) * (1/2) = ((p.2+1 : ℕ) : ℝ) * Real.pi by
          rw [hidx, hidx]; push_cast; ring,
        show 2 * Real.pi * (index p.1 + index p.2 + index p.1) * (1/2) = ((2*p.1+p.2+3 : ℕ) : ℝ) * Real.pi by
          rw [hidx, hidx]; push_cast; ring]
    rw [Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; simp
  set f : ℕ → ℝ := fun j => Real.cos (2 * index j * Real.pi * (1/2)) / (index j)^2 with hf
  set g : ℕ → ℝ := fun j => 1 / (index j)^2 with hg
  have hgs : Summable g := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine this.congr ?_
    intro j; simp [g, index]
  have hfg : ∀ j, ‖f j‖ ≤ g j := by
    intro j
    have hpos : 0 < (index j)^2 := by unfold index; positivity
    simp only [f, g, Real.norm_eq_abs, abs_div]
    rw [abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hpos.le
  have hfs : Summable f := Summable.of_norm_bounded hgs hfg
  have hCZ : 0 ≤ (∑' j, f j) + ∑' j, g j := by
    have : ∑' j, -g j ≤ ∑' j, f j := by
      refine Summable.tsum_le_tsum (fun j => ?_) hgs.neg hfs
      have := hfg j; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (f j)]
    rw [tsum_neg] at this; linarith
  unfold displayed at hD
  simp only [s1, s2, s3, zero_div, tsum_zero, mul_zero, sub_zero, add_zero] at hD
  have hpi : 0 < Real.pi := Real.pi_pos
  have key : ((1:ℝ)/2)^2/4 - (1/2)/4 + ((1:ℝ)/2 - 1)/(2*Real.pi^2) * (∑' j, f j)
      - (1/2)/(2*Real.pi^2) * (∑' j, g j) = -1/16 - ((∑' j, f j) + ∑' j, g j) / (4 * Real.pi^2) := by
    field_simp; ring
  have : 0 ≤ ((∑' j, f j) + ∑' j, g j) / (4 * Real.pi^2) := by positivity
  have hD' : ((1:ℝ)/2)^2/4 - (1/2)/4 + ((1:ℝ)/2 - 1)/(2*Real.pi^2) * (∑' j, f j)
      - (1/2)/(2*Real.pi^2) * (∑' j, g j) = 0 := hD
  linarith
