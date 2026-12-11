import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
import Mathlib

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H1.R1.H1`

Constructs an explicit finite rational grid on `[4/5, 1)` of mesh `< ε / 8` and proves the
Lipschitz exponent inequality `3(1 - q)/(3q - 1) - 3(1 - σ)/(3σ - 1) ≤ 4(σ - q) < ε / 2`
for `4/5 ≤ q ≤ σ ≤ 1`.
-/

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H1 := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < 5 * (ε / 8) by positivity)
  let D : ℝ := 5 * ((m : ℝ) + 1)
  let q (i : ℕ) : ℚ := 4 / 5 + (i : ℚ) / (5 * ((m : ℚ) + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  have hqCast (i : ℕ) : (q i : ℝ) = 4 / 5 + (i : ℝ) / D := by
    dsimp [D, q]; push_cast; rfl
  refine ⟨(Finset.range (m + 1)).image q, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hiQ : (i : ℚ) ≤ m := by exact_mod_cast him
    dsimp [q]
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have hlt : (i : ℚ) / (5 * ((m : ℚ) + 1)) < 1 / 5 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · intro σ hσ0 hσ1
    let t : ℝ := (σ - 4 / 5) * D
    let i : ℕ := min ⌊t⌋₊ m
    have hti : 0 ≤ t := mul_nonneg (by linarith) hD.le
    have him : i ≤ m := min_le_right _ _
    have hiFloor : (i : ℝ) ≤ t :=
      (show (i : ℝ) ≤ (⌊t⌋₊ : ℝ) by exact_mod_cast min_le_left ⌊t⌋₊ m).trans (Nat.floor_le hti)
    have hclose : t ≤ (i : ℝ) + 1 := by
      by_cases h : ⌊t⌋₊ ≤ m
      · dsimp [i]; rw [min_eq_left h]; exact (Nat.lt_floor_add_one t).le
      · dsimp [i]; rw [min_eq_right (le_of_not_ge h)]
        dsimp [t, D]
        nlinarith [mul_nonneg (sub_nonneg.mpr hσ1) (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)]
    have hqMem : q i ∈ (Finset.range (m + 1)).image q :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le him), rfl⟩
    have hqLe : (q i : ℝ) ≤ σ := by
      rw [hqCast]
      have hdiv : (i : ℝ) / D ≤ σ - 4 / 5 := (div_le_iff₀ hD).mpr hiFloor
      linarith
    have hq45 : (4 / 5 : ℝ) ≤ (q i : ℝ) := by
      rw [hqCast]; exact le_add_of_nonneg_right (by positivity)
    have hGap : σ - (q i : ℝ) < ε / 8 := by
      rw [hqCast]
      have hmesh : 1 / D < ε / 8 := by
        have hm' : 1 / ((m : ℝ) + 1) < 5 * (ε / 8) := hm
        rw [div_lt_iff₀ hD]
        have h1 : 1 < 5 * (ε / 8) * ((m : ℝ) + 1) :=
          (div_lt_iff₀ (show (0 : ℝ) < (m : ℝ) + 1 by positivity)).mp hm'
        dsimp [D]; linarith
      have hh : σ - (4 / 5 + (i : ℝ) / D) ≤ 1 / D := by
        have hh' : σ - 4 / 5 ≤ ((i : ℝ) + 1) / D := (le_div_iff₀ hD).mpr hclose
        rw [add_div] at hh'; linarith
      exact hh.trans_lt hmesh
    refine ⟨q i, hqMem, hqLe, ?_⟩
    have hdenQ : 0 < 3 * (q i : ℝ) - 1 := by linarith
    have hdenS : 0 < 3 * σ - 1 := by linarith
    have hProdGe : (3 / 2 : ℝ) ≤ (3 * (q i : ℝ) - 1) * (3 * σ - 1) := by nlinarith
    have hDiffEq :
        3 * (1 - (q i : ℝ)) / (3 * (q i : ℝ) - 1) - 3 * (1 - σ) / (3 * σ - 1) =
          6 * (σ - (q i : ℝ)) / ((3 * (q i : ℝ) - 1) * (3 * σ - 1)) := by
      field_simp [hdenQ.ne', hdenS.ne']
      ring
    have hLip :
        6 * (σ - (q i : ℝ)) / ((3 * (q i : ℝ) - 1) * (3 * σ - 1)) ≤ 4 * (σ - (q i : ℝ)) := by
      rw [div_le_iff₀ (mul_pos hdenQ hdenS)]
      nlinarith [sub_nonneg.mpr hqLe]
    linarith
