import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1030.erdos_1030.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1030.erdos_1030.R1.H1.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →     q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤       q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +         SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k) →   (     ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →       (SimpleGraph.classicalRamsey (m + 1) m : ℝ) / (SimpleGraph.classicalRamsey m m : ℝ) ≤         (SimpleGraph.classicalRamsey (k + 1) k : ℝ) / (SimpleGraph.classicalRamsey k k : ℝ) + δ   )

/-- A cleared-denominator ratio inequality over the naturals gives the real one. -/
theorem OMA.ratio_bound (a b c d q : ℕ) (δ : ℝ) (hb : 0 < b) (hd : 0 < d) (hq : 1 ≤ q)
    (hδ : 1 / (q : ℝ) ≤ δ) (h : q * (a * d) ≤ q * (c * b) + b * d) :
    (a : ℝ) / b ≤ (c : ℝ) / d + δ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ) * ((a : ℝ) * d) ≤ q * ((c : ℝ) * b) + (b : ℝ) * d := by exact_mod_cast h
  have key : (a : ℝ) / b ≤ (c : ℝ) / d + 1 / q := by
    rw [div_add_div _ _ hd'.ne' hq'.ne', div_le_div_iff₀ hb' (by positivity)]
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H1 := by
  intro h δ hδ
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hq0 : (0 : ℝ) < q := lt_trans (one_div_pos.mpr hδ) hq
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (by exact_mod_cast hq0)
  obtain ⟨K, hK⟩ := h q hq1
  refine ⟨max K 1, fun k m hk hkm => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hm1 : 1 ≤ m := le_trans hk1 hkm
  have hd : 0 < SimpleGraph.classicalRamsey k k :=
    lt_of_lt_of_le hk1 (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hk1)
  have hb : 0 < SimpleGraph.classicalRamsey m m :=
    lt_of_lt_of_le hm1 (OMA.R_Erdos1030_erdos_1030_R1.le_classicalRamsey_diag hm1)
  have hqδ : 1 / (q : ℝ) ≤ δ := by
    rw [div_le_iff₀ hq0]
    have h1 := (div_lt_iff₀ hδ).mp hq
    linarith
  exact OMA.ratio_bound _ _ _ _ q δ hb hd hq1 hqδ (hK k m (le_trans (le_max_left _ _) hk) hkm)
