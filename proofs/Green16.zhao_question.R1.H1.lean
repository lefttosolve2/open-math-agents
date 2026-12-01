import OMAReductions.R_Green16_zhao_question_R1
import Mathlib

-- READY step Green16.zhao_question.R1.H1 | PR 115953 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s11x

open Real

lemma h_le (N g : ℕ) (j : ℕ) (hN : 2 ≤ N) (hg : 1 ≤ g)
    (h : N ^ (j + 1) ≤ g ^ (3 * (j + 1)) * N ^ 3) :
    (1 / 3 : ℝ) - 1 / ((j : ℝ) + 1) ≤ Real.log (g : ℝ) / Real.log (N : ℝ) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hr : (N : ℝ) ^ (j + 1) ≤ (g : ℝ) ^ (3 * (j + 1)) * (N : ℝ) ^ 3 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  rw [le_div_iff₀ hL]
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have : ((1 / 3 : ℝ) - 1 / ((j : ℝ) + 1)) * Real.log (N : ℝ)
      = ((j : ℝ) + 1 - 3) * Real.log (N : ℝ) / (3 * ((j : ℝ) + 1)) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

lemma choose_j (ε : ℝ) (hε : 0 < ε) : ∃ j : ℕ, 1 / ((j : ℝ) + 1) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  refine ⟨m, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hm
  nlinarith

end LB3s11x

open Filter Topology in
theorem OMA.solution : OMA.R_Green16_zhao_question_R1.H1 := by
  intro H
  refine ⟨fun N => max 0 ((1 / 3 : ℝ) - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)), ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _)
    · obtain ⟨j, hj⟩ := LB3s11x.choose_j a ha
      obtain ⟨N₀, hN₀⟩ := H j
      rw [eventually_atTop]
      refine ⟨max N₀ 2, fun N hN => ?_⟩
      have hN0 := hN₀ N (le_trans (le_max_left _ _) hN)
      have := LB3s11x.h_le N _ j (le_trans (le_max_right _ _) hN) hN0.1 hN0.2
      refine lt_of_le_of_lt (max_le (by positivity) (by linarith)) hj
  · rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := H 0
    refine ⟨max N₀ 2, fun N hN => ?_⟩
    have hN0 := hN₀ N (le_trans (le_max_left _ _) hN)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hgr : (1 : ℝ) ≤ Green16.g N := by exact_mod_cast hN0.1
    have hgpos : (0 : ℝ) < Green16.g N := by linarith
    show (N : ℝ) ^ (1 / 3 - max 0 ((1 / 3 : ℝ) - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)))
      ≤ (Green16.g N : ℝ)
    have e1 : (N : ℝ) ^ (Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)) = (Green16.g N : ℝ) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      rw [mul_div_cancel₀ _ hL.ne', Real.exp_log hgpos]
    calc (N : ℝ) ^ (1 / 3 - max 0 ((1 / 3 : ℝ) - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)))
        ≤ (N : ℝ) ^ (Real.log (Green16.g N : ℝ) / Real.log (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by
            have := le_max_right 0 ((1 / 3 : ℝ) - Real.log (Green16.g N : ℝ) / Real.log (N : ℝ))
            linarith)
      _ = _ := e1
