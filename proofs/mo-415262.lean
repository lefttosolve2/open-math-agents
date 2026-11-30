import OMAStatements.S_mo_415262
import Mathlib

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_415262.main := by
  intro 𝔸 _ _ _ A B a hAB hsum
  set S := A + B with hSdef
  set T := A ^ 2 + B ^ 2 with hTdef
  have hT : S ^ 2 = T := by
    calc S ^ 2 = A ^ 2 + B ^ 2 + (A * B + B * A) := by rw [hSdef]; noncomm_ring
      _ = T := by rw [hAB, add_zero]
  have hev : ∀ k : ℕ, S ^ (2 * k) = T ^ k := fun k => by rw [pow_mul, hT]
  have hod : ∀ k : ℕ, S ^ (2 * k + 1) = S * T ^ k := fun k => by rw [pow_succ', pow_mul, hT]
  set C : ℝ := max ‖(1 : 𝔸)‖ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hnorm : ∀ k : ℕ, ‖S ^ k‖ ≤ C * ‖S‖ ^ k := by
    intro k
    rcases k with _ | k
    · simp [hC]
    · calc ‖S ^ (k + 1)‖ ≤ ‖S‖ ^ (k + 1) := norm_pow_le' S (Nat.succ_pos k)
        _ ≤ C * ‖S‖ ^ (k + 1) := le_mul_of_one_le_left (by positivity) hC1
  have hf : Summable (fun k => a k • S ^ k) := by
    refine Summable.of_norm_bounded (hsum.mul_left C) (fun k => ?_)
    rw [norm_smul]
    calc ‖a k‖ * ‖S ^ k‖ ≤ ‖a k‖ * (C * ‖S‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hnorm k) (norm_nonneg _)
      _ = C * (‖a k‖ * ‖S‖ ^ k) := by ring
  have hinj_e : Function.Injective (fun k : ℕ => 2 * k) := fun x y h => by simp at h; exact h
  have hinj_o : Function.Injective (fun k : ℕ => 2 * k + 1) := fun x y h => by simp at h; exact h
  have he := hf.comp_injective hinj_e
  have ho := hf.comp_injective hinj_o
  rw [← tsum_even_add_odd he ho]
  congr 1
  · congr 1; funext k; rw [hev]
  · by_cases hS : S = 0
    · have h0 : ∀ k : ℕ, a (2 * k + 1) • S ^ (2 * k + 1) = 0 := fun k => by
        rw [hS, zero_pow (Nat.succ_ne_zero _), smul_zero]
      rw [show (fun k : ℕ => a (2 * k + 1) • S ^ (2 * k + 1)) = fun _ => (0 : 𝔸) from
        funext (fun k => h0 k), tsum_zero, hS, zero_mul]
    · have hSpos : 0 < ‖S‖ := norm_pos_iff.mpr hS
      have hg : Summable (fun k => a (2 * k + 1) • T ^ k) := by
        have hs2 := (hsum.comp_injective hinj_o).mul_left (C / ‖S‖)
        refine Summable.of_norm_bounded hs2 (fun k => ?_)
        rw [norm_smul, ← hev]
        simp only [Function.comp_apply]
        calc ‖a (2 * k + 1)‖ * ‖S ^ (2 * k)‖ ≤ ‖a (2 * k + 1)‖ * (C * ‖S‖ ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _)
          _ = C / ‖S‖ * (‖a (2 * k + 1)‖ * ‖S‖ ^ (2 * k + 1)) := by
              field_simp; ring
      have e : ∀ k : ℕ, a (2 * k + 1) • S ^ (2 * k + 1) = S * (a (2 * k + 1) • T ^ k) := by
        intro k; rw [hod, mul_smul_comm]
      simp only [Function.comp_apply, e]
      exact hg.tsum_mul_left S
