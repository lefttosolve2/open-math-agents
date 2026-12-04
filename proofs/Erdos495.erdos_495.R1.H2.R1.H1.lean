import OMAReductions.R_Erdos495_erdos_495_R1_H2_R1
import Mathlib

-- Step Erdos495.erdos_495.R1.H2.R1.H1: hypothesis H1 of reduction Erdos495.erdos_495.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := (∀ α β : ℝ,     (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →     (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →     (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →     (Transcendental ℚ α ∨ Transcendental ℚ β) →     ∀ m M : ℕ, 1 ≤ m → ∃ n : ℕ, M ≤ n ∧       (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1) →   (     ∀ α β : ℝ,       (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * α)) →       (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ n * distToNearestInt (n * β)) →       (∀ a b c : ℤ, (a : ℝ) + b * α + c * β = 0 → a = 0 ∧ b = 0 ∧ c = 0) →       (Transcendental ℚ α ∨ Transcendental ℚ β) →       liminf (fun n : ℕ ↦ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) atTop = 0   )

open Filter

theorem OMA.liminf_zero (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ m M : ℕ, 1 ≤ m → ∃ n, M ≤ n ∧ (m : ℝ) * u n ≤ 1) : liminf u atTop = 0 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun n => h0 n⟩
  have hfreq : ∀ m : ℕ, 1 ≤ m → ∃ᶠ n in atTop, u n ≤ 1 / (m : ℝ) := by
    intro m hm
    rw [frequently_atTop]
    intro M
    obtain ⟨n, hn, hle⟩ := h m M hm
    refine ⟨n, hn, ?_⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hm0]
    linarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm0 : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hε) hm
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hm0)
    have h1 : liminf u atTop ≤ 1 / (m : ℝ) := liminf_le_of_frequently_le (hfreq m hm1) hbdd
    have h2 : 1 / (m : ℝ) ≤ ε := by
      rw [div_le_iff₀ hm0]
      have h3 := (div_lt_iff₀ hε).mp hm
      linarith
    linarith
  · have hcob : IsCoboundedUnder (· ≥ ·) atTop u :=
      IsCoboundedUnder.of_frequently_le (hfreq 1 le_rfl)
    exact le_liminf_of_le hcob (Eventually.of_forall h0)


theorem OMA.solution : OMA.R_Erdos495_erdos_495_R1_H2_R1.H1 := by
  intro h α β hα hβ hind htr
  refine OMA.liminf_zero _ (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
    (distToNearestInt_nonneg _)) (distToNearestInt_nonneg _)) ?_
  intro m M hm
  exact h α β hα hβ hind htr m M hm
