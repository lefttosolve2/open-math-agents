import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R1.H1

The `ε` lower bounds give integer multipliers `m ≥ 1 / ε`. The product `f n` is nonnegative, and the
hypothesis makes it frequently smaller than any `1 / k`, so `{a | ∀ᶠ n, a ≤ f n} = Iic 0` and the
liminf is `sSup (Iic 0) = 0`.
-/

open Filter

namespace OMAlwH1

lemma mult (γ : ℝ) (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε ≤ n * distToNearestInt (n * γ)) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * γ)) := by
  obtain ⟨ε, hε, hev⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m, N, by exact_mod_cast hm0, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : 1 < (m : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hm
  nlinarith

end OMAlwH1

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h α β hα hβ hεα hεβ
  have key := h α β hα hβ (OMAlwH1.mult α hεα) (OMAlwH1.mult β hεβ)
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β) :=
    fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  rw [Filter.liminf_eq]
  have hS : {a : ℝ | ∀ᶠ n : ℕ in atTop,
      a ≤ (n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)} = Set.Iic 0 := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_Iic]
    constructor
    · intro hev
      by_contra ha
      push Not at ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
      have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
      have hk1 : 1 ≤ k := by
        have : 0 < k := by exact_mod_cast hk0
        omega
      obtain ⟨n, hn, hlt⟩ := key k N hk1
      have h1 := hN n hn
      have h2 : 1 < (k : ℝ) * a := by rwa [div_lt_iff₀ ha] at hk
      nlinarith
    · intro ha
      exact Eventually.of_forall fun n => le_trans ha (hnn n)
  rw [hS, csSup_Iic]
