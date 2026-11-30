import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
A positive eventual lower bound `ε` gives an integer threshold `m > 1 / ε`. For the conclusion,
the sequence is nonnegative and, by the explicit thresholds, falls below `1 / k` beyond any index;
so the set of eventual lower bounds is exactly the nonpositive reals and the lower limit is `0`.
-/

namespace LittlewoodBridge

open Filter

theorem threshold (g : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (he : ∀ᶠ n : ℕ in atTop, ε ≤ g n) :
    ∃ m N : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N ≤ n → 1 ≤ (m : ℝ) * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m, N, by exact_mod_cast hmpos, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  nlinarith

theorem liminf_zero (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (hf : ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ (k : ℝ) * u n < 1) :
    atTop.liminf u = 0 := by
  rw [Filter.liminf_eq]
  have hset : {a : ℝ | ∀ᶠ n in atTop, a ≤ u n} = Set.Iic 0 := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_Iic, eventually_atTop]
    constructor
    · rintro ⟨N, hN⟩
      by_contra hneg
      have hpos : 0 < a := lt_of_not_ge hneg
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / a)
      have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
      obtain ⟨n, hn, hlt⟩ := hf k N (by exact_mod_cast hkpos)
      have h1 := hN n hn
      have h2 : 1 < (k : ℝ) * a := (div_lt_iff₀ hpos).mp hk
      nlinarith
    · intro ha
      exact ⟨0, fun n _ => le_trans ha (h0 n)⟩
  rw [hset, csSup_Iic]

end LittlewoodBridge

theorem OMA.solution :
    OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h α β hα hβ h1 h2
  obtain ⟨ε₁, hε₁, he₁⟩ := h1
  obtain ⟨ε₂, hε₂, he₂⟩ := h2
  have t1 := LittlewoodBridge.threshold (fun n : ℕ => (n : ℝ) * distToNearestInt (n * α)) ε₁ hε₁ he₁
  have t2 := LittlewoodBridge.threshold (fun n : ℕ => (n : ℝ) * distToNearestInt (n * β)) ε₂ hε₂ he₂
  exact LittlewoodBridge.liminf_zero _
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _))
    (fun k N hk => h α β hα hβ t1 t2 k N hk)
