import OMAStatements.S_mo_293357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293357.main := by
  refine ⟨4, ?_⟩
  intro s s' hs hss hss' hlt hgap
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ℕ, a * a ≤ s ∧ s < (a + 1) * (a + 1) :=
    ⟨Nat.sqrt s, Nat.sqrt_le s, Nat.lt_succ_sqrt s⟩
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℕ, c * c ≤ s - a * a ∧ s - a * a < (c + 1) * (c + 1) :=
    ⟨Nat.sqrt (s - a * a), Nat.sqrt_le _, Nat.lt_succ_sqrt _⟩
  have hu : OMA.S_mo_293357.IsSumTwoSq (a ^ 2 + (c + 1) ^ 2) := ⟨a, c + 1, rfl⟩
  have e1 : a ^ 2 + (c + 1) ^ 2 = a * a + c * c + 2 * c + 1 := by ring
  have e2 : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
  have e3 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
  have hsu : s < a ^ 2 + (c + 1) ^ 2 := by omega
  have hs'u : s' ≤ a ^ 2 + (c + 1) ^ 2 := by
    by_contra hcon
    exact hgap _ hsu (not_le.mp hcon) hu
  have hdiff : s' - s ≤ 2 * c + 1 := by omega
  have hcr : ((s' - s : ℕ) : ℝ) ≤ 2 * (c : ℝ) + 1 := by exact_mod_cast hdiff
  have h2a : c * c ≤ 2 * a := by omega
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht1 : 1 ≤ (s : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hs1 (by norm_num)
  have ht4 : ((s : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (s : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  generalize (s : ℝ) ^ ((1 : ℝ) / 4) = t at *
  have haR : (a : ℝ) * a ≤ t ^ 4 := by rw [ht4]; exact_mod_cast ha1
  have hcR : (c : ℝ) * c ≤ 2 * a := by exact_mod_cast h2a
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hat : (a : ℝ) ≤ t ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : t ^ 2 * t ^ 2 < (a : ℝ) * a := by
      have := sq_nonneg t
      nlinarith
    nlinarith
  have hct : (c : ℝ) ≤ 3 / 2 * t := by
    by_contra h
    push_neg at h
    have h1 : (3 / 2 * t) * (3 / 2 * t) < (c : ℝ) * c := by nlinarith
    nlinarith
  linarith
