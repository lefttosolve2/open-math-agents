import OMAStatements.S_mo_450305
import Mathlib

open OMA.S_mo_450305

theorem OMA.solution : type_of% @OMA.S_mo_450305.main := by
  intro p q hpq
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have h1 : 2 * (p : ℝ) * Real.pi * (1 / 2) = (p : ℝ) * Real.pi := by ring
    have h2 : 2 * (q : ℝ) * Real.pi * (1 / 2) = (q : ℝ) * Real.pi := by ring
    simp only [h1, h2, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd p with hp | hp
    · have hq : Odd q := by
        rcases Nat.even_or_odd q with hq | hq
        · exact absurd hpq (by simpa [Nat.not_odd_iff_even] using hp.add hq)
        · exact hq
      rw [hp.neg_one_pow, hq.neg_one_pow]; norm_num
    · have hq : Even q := by
        rcases Nat.even_or_odd q with hq | hq
        · exact hq
        · exact absurd hpq (by simpa [Nat.not_odd_iff_even] using hp.add_odd hq)
      rw [hp.neg_one_pow, hq.neg_one_pow]; norm_num
  · rintro _ ⟨x, -, rfl⟩
    have a := Real.neg_one_le_cos (2 * p * Real.pi * x)
    have b := Real.cos_le_one (2 * p * Real.pi * x)
    have c := Real.neg_one_le_cos (2 * q * Real.pi * x)
    have d := Real.cos_le_one (2 * q * Real.pi * x)
    rw [abs_le]; constructor <;> linarith
