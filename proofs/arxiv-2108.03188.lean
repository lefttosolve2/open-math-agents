import OMAStatements.S_arxiv_2108_03188
import Mathlib

namespace A210803188P

open PowerSeries

variable {R : Type} [CommRing R] [Algebra ℚ R]

noncomputable abbrev E (f : PowerSeries R) : PowerSeries R := (exp R).subst f

theorem cc_E (f : PowerSeries R) (hf : constantCoeff f = 0) : constantCoeff (E f) = 1 := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h := constantCoeff_subst (R := R) hs (exp R)
  rw [finsum_eq_single _ 0] at h
  · have h2 : coeff 0 (exp R) • MvPowerSeries.constantCoeff (f ^ 0) = (1 : R) := by simp
    exact h.trans h2
  · intro d hd
    have : MvPowerSeries.constantCoeff (f ^ d) = 0 := by
      rw [map_pow]
      have hf' : MvPowerSeries.constantCoeff f = 0 := hf
      rw [hf', zero_pow hd]
    rw [this, smul_zero]

theorem d_E (f : PowerSeries R) (hf : constantCoeff f = 0) :
    derivative R (E f) = E f * derivative R f := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [derivative_subst hs, derivative_exp]

theorem eq_C_of_d_zero (W : PowerSeries R) (h : derivative R W = 0) :
    W = C (constantCoeff W) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have e := congrArg (coeff n) h
    rw [coeff_derivative, map_zero] at e
    have hu : IsUnit ((n : R) + 1) := by
      have : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by
        rw [map_add, map_natCast, map_one]
      rw [this]
      exact (IsUnit.mk0 _ (by positivity)).map _
    rw [coeff_C, if_neg (Nat.succ_ne_zero n)]
    exact (hu.mul_left_eq_zero).mp e

theorem E_neg_mul (h : PowerSeries R) (hh : constantCoeff h = 0) : E h * E (-h) = 1 := by
  have hn : constantCoeff (-h) = 0 := by rw [map_neg, hh, neg_zero]
  have hd : derivative R (E h * E (-h)) = 0 := by
    rw [Derivation.leibniz, d_E _ hh, d_E _ hn, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  rw [eq_C_of_d_zero _ hd]
  simp only [map_mul, cc_E _ hh, cc_E _ hn, mul_one, map_one]

theorem E_add (f g : PowerSeries R) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    E (f + g) = E f * E g := by
  have hfg : constantCoeff (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  have hn : constantCoeff (-(f + g)) = 0 := by rw [map_neg, hfg, neg_zero]
  have hW : E f * E g * E (-(f + g)) = 1 := by
    have hd : derivative R (E f * E g * E (-(f + g))) = 0 := by
      rw [Derivation.leibniz, Derivation.leibniz, d_E _ hf, d_E _ hg, d_E _ hn, map_neg, map_add,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [eq_C_of_d_zero _ hd]
    simp only [map_mul, cc_E _ hf, cc_E _ hg, cc_E _ hn, mul_one, map_one]
  calc E (f + g) = E (f + g) * (E f * E g * E (-(f + g))) := by rw [hW, mul_one]
    _ = E f * E g * (E (f + g) * E (-(f + g))) := by ring
    _ = E f * E g := by rw [E_neg_mul _ hfg, mul_one]

end A210803188P

open PowerSeries Finset.HasAntidiagonal OMA.S_arxiv_2108_03188 A210803188P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have hL : ∀ (p : ℕ → R) (b : Bool), constantCoeff (powerSumLog p b) = 0 := by
    intro p b
    rw [← coeff_zero_eq_constantCoeff_apply, powerSumLog, coeff_mk]
  have hadd : ∀ b : Bool, powerSumLog (p + q) b = powerSumLog p b + powerSumLog q b := by
    intro b
    ext k
    rw [map_add]
    simp only [powerSumLog, coeff_mk]
    cases k with
    | zero => simp
    | succ k => simp only [Pi.add_apply]; ring
  have key : ∀ b : Bool, symmetricSeries (p + q) b = symmetricSeries p b * symmetricSeries q b := by
    intro b
    simp only [symmetricSeries]
    rw [hadd b]
    exact E_add _ _ (hL p b) (hL q b)
  refine ⟨?_, ?_⟩
  · rw [key, coeff_mul]
  · rw [key, coeff_mul]
