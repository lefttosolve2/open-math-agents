import OMAStatements.S_arxiv_2108_03188
import Mathlib

open PowerSeries

lemma OMA.aux_uniq_2108 {R : Type} [CommRing R] [Algebra ℚ R] (F G h : PowerSeries R)
    (hF : d⁄dX R F = F * h) (hG : d⁄dX R G = G * h)
    (hc : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using hc
    | succ n =>
      have h1 : coeff (n + 1) F * ((n : R) + 1) = coeff (n + 1) G * ((n : R) + 1) := by
        rw [← coeff_derivative, ← coeff_derivative, hF, hG, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ij hij => ?_
        rw [ih ij.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
      have hu : ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) = 1 := by
        have h2 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        rw [h2, ← map_mul, mul_one_div_cancel (by positivity), map_one]
      calc coeff (n + 1) F
          = coeff (n + 1) F * (((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1))) := by
            rw [hu, mul_one]
        _ = coeff (n + 1) G * (((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1))) := by
            rw [← mul_assoc, h1, mul_assoc]
        _ = coeff (n + 1) G := by rw [hu, mul_one]

lemma OMA.aux_exp_add_2108 {R : Type} [CommRing R] [Algebra ℚ R] (f g : PowerSeries R)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp R).subst (f + g) = (exp R).subst f * (exp R).subst g := by
  have hsf := HasSubst.of_constantCoeff_zero' hf
  have hsg := HasSubst.of_constantCoeff_zero' hg
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hsfg : HasSubst (f + g) := HasSubst.of_constantCoeff_zero' hfg
  have hd : ∀ a : PowerSeries R, HasSubst a →
      d⁄dX R ((exp R).subst a) = (exp R).subst a * d⁄dX R a := by
    intro a ha
    rw [derivative_subst ha, derivative_exp]
  have hc : ∀ a : PowerSeries R, constantCoeff a = 0 →
      constantCoeff ((exp R).subst a) = 1 := by
    intro a ha0
    have ha := HasSubst.of_constantCoeff_zero' ha0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' ha, finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ha0, zero_pow hd, smul_zero]
  apply OMA.aux_uniq_2108 _ _ (d⁄dX R (f + g))
  · exact hd _ hsfg
  · rw [Derivation.leibniz, hd f hsf, hd g hsg, map_add]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, hc f hf, hc g hg, hc (f + g) hfg, mul_one]

open OMA.S_arxiv_2108_03188 in
lemma OMA.aux_log0_2108 {R : Type} [CommRing R] [Algebra ℚ R] (p : ℕ → R) (e : Bool) :
    constantCoeff (powerSumLog p e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSumLog, coeff_mk]

open OMA.S_arxiv_2108_03188 in
lemma OMA.aux_logadd_2108 {R : Type} [CommRing R] [Algebra ℚ R] (p q : ℕ → R) (e : Bool) :
    powerSumLog (p + q) e = powerSumLog p e + powerSumLog q e := by
  ext n
  cases n with
  | zero => simp [powerSumLog, coeff_mk]
  | succ k =>
    simp only [powerSumLog, coeff_mk, map_add, Pi.add_apply]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  have key : ∀ e, OMA.S_arxiv_2108_03188.symmetricSeries (p + q) e =
      OMA.S_arxiv_2108_03188.symmetricSeries p e *
        OMA.S_arxiv_2108_03188.symmetricSeries q e := by
    intro e
    unfold OMA.S_arxiv_2108_03188.symmetricSeries
    rw [OMA.aux_logadd_2108, OMA.aux_exp_add_2108 _ _ (OMA.aux_log0_2108 p e)
      (OMA.aux_log0_2108 q e)]
  constructor <;> rw [key, coeff_mul]
