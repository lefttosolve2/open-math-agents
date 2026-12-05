import OMAStatements.S_arxiv_2609_02409
import Mathlib

namespace OMA.Aux_arxiv_2609_02409

open OMA.S_arxiv_2609_02409

abbrev K := Polynomial ℚ

section Generic

variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsAddTorsionFree R]

noncomputable def E (a : PowerSeries R) : PowerSeries R := (PowerSeries.exp R).subst a

theorem E_const {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (E a) = 1 := by
  unfold E
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

theorem E_deriv {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.derivative R (E a) = E a * PowerSeries.derivative R a := by
  unfold E
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    PowerSeries.derivative_exp]

theorem E_mul_neg {a : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0) :
    E a * E (-a) = 1 := by
  have hna : PowerSeries.constantCoeff (-a) = 0 := by simp [ha]
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, E_deriv ha, E_deriv hna]
    simp only [map_neg, smul_eq_mul, Derivation.map_one_eq_zero]
    ring
  · rw [map_mul, E_const ha, E_const hna, map_one, mul_one]

theorem E_add {a b : PowerSeries R} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) : E a * E b = E (a + b) := by
  have hab : PowerSeries.constantCoeff (a + b) = 0 := by simp [ha, hb]
  have hn : PowerSeries.constantCoeff (-(a + b)) = 0 := by simp [ha, hb]
  have key : E a * E b * E (-(a + b)) = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz, E_deriv ha, E_deriv hb, E_deriv hn]
      simp only [map_neg, map_add, smul_eq_mul, Derivation.map_one_eq_zero]
      ring
    · rw [map_mul, map_mul, E_const ha, E_const hb, E_const hn, map_one, mul_one, mul_one]
  calc E a * E b = E a * E b * (E (a + b) * E (-(a + b))) := by rw [E_mul_neg hab, mul_one]
    _ = (E a * E b * E (-(a + b))) * E (a + b) := by ring
    _ = E (a + b) := by rw [key, one_mul]

theorem E_zero : E (0 : PowerSeries R) = 1 := by
  have h := E_mul_neg (a := (0 : PowerSeries R)) (by simp)
  have h2 := E_add (a := (0 : PowerSeries R)) (b := 0) (by simp) (by simp)
  rw [neg_zero] at h
  rw [add_zero, h] at h2
  exact h2.symm

theorem E_sum (f : ℕ → PowerSeries R) (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (n : ℕ) :
    ∏ i ∈ Finset.range n, E (f i) = E (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, E_add _ (hf n)]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hf i

theorem invOfUnit_eq_of_mul {f h : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1)
    (hfh : f * h = 1) : f.invOfUnit 1 = h := by
  have h1 : f * f.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
  calc f.invOfUnit 1 = (f * h) * f.invOfUnit 1 := by rw [hfh, one_mul]
    _ = h * (f * f.invOfUnit 1) := by ring
    _ = h := by rw [h1, mul_one]

end Generic

theorem aeval_neg_bernoulli (x : K) (m : ℕ) (hm : Odd m) :
    Polynomial.aeval (-x) (Polynomial.bernoulli m) =
      - Polynomial.aeval (x + 1) (Polynomial.bernoulli m) := by
  have h := congrArg (Polynomial.aeval (x + 1)) (Polynomial.bernoulli_comp_one_sub_X m)
  rw [Polynomial.aeval_comp] at h
  simp only [hm.neg_one_pow, map_sub, map_one, Polynomial.aeval_X, neg_mul, one_mul,
    map_neg] at h
  rw [← h]
  congr 1
  ring

theorem aeval_add_nat_bernoulli (x : K) (m D : ℕ) :
    Polynomial.aeval (x + (D : K)) (Polynomial.bernoulli m) =
      Polynomial.aeval x (Polynomial.bernoulli m) +
        (m : ℚ) • ∑ k ∈ Finset.range D, (x + (k : K)) ^ (m - 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h := congrArg (Polynomial.aeval (x + (D : K))) (Polynomial.bernoulli_comp_one_add_X m)
    rw [Polynomial.aeval_comp] at h
    simp only [map_add, map_one, Polynomial.aeval_X, map_nsmul, map_pow] at h
    rw [Finset.sum_range_succ, smul_add, ← add_assoc, ← ih, Nat.cast_smul_eq_nsmul, ← h]
    congr 1
    push_cast
    ring

theorem constantCoeff_gammaLog (y : K) : PowerSeries.constantCoeff (gammaLog y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gammaLog, PowerSeries.coeff_mk]
  simp

theorem constantCoeff_sLog (y : K) : PowerSeries.constantCoeff (sLog y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sLog, PowerSeries.coeff_mk]
  simp

theorem gammaLog_neg (x : K) : gammaLog (-x) = - gammaLog (x + 1) := by
  refine PowerSeries.ext fun n => ?_
  simp only [gammaLog, PowerSeries.coeff_mk, map_neg]
  split_ifs with h
  · rw [aeval_neg_bernoulli x (n + 1) (Nat.odd_iff.mpr (by omega)), smul_neg]
  · simp

theorem gammaLog_add (x : K) (d : ℕ) :
    gammaLog x + gammaLog (-x - (d : K)) =
      - ∑ k ∈ Finset.range (d + 1), sLog (x + (k : K)) := by
  have h1 : -x - (d : K) = -(x + (d : K)) := by ring
  rw [h1, gammaLog_neg]
  refine PowerSeries.ext fun n => ?_
  simp only [gammaLog, sLog, map_add, map_neg, map_sum, PowerSeries.coeff_mk]
  split_ifs with h
  · have h2 : x + (d : K) + 1 = x + ((d + 1 : ℕ) : K) := by push_cast; ring
    rw [h2, aeval_add_nat_bernoulli, ← Finset.smul_sum]
    simp only [Nat.add_sub_cancel]
    rw [smul_add, smul_smul]
    have hn : (n : ℚ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have hc : bernoulli n / ((n : ℚ) * ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : ℚ) =
        bernoulli n / ((n : ℚ) * (n.factorial : ℚ)) := by
      have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    rw [hc]
    abel
  · simp

end OMA.Aux_arxiv_2609_02409

open OMA.Aux_arxiv_2609_02409 OMA.S_arxiv_2609_02409 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  constructor
  · symm
    apply invOfUnit_eq_of_mul
    · exact E_const (constantCoeff_gammaLog _)
    · show E (gammaLog (x + 1)) * E (gammaLog (-x)) = 1
      rw [gammaLog_neg]
      exact E_mul_neg (constantCoeff_gammaLog _)
  · show E (gammaLog x) * E (gammaLog (-x - (d : K))) =
      ∏ k ∈ Finset.range (d + 1), (E (sLog (x + (k : K)))).invOfUnit 1
    have hinv : ∀ k : ℕ, (E (sLog (x + (k : K)))).invOfUnit 1 = E (-(sLog (x + (k : K)))) :=
      fun k => invOfUnit_eq_of_mul (E_const (constantCoeff_sLog _))
        (E_mul_neg (constantCoeff_sLog _))
    simp_rw [hinv]
    rw [E_add (constantCoeff_gammaLog _) (constantCoeff_gammaLog _),
      E_sum (fun k => -(sLog (x + (k : K)))) (fun k => by simp [constantCoeff_sLog]),
      gammaLog_add, Finset.sum_neg_distrib]
