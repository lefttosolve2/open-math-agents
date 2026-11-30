import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1
import Mathlib
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H2
-- Credit: @vantawhiteout
-- A coefficient sequence bounded by d(n)·n^(1/2) has an absolutely convergent
-- L-series for Re s > 3/2.  The divisor count d(n) is summable against n^p for
-- every p < -1, via the equivalence between the divisor antidiagonals and ℕ+ × ℕ+.

set_option maxHeartbeats 800000 in
private lemma summable_divisors_card_rpow (p : ℝ) (hp : p < -1) :
    Summable fun n : ℕ+ => ((n : ℕ).divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ p := by
  open Complex ArithmeticFunction Nat Topology in
    have hpNat : Summable fun n : ℕ => (n : ℝ) ^ p := Real.summable_nat_rpow.mpr hp
    have hpNatSucc : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p := hpNat.comp_injective Nat.succ_injective
    have hpP : Summable fun n : ℕ+ => (n : ℝ) ^ p := by
      have h := hpNatSucc.comp_injective PNat.natPred_injective
      refine h.congr ?_
      intro n
      dsimp [Function.comp]
      rw [show PNat.natPred n + 1 = n from PNat.natPred_add_one n]
    have hnonneg : 0 ≤ (fun n : ℕ+ => (n : ℝ) ^ p) := by
      intro n
      exact Real.rpow_nonneg (by positivity) _
    have hprod : Summable fun ab : ℕ+ × ℕ+ => (ab.1 : ℝ) ^ p * (ab.2 : ℝ) ^ p :=
      Summable.mul_of_nonneg hpP hpP hnonneg hnonneg
    have hsigma : Summable fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) => ((x.1 : ℕ) : ℝ) ^ p := by
      refine (Equiv.summable_iff sigmaAntidiagonalEquivProd.symm).mp ?_
      convert hprod using 1
      ext ab
      dsimp [Function.comp]
      rw [sigmaAntidiagonalEquivProd_symm_apply_fst]
      push_cast
      exact Real.mul_rpow (by positivity : (0 : ℝ) ≤ (ab.1 : ℕ)) (by positivity : (0 : ℝ) ≤ (ab.2 : ℕ))
    have hf := hsigma.sigma
    refine hf.congr ?_
    intro n
    rw [tsum_fintype]
    simp

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1.H2 := by
  intro a s hs ha
  let p : ℝ := 1 / 2 - s.re
  have hp : p < -1 := by dsimp [p]; linarith
  have hP := summable_divisors_card_rpow p hp
  have hshift : Summable fun n : ℕ =>
      (((n + 1 : ℕ).divisorsAntidiagonal.card : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ p := by
    have h := ((Equiv.summable_iff Equiv.pnatEquivNat.symm).mpr hP :
        Summable ((fun n : ℕ+ => ((n : ℕ).divisorsAntidiagonal.card : ℝ) * (n : ℝ) ^ p) ∘
          Equiv.pnatEquivNat.symm))
    refine h.congr ?_
    intro n
    dsimp [Function.comp]
    rw [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one]
  have hnat : Summable fun n : ℕ => ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ p := by
    have h := (summable_nat_add_iff
      (f := fun n : ℕ => ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ p) 1).mp hshift
    refine h.congr ?_
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Nat.divisorsAntidiagonal_zero, p]
    · rfl
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hnat
  intro n
  rw [LSeries.term]
  split_ifs with hn
  · simp [hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [norm_div]
    change ‖a n‖ / ‖((n : ℝ) : ℂ) ^ s‖ ≤
      ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ p
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hnR]
    calc
      ‖a n‖ / (n : ℝ) ^ s.re ≤
          (((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ s.re := by
        exact div_le_div_of_nonneg_right (ha n hnpos) (Real.rpow_nonneg hnR.le _)
      _ = ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ p := by
        dsimp [p]
        rw [div_eq_mul_inv, ← Real.rpow_neg hnR.le]
        calc
          ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-s.re)
              = ((n.divisorsAntidiagonal.card : ℕ) : ℝ) *
                  ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
          _ = ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ ((1 / 2 : ℝ) + (-s.re)) := by
            rw [Real.rpow_add hnR]
          _ = ((n.divisorsAntidiagonal.card : ℕ) : ℝ) * (n : ℝ) ^ (1 / 2 - s.re) := by ring_nf
