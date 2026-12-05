import OMAStatements.S_mo_112703
import Mathlib

/-!
Write L = log (1/δ), C = N L + 1 and k = target/w - target > 0, so that t = log (C/δ) / k is
nonnegative and exp (-k t) = δ / C. If no rate equals the target, every term of the mixture tail
is at most exp (-(target/w) t), and the union bound gives at most m times that, which is at most
(N L exp (target t) + 1) exp (-(target/w) t) ≤ (N L + 1) δ / C = δ. If some rate equals the
target, the tail T is at least exp (-target t) / N, so m T ≥ L; by independence the probability
that every draw is at most t equals (1 - T)^m ≤ exp (-m T) ≤ exp (-L) = δ.
-/

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N target w δ hN htar hw hw1 hδ hδ1 C t m
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hδ' : 1 < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
  have hΛ : 0 < Real.log (1 / δ) := Real.log_pos hδ'
  have hC : C = (N:ℝ) * Real.log (1 / δ) + 1 := rfl
  have hC1 : 1 < C := by rw [hC]; nlinarith
  have hC0 : C ≠ 0 := by linarith
  have hκ : target < target / w := by rw [lt_div_iff₀ hw]; nlinarith
  have hκ0 : 0 < target / w - target := by linarith
  have ht : t = Real.log (C / δ) / (target / w - target) := rfl
  have hCδ : 1 < C / δ := by rw [lt_div_iff₀ hδ]; linarith
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (Real.log_nonneg hCδ.le) hκ0.le
  have hK : Real.exp (-((target / w - target) * t)) = δ / C := by
    rw [ht, mul_div_cancel₀ _ hκ0.ne', Real.exp_neg, Real.exp_log (by linarith), inv_div]
  refine ⟨ht0, ?_⟩
  intro rates hsep Ω _ μ _ X hXm hind htail
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (∑ j, Real.exp (-(rates j) * t)) / N := ⟨_, rfl⟩
  have htail' : ∀ j, μ.real (X j ⁻¹' Ioi t) = T := fun j => (htail j).trans hTdef.symm
  constructor
  · intro hne
    have hle : ∀ j, Real.exp (-(rates j) * t) ≤ Real.exp (-(target / w) * t) := by
      intro j
      have := (hsep j).resolve_left (hne j)
      apply Real.exp_le_exp.mpr
      nlinarith
    have hTle : T ≤ Real.exp (-(target / w) * t) := by
      rw [hTdef, div_le_iff₀ hNr]
      calc (∑ j, Real.exp (-(rates j) * t)) ≤ ∑ _j : Fin N, Real.exp (-(target / w) * t) :=
            Finset.sum_le_sum (fun j _ => hle j)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hU := measureReal_iUnion_fintype_le (μ := μ) (fun j => X j ⁻¹' Ioi t)
    have hsum : ∑ j, μ.real (X j ⁻¹' Ioi t) = (m:ℝ) * T := by
      rw [Finset.sum_congr rfl (fun j _ => htail' j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hmle : (m:ℝ) ≤ (N:ℝ) * Real.log (1 / δ) * Real.exp (target * t) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hE0 : 0 ≤ Real.exp (-(target / w) * t) := (Real.exp_pos _).le
    have hE1 : Real.exp (target * t) * Real.exp (-(target / w) * t) = δ / C := by
      rw [← Real.exp_add, ← hK]
      congr 1
      ring
    have hE2 : Real.exp (-(target / w) * t) ≤ δ / C := by
      rw [← hK]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hfin : (C:ℝ) * (δ / C) = δ := mul_div_cancel₀ δ hC0
    calc μ.real (⋃ j, X j ⁻¹' Ioi t) ≤ (m:ℝ) * T := hU.trans hsum.le
      _ ≤ (m:ℝ) * Real.exp (-(target / w) * t) :=
          mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg _)
      _ ≤ ((N:ℝ) * Real.log (1 / δ) * Real.exp (target * t) + 1) * Real.exp (-(target / w) * t) :=
          mul_le_mul_of_nonneg_right hmle hE0
      _ = (N:ℝ) * Real.log (1 / δ) * (Real.exp (target * t) * Real.exp (-(target / w) * t))
            + Real.exp (-(target / w) * t) := by ring
      _ ≤ (N:ℝ) * Real.log (1 / δ) * (δ / C) + δ / C := by
          rw [hE1]
          linarith
      _ = δ := by linear_combination hfin - (δ / C) * hC
  · rintro ⟨j0, hj0⟩
    have hT0 : Real.exp (-(target * t)) / N ≤ T := by
      rw [hTdef]
      apply (div_le_div_iff_of_pos_right hNr).mpr
      calc Real.exp (-(target * t)) = Real.exp (-(rates j0) * t) := by rw [hj0, neg_mul]
        _ ≤ ∑ j, Real.exp (-(rates j) * t) :=
            Finset.single_le_sum (f := fun j => Real.exp (-(rates j) * t))
              (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
    have hcomp : ∀ j, μ.real (X j ⁻¹' Iic t) = 1 - T := by
      intro j
      have hms : MeasurableSet (X j ⁻¹' Ioi t) := hXm j measurableSet_Ioi
      have hset : X j ⁻¹' Iic t = (X j ⁻¹' Ioi t)ᶜ := by
        rw [← Set.preimage_compl, Set.compl_Ioi]
      rw [hset, measureReal_compl hms, probReal_univ, htail' j]
    have hI : μ.real (⋂ j, X j ⁻¹' Iic t) = ∏ j, μ.real (X j ⁻¹' Iic t) := by
      show (μ (⋂ j, X j ⁻¹' Iic t)).toReal = ∏ j, (μ (X j ⁻¹' Iic t)).toReal
      rw [hind.meas_iInter (s := fun j => X j ⁻¹' Iic t)
        (fun j => ⟨Iic t, measurableSet_Iic, rfl⟩), ENNReal.toReal_prod]
    have hA : (N:ℝ) * Real.log (1 / δ) * Real.exp (target * t) ≤ m := Nat.le_ceil _
    have hee : Real.exp (target * t) * Real.exp (-(target * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hN0 : (N:ℝ) ≠ 0 := hNr.ne'
    have hprod : (N:ℝ) * Real.log (1 / δ) * Real.exp (target * t)
        * (Real.exp (-(target * t)) / N) = Real.log (1 / δ) := by
      linear_combination (Real.log (1 / δ) * N * (N:ℝ)⁻¹) * hee
        + Real.log (1 / δ) * (mul_inv_cancel₀ hN0)
    have hmT : Real.log (1 / δ) ≤ (m:ℝ) * T := by
      rw [← hprod]
      exact mul_le_mul hA hT0 (by positivity) (Nat.cast_nonneg _)
    have hfin : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    calc μ.real (⋂ j, X j ⁻¹' Iic t) = ∏ _j : Fin m, (1 - T) := by
          rw [hI]
          exact Finset.prod_congr rfl (fun j _ => hcomp j)
      _ ≤ ∏ _j : Fin m, Real.exp (-T) := by
          apply Finset.prod_le_prod
          · intro j _
            rw [← hcomp j]
            exact measureReal_nonneg
          · intro j _
            linarith [Real.add_one_le_exp (-T)]
      _ = Real.exp ((m:ℝ) * (-T)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
      _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := hfin
