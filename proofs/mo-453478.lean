import OMAStatements.S_mo_453478
import Mathlib

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_453478
open scoped BigOperators ENNReal NNReal

private theorem weight_le {n : ℕ} (S T : Cut n) (e : Edge n) : weight S T e ≤ 2 := by
  unfold weight
  split <;> split <;> omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_453478.main := by
  classical
  intro Ω _ μ _ X m hm hind hmeas hb hmean
  have ht (ε : ℝ) (he : 0 < ε) (n : ℕ) (S T : Cut n) (sign : Bool) :
      μ {ω | ε * ((n : ℝ) + 1)^2 ≤
        (if sign then 1 else -1) * centeredCut (X n) m S T ω} ≤
        ENNReal.ofReal (Real.exp (-(ε^2/8) * ((n : ℝ) + 1)^2)) := by
    let c (e : Edge n) : ℝ := (if sign then 1 else -1) * (weight S T e : ℝ)
    let Y (e : Edge n) (ω : Ω) := c e * (X n e ω - m)
    have hi : iIndepFun Y μ :=
      (hind n).comp (fun e (x : ℝ) => c e * (x - m)) (fun _ => by fun_prop)
    have hc (e : Edge n) : |c e| ≤ 2 := by
      have h := weight_le S T e
      have h' : (weight S T e : ℝ) ≤ 2 := by exact_mod_cast h
      cases sign <;> simpa [c, abs_of_nonneg (by positivity : 0 ≤ (weight S T e : ℝ))] using h'
    have hg (e : Edge n) : HasSubgaussianMGF (Y e) 4 μ := by
      have hY : Measurable (Y e) := measurable_const.mul ((hmeas n e).sub_const _)
      have hbound : ∀ᵐ ω ∂μ, Y e ω ∈ Set.Icc (-2 : ℝ) 2 := by
        filter_upwards [hb n e] with ω hω
        have hxm : |X n e ω - m| ≤ 1 := abs_le.mpr
          ⟨by linarith [hω.1, hm.2], by linarith [hω.2, hm.1]⟩
        have ha : |Y e ω| ≤ 2 := by
          change |c e * (X n e ω - m)| ≤ 2
          rw [abs_mul]
          simpa using mul_le_mul (hc e) hxm (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        exact abs_le.mp ha
      have hmY : ∫ ω, Y e ω ∂μ = 0 := by
        have hxi := Integrable.of_mem_Icc 0 1 (hmeas n e).aemeasurable (hb n e)
        simp [Y, integral_const_mul, integral_sub hxi (integrable_const m), hmean]
      have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hY.aemeasurable hbound hmY
      have hparam : (‖(2 : ℝ) - (-2)‖₊ / 2)^2 = (4 : ℝ≥0) := by
        ext
        norm_num [Real.norm_eq_abs]
      exact hparam ▸ hsub
    have hprob := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
      (s := Finset.univ) (fun e _ => hg e) (ε := ε * ((n : ℝ) + 1)^2) (by positivity)
    have hs (ω : Ω) : (∑ e, Y e ω) =
        (if sign then 1 else -1) * centeredCut (X n) m S T ω := by
      simp [Y, c, centeredCut, Finset.mul_sum]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hprob
    rw [← MeasureTheory.ofReal_measureReal]
    apply (ENNReal.ofReal_le_ofReal hprob).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hcard : (Fintype.card (Edge n) : ℝ) ≤ ((n : ℝ) + 1)^2 := by
      have h := Fintype.card_subtype_le (fun e : Fin (n+1) × Fin (n+1) => e.1 ≤ e.2)
      simp only [Fintype.card_prod, Fintype.card_fin] at h
      exact_mod_cast (show Fintype.card (Edge n) ≤ (n+1)^2 by simpa [pow_two] using h)
    have : Nonempty (Edge n) := ⟨⟨(0,0), le_rfl⟩⟩
    have hpos : 0 < (Fintype.card (Edge n) : ℝ) := by positivity
    push_cast
    apply (div_le_iff₀ (by positivity)).2
    have hp := mul_le_mul_of_nonneg_left hcard (show 0 ≤ ε^2 * ((n : ℝ) + 1)^2 by positivity)
    nlinarith only [hp]
  have hae (ε : ℝ) (he : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ S T : Cut n,
        |centeredCut (X n) m S T ω| < ε * ((n : ℝ) + 1)^2 := by
    let bad (n : ℕ) :=
      ⋃ p : (Cut n × Cut n) × Bool, {ω | ε * ((n : ℝ) + 1)^2 ≤
        (if p.2 then 1 else -1) * centeredCut (X n) m p.1.1 p.1.2 ω}
    let b (n : ℕ) := (2 : ℝ) * Real.exp
      (2 * ((n : ℝ) + 1) * Real.log 2 - (ε^2/8) * ((n : ℝ) + 1)^2)
    have hbad (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (b n) := by
      calc
        _ ≤ ∑ p : (Cut n × Cut n) × Bool,
          ENNReal.ofReal (Real.exp (-(ε^2/8) * ((n : ℝ) + 1)^2)) :=
          (measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun p _ =>
            ht ε he n p.1.1 p.1.2 p.2)
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          have hpow : (2 : ℝ)^(n+1) = Real.exp (((n : ℝ) + 1) * Real.log 2) := by
            rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by simp, Real.exp_nat_mul,
              Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          unfold b
          rw [hpow, Real.exp_sub]
          rw [show 2 * ((n : ℝ) + 1) * Real.log 2 =
            ((n : ℝ) + 1) * Real.log 2 + ((n : ℝ) + 1) * Real.log 2 by ring]
          rw [Real.exp_add, show -(ε^2/8) * ((n : ℝ) + 1)^2 =
            -(ε^2/8 * ((n : ℝ) + 1)^2) by ring, Real.exp_neg, div_eq_mul_inv]
          ring
    have hbSum : Summable b := by
      let δ := ε^2/8
      have hδ : 0 < δ := by dsimp [δ]; positivity
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * Real.log 2 + 1) / δ)
      have hle (n : ℕ) (hn : N ≤ n) : b n ≤ 2 * (Real.exp (-1))^n := by
        have h' : 2 * Real.log 2 + 1 ≤ δ * ((n : ℝ) + 1) := by
          have hN' := (div_lt_iff₀ hδ).mp hN
          have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        rw [← Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        dsimp [b, δ] at *
        have hm' := mul_le_mul_of_nonneg_right h' (show 0 ≤ (n : ℝ) + 1 by positivity)
        nlinarith
      have hg : Summable (fun n : ℕ => (Real.exp (-1))^n) :=
        summable_geometric_of_lt_one (Real.exp_nonneg _) (by simpa using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0))
      apply (summable_nat_add_iff N).mp
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => hle (n + N) (by omega))
        ((summable_nat_add_iff N).mpr (hg.mul_left 2))
      dsimp [b]
      positivity
    have htsum : (∑' n, μ (bad n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hbad)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [b]; positivity) hbSum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with ω hw
    filter_upwards [hw] with n hn
    intro S T
    apply abs_lt.mpr
    constructor
    · have hh : ω ∉ {ω | ε * ((n : ℝ) + 1)^2 ≤
          (if false then 1 else -1) * centeredCut (X n) m S T ω} :=
        fun h => hn (Set.mem_iUnion.mpr ⟨((S,T),false), h⟩)
      simp only [Set.mem_ofPred_eq, Bool.false_eq_true, if_false, neg_one_mul, not_le] at hh
      linarith
    · have hh : ω ∉ {ω | ε * ((n : ℝ) + 1)^2 ≤
          (if true then 1 else -1) * centeredCut (X n) m S T ω} :=
        fun h => hn (Set.mem_iUnion.mpr ⟨((S,T),true), h⟩)
      simpa using hh
  have hcount : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S T : Cut n,
        |centeredCut (X n) m S T ω| < (1 / ((k : ℝ) + 1)) * ((n : ℝ) + 1)^2 :=
    ae_all_iff.mpr (fun k => hae _ (by positivity))
  filter_upwards [hcount] with ω hω
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hsmall : 1 / ((k : ℝ) + 1) ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hk
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  filter_upwards [hω k] with n hn
  intro S T
  exact (hn S T).trans_le (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
