import OMAStatements.S_mo_485657

open OMA.S_mo_485657
open Filter
open scoped Topology BigOperators

namespace OMA.P_mo_485657

universe u

abbrev D := ULift.{u} (ZMod 2)

lemma point_bot (P : ClosedPoint D.{u}) : P.val = ⊥ :=
  (Ideal.eq_bot_or_top _).resolve_right P.property.ne_top

noncomputable instance : Unique (ClosedPoint D.{u}) where
  default := ⟨⊥, Ideal.bot_isMaximal⟩
  uniq P := Subtype.ext (point_bot P)

lemma size_two (P : ClosedPoint D.{u}) : residueSize P = 2 := by
  unfold residueSize
  rw [point_bot P, Nat.card_congr (RingEquiv.quotientBot D.{u}).toEquiv,
    Nat.card_congr (Equiv.ulift : D.{u} ≃ ZMod 2), Nat.card_zmod]

lemma factorial_one (n : ℕ) : bhargavaFactorial D.{u} n = 1 := by
  unfold bhargavaFactorial factorialIdeal
  simp only [point_bot, if_true]
  rw [finprod_eq_one_of_forall_eq_one (fun _ => rfl), Ideal.one_eq_top]
  exact Nat.card_unique

lemma coeff_nonneg (n : ℕ) : 0 ≤ dirichletCoefficient D.{u} n := by
  unfold dirichletCoefficient
  apply finsum_nonneg
  intro P
  apply Finset.sum_nonneg
  intro k _
  rw [size_two]
  split <;> positivity

lemma rank_zero : rankDifference D.{u} = 0 := by
  letI : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  letI : Subsingleton D.{u}ˣ :=
    (Units.mapEquiv (ULift.ringEquiv : D.{u} ≃+* ZMod 2).toMulEquiv).injective.subsingleton
  haveI : Subsingleton (Additive D.{u}ˣ) := ‹Subsingleton D.{u}ˣ›
  simp [rankDifference]

noncomputable def F (s : ℂ) : ℂ := (1 - (2 : ℂ) ^ (-s))⁻¹

lemma denom_ne (s : ℂ) (hs : 0 < s.re) : 1 - (2 : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have he : (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(2 : ℂ) ^ (-s)‖ < 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  simpa [he] using hn

lemma denom_analytic (s : ℂ) : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (-z)) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  fun_prop

lemma order_zero (Z : ℂ → ℂ) (hZ : IsArithmeticZeta D.{u} Z) (s : ℂ)
    (hs : 0 < s.re) : meromorphicOrderAt Z s = 0 := by
  have hF : Meromorphic F := fun z => (denom_analytic z).meromorphicAt.inv
  have heq (z : ℂ) (hz : 1 < z.re) : Z z = F z := by
    have hp := hZ.2 z hz
    exact hp.unique (by simpa [size_two, F] using
      (hasProd_unique (fun P : ClosedPoint D.{u} => (1 - (residueSize P : ℂ) ^ (-z))⁻¹)))
  have hmer : Meromorphic (Z - F) := hZ.1.sub hF
  have ht : meromorphicOrderAt (Z - F) 2 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have h : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt (Ioi_mem_nhds (by norm_num))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with z hz
    exact sub_eq_zero.mpr (heq z hz)
  have htop : meromorphicOrderAt (Z - F) s = ⊤ := by
    by_contra hn
    exact (hmer.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨s, hn⟩ 2) ht
  have hlocal : Z =ᶠ[𝓝[≠] s] F := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop] with z hz
    exact sub_eq_zero.mp hz
  rw [meromorphicOrderAt_congr hlocal]
  have ha : AnalyticAt ℂ F s := (denom_analytic s).inv (denom_ne s hs)
  have hfne : F s ≠ 0 := inv_ne_zero (denom_ne s hs)
  rw [ha.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hfne)]
  simp

lemma sum_zero (Z : ℂ → ℂ) (hZ : IsArithmeticZeta D.{u} Z) (n : ℕ) (T : ℝ) :
    zerosUpTo Z n T = 0 := by
  unfold zerosUpTo
  apply finsum_eq_zero_of_forall_eq_zero
  intro ρ
  by_cases hr : 0 < ρ.re
  · simp [order_zero Z hZ ρ hr]
  · simp [hr]

end OMA.P_mo_485657

open OMA.P_mo_485657

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485657.main) := by
  classical
  intro h
  let D' : Type _ := D
  letI : Algebra.FiniteType ℤ D' :=
    Algebra.FiniteType.of_surjective (Algebra.ofId ℤ D') (by
      intro x
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective x.down
      exact ⟨z, ULift.ext _ _ hz⟩)
  obtain ⟨Z, S, γ, C, hZ, hS, hlim⟩ := h D'
  have hs (n : ℕ) (hn : 0 < n) : S n = 0 := by
    apply tendsto_nhds_unique (hS n hn)
    have hfun : zerosUpTo Z n = fun _ : ℝ => 0 := funext (sum_zero Z hZ n)
    rw [hfun]
    exact tendsto_const_nhds
  let a : ℝ := -(1 + γ - Real.eulerMascheroniConstant)
  let b : ℝ := Real.exp (C / 2)
  have hb : 0 < b := Real.exp_pos _
  have he : 0 < Real.exp a := Real.exp_pos _
  have hl := hlim.norm
  have hnear := (tendsto_order.mp hl).1 (1/2 : ℝ) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop, max 1 (2 / b) < (n : ℝ) * Real.exp a :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const he).eventually_gt_atTop _
  obtain ⟨n, hn, hnlarge, hnnear⟩ := (eventually_ge_atTop (1 : ℕ) |>.and (hlarge.and hnear)).exists
  have hnpos : 0 < n := by omega
  rw [factorial_one, rank_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, hs n hnpos, sub_zero,
    Nat.cast_one, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_exp,
    Complex.ofReal_re] at hnnear
  have hcoeff : 0 ≤ dirichletCoefficient D' n := coeff_nonneg n
  have hexp : Real.exp (a * n + C / 2) ≤
      Real.exp (a * n + (dirichletCoefficient D' n + C) / 2) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpow : (n : ℝ) * Real.exp a ≤ ((n : ℝ) * Real.exp a) ^ n :=
    le_self_pow₀ (le_of_lt ((le_max_left _ _).trans_lt hnlarge)) hnpos.ne'
  have hbound : 2 ≤ (n : ℝ)^n * Real.exp (a * n + (dirichletCoefficient D' n + C) / 2) := by
    calc
      2 ≤ ((n : ℝ) * Real.exp a) * b := (div_le_iff₀ hb).mp (le_of_lt ((le_max_right _ _).trans_lt hnlarge))
      _ ≤ ((n : ℝ) * Real.exp a)^n * b := mul_le_mul_of_nonneg_right hpow hb.le
      _ = (n : ℝ)^n * Real.exp (a * n + C / 2) := by
        rw [mul_pow, Real.exp_add, mul_comm a (n : ℝ), Real.exp_nat_mul]
        simp only [b, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  change 1 / 2 < 1 / ((n : ℝ)^n * Real.exp (a * n + (dirichletCoefficient D' n + C) / 2)) at hnnear
  exact (not_lt_of_ge (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbound)) hnnear
