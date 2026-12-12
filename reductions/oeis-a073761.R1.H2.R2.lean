import OMAReductions.R_oeis_a073761_R1
import Mathlib

/-!
Credit: Sunidhi Ashtekar. The index-two character argument builds on the
arguments of @tsalderton-source and @Aranduil in the problem notes.
This file formalizes the nonvanishing step and applies it to that case.
A GPT-6.2 Astra helper assembled the odd primitive character lemma and the
coprime twisting argument, which were checked in the pinned toolchain.
-/


section

section

open Complex Finset HurwitzZeta

namespace DecimalOddCharacter

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

omit [NeZero N] in
lemma odd_ne_one (ho : χ.Odd) : χ ≠ 1 := by
  intro h
  apply ho.not_even
  rw [h]
  exact MulChar.one_apply isUnit_one.neg

lemma odd_LFunction_zero_ne_zero (hp : χ.IsPrimitive) (ho : χ.Odd) :
    χ.LFunction 0 ≠ 0 := by
  have hinv : χ⁻¹.IsPrimitive := by simpa only [DirichletCharacter.IsPrimitive,
    DirichletCharacter.conductor_inv] using hp
  have hN : N ≠ 1 := fun h => odd_ne_one ho (DirichletCharacter.level_one' _ h)
  have hn := DirichletCharacter.LFunction_apply_one_ne_zero (χ := χ⁻¹)
    (by simpa only [ne_eq, inv_eq_one] using odd_ne_one ho)
  intro h0
  have e := hinv.completedLFunction_one_sub 0
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 0 (.inr hN),
    ho.gammaFactor_def, zero_add, Gammaℝ_one, div_one] at h0
  simp only [sub_zero, inv_inv, h0, mul_zero] at e
  apply hn
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inl one_ne_zero), e, zero_div]

end DecimalOddCharacter
end
section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace DecimalOddCharacter

/-- A kernel vanishing at least linearly at the origin forces its normalized Mellin transform
    to vanish there. This formulation applies to any entire interpolation of the Dirichlet series. -/
lemma normalized_mellin_zero {L : ℂ → ℂ} (hL : Differentiable ℂ L) {F : ℝ → ℂ}
    (hloc : LocallyIntegrableOn F (Ioi 0)) {a : ℝ} (ha : 0 < a)
    (hinf : F =O[atTop] fun t => Real.exp (-a * t))
    (hzero : F =O[𝓝[>] 0] fun t => t)
    (hrel : ∀ s : ℂ, 1 < s.re → mellin F s = Gamma s * L s) :
    L 0 = 0 := by
  let U := {s : ℂ | -1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear (-1)).isPreconnected
  have hG : DifferentiableOn ℂ (fun s => mellin F s * (Gamma s)⁻¹) U := by
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul _ (differentiable_one_div_Gamma s)
    apply mellin_differentiableAt_of_isBigO_rpow_exp (b := -1) ha hloc hinf _ hs
    simpa using hzero
  have hEq := (hL.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd hU) hc (z₀ := 2) (by norm_num [U])
  have hh : L =ᶠ[𝓝 (2 : ℂ)] fun s => mellin F s * (Gamma s)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    rw [hrel s hs]
    field_simp [Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)]
  simpa [Gamma_zero] using hEq hh (show (0 : ℂ) ∈ U by norm_num [U])

end DecimalOddCharacter
end
section

open Complex Set Filter MeasureTheory Asymptotics Polynomial
open scoped Topology Polynomial

namespace DecimalOddCharacter

lemma quadratic_kernel {P : ℂ[X]} (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0)
    (h1' : P.derivative.eval 1 = 0) :
    ∃ Q : ℂ[X], P = (1 - X) * X * Q ∧ Q.eval 1 = 0 := by
  obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr (show P.IsRoot 1 from h1)
  rw [hB] at h0 h1'
  have hB0 : B.eval 0 = 0 := by simpa using h0
  have hB1 : B.eval 1 = 0 := by simpa [derivative_mul] using h1'
  obtain ⟨C, hC⟩ := X_dvd_iff.mpr (show B.coeff 0 = 0 by simpa [coeff_zero_eq_eval_zero] using hB0)
  rw [hC] at hB1 hB
  refine ⟨-C, ?_, ?_⟩
  · rw [hB]; simp; ring
  · simpa using hB1

lemma rationalKernel_bounds {Q D : ℂ[X]} (hQ : Q.eval 1 = 0)
    (hD : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → D.eval (x : ℂ) ≠ 0) :
    LocallyIntegrableOn ((fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ)))) (Ioi 0) ∧
    ((fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ))) =O[atTop] fun t => Real.exp (-t)) ∧
    ((fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ))) =O[𝓝[>] 0] fun t => t) := by
  have hz (t : ℝ) : DifferentiableAt ℝ (fun t : ℝ => (Real.exp (-t) : ℂ)) t := by fun_prop
  have hdiff {t : ℝ} (ht : 0 ≤ t) : DifferentiableAt ℝ ((fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ)))) t := by
    exact (hz t).mul (((Q.differentiableAt.restrictScalars ℝ).comp t (hz t)).div
      ((D.differentiableAt.restrictScalars ℝ).comp t (hz t))
      (hD _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  refine ⟨ContinuousOn.locallyIntegrableOn (fun t (ht : 0 < t) => (hdiff ht.le).continuousAt.continuousWithinAt) measurableSet_Ioi, ?_, ?_⟩
  · have htz : Tendsto (fun t : ℝ => (Real.exp (-t) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
    have hlim := (Q.continuous.continuousAt.tendsto.comp htz).div (D.continuous.continuousAt.tendsto.comp htz) (by simpa using hD 0 le_rfl zero_le_one)
    have hzO : (fun t : ℝ => (Real.exp (-t) : ℂ)) =O[atTop] fun t => Real.exp (-t) :=
      IsBigO.of_bound' <| .of_forall fun t => by rw [norm_real]
    change (fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ))) =O[atTop] _
    simpa only [Function.comp_apply, Pi.div_apply, mul_one] using hzO.mul (hlim.isBigO_one ℝ)
  · have ht0 : (fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ))) 0 = 0 := by simp [hQ]
    have H := (hdiff (t := 0) le_rfl).hasFDerivAt.isBigO_sub.mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [ht0, sub_zero] using H

end DecimalOddCharacter
end
section

open Complex Set Finset Polynomial
open scoped Polynomial

namespace DecimalOddCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

lemma numerator_eval (z : ℂ) : (∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).eval z = ∑ j : ZMod N, χ j * z ^ j.val := by
  simp [eval_finsetSum, eval_monomial]

lemma numerator_deriv_eval : (∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).derivative.eval 1 = ∑ j : ZMod N, (j.val : ℂ) * χ j := by
  simp [map_sum, eval_finsetSum, derivative_monomial, eval_monomial, mul_comm]

lemma character_power_series (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => χ (n : ZMod N) * z ^ n) ((∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).eval z / (1 - z ^ N)) := by
  have hS : Summable fun n : ℕ => χ (n : ZMod N) * z ^ n := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) hz).of_norm_bounded (fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hpow : ‖z ^ N‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (NeZero.ne N)
  rw [hS.hasSum_iff, Nat.sumByResidueClasses hS N, numerator_eval, sum_div]
  apply sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, pow_add, pow_mul, ← mul_assoc, tsum_mul_left, tsum_geometric_of_norm_lt_one hpow, div_eq_mul_inv]

lemma character_mellin {F : ℝ → ℂ} (hzero : χ 0 = 0)
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun n : ℕ => χ (n : ZMod N) * (Real.exp (-(n : ℝ) * t) : ℂ)) (F t))
    (s : ℂ) (hs : 1 < s.re) : mellin F s = Gamma s * χ.LFunction s := by
  have hnorm : Summable fun n : ℕ => ‖χ (n : ZMod N)‖ / (n : ℝ) ^ s.re := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    gcongr
    exact χ.norm_le_one _
  have h := hasSum_mellin (p := fun n : ℕ => (n : ℝ)) (a := fun n : ℕ => χ (n : ZMod N))
    (fun n => by cases n with | zero => exact Or.inl (by simpa using hzero) | succ n => exact Or.inr (by positivity)) (zero_lt_one.trans hs) hF hnorm
  rw [← h.tsum_eq, DirichletCharacter.LFunction_eq_LSeries _ hs, LSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs)]
  push_cast
  ring

end DecimalOddCharacter
end
open Complex Set Filter MeasureTheory Asymptotics Finset Polynomial
open scoped Topology Polynomial

namespace DecimalOddCharacter

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The first generalized Bernoulli number of a primitive odd character is nonzero. -/
theorem primitive_odd_weighted_sum_ne_zero (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∑ j : ZMod N, (j.val : ℂ) * χ j ≠ 0 := by
  intro h
  have hχ0 : χ 0 = 0 := ho.to_fun.map_zero
  have h0 : (∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).eval 0 = 0 := by
    rw [numerator_eval]
    apply sum_eq_zero
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hχ0]
    · simp [(ZMod.val_ne_zero j).mpr hj]
  have h1 : (∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).eval 1 = 0 := by simpa [numerator_eval] using χ.sum_eq_zero_of_ne_one (odd_ne_one ho)
  obtain ⟨Q, hP, hQ⟩ := quadratic_kernel h0 h1 ((numerator_deriv_eval χ).trans h)
  let D : ℂ[X] := ∑ i ∈ range N, X ^ i
  have hD (x : ℝ) (hx : 0 ≤ x) (_ : x ≤ 1) : D.eval (x : ℂ) ≠ 0 := by
    rw [show D.eval (x : ℂ) = _ from eval_geom_sum]
    have ht : 0 < ∑ i ∈ range N, x ^ i := sum_pos' (fun i _ => pow_nonneg hx i)
      ⟨0, mem_range.mpr (NeZero.pos N), by simp⟩
    exact_mod_cast ht.ne'
  obtain ⟨hloc, hinf, hzero⟩ := rationalKernel_bounds hQ hD
  apply odd_LFunction_zero_ne_zero hp ho
  apply normalized_mellin_zero (DirichletCharacter.differentiable_LFunction (odd_ne_one ho)) hloc (a := 1) zero_lt_one (by simpa using hinf) hzero
  apply character_mellin χ hχ0
  intro t ht
  let z : ℂ := Real.exp (-t)
  have hz : ‖z‖ < 1 := by rw [show ‖z‖ = Real.exp (-t) by rw [show z = (Real.exp (-t) : ℂ) from rfl, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], Real.exp_lt_one_iff]; exact neg_lt_zero.mpr ht
  have E : 1 - z ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e, norm_one] at hz; exact hz.false)
  have hgeom : 1 - z ^ N = (1 - z) * D.eval z := by simp [D, mul_neg_geom_sum]
  have hv : (∑ j : ZMod N, Polynomial.monomial j.val (χ j) : ℂ[X]).eval z / (1 - z ^ N) = (fun t : ℝ => (Real.exp (-t) : ℂ) * (Q.eval (Real.exp (-t) : ℂ) / D.eval (Real.exp (-t) : ℂ))) t := by
    rw [hP, hgeom]
    change ((1 - X) * X * Q).eval z / ((1-z)* D.eval z) = z * (Q.eval z / D.eval z)
    simp only [eval_mul, eval_sub, eval_one, eval_X]
    rw [mul_assoc, mul_div_mul_left _ _ E, mul_div_assoc]
  dsimp only at hv
  rw [← hv]
  apply (character_power_series χ z hz).congr_fun
  intro n
  congr 1
  rw [show -(n : ℝ) * t = n * (-t) by ring, Real.exp_nat_mul]
  simp [z]

end DecimalOddCharacter

end
section

namespace DecimalOddCharacter
open DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R]

lemma conductor_dvd_mul_of_coprime {n : ℕ} (A B : DirichletCharacter R n)
    (hc : A.conductor.Coprime B.conductor) : A.conductor ∣ (A * B).conductor := by
  apply hc.dvd_of_dvd_mul_right
  have h := conductor_mul_dvd_lcm_conductor (A * B) B⁻¹
  rw [mul_inv_cancel_right, conductor_inv] at h
  exact h.trans (Nat.lcm_dvd_mul _ _)

lemma coprime_primitive_mul {n m : ℕ} [NeZero n] [NeZero m]
    {χ : DirichletCharacter R n} {ψ : DirichletCharacter R m}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hc : n.Coprime m) :
    (DirichletCharacter.mul χ ψ).IsPrimitive := by
  let : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  let A := changeLevel (Nat.dvd_lcm_left n m) χ
  let B := changeLevel (Nat.dvd_lcm_right n m) ψ
  have ha : A.conductor = n := (conductor_changeLevel _ _).trans hχ
  have hb : B.conductor = m := (conductor_changeLevel _ _).trans hψ
  have hAB : A.conductor.Coprime B.conductor := by rwa [ha, hb]
  change (A * B).conductor = n.lcm m
  apply Nat.dvd_antisymm (conductor_dvd_level _)
  apply Nat.lcm_dvd
  · simpa only [← ha] using conductor_dvd_mul_of_coprime A B hAB
  · simpa only [← hb, mul_comm B A] using conductor_dvd_mul_of_coprime B A hAB.symm

end DecimalOddCharacter

end
section

namespace DecimalOddCharacter
open Complex DirichletCharacter

/-- A primitive odd character modulo five, with zero sum on every translate. -/
lemma exists_odd_character_five : ∃ ψ : DirichletCharacter ℂ 5, ψ.IsPrimitive ∧ ψ.Odd ∧
    ∀ a : ZMod 5, ∑ j : Fin 5, ψ (a + (j.val : ZMod 5)) = 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let values (x : ZMod 5) : GaussianInt :=
    match x.val with
    | 0 => 0
    | 1 => 1
    | 2 => ⟨0, 1⟩
    | 3 => ⟨0, -1⟩
    | _ => -1
  let ψ : DirichletCharacter ℂ 5 :=
    { toFun := fun x => GaussianInt.toComplex (values x)
      map_one' := GaussianInt.toComplex.map_one
      map_mul' := fun x y => by
        have hm : ∀ a b : ZMod 5, values (a * b) = values a * values b := by decide
        rw [hm, map_mul]
      map_nonunit' := fun x hx => by
        have hx' : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
        rw [hx']
        exact GaussianInt.toComplex.map_zero }
  have hodd : ψ.Odd := by
    change GaussianInt.toComplex (-1) = -1
    simp
  have hprim : ψ.IsPrimitive := by
    apply ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ ψ.conductor_dvd_level).resolve_left
    intro h
    have ht : ψ = 1 := eq_one_iff_conductor_eq_one.mpr h
    apply hodd.not_even
    rw [ht]
    exact MulChar.one_apply isUnit_one.neg
  refine ⟨ψ, hprim, hodd, fun a => ?_⟩
  have ht : ∀ b : ZMod 5, ∑ j : Fin 5, values (b + (j.val : ZMod 5)) = 0 := by decide
  change ∑ j : Fin 5, GaussianInt.toComplex (values (a + (j.val : ZMod 5))) = 0
  rw [← map_sum, ht, map_zero]

lemma changeLevel_neg_one {n m : ℕ} (χ : DirichletCharacter ℂ n) (h : n ∣ m) :
    changeLevel h χ (-1) = χ (-1) := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := (-1 : ℤ)) ⟨-1, 0, by simp⟩

lemma mul_even_odd {n : ℕ} {χ : DirichletCharacter ℂ n} {ψ : DirichletCharacter ℂ 5}
    (hχ : χ.Even) (hψ : ψ.Odd) : (DirichletCharacter.mul χ ψ).Odd := by
  rw [DirichletCharacter.Odd, DirichletCharacter.mul, MulChar.mul_apply, changeLevel_neg_one, changeLevel_neg_one, hχ, hψ, one_mul]

end DecimalOddCharacter

end
namespace DecimalOddCharacter
open DirichletCharacter

/-- Evaluation of the product at every integer, including nonunits of the product level. -/
lemma mul_apply_int_of_coprime {n m : ℕ} (hc : n.Coprime m)
    (χ : DirichletCharacter ℂ n) (ψ : DirichletCharacter ℂ m) (z : ℤ) :
    (DirichletCharacter.mul χ ψ) (z : ZMod (n.lcm m)) = χ (z : ZMod n) * ψ (z : ZMod m) := by
  by_cases hz : IsCoprime z (n.lcm m : ℕ)
  · rw [DirichletCharacter.mul, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ hz,
      changeLevel_eq_cast_of_dvd' _ _ hz]
  · rw [(DirichletCharacter.apply_eq_zero_iff _ z).2 hz]
    rw [hc.lcm_eq_mul, Nat.cast_mul, IsCoprime.mul_right_iff] at hz
    by_cases hn : IsCoprime z (n : ℤ)
    · have hm : ¬ IsCoprime z (m : ℤ) := fun h => hz ⟨hn,h⟩
      rw [(DirichletCharacter.apply_eq_zero_iff _ z).2 hm, mul_zero]
    · rw [(DirichletCharacter.apply_eq_zero_iff _ z).2 hn, zero_mul]

lemma sum_fin_val_eq_zmod_val {n : ℕ} [NeZero n] (f : ℕ → ℂ) :
    ∑ a : Fin n, f a.val = ∑ a : ZMod n, f a.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

/-- The five-twist character obstruction in the integer indexing of the decimal problem. -/
theorem odd_twist_weighted_fin_ne_zero {p : ℕ} [NeZero p] (hc : p.Coprime 5)
    {χ : DirichletCharacter ℂ p} (he : χ.Even) (hp : χ.IsPrimitive)
    {ψ : DirichletCharacter ℂ 5} (ho : ψ.Odd) (hprim : ψ.IsPrimitive) :
    ∑ z : Fin (5 * p), (z.val : ℂ) * χ (z.val : ZMod p) * ψ (z.val : ZMod 5) ≠ 0 := by
  let : NeZero (p.lcm 5) := ⟨Nat.lcm_ne_zero (NeZero.ne p) (by decide)⟩
  have H := primitive_odd_weighted_sum_ne_zero (coprime_primitive_mul hp hprim hc)
    (mul_even_odd he ho)
  let f (a : ℕ) := (a : ℂ) * χ (a : ZMod p) * ψ (a : ZMod 5)
  have hterm (a : ZMod (p.lcm 5)) : (a.val : ℂ) * DirichletCharacter.mul χ ψ a = f a.val := by
    have hh := mul_apply_int_of_coprime hc χ ψ (a.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hh
    rw [hh]
    exact (mul_assoc ..).symm
  simp only [hterm] at H
  rw [← sum_fin_val_eq_zmod_val f] at H
  exact (congrArg (fun n : ℕ => ∑ z : Fin n, f z.val)
    (hc.lcm_eq_mul.trans (Nat.mul_comm p 5)).symm).trans_ne H

end DecimalOddCharacter



namespace RepeatingDecimalBalance

open OMA.S_oeis_a073761

/-- The digits in the statement can be computed by a remainder orbit. -/
theorem digit_from_remainder (p n : ℕ) (hp : 0 < p) :
    10 ^ (n + 1) / p % 10 = (10 * (10 ^ n % p)) / p := by
  have hdecomp : 10 ^ (n + 1) = 10 * (10 ^ n % p) + p * (10 * (10 ^ n / p)) := by
    rw [pow_succ]
    nth_rw 1 [← Nat.mod_add_div (10 ^ n) p]
    ring
  have hbound : 10 * (10 ^ n % p) / p < 10 := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
  rw [hdecomp, Nat.add_mul_div_left _ _ hp]
  simp [Nat.mod_eq_of_lt hbound]

/-- More than a tenth of a period cannot consist of an initial string of zeros. -/
theorem upper_bound_from_leading_zeros {p a : ℕ}
    (hdvd : 10 ∣ per p) (ha : a ≤ per p) (hpower : 10 ^ a < p) (hequi : Equi p) :
    a ≤ per p / 10 := by
  have hsub : Finset.Icc 1 a ⊆
      (Finset.Icc 1 (per p)).filter (fun k => 10 ^ k / p % 10 = 0) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.trans ha⟩, ?_⟩
    have hlt : 10 ^ k < p := (Nat.pow_le_pow_right (by decide) hk'.2).trans_lt hpower
    simp [Nat.div_eq_of_lt hlt]
  have hcount := Finset.card_le_card hsub
  have heq := hequi 0 (by decide)
  rw [Nat.card_Icc] at hcount
  omega

/-- Representatives equidistribute modulo ten exactly when the decimal digits do,
once the prime denominator is one modulo ten. The remainder at a digit position
is taken after that digit. -/
theorem digit_zero_iff_remainder_zero (p k : ℕ) (hp : p % 10 = 1) :
    10 ^ (k + 1) / p % 10 = 0 ↔ (10 ^ (k + 1) % p) % 10 = 0 := by
  let d := 10 ^ (k + 1) / p
  let r := 10 ^ (k + 1) % p
  have hsplit : (r + p * d) % 10 = 0 := by
    dsimp only [r, d]
    rw [Nat.mod_add_div, pow_succ]
    simp
  rw [Nat.add_mod, Nat.mul_mod, hp, one_mul] at hsplit
  change d % 10 = 0 ↔ r % 10 = 0
  have hd := Nat.mod_lt d (by decide : 0 < 10)
  have hr := Nat.mod_lt r (by decide : 0 < 10)
  have hd' : d % 10 % 10 = d % 10 := Nat.mod_mod ..
  rw [hd'] at hsplit
  omega

/-- A uniformly distributed decimal period has uniformly distributed
after-digit remainder representatives modulo five. -/
theorem remainder_buckets_mod_five {p j : ℕ} (hp : p % 5 = 1)
    (hj : j < 5) (hequi : Equi p) :
    ((Finset.Icc 1 (per p)).filter
      (fun k => (10 ^ k % p) % 5 = j)).card = 2 * (per p / 10) := by
  let digit (k : ℕ) := 10 ^ k / p % 10
  let target := (5 - j) % 5
  have htarget : target < 5 := Nat.mod_lt _ (by decide)
  have hmatch (k : ℕ) (hk : 1 ≤ k) :
      (10 ^ k % p) % 5 = j ↔ digit k = target ∨ digit k = target + 5 := by
    have hzero : 10 ^ k % 5 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [pow_succ, Nat.mul_mod]
      simp
    have hsplit := congrArg (· % 5) (Nat.mod_add_div (10 ^ k) p)
    rw [hzero, Nat.add_mod, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hsplit
    have hmod : digit k % 5 = (10 ^ k / p) % 5 :=
      Nat.mod_mul_right_mod _ 5 2
    rw [← hmod] at hsplit
    have hsmall : digit k < 10 := Nat.mod_lt _ (by decide)
    dsimp [target] at *
    omega
  let low := (Finset.Icc 1 (per p)).filter (fun k => digit k = target)
  let high := (Finset.Icc 1 (per p)).filter (fun k => digit k = target + 5)
  have hset : (Finset.Icc 1 (per p)).filter (fun k => (10 ^ k % p) % 5 = j) = low ∪ high := by
    ext k
    simp only [low, high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hkr⟩
      rcases (hmatch k (Finset.mem_Icc.mp hk).1).mp hkr with h | h
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, h⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
      · exact ⟨hk, (hmatch k (Finset.mem_Icc.mp hk).1).mpr (Or.inl h)⟩
      · exact ⟨hk, (hmatch k (Finset.mem_Icc.mp hk).1).mpr (Or.inr h)⟩
  have hdisj : Disjoint low high := by
    rw [Finset.disjoint_left]
    intro k hl hh
    have hl' := (Finset.mem_filter.mp hl).2
    have hh' := (Finset.mem_filter.mp hh).2
    omega
  have hlow : 10 * low.card = per p := hequi target (by omega)
  have hhigh : 10 * high.card = per p := hequi (target + 5) (by omega)
  rw [hset, Finset.card_union_of_disjoint hdisj]
  omega

private theorem half_period_neg_one {p h : ℕ} (hp : p.Prime)
    (hperiod : per p = 2 * h) (hh : 0 < h) :
    (10 : ZMod p) ^ h = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsquare : ((10 : ZMod p) ^ h) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm h, ← hperiod, per, pow_orderOf_eq_one]
  have hnot : (10 : ZMod p) ^ h ≠ 1 := by
    intro h1
    have hdiv := (orderOf_dvd_iff_pow_eq_one).mpr h1
    change per p ∣ h at hdiv
    have hle := Nat.le_of_dvd hh hdiv
    omega
  have hfact : ((10 : ZMod p) ^ h - 1) * ((10 : ZMod p) ^ h + 1) = 0 := by
    linear_combination hsquare
  have hzero := (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hnot)
  linear_combination hzero

private theorem not_prime_pow_ten_add_one (d : ℕ) (hd : 0 < d) :
    ¬ (10 ^ (5 * d) + 1).Prime := by
  let a : ℕ := 10 ^ d
  have ha : 1 < a := by
    dsimp only [a]
    exact one_lt_pow₀ (by decide) (by omega)
  have heq : 10 ^ (5 * d) = a ^ 5 := by rw [Nat.mul_comm, pow_mul]
  rw [heq]
  let quotient := (a - 1) * a * (a ^ 2 + 1) + 1
  have hb : 1 < quotient := by
    dsimp [quotient]
    have hfactor : 0 < a - 1 := by omega
    have : 0 < (a - 1) * a * (a ^ 2 + 1) := by positivity
    omega
  have hprod : (a + 1) * quotient = a ^ 5 + 1 := by
    dsimp [quotient]
    zify [show 1 ≤ a by omega]
    ring
  intro hprime
  have hdiv : a + 1 ∣ a ^ 5 + 1 := ⟨_, hprod.symm⟩
  have hcontra := hprime.eq_one_or_self_of_dvd (a + 1) hdiv
  rcases hcontra with h | h
  · omega
  · have hbig := Nat.mul_lt_mul_of_pos_left hb (show 0 < a + 1 by omega)
    simp only [mul_one] at hbig
    omega

/-- A prime congruent to one modulo `10^s` has another run of at least `s`
zero digits before its midpoint, disjoint from the leading run. -/
theorem upper_bound_from_two_zero_runs {p a s : ℕ} (hp : p.Prime)
    (hpos : 0 < per p) (hdvd : 10 ∣ per p) (hleading : 10 ^ a < p)
    (hcongr : 10 ^ s ∣ p - 1) (hequi : Equi p) :
    a + s ≤ per p / 10 := by
  obtain ⟨b, hb⟩ := hdvd
  let h := 5 * b
  have hperiod : per p = 2 * h := by dsimp [h]; omega
  have hh : 0 < h := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hhalf := half_period_neg_one hp hperiod hh
  have hten_ne : (10 : ZMod p) ≠ 0 := by
    intro hzero
    simp [hzero, zero_pow hh.ne'] at hhalf
  have hrem : 10 ^ h % p = p - 1 := by
    have hval := congrArg ZMod.val (hhalf.trans hcast.symm)
    rw [show (10 : ZMod p) ^ h = ((10 ^ h : ℕ) : ZMod p) by norm_cast,
      ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : p - 1 < p)] at hval
    exact hval
  have hnot : 10 ^ h ≠ p - 1 := by
    intro heq
    have hbe : 0 < b := by dsimp [h] at hh; omega
    exact not_prime_pow_ten_add_one b hbe (by
      change (10 ^ h + 1).Prime
      rwa [heq, Nat.sub_add_cancel hp1])
  have hpow : p - 1 < 10 ^ h := by
    apply lt_of_le_of_ne _ hnot.symm
    rw [← hrem]
    exact Nat.mod_le ..
  have hslt : s < h := by
    by_contra! hs
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hcongr))
      (hpow.trans_le (Nat.pow_le_pow_right (by decide) hs))
  have halt : a < h := by
    by_contra! ha
    exact hpow.not_ge ((Nat.pow_le_pow_right (by decide) ha).trans (by omega))
  have hquotient {j : ℕ} (hjh : j ≤ h) (hd : 10 ^ j ∣ p - 1) :
      10 ^ (h - j) % p = (p - 1) / 10 ^ j := by
    let r := (p - 1) / 10 ^ j
    have hrprod : 10 ^ j * r = p - 1 := Nat.mul_div_cancel' hd
    have hrlt : r < p := (Nat.div_le_self ..).trans_lt (by omega)
    have heq : ((10 ^ (h - j) : ℕ) : ZMod p) = (r : ZMod p) := by
      apply mul_left_cancel₀ (pow_ne_zero j hten_ne)
      calc
        _ = (10 : ZMod p) ^ h := by
          push_cast
          rw [← pow_add, Nat.add_sub_of_le hjh]
        _ = ((p - 1 : ℕ) : ZMod p) := hhalf.trans hcast.symm
        _ = _ := by rw [← hrprod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp heq).trans (Nat.mod_eq_of_lt hrlt)
  let leading := Finset.Icc 1 a
  let tail := Finset.Icc (h - s + 1) h
  have hdigit (k : ℕ) (hk : k ∈ tail) : 10 ^ k / p % 10 = 0 := by
    have hkr := Finset.mem_Icc.mp hk
    change h - s + 1 ≤ k ∧ k ≤ h at hkr
    let j := h + 1 - k
    have hj : 1 ≤ j ∧ j ≤ s ∧ k = h - j + 1 := by
      dsimp [j]
      omega
    have hd : 10 ^ j ∣ p - 1 := (pow_dvd_pow 10 hj.2.1).trans hcongr
    let r := (p - 1) / 10 ^ j
    have hrprod : 10 ^ j * r = p - 1 := Nat.mul_div_cancel' hd
    have hrr : 10 ^ (h - j) % p = r := hquotient (by omega) hd
    have hten : 10 ≤ 10 ^ j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 10) hj.1
    have hsmall : 10 * r < p :=
      (Nat.mul_le_mul_right r hten).trans_lt (hrprod ▸ (by omega : p - 1 < p))
    rw [hj.2.2, digit_from_remainder _ _ hp.pos, hrr, Nat.div_eq_of_lt hsmall]
  have hdisj : Disjoint leading tail := by
    rw [Finset.disjoint_left]
    intro k hkl hkt
    have hkl' := Finset.mem_Icc.mp hkl
    have hkt' := Finset.mem_Icc.mp hkt
    change h - s + 1 ≤ k ∧ k ≤ h at hkt'
    let j := h + 1 - k
    have hj : j ≤ s ∧ h - j = k - 1 ∧ k - 1 + j = h := by
      dsimp [j]
      omega
    have hd : 10 ^ j ∣ p - 1 := (pow_dvd_pow 10 hj.1).trans hcongr
    have hab : 10 ^ (k - 1) < p :=
      (Nat.pow_le_pow_right (by decide) (by omega : k - 1 ≤ a)).trans_lt hleading
    have hr := hquotient (by omega : j ≤ h) hd
    rw [hj.2.1, Nat.mod_eq_of_lt hab] at hr
    apply hnot
    rw [← hj.2.2, pow_add, Nat.mul_comm, hr, Nat.mul_div_cancel' hd]
  have hsub : leading ∪ tail ⊆
      (Finset.Icc 1 (per p)).filter (fun k => 10 ^ k / p % 10 = 0) := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨hk1, hka⟩ := Finset.mem_Icc.mp hk
      have hpw : 10 ^ k < p := (Nat.pow_le_pow_right (by decide) hka).trans_lt hleading
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩,
        by simp [Nat.div_eq_of_lt hpw]⟩
    · obtain ⟨hkl, hkh⟩ := Finset.mem_Icc.mp hk
      change h - s + 1 ≤ k at hkl
      change k ≤ h at hkh
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdigit k hk⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcount
  dsimp [leading, tail] at hcount
  simp only [Nat.card_Icc] at hcount
  have heq := hequi 0 (by decide)
  omega

end RepeatingDecimalBalance


namespace RepeatingDecimalBalance

/-- The positive powers through one full period exhaust the roots of unity
of order dividing the period. -/
theorem powers_exhaust_roots {F : Type*} [Field F] [DecidableEq F]
    (x : F) (hx : x ≠ 0) (hL : 0 < orderOf x) :
    (Finset.univ.image fun i : Fin (orderOf x) => x ^ (i.val + 1)) =
      Polynomial.nthRootsFinset (orderOf x) 1 := by
  have hinj : Function.Injective (fun i : Fin (orderOf x) => x ^ (i.val + 1)) := by
    intro i j hij
    simp only [pow_succ] at hij
    apply Fin.ext
    exact pow_injOn_Iio_orderOf i.isLt j.isLt (mul_right_cancel₀ hx hij)
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Polynomial.mem_nthRootsFinset hL, pow_right_comm, pow_orderOf_eq_one, one_pow]
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      Polynomial.nthRootsFinset_def]
    exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots ..)

/-- If the decimal order is half the size of the unit group, its remainder orbit
consists of exactly the quadratic residues. -/
theorem quadratic_char_eq_one_iff_in_orbit {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hL : 0 < orderOf (10 : ZMod p))
    (hindex : 2 * orderOf (10 : ZMod p) = p - 1) (y : ZMod p) :
    quadraticChar (ZMod p) y = 1 ↔
      y ∈ (Finset.univ.image fun i : Fin (orderOf (10 : ZMod p)) =>
        (10 : ZMod p) ^ (i.val + 1)) := by
  classical
  have hten : (10 : ZMod p) ≠ 0 := by
    intro h
    have hpow : (10 : ZMod p) ^ orderOf (10 : ZMod p) = 0 :=
      (congrArg (fun y : ZMod p => y ^ orderOf (10 : ZMod p)) h).trans (zero_pow hL.ne')
    exact zero_ne_one (hpow.symm.trans (pow_orderOf_eq_one _))
  rw [powers_exhaust_roots _ hten hL, Polynomial.mem_nthRootsFinset hL]
  have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp
  have hcard : Fintype.card (ZMod p) / 2 = orderOf (10 : ZMod p) := by
    rw [ZMod.card]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    omega
  by_cases hy : y = 0
  · simp [hy, zero_pow hL.ne']
  have he := quadraticChar_eq_pow_of_char_ne_two hchar hy
  rw [hcard] at he
  constructor
  · intro h
    simpa [h] using he.symm
  · intro h
    exact he.trans (if_pos h)

end RepeatingDecimalBalance



namespace RepeatingDecimalBalance

open scoped BigOperators

/-- A function with zero sum in each of the five residue classes has zero
first moment after twisting by any mean-zero function modulo five. -/
theorem weighted_twist_zero (p : ℕ) (hp : (p : ZMod 5) = 1)
    (χ : ZMod p → ℂ) (ψ : ZMod 5 → ℂ)
    (hχ : ∀ j : ZMod 5, ∑ x ∈ Finset.univ.filter (fun x : Fin p => (x.val : ZMod 5) = j),
      χ (x.val : ZMod p) = 0)
    (hψ : ∀ a : ZMod 5, ∑ j : Fin 5, ψ (a + (j.val : ZMod 5)) = 0) :
    ∑ z : Fin (5 * p), (z.val : ℂ) * χ (z.val : ZMod p) * ψ (z.val : ZMod 5) = 0 := by
  classical
  let D (a : ZMod 5) := ∑ j : Fin 5, (j.val : ℂ) * ψ (a + (j.val : ZMod 5))
  have hreindex := Equiv.sum_comp (finProdFinEquiv (m := 5) (n := p))
    (fun z : Fin (5 * p) => (z.val : ℂ) * χ (z.val : ZMod p) * ψ (z.val : ZMod 5))
  rw [← hreindex, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm (x : Fin p) (j : Fin 5) :
      (((x.val + p * j.val : ℕ) : ℂ) * χ ((x.val + p * j.val : ℕ) : ZMod p) *
        ψ ((x.val + p * j.val : ℕ) : ZMod 5)) =
      (x.val : ℂ) * χ (x.val : ZMod p) * ψ ((x.val : ZMod 5) + j.val) +
        (p : ℂ) * χ (x.val : ZMod p) * ((j.val : ℂ) * ψ ((x.val : ZMod 5) + j.val)) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, hp, one_mul]
    ring
  calc
    _ = ∑ x : Fin p, (p : ℂ) * χ (x.val : ZMod p) * D (x.val : ZMod 5) := by
      apply Finset.sum_congr rfl
      intro x _
      change (∑ j : Fin 5, ((x.val + p * j.val : ℕ) : ℂ) *
        χ ((x.val + p * j.val : ℕ) : ZMod p) * ψ ((x.val + p * j.val : ℕ) : ZMod 5)) = _
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hψ, mul_zero, zero_add, D]
    _ = ∑ j : ZMod 5, ∑ x ∈ Finset.univ.filter (fun x : Fin p => (x.val : ZMod 5) = j),
        (p : ℂ) * χ (x.val : ZMod p) * D (x.val : ZMod 5) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      simp
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      calc
        _ = ∑ x ∈ Finset.univ.filter (fun x : Fin p => (x.val : ZMod 5) = j),
            ((p : ℂ) * D j) * χ (x.val : ZMod p) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
          ring
        _ = 0 := by rw [← Finset.mul_sum, hχ j, mul_zero]

end RepeatingDecimalBalance


namespace RepeatingDecimalBalance

open OMA.S_oeis_a073761

private theorem period_cast (p k : ℕ) :
    ((10 ^ k % p : ℕ) : ZMod p) = (10 : ZMod p) ^ k := by
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

/-- At index two, uniform digits imply that the quadratic character sums
to zero in every residue class modulo five. -/
theorem quadratic_residue_buckets {p : ℕ} [Fact p.Prime]
    (hp5 : p % 5 = 1) (hpos : 0 < per p) (hindex : 2 * per p = p - 1)
    (hequi : Equi p) (j : ZMod 5) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin p => (x.val : ZMod 5) = j),
      (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ) = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hten : (10 : ZMod p) ≠ 0 := by
    intro hzero
    have hz : (10 : ZMod p) ^ per p = 0 :=
      (congrArg (fun y : ZMod p => y ^ per p) hzero).trans (zero_pow hpos.ne')
    exact zero_ne_one (hz.symm.trans (pow_orderOf_eq_one _))
  let all := Finset.univ.filter (fun x : Fin p => (x.val : ZMod 5) = j)
  let nonzero := all.filter (fun x => x.val ≠ 0)
  let positive := all.filter (fun x => quadraticChar (ZMod p) (x.val : ZMod p) = 1)
  let positions := (Finset.Icc 1 (per p)).filter (fun k => (10 ^ k % p) % 5 = j.val)
  let rem (k : ℕ) : Fin p := ⟨10 ^ k % p, Nat.mod_lt _ hp.pos⟩
  have hcast5 (x : ℕ) : (x : ZMod 5) = j ↔ x % 5 = j.val := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h
    · intro h
      apply ZMod.val_injective 5
      simpa only [ZMod.val_natCast] using h
  have hpositive : positive.card = 2 * (per p / 10) := by
    rw [← remainder_buckets_mod_five hp5 (ZMod.val_lt j) hequi]
    symm
    apply Finset.card_bij (fun k _ => rem k)
    · intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hkr := Finset.mem_Icc.mp hk'.1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcast5 _).2 hk'.2⟩, ?_⟩
      change quadraticChar (ZMod p) ((10 ^ k % p : ℕ) : ZMod p) = 1
      rw [period_cast, quadratic_char_eq_one_iff_in_orbit hp2 hpos hindex]
      refine Finset.mem_image.mpr ⟨⟨k - 1, show k - 1 < per p by omega⟩, Finset.mem_univ _, ?_⟩
      congr 1
      exact Nat.sub_add_cancel hkr.1
    · intro k hk l hl h
      have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hl' := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
      have hval : 10 ^ k % p = 10 ^ l % p := congrArg Fin.val h
      have hz := congrArg (fun x : ℕ => (x : ZMod p)) hval
      simp only [period_cast] at hz
      have hs : (10 : ZMod p) ^ (k - 1) = (10 : ZMod p) ^ (l - 1) := by
        apply mul_right_cancel₀ hten
        simpa only [← pow_succ, Nat.sub_add_cancel hk'.1, Nat.sub_add_cancel hl'.1] using hz
      have he := pow_injOn_Iio_orderOf (show k - 1 < per p by omega)
        (show l - 1 < per p by omega) hs
      omega
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hresidue := (Finset.mem_filter.mp hx'.1).2
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
        ((quadratic_char_eq_one_iff_in_orbit hp2 hpos hindex _).mp hx'.2)
      have hrem : 10 ^ (i.val + 1) % p = x.val := by
        have hv := congrArg ZMod.val hi
        rw [← period_cast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos),
          ZMod.val_natCast_of_lt x.isLt] at hv
        exact hv
      refine ⟨i.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩,
        Fin.ext hrem⟩
      · exact i.isLt
      · simpa only [hrem] using (hcast5 _).mp hresidue
  have hall : all.card = p / 5 + (if j.val = 0 then 1 else 0) := by
    have hc : all.card = p.count (fun k => k ≡ j.val [MOD 5]) := by
      rw [Nat.count_eq_card_filter_range]
      symm
      apply Finset.card_bij (fun k hk => (⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩ : Fin p))
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcast5 _).2
          (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt j)] using (Finset.mem_filter.mp hk).2)⟩
      · intro k _ l _ h
        exact congrArg Fin.val h
      · intro x hx
        refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, ?_⟩, Fin.ext rfl⟩
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt j)] using
          (hcast5 _).mp (Finset.mem_filter.mp hx).2
    rw [hc, Nat.count_modEq_card p (by decide : 0 < 5) j.val, hp5,
      Nat.mod_eq_of_lt (ZMod.val_lt j)]
    simp only [show j.val < 1 ↔ j.val = 0 by omega]
  let z : Fin p := ⟨0, hp.pos⟩
  have hz : z ∈ all ↔ j.val = 0 := by
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have h := hcast5 0
    change (0 : ZMod 5) = j ↔ 0 = j.val at h
    exact h.trans eq_comm
  have hnz : nonzero = all.erase z := by
    ext x
    have hx : x ≠ z ↔ x.val ≠ 0 :=
      ⟨fun h h0 => h (Fin.ext h0), fun h h0 => h (congrArg Fin.val h0)⟩
    rw [Finset.mem_filter, Finset.mem_erase, hx, and_comm]
  have hcount : nonzero.card = p / 5 := by
    rw [hnz]
    by_cases hj : j.val = 0
    · rw [Finset.card_erase_of_mem (hz.mpr hj), hall, if_pos hj]
      omega
    · rw [Finset.erase_eq_of_notMem (mt hz.mp hj), hall, if_neg hj, add_zero]
  have hqp : positive ⊆ nonzero := by
    intro x hx
    obtain ⟨hxa, hxq⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hxa, ?_⟩
    intro hx0
    simp [hx0] at hxq
  have hcount_neg : (nonzero \ positive).card = 2 * (per p / 10) := by
    have hs := Finset.card_sdiff_add_card_eq_card hqp
    have hlda := hequi 0 (by decide)
    rw [hpositive, hcount] at hs
    omega
  have hsum_nonzero :
      (∑ x ∈ nonzero, (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ)) =
      (∑ x ∈ all, (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ)) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have h0 : x.val = 0 := by
      by_contra h
      exact hx (Finset.mem_filter.mpr ⟨‹x ∈ all›, h⟩)
    simp [h0]
  change (∑ x ∈ all, (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ)) = 0
  rw [← hsum_nonzero, ← Finset.sum_sdiff hqp]
  have hpos_sum :
      (∑ x ∈ positive, (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ)) =
      (positive.card : ℂ) := by
    rw [← nsmul_one, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    simp [(Finset.mem_filter.mp hx).2]
  have hneg_sum :
      (∑ x ∈ nonzero \ positive, (quadraticChar (ZMod p) (x.val : ZMod p) : ℂ)) =
      -((nonzero \ positive).card : ℂ) := by
    calc
      _ = ∑ _ ∈ nonzero \ positive, (-1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨hxn, hxnp⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxa, hx0⟩ := Finset.mem_filter.mp hxn
        have hxne : (x.val : ZMod p) ≠ 0 := by
          intro h
          exact hx0 (by simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_zero] using congrArg ZMod.val h)
        have hq := (quadraticChar_eq_neg_one_iff_not_one hxne).mpr
          (fun h => hxnp (Finset.mem_filter.mpr ⟨hxa, h⟩))
        simp [hq]
      _ = _ := by simp
  rw [hpos_sum, hneg_sum, hpositive, hcount_neg, neg_add_cancel]

end RepeatingDecimalBalance


namespace RepeatingDecimalBalance

open OMA.S_oeis_a073761
open DecimalOddCharacter

/-- A prime with decimal period divisible by ten and of index two
cannot have equal digit frequencies. -/
theorem exclude_index_two {p : ℕ} (hp : p.Prime) (hc : p.Coprime 10)
    (hdiv : 10 ∣ per p) (hindex : 2 * per p = p - 1) :
    ¬ Equi p := by
  intro hequi
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < per p := by
    have := hp.one_lt
    omega
  obtain ⟨k, hk⟩ := hdiv
  have hp5 : p % 5 = 1 := by omega
  have hcast5 : (p : ZMod 5) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 5).mpr (by simpa using hp5)
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp2
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one' hchar
    intro h
    have hfun := DFunLike.congr_fun h (x : ZMod p)
    rw [MulChar.one_apply_coe] at hfun
    norm_num [χ, hx] at hfun
  have hprim : χ.IsPrimitive :=
    ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left
      (fun h => hne (χ.eq_one_iff_conductor_eq_one.mpr h))
  have heven : χ.Even := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hval := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq
    change ((quadraticChar (ZMod p) (-1) : ℤ) : ℂ) = 1
    simp [hval]
  obtain ⟨ψ, hψprim, hψodd, hψsum⟩ := exists_odd_character_five
  apply odd_twist_weighted_fin_ne_zero (hc.coprime_dvd_right (by decide : 5 ∣ 10))
    heven hprim hψodd hψprim
  apply weighted_twist_zero p hcast5
  · intro j
    simpa [χ] using quadratic_residue_buckets hp5 hpos hindex hequi j
  · exact hψsum

end RepeatingDecimalBalance

namespace OMA.R_oeis_a073761_R1_H2_R2

open OMA.S_oeis_a073761 RepeatingDecimalBalance

/-- The remaining index-three case, subject to the necessary count of zeros. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 10 → 10 ∣ per p →
    3 * per p = p - 1 →
    (∀ a s : ℕ, 10 ^ a < p → 10 ^ s ∣ p - 1 → a + s ≤ per p / 10) →
    ¬ Equi p

/-- The higher-index cases, subject to the necessary count of zeros. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p.Coprime 10 → 10 ∣ per p →
    4 * per p ≤ p - 1 →
    (∀ a s : ℕ, 10 ^ a < p → 10 ^ s ∣ p - 1 → a + s ≤ per p / 10) →
    ¬ Equi p

theorem main : H1 → H2 → OMA.R_oeis_a073761_R1.H2 := by
  intro small large p hp hc hdiv hequi
  let : Fact p.Prime := ⟨hp⟩
  have hnz : (10 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp (by norm_cast at h ⊢)
    have he := hc.gcd_eq_one
    rw [Nat.gcd_eq_left hd] at he
    exact hp.ne_one he
  have hv : per p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpos : 0 < per p := Nat.pos_of_dvd_of_pos hv hp1
  have hzero (a s : ℕ) (ha : 10 ^ a < p) (hs : 10 ^ s ∣ p - 1) : a + s ≤ per p / 10 :=
    upper_bound_from_two_zero_runs hp hpos hdiv ha hs hequi
  obtain ⟨index, hi⟩ := hv
  have hi_pos : 0 < index := by by_contra! hn; simp [show index = 0 by omega] at hi; omega
  by_cases h1 : index = 1
  · simpa [h1] using hi.symm
  exfalso
  by_cases h2 : index = 2
  · exact exclude_index_two hp hc hdiv (by simpa [h2, Nat.mul_comm] using hi.symm) hequi
  by_cases h3 : index = 3
  · exact small p hp hc hdiv (by simpa [h3, Nat.mul_comm] using hi.symm) hzero hequi
  · exact large p hp hc hdiv
      (by rw [hi, Nat.mul_comm 4]; exact Nat.mul_le_mul_left (per p) (by omega))
      hzero hequi

end OMA.R_oeis_a073761_R1_H2_R2
