import OMAStatements.S_mo_313612
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A non-holonomic single-row specialization for MathOverflow 313612

The first ordinary-series question is refuted by p*_1 = 1 and p*_i = 0 for i > 1.
The determinant and standard power-sum correspondence is proved below.
Source: https://mathoverflow.net/questions/313612
Shifted Schur definitions: https://arxiv.org/abs/q-alg/9605042
-/

section

open PowerSeries
open scoped PowerSeries

namespace MO313612Probe

open Finset

noncomputable def factorialSeries (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => 1 / ((n.factorial : ℚ) * ((n + k + 1).factorial : ℚ))

theorem derivative_factorialSeries (k : ℕ) :
    d⁄dX ℚ (factorialSeries k) = factorialSeries (k + 1) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [factorialSeries, PowerSeries.coeff_mk]
  have hIndex : n + 1 + k + 1 = n + (k + 1) + 1 := by omega
  rw [hIndex, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add_one]
  field_simp

theorem iterated_derivative_factorialSeries (k : ℕ) :
    ((d⁄dX ℚ)^[k]) (factorialSeries 0) = factorialSeries k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_factorialSeries]

noncomputable def expSub : ℚ⟦X⟧ := PowerSeries.exp ℚ - 1

theorem expSub_hasSubst : PowerSeries.HasSubst expSub := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change PowerSeries.constantCoeff expSub = 0
  simp [expSub]

theorem derivative_expSub : d⁄dX ℚ expSub = PowerSeries.exp ℚ := by
  simp [expSub, PowerSeries.derivative_exp]

theorem euler_substitution (f : ℚ⟦X⟧) :
    d⁄dX ℚ (f.subst expSub) =
      (((1 + PowerSeries.X) * d⁄dX ℚ f : ℚ⟦X⟧).subst expSub) := by
  rw [PowerSeries.derivative_subst expSub_hasSubst]
  rw [derivative_expSub]
  rw [PowerSeries.subst_mul expSub_hasSubst]
  have hs : PowerSeries.subst expSub (1 + PowerSeries.X : ℚ⟦X⟧) = exp ℚ := by
    rw [← PowerSeries.coe_substAlgHom expSub_hasSubst, map_add, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X expSub_hasSubst]
    simp [expSub]
  rw [hs, mul_comm]

noncomputable def normalizedPower (k : ℕ) : ℚ⟦X⟧ :=
  expSub ^ k * PowerSeries.C ((k.factorial : ℚ)⁻¹)

theorem derivative_normalizedPower (k : ℕ) :
    d⁄dX ℚ (normalizedPower (k + 1)) =
      normalizedPower k + PowerSeries.C ((k : ℚ) + 1) * normalizedPower (k + 1) := by
  have h : ((k : ℚ) + 1) * (((k + 1).factorial : ℚ)⁻¹) = (k.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp
  have hC := congrArg (PowerSeries.C (R := ℚ)) h
  rw [map_mul] at hC
  unfold normalizedPower
  simp only [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, zero_add]
  rw [PowerSeries.derivative_pow, derivative_expSub, Nat.cast_add_one,
    show k + 1 - 1 = k by omega, pow_succ expSub k,
    show (PowerSeries.exp ℚ) = 1 + expSub by simp [expSub]]
  simp only [map_add, map_natCast, map_one] at hC ⊢
  linear_combination expSub ^ k * hC

theorem normalizedPower_coeff (n k : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (normalizedPower k) = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [normalizedPower]
    | succ k =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [normalizedPower, expSub]
  | succ n ih =>
    cases k with
    | zero => simp [normalizedPower, Nat.stirlingSecond_succ_zero]
    | succ k =>
      have h := congrArg (PowerSeries.coeff n) (derivative_normalizedPower k)
      rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul] at h
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, Nat.stirlingSecond_succ_succ,
        Nat.cast_add, Nat.cast_mul, Nat.cast_add_one, ← ih k, ← ih (k + 1)]
      linear_combination (n.factorial : ℚ) * h

/-- Formal Laplace transform with the reciprocal variable as the power-series variable. -/
noncomputable def formalLaplace (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.X * PowerSeries.mk (fun n => (n.factorial : ℚ) * PowerSeries.coeff n f)

theorem formalLaplace_add (f g : ℚ⟦X⟧) :
    formalLaplace (f + g) = formalLaplace f + formalLaplace g := by
  unfold formalLaplace
  rw [← mul_add]
  congr 1
  ext n
  simp [mul_add]

theorem formalLaplace_C_mul (a : ℚ) (f : ℚ⟦X⟧) :
    formalLaplace (PowerSeries.C a * f) = PowerSeries.C a * formalLaplace f := by
  unfold formalLaplace
  rw [mul_left_comm]
  congr 1
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  ring

theorem formalLaplace_derivative (f : ℚ⟦X⟧) :
    PowerSeries.X * formalLaplace (d⁄dX ℚ f) =
      formalLaplace f - PowerSeries.X * PowerSeries.C (PowerSeries.coeff 0 f) := by
  unfold formalLaplace
  rw [← mul_sub]
  congr 1
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_derivative,
      map_sub, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring

theorem formalLaplace_normalizedPower_step (k : ℕ) :
    (1 - PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X) * formalLaplace (normalizedPower (k + 1)) =
      PowerSeries.X * formalLaplace (normalizedPower k) := by
  have h := formalLaplace_derivative (normalizedPower (k + 1))
  rw [derivative_normalizedPower, formalLaplace_add, formalLaplace_C_mul] at h
  have hc : PowerSeries.coeff 0 (normalizedPower (k + 1)) = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff, normalizedPower, expSub]
  rw [hc, map_zero, mul_zero, sub_zero] at h
  linear_combination -h

theorem formalLaplace_normalizedPower_factor (k : ℕ) :
    (∏ i ∈ range (k + 1), (1 - PowerSeries.C (i : ℚ) * PowerSeries.X)) *
      formalLaplace (normalizedPower k) = PowerSeries.X ^ (k + 1) := by
  induction k with
  | zero =>
    have hMk : PowerSeries.mk (fun n => (n.factorial : ℚ) *
        PowerSeries.coeff n (1 : ℚ⟦X⟧)) = 1 := by
      ext n
      cases n <;> simp
    have hLap : formalLaplace (1 : ℚ⟦X⟧) = PowerSeries.X := by
      rw [formalLaplace, hMk, mul_one]
    simp [normalizedPower, hLap]
  | succ k ih =>
    rw [prod_range_succ, mul_assoc, Nat.cast_add_one, formalLaplace_normalizedPower_step]
    rw [← mul_left_comm, ih, ← pow_succ']

theorem formalLaplace_factorialSeries :
    formalLaplace (factorialSeries 0) = PowerSeries.exp ℚ - 1 := by
  ext n
  cases n with
  | zero => simp [formalLaplace, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp only [formalLaplace, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, factorialSeries,
      Nat.add_zero, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, Nat.succ_ne_zero,
      if_false, sub_zero]
    simp
    field_simp

noncomputable def shiftedEGF (a : ℕ → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => a (k + 1) / k.factorial

theorem coeff_shiftedEGF_subst (a : ℕ → ℚ) (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n ((shiftedEGF a).subst expSub) =
      ∑ k ∈ range (n + 1), a (k + 1) * (Nat.stirlingSecond n k : ℚ) := by
  rw [PowerSeries.coeff_subst' expSub_hasSubst]
  have hz : PowerSeries.constantCoeff expSub = 0 := by simp [expSub]
  have hs : ∀ k ∉ range (n + 1),
      PowerSeries.coeff k (shiftedEGF a) • PowerSeries.coeff n (expSub ^ k) = 0 := by
    intro k hk
    apply smul_eq_zero_of_right
    refine PowerSeries.coeff_of_lt_order n <| lt_of_lt_of_le ?_
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hz)
    exact_mod_cast (show n < k by simpa using hk)
  have hSupport : Function.support (fun k : ℕ =>
      PowerSeries.coeff k (shiftedEGF a) • PowerSeries.coeff n (expSub ^ k)) ⊆
      ↑(range (n + 1)) := by
    intro k hk
    by_contra hn
    exact hk (hs k hn)
  rw [finsum_eq_sum_of_support_subset _ hSupport, mul_sum]
  apply sum_congr rfl
  intro k _
  have h := normalizedPower_coeff n k
  rw [normalizedPower, PowerSeries.coeff_mul_C] at h
  simp only [shiftedEGF, PowerSeries.coeff_mk, smul_eq_mul]
  rw [← h, div_eq_mul_inv]
  ring

/-- The specialized Newton coefficients after dropping the constant term. -/
noncomputable def specializedRowTail : ℕ → ℚ :=
  Nat.lt_wfRel.wf.fix fun n previous =>
    ((n + 1).factorial : ℚ)⁻¹ -
      ∑ k : Fin n, previous k k.isLt * (Nat.stirlingSecond n k : ℚ)

theorem specializedRowTail_eq (n : ℕ) :
    specializedRowTail n = ((n + 1).factorial : ℚ)⁻¹ -
      ∑ k ∈ range n, specializedRowTail k * (Nat.stirlingSecond n k : ℚ) := by
  conv_lhs => rw [specializedRowTail, WellFounded.fix_eq]
  simp only [← Fin.sum_univ_eq_sum_range]
  rfl

noncomputable def specializedRow : ℕ → ℚ
  | 0 => 1
  | n + 1 => specializedRowTail n

theorem specializedRow_subst_expSub :
    (shiftedEGF specializedRow).subst expSub = factorialSeries 0 := by
  ext n
  have h := coeff_shiftedEGF_subst specializedRow n
  simp only [specializedRow] at h
  rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, mul_one, specializedRowTail_eq n] at h
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [factorialSeries, PowerSeries.coeff_mk, Nat.add_zero]
  apply (mul_left_cancel₀ hfac)
  rw [h]
  field_simp <;> ring

theorem specializedRow_newton_coeff (n : ℕ) :
    (∑ k ∈ range (n + 1), specializedRow (k + 1) *
      PowerSeries.coeff (n + 1) (formalLaplace (normalizedPower k))) =
      PowerSeries.coeff (n + 1) (PowerSeries.exp ℚ) := by
  have hCoeff (k : ℕ) :
      PowerSeries.coeff (n + 1) (formalLaplace (normalizedPower k)) =
        Nat.stirlingSecond n k := by
    rw [formalLaplace, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      normalizedPower_coeff]
  have h := coeff_shiftedEGF_subst specializedRow n
  rw [specializedRow_subst_expSub] at h
  simp_rw [hCoeff, ← h]
  have hLap := congrArg (PowerSeries.coeff (n + 1)) formalLaplace_factorialSeries
  simpa only [formalLaplace, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
    map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, sub_zero] using hLap

end MO313612Probe

end

section

open Finset Filter
open scoped BigOperators Topology

namespace MO313612Probe

noncomputable def factorialTerm (k n : ℕ) (x : ℝ) : ℝ :=
  x ^ n / ((n.factorial : ℝ) * ((n + k + 1).factorial : ℝ))

noncomputable def factorialSum (k : ℕ) (x : ℝ) : ℝ :=
  ∑' n, factorialTerm k n x

theorem factorialTerm_nonneg (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ factorialTerm k n x := by
  unfold factorialTerm
  positivity

theorem factorialTerm_summable (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n => factorialTerm k n x) := by
  apply Summable.of_nonneg_of_le (fun n => factorialTerm_nonneg k n hx) _
    (Real.summable_pow_div_factorial x)
  intro n
  unfold factorialTerm
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  conv_lhs => rw [← mul_one (n.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.factorial_pos (n + k + 1))) (by positivity)

theorem factorialSum_lower_bound (k n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    factorialTerm k n x ≤ factorialSum k x :=
  (factorialTerm_summable k hx).le_tsum n (fun j _ => factorialTerm_nonneg k j hx)

theorem factorialSum_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < factorialSum k x := by
  refine lt_of_lt_of_le ?_ (factorialSum_lower_bound k 0 hx)
  simp only [factorialTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  positivity

theorem factorialSum_exp_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    factorialSum k x ≤ Real.exp 2 * Real.exp (x / 2) := by
  have hsum := (Real.summable_pow_div_factorial (x / 2)).mul_left (Real.exp 2)
  have h := (factorialTerm_summable k hx).tsum_le_tsum (fun n => (show
      factorialTerm k n x ≤ Real.exp 2 * ((x / 2) ^ n / (n.factorial : ℝ)) from by
    have hFact : (n.factorial : ℝ) ≤ ((n + k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (show n ≤ n + k + 1 by omega)
    have hPow : (2 : ℝ)^n / ((n + k + 1).factorial : ℝ) ≤ Real.exp 2 := by
      refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hFact) ?_
      exact Real.pow_div_factorial_le_exp 2 (by norm_num) n
    calc
      _ = (2 ^ n / ((n + k + 1).factorial : ℝ)) * ((x / 2) ^ n / (n.factorial : ℝ)) := by
        rw [factorialTerm, div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hPow (by positivity))) hsum
  rw [tsum_mul_left, ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) _,
    ← Real.exp_eq_exp_ℝ] at h
  exact h

theorem factorialTerm_succ (k n : ℕ) (x : ℝ) :
    factorialTerm (k + 1) n x = factorialTerm k n x / ((n + k + 2 : ℕ) : ℝ) := by
  have hi : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega
  simp only [factorialTerm, hi, Nat.factorial_succ (n + k + 1), Nat.cast_mul]
  field_simp

theorem factorialSum_ratio_bound (k M : ℕ) (hM : 0 < M) {x : ℝ} (hx : 1 ≤ x) :
    factorialSum (k + 1) x / factorialSum k x ≤
      ((M : ℝ) * M.factorial * ((M + k + 1).factorial : ℝ)) / x + 1 / (M + k + 2 : ℝ) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hFactor (n j : ℕ) : 1 ≤ (n.factorial : ℝ) * ((n + j + 1).factorial : ℝ) := by
    apply one_le_mul_of_one_le_of_one_le <;> exact_mod_cast Nat.factorial_pos _
  have hEarly :
      (∑ n ∈ range M, factorialTerm (k + 1) n x) ≤ (M : ℝ) * x ^ (M - 1) := by
    calc
      _ ≤ ∑ _n ∈ range M, x ^ (M - 1) := by
        apply sum_le_sum
        intro n hn
        have hnM : n ≤ M - 1 := by
          rw [mem_range] at hn
          omega
        unfold factorialTerm
        exact (div_le_self (by positivity) (hFactor n (k + 1))).trans
          (pow_le_pow_right₀ hx hnM)
      _ = _ := by simp
  have hSum₀ := factorialTerm_summable k hx0
  have hSum₁ := factorialTerm_summable (k + 1) hx0
  have hTail₀ : Summable (fun n => factorialTerm k (n + M) x) :=
    (summable_nat_add_iff M).mpr hSum₀
  have hTail₁ : Summable (fun n => factorialTerm (k + 1) (n + M) x) :=
    (summable_nat_add_iff M).mpr hSum₁
  let δ : ℝ := 1 / (M + k + 2 : ℝ)
  have hTail : (∑' n, factorialTerm (k + 1) (n + M) x) ≤ δ * factorialSum k x := by
    have ht := hTail₁.tsum_le_tsum (fun n => (show
        factorialTerm (k + 1) (n + M) x ≤ δ * factorialTerm k (n + M) x from by
      rw [factorialTerm_succ]
      unfold δ
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (factorialTerm_nonneg k (n + M) hx0) (by positivity)
      push_cast
      linarith [show (0 : ℝ) ≤ n by positivity])) (hTail₀.mul_left δ)
    rw [tsum_mul_left] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by unfold δ; positivity))
    unfold factorialSum
    rw [← hSum₀.sum_add_tsum_nat_add M]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => factorialTerm_nonneg k i hx0)
  have hS : factorialSum (k + 1) x ≤ (M : ℝ) * x ^ (M - 1) + δ * factorialSum k x := by
    unfold factorialSum at *
    rw [← hSum₁.sum_add_tsum_nat_add M]
    exact add_le_add hEarly hTail
  have hn : x ^ (M - 1) * x = x ^ M := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hM))]
  have hLower := factorialSum_lower_bound k M hx0
  have hDen : 0 < factorialTerm k M x := by unfold factorialTerm; positivity
  calc
    _ ≤ ((M : ℝ) * x ^ (M - 1) + δ * factorialSum k x) / factorialSum k x :=
      div_le_div_of_nonneg_right hS (factorialSum_pos k hx0).le
    _ ≤ (M : ℝ) * x ^ (M - 1) / factorialTerm k M x + δ := by
      rw [add_div, mul_div_cancel_right₀ _ (factorialSum_pos k hx0).ne']
      have hNum : 0 ≤ (M : ℝ) * x ^ (M - 1) := by positivity
      exact add_le_add_left (div_le_div_of_nonneg_left hNum hDen hLower) δ
    _ = _ := by
      unfold factorialTerm
      rw [← hn]
      unfold δ
      field_simp

theorem factorialSum_ratio_tendsto (k : ℕ) :
    Tendsto (fun x => factorialSum (k + 1) x / factorialSum k x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact ha.trans_le (div_nonneg (factorialSum_pos (k + 1) hx).le (factorialSum_pos k hx).le)
  · intro b hb
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / b + 1)
    have hPosM : 0 < M := by
      have hPos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
      exact_mod_cast hPos
    have hTail : 1 / (M + k + 2 : ℝ) < b / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hM' : 2 / b < (M : ℝ) := by linarith
      have h := (div_lt_iff₀ hb).mp hM'
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    let C : ℝ := (M : ℝ) * M.factorial * ((M + k + 1).factorial : ℝ)
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2 * C / b)] with x hx hCx
    have hEarly : C / x < b / 2 := by
      rw [div_lt_iff₀ (zero_lt_one.trans_le hx)]
      have h := (div_lt_iff₀ hb).mp hCx
      linarith
    exact (factorialSum_ratio_bound k M hPosM hx).trans_lt (add_lt_add hEarly hTail) |>.trans_eq
      (by ring)

theorem factorialSum_ratio_gap_tendsto (k d : ℕ) :
    Tendsto (fun x => factorialSum (k + d + 1) x / factorialSum k x) atTop (𝓝 0) := by
  induction d with
  | zero => simpa using factorialSum_ratio_tendsto k
  | succ d ih =>
    have h := (factorialSum_ratio_tendsto (k + d + 1)).mul ih
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hm := (factorialSum_pos (k + d + 1) hx).ne'
    field_simp [hm, (factorialSum_pos k hx).ne']
    simp [Nat.add_assoc]

theorem factorialSum_scaled_tendsto (j J k K : ℕ) (hj : j < J) :
    Tendsto (fun x => Real.exp (((j : ℝ) - J) * x) *
      (factorialSum k x / factorialSum K x)) atTop (𝓝 0) := by
  let C : ℝ := ((K + 1).factorial : ℝ) * Real.exp 2
  have hScale : Tendsto (fun x : ℝ => x / 2) atTop atTop := by
    simp only [div_eq_inv_mul]
    exact tendsto_id.const_mul_atTop (by norm_num)
  have hExp : Tendsto (fun x : ℝ => Real.exp (-(x / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
  refine squeeze_zero' ?_ ?_ (by simpa using hExp.const_mul C)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (Real.exp_pos _).le
      (div_nonneg (factorialSum_pos k hx).le (factorialSum_pos K hx).le)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    let F : ℝ := ((K + 1).factorial : ℝ)
    have hLow : 1 / F ≤ factorialSum K x := by
      simpa [F, factorialTerm] using factorialSum_lower_bound K 0 hx
    have hR : factorialSum k x / factorialSum K x ≤ C * Real.exp (x / 2) := by
      apply (div_le_iff₀ (factorialSum_pos K hx)).2
      refine (factorialSum_exp_bound k hx).trans ?_
      calc
        _ = (C * Real.exp (x / 2)) * (1 / F) := by unfold C F; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by unfold C; positivity)
    have hJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    calc
      _ ≤ Real.exp (((j : ℝ) - J) * x) * (C * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
      _ = C * Real.exp (((j : ℝ) - J) * x + x / 2) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold C; positivity)
        nlinarith [mul_nonneg (show 0 ≤ (J : ℝ) - j - 1 by linarith) hx]

theorem no_factorialSum_relation
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ)
    (hS : S.Nonempty) (hc : ∀ p ∈ S, c p ≠ 0) :
    ¬ ∀ x : ℝ, 0 ≤ x →
      ∑ p ∈ S, c p * (Real.exp ((p.1 : ℝ) * x) * factorialSum p.2 x) = 0 := by
  intro hz
  obtain ⟨q, hq, hMax⟩ := S.exists_max_image Prod.fst hS
  have hS' : (S.filter fun p => p.1 = q.1).Nonempty := by
    exact ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  obtain ⟨p₀, hp₀', hMin⟩ := (S.filter fun p => p.1 = q.1).exists_min_image Prod.snd hS'
  obtain ⟨hp₀, hIndex⟩ := mem_filter.mp hp₀'
  let scaled (p : ℕ × ℕ) (x : ℝ) :=
    c p * (Real.exp (((p.1 : ℝ) - p₀.1) * x) *
      (factorialSum p.2 x / factorialSum p₀.2 x))
  have hEach (p : ℕ × ℕ) (hp : p ∈ S) :
      Tendsto (scaled p) atTop (𝓝 (if p = p₀ then c p₀ else 0)) := by
    by_cases he : p = p₀
    · subst p
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [scaled, (factorialSum_pos p₀.2 hx).ne']
    · rw [if_neg he]
      have hpLe : p.1 ≤ p₀.1 := by rw [hIndex]; exact hMax p hp
      rcases lt_or_eq_of_le hpLe with hlt | heq
      · simpa [scaled] using (factorialSum_scaled_tendsto p.1 p₀.1 p.2 p₀.2 hlt).const_mul (c p)
      · have hGe := hMin p (mem_filter.mpr ⟨hp, heq.trans hIndex⟩)
        have hLt : p₀.2 < p.2 := lt_of_le_of_ne hGe fun he' => he (Prod.ext heq he'.symm)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show p₀.2 + 1 ≤ p.2 from hLt)
        have hDe : p₀.2 + d + 1 = p.2 := by omega
        simpa [scaled, heq, hDe] using (factorialSum_ratio_gap_tendsto p₀.2 d).const_mul (c p)
  have hSums := tendsto_finsetSum S hEach
  simp only [sum_ite_eq', hp₀, if_pos] at hSums
  have hZero : (fun x : ℝ => ∑ p ∈ S, scaled p x) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    calc
      _ = (∑ p ∈ S, c p * (Real.exp ((p.1 : ℝ) * x) * factorialSum p.2 x)) *
          ((Real.exp ((p₀.1 : ℝ) * x))⁻¹ * (factorialSum p₀.2 x)⁻¹) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p _
        simp only [scaled, sub_mul, Real.exp_sub, div_eq_mul_inv]
        ring
      _ = _ := by rw [hz x hx, zero_mul]
  exact hc p₀ hp₀ (tendsto_nhds_unique hSums (tendsto_const_nhds.congr' hZero.symm))

end MO313612Probe

end

section

open PowerSeries
open scoped PowerSeries

namespace MO313612Normalization

noncomputable abbrev QSeries := PowerSeries ℚ
noncomputable abbrev D := PowerSeries.derivative ℚ

/-- Coefficientwise division by factorials. -/
noncomputable def borel : QSeries →ₗ[ℚ] QSeries where
  toFun f := PowerSeries.mk fun n => PowerSeries.coeff n f / (n.factorial : ℚ)
  map_add' f g := by
    ext n
    simp [add_div]
  map_smul' q f := by
    ext n
    simp [div_eq_mul_inv, smul_eq_mul, mul_assoc]

@[simp] theorem coeff_borel (f : QSeries) (n : ℕ) :
    PowerSeries.coeff n (borel f) = PowerSeries.coeff n f / (n.factorial : ℚ) := by
  simp [borel]

theorem derivative_borel (f : QSeries) :
    D (borel f) = PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) f / (n.factorial : ℚ)) := by
  ext n
  simp only [PowerSeries.coeff_derivative, coeff_borel, PowerSeries.coeff_mk]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem derivative_borel_X (f : QSeries) :
    D (borel (PowerSeries.X * f)) = borel f := by
  rw [derivative_borel]
  ext n
  simp [PowerSeries.coeff_succ_X_mul]

noncomputable def eulerDerivative (f : QSeries) : QSeries :=
  D (PowerSeries.X * D f)

theorem borel_derivative (f : QSeries) :
    borel (D f) = eulerDerivative (borel f) := by
  ext n
  simp only [coeff_borel, PowerSeries.coeff_derivative, eulerDerivative,
    PowerSeries.coeff_succ_X_mul]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem iterate_euler_borel (k : ℕ) (f : QSeries) :
    eulerDerivative^[k] (borel f) = borel (D^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', ih] using (borel_derivative (D^[k] f)).symm

theorem derivative_iterate_borel_X_pow (j : ℕ) (f : QSeries) :
    D^[j] (borel (PowerSeries.X ^ j * f)) = borel f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, derivative_borel_X, ih]

theorem derivative_iterate_borel_monomial (m j k : ℕ) (hj : j ≤ m) (f : QSeries) :
    D^[m] (borel (PowerSeries.X ^ j * D^[k] f)) =
      D^[m-j] (eulerDerivative^[k] (borel f)) := by
  conv_lhs => rw [show m = m-j+j by omega]
  rw [Function.iterate_add_apply, derivative_iterate_borel_X_pow, iterate_euler_borel]


/-- A second-order operator on the differentiated Borel transform. -/
noncomputable def K (f : QSeries) : QSeries := D (D (PowerSeries.X * f))

theorem derivative_iterate_euler (k : ℕ) (f : QSeries) :
    D (eulerDerivative^[k] f) = K^[k] (D f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', eulerDerivative, K] using
      congrArg (fun g : QSeries => D (D (PowerSeries.X * g))) ih

theorem shifted_borel_monomial (m j k : ℕ) (hj : j ≤ m) (f : QSeries) :
    D^[m + 1] (borel (PowerSeries.X ^ j * D^[k] f)) =
      D^[m-j] (K^[k] (D (borel f))) := by
  rw [derivative_iterate_borel_monomial (m + 1) j k (by omega),
    show m + 1 - j = m - j + 1 by omega, Function.iterate_succ_apply,
    derivative_iterate_euler]

open Finset

/-- A polynomial differential operator represented by its coefficients. -/
abbrev Operator := ℕ → Polynomial ℚ

noncomputable def action (p : Operator) (r : ℕ) (f : QSeries) : QSeries :=
  ∑ i ∈ range (r + 1), (p i : QSeries) * D^[i] f

def supported (p : Operator) (r : ℕ) : Prop := ∀ i, r < i → p i = 0

noncomputable def step (p : Operator) : Operator
  | 0 => (p 0).derivative
  | i+1 => (p (i+1)).derivative + p i

theorem supported_step (p : Operator) (r : ℕ) (hp : supported p r) :
    supported (step p) (r+1) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => simp [step, hp i (by omega), hp (i+1) (by omega)]

theorem step_leading (p : Operator) (r : ℕ) (hp : supported p r) :
    step p (r+1) = p r := by
  simp [step, hp (r+1) (by omega)]

theorem action_step (p : Operator) (r : ℕ) (hp : supported p r) (f : QSeries) :
    action (step p) (r+1) f = D (action p r f) := by
  let A (i : ℕ) : QSeries := ((p i).derivative : QSeries) * D^[i] f
  let B (i : ℕ) : QSeries := (p i : QSeries) * D^[i+1] f
  have hl : action (step p) (r+1) f =
      (∑ i ∈ range (r+1), (A (i+1) + B i)) + A 0 := by
    unfold action
    rw [Finset.sum_range_succ']
    simp only [A, B, step, Polynomial.coe_add, add_mul]
  have hr : D (action p r f) = ∑ i ∈ range (r+1), (A i + B i) := by
    unfold action
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [A, B, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe,
      Function.iterate_succ_apply']
    ac_rfl
  have hA : A (r+1) = 0 := by
    simp [A, hp (r+1) (by omega)]
  rw [hl, hr]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' A r,
    Finset.sum_range_succ (fun i => A (i+1)) r, hA, add_zero]
  ac_rfl


structure Representation (T : QSeries → QSeries) (r : ℕ) (leading : Polynomial ℚ) where
  coefficients : Operator
  support : supported coefficients r
  act : ∀ f, action coefficients r f = T f
  top : coefficients r = leading

noncomputable def Representation.der (rep : Representation T r h) :
    Representation (fun f => D (T f)) (r+1) h where
  coefficients := step rep.coefficients
  support := supported_step _ _ rep.support
  act f := (action_step _ _ rep.support f).trans (congrArg D (rep.act f))
  top := (step_leading _ _ rep.support).trans rep.top

noncomputable def Representation.mulX (rep : Representation T r h) :
    Representation (fun f => PowerSeries.X * T f) r (Polynomial.X * h) where
  coefficients := fun i => Polynomial.X * rep.coefficients i
  support i hi := by simp [rep.support i hi]
  act f := by
    rw [← rep.act f]
    simp only [action, Finset.mul_sum, Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]
  top := by simp [rep.top]

noncomputable def Representation.id : Representation id 0 1 where
  coefficients i := if i = 0 then 1 else 0
  support i hi := if_neg (by omega)
  act f := by simp [action]
  top := by simp

noncomputable def iterateKRep (k : ℕ) : Representation (K^[k]) (2*k) (Polynomial.X ^ k) := by
  induction k with
  | zero => exact Representation.id
  | succ k ih =>
    rw [Function.iterate_succ', pow_succ', show 2 * (k+1) = 2*k+1+1 by omega]
    exact ih.mulX.der.der

noncomputable def iterateDRep (rep : Representation T r h) (m : ℕ) :
    Representation (fun f => D^[m] (T f)) (r+m) h := by
  induction m with
  | zero => exact rep
  | succ m ih => simpa only [Function.iterate_succ_apply', Nat.add_assoc] using ih.der

theorem action_eq_of_supported (p : Operator) (r s : ℕ) (hp : supported p r)
    (hr : r ≤ s) (f : QSeries) :
    action p s f = action p r f := by
  induction s, hr using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    unfold action
    rw [Finset.sum_range_succ]
    rw [hp (s+1) (by omega), Polynomial.coe_zero, zero_mul, add_zero]
    exact ih


noncomputable def normalizeDiffRep (m : ℕ) (t : ℕ × ℕ) :
    Representation (fun f => D^[m-t.1] (K^[t.2] f)) (2*t.2 + (m-t.1))
      (Polynomial.X ^ t.2) :=
  iterateDRep (iterateKRep t.2) (m-t.1)

theorem normalize_monomial_ode (f : QSeries) (m : ℕ) (s : Finset (ℕ × ℕ))
    (hs : s.Nonempty) (c : ℕ × ℕ → ℚ) (hc : ∀ t ∈ s, c t ≠ 0)
    (hm : ∀ t ∈ s, t.1 ≤ m)
    (hode : ∑ t ∈ s, c t • (PowerSeries.X ^ t.1 * D^[t.2] f) = 0) :
    ∃ (r : ℕ) (p : Operator), p r ≠ 0 ∧ action p r (D (borel f)) = 0 := by
  classical
  let ord (t : ℕ × ℕ) := 2*t.2 + (m-t.1)
  let r := s.sup ord
  let p (i : ℕ) := ∑ t ∈ s, Polynomial.C (c t) * (normalizeDiffRep m t).coefficients i
  have hr : ∀ t ∈ s, ord t ≤ r := fun _ ht => Finset.le_sup ht
  obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup s hs ord
  have hwr : r = ord w := hsup
  refine ⟨r, p, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun q : Polynomial ℚ => q.coeff w.2) h
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hz
    rw [Finset.sum_eq_single w] at hz
    · rw [hwr, (normalizeDiffRep m w).top, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at hz
      exact hc w hw hz
    · intro t ht htw
      by_cases htr : ord t = r
      · have h2 : t.2 ≠ w.2 := by
          intro he
          apply htw
          apply Prod.ext _ he
          have h1t := hm t ht
          have h1w := hm w hw
          dsimp [r, ord] at hwr htr ⊢
          omega
        rw [← htr, (normalizeDiffRep m t).top, Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm h2]
      · rw [(normalizeDiffRep m t).support r (lt_of_le_of_ne (hr t ht) htr), mul_zero,
          Polynomial.coeff_zero]
    · exact fun h => False.elim (h hw)
  · have he : ∑ t ∈ s, c t • (D^[m-t.1] (K^[t.2] (D (borel f)))) = 0 := by
      let L := ((D.toLinearMap ^ (m+1)).comp borel : QSeries →ₗ[ℚ] QSeries)
      have z := congrArg L hode
      simp only [map_sum, LinearMap.map_smul, map_zero, L, LinearMap.comp_apply,
        Module.End.pow_apply, Derivation.coeFn_coe] at z
      rw [← z]
      exact Finset.sum_congr rfl fun t ht =>
        congrArg (fun g : QSeries => c t • g) (shifted_borel_monomial m t.1 t.2 (hm t ht) f).symm
    rw [← he]
    unfold action
    have hCo (i : ℕ) : (p i : QSeries) =
        ∑ t ∈ s, ((Polynomial.C (c t) * (normalizeDiffRep m t).coefficients i : Polynomial ℚ) : QSeries) := by
      dsimp [p]
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [hCo, Polynomial.coe_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    change (Polynomial.C (c t) : QSeries) * action (normalizeDiffRep m t).coefficients r
      (D (borel f)) = _
    rw [action_eq_of_supported _ (ord t) r (normalizeDiffRep m t).support (hr t ht),
      (normalizeDiffRep m t).act]
    simp [Algebra.smul_def]


/-- A homogeneous polynomial differential equation with nonzero highest coefficient. -/
def DFinite (f : QSeries) : Prop :=
  ∃ (r : ℕ) (p : Operator), p r ≠ 0 ∧ action p r f = 0

/-- Dividing the coefficients by factorials and shifting indices down preserves
D-finiteness. The witnesses are obtained by conjugating each differential monomial. -/
theorem dFinite_shifted_borel {f : QSeries} (hf : DFinite f) :
    DFinite (PowerSeries.mk fun n => PowerSeries.coeff (n+1) f / (n.factorial : ℚ)) := by
  rw [← derivative_borel f]
  obtain ⟨d, p, hp, h⟩ := hf
  classical
  let m := (range (d+1)).sup (fun i => (p i).natDegree)
  let s₀ := range (m+1) ×ˢ range (d+1)
  let c (t : ℕ × ℕ) := (p t.2).coeff t.1
  let s := s₀.filter (fun t => c t ≠ 0)
  have hdeg : ∀ k ∈ range (d+1), (p k).natDegree < m+1 :=
    fun _ hk => Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) hk)
  have hs : s.Nonempty := by
    refine ⟨((p d).natDegree, d), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hdeg d (by simp)), by simp⟩
    · change (p d).leadingCoeff ≠ 0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
  apply normalize_monomial_ode f m s hs c
  · exact fun t ht => (Finset.mem_filter.mp ht).2
  · intro t ht
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp ht).1).1)
  · rw [← h]
    unfold action
    calc
      ∑ t ∈ s, c t • (PowerSeries.X ^ t.1 * D^[t.2] f) =
        ∑ t ∈ s₀, c t • (PowerSeries.X ^ t.1 * D^[t.2] f) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro t ht ht'
          have ht₀ : c t = 0 := by
            by_contra hz
            exact ht' (Finset.mem_filter.mpr ⟨ht, hz⟩)
          simp [ht₀]
      _ = ∑ k ∈ range (d+1), (p k : QSeries) * D^[k] f := by
        rw [Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro k hk
        conv_rhs =>
          rw [Polynomial.as_sum_range_C_mul_X_pow' (p k) (hdeg k hk)]
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        simp [c, Algebra.smul_def, mul_assoc]

end MO313612Normalization

end

section
-- Add Mathlib.LinearAlgebra.Dual.Lemmas to the imports. Append after DFiniteNormalization.
namespace MO313612Normalization

open Finset PowerSeries
open scoped PowerSeries

/-- Reflect a nonzero polynomial differential equation for a rational series
from any extension field back to the rationals. -/
theorem dFinite_of_extension {K : Type*} [Field K] [Algebra ℚ K] {f : QSeries}
    (h : ∃ (d : ℕ) (p : ℕ → Polynomial K), p d ≠ 0 ∧
      (∑ i ∈ range (d+1), (p i : K⟦X⟧) *
        ((d⁄dX K)^[i]) (f.map (algebraMap ℚ K))) = 0) :
    DFinite f := by
  classical
  obtain ⟨d, p, hp, heq⟩ := h
  let j := (p d).natDegree
  have hj : (p d).coeff j ≠ 0 := by
    rw [show j = (p d).natDegree by rfl, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero ℚ hj
  let q (i : ℕ) : Polynomial ℚ :=
    ∑ k ∈ (p i).support, Polynomial.monomial k (L ((p i).coeff k))
  have hq (i k : ℕ) : (q i).coeff k = L ((p i).coeff k) := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hn : (p i).coeff k = 0 <;> simp [Polynomial.mem_support_iff, hn]
  have hqn : q d ≠ 0 := by
    intro hz
    apply hL
    rw [← hq d j, hz, Polynomial.coeff_zero]
  refine ⟨d, q, hqn, ?_⟩
  unfold action
  ext n
  have hD (i b : ℕ) :
      PowerSeries.coeff b (((d⁄dX K)^[i]) (f.map (algebraMap ℚ K))) =
        algebraMap ℚ K (PowerSeries.coeff b (((d⁄dX ℚ)^[i]) f)) := by
    rw [PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_iterate_derivative,
      PowerSeries.coeff_map, map_mul, map_natCast]
  have hLin (x : K) (a : ℚ) : L (x * algebraMap ℚ K a) = L x * a := by
    rw [mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hz := congrArg (fun F : K⟦X⟧ => L (PowerSeries.coeff n F)) heq
  simp only [map_sum, map_zero, PowerSeries.coeff_mul, Polynomial.coeff_coe, hD,
    hLin] at hz
  simp only [map_sum, map_zero, PowerSeries.coeff_mul, Polynomial.coeff_coe, hq]
  exact hz

end MO313612Normalization

end

section

open Finset Polynomial

namespace MO313612Probe

variable {K : Type*} [Field K]

/-- The determinant with columns indexed by increasing falling-factorial degree. -/
noncomputable def oneRowAlternant (r degree : ℕ) (y : Fin (r + 1) → K) : K :=
  (Matrix.of fun i j : Fin (r + 1) =>
    (descPochhammer K (if j = Fin.last r then r + degree else j.val)).eval (y i)).det

/-- Divide by the degree-zero alternant, the same normalization as the shifted Schur quotient. -/
noncomputable def oneRowQuotient (r degree : ℕ) (y : Fin (r + 1) → K) : K :=
  oneRowAlternant r degree y / oneRowAlternant r 0 y

/-- The original descending column order of the single-row shifted Schur alternant. -/
noncomputable def descendingAlternant (r degree : ℕ) (y : Fin (r + 1) → K) : K :=
  (Matrix.of fun i j : Fin (r + 1) =>
    (descPochhammer K (if j = 0 then r + degree else r - j.val)).eval (y i)).det

theorem descendingQuotient_eq_oneRowQuotient (r degree : ℕ) (y : Fin (r + 1) → K) :
    descendingAlternant r degree y / descendingAlternant r 0 y =
      oneRowQuotient r degree y := by
  let M (d : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun i j =>
      (descPochhammer K (if j = Fin.last r then r + d else j.val)).eval (y i)
  have hRev (d : ℕ) :
      (M d).submatrix id (Fin.revPerm : Equiv.Perm (Fin (r + 1))) =
        Matrix.of (fun i j =>
          (descPochhammer K (if j = 0 then r + d else r - j.val)).eval (y i)) := by
    ext i j
    have hLast : j.rev = Fin.last r ↔ j = 0 := by
      rw [Fin.rev_eq_iff, Fin.rev_last]
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
      hLast, Fin.val_rev]
    congr 3; omega
  have hDet (d : ℕ) : descendingAlternant r d y =
      (↑(Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) : K) *
        oneRowAlternant r d y := by
    unfold descendingAlternant oneRowAlternant
    exact (congrArg Matrix.det (hRev d)).symm.trans (Matrix.det_permute' _ _)
  rw [hDet, hDet, oneRowQuotient, mul_div_mul_left]
  exact (Units.map (Int.castRingHom K).toMonoidHom
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1))))).ne_zero

theorem oneRowAlternant_zero (r : ℕ) (y : Fin (r + 1) → K) :
    oneRowAlternant r 0 y = (Matrix.vandermonde y).det := by
  have h (j : Fin (r + 1)) : (if j = Fin.last r then r + 0 else j.val) = j.val := by
    split
    · rename_i hj
      subst j
      rfl
    · rfl
  simp only [oneRowAlternant, h]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
    (fun j => descPochhammer K j) (fun j => descPochhammer_natDegree K j)
    (fun j => monic_descPochhammer K j)).symm

theorem oneRowQuotient_eq_dividedDifference (r degree : ℕ)
    (y : Fin (r + 1) → K) (hy : Function.Injective y) :
    oneRowQuotient r degree y =
      ∑ i : Fin (r + 1), (descPochhammer K (r + degree)).eval (y i) /
        ∏ j ∈ univ.erase i, (y i - y j) := by
  let values := fun i => (descPochhammer K (r + degree)).eval (y i)
  let interpolation : Polynomial K := Lagrange.interpolate univ y values
  have hInj : Set.InjOn y (↑(univ : Finset (Fin (r + 1)))) := hy.injOn
  have hDegree : interpolation.degree < (r + 1 : ℕ) := by
    simpa [interpolation] using Lagrange.degree_interpolate_lt values hInj
  have hEval (i : Fin (r + 1)) : interpolation.eval (y i) = values i :=
    Lagrange.eval_interpolate_at_node values hInj (mem_univ i)
  let p : Fin (r + 1) → Polynomial K :=
    fun j => if j = Fin.last r then interpolation else descPochhammer K j
  have hLe (j : Fin (r + 1)) : (p j).natDegree ≤ j := by
    by_cases hj : j = Fin.last r
    · subst j
      simp only [p, if_pos rfl, Fin.val_last]
      by_cases hZero : interpolation = 0
      · simp [hZero]
      · exact Nat.le_of_lt_succ <| (Polynomial.natDegree_lt_iff_degree_lt hZero).mpr hDegree
    · simp [p, hj, descPochhammer_natDegree]
  have hM : oneRowAlternant r degree y = (Matrix.of fun i j => (p j).eval (y i)).det := by
    unfold oneRowAlternant
    congr 1
    ext i j
    by_cases hj : j = Fin.last r
    · simp [hj, p, hEval, values]
    · simp [hj, p]
  have hProd :
      (∏ j : Fin (r + 1), (p j).coeff j.val) = interpolation.coeff r := by
    rw [← Finset.prod_erase_mul
      (s := univ) (a := Fin.last r) (f := fun j => (p j).coeff j.val) (mem_univ _)]
    have hOnes : ∏ j ∈ (univ : Finset (Fin (r + 1))).erase (Fin.last r),
        (p j).coeff j.val = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hne := (mem_erase.mp hj).1
      simp only [p, if_neg hne]
      have hCoeff := (monic_descPochhammer K j.val).leadingCoeff
      rwa [leadingCoeff, descPochhammer_natDegree] at hCoeff
    simp [hOnes, p]
  unfold oneRowQuotient
  rw [hM, oneRowAlternant_zero, Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials y p hLe,
    Matrix.det_mul, Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_blockTriangular p hLe)]
  simp only [Matrix.of_apply]
  rw [hProd, mul_div_cancel_left₀ _ (Matrix.det_vandermonde_ne_zero_iff.mpr hy)]
  have hd : interpolation.degree < #((univ : Finset (Fin (r + 1)))) := by simpa using hDegree
  simpa [hEval, values] using Lagrange.coeff_eq_sum hInj hd

theorem interpolation_partialFractions (r : ℕ) (y : Fin (r + 1) → K)
    (hy : Function.Injective y) (z : K) (hz : ∀ i, z ≠ y i)
    (p : Polynomial K) (hp : p.degree < (r + 1 : ℕ)) :
    p.eval z / (∏ i, (z - y i)) =
      ∑ i : Fin (r + 1), (p.eval (y i) / ∏ j ∈ univ.erase i, (y i - y j)) / (z - y i) := by
  have hInj : Set.InjOn y (↑(univ : Finset (Fin (r + 1)))) := hy.injOn
  have hd : p.degree < #(univ : Finset (Fin (r + 1))) := by simpa using hp
  have hEval := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hInj hd)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hEval
  rw [hEval, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  have hZprod : ∏ j ∈ univ.erase i, (z - y j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hz j)
  rw [← prod_erase_mul (s := univ) (a := i) (f := fun j => z - y j) (mem_univ i)]
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  rw [prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv, div_eq_mul_inv]
  field_simp [hZprod, sub_ne_zero.mpr (hz i)]

theorem shiftedRational_decompose (r : ℕ) (y : Fin (r + 1) → K)
    (hy : Function.Injective y) (z : K) (hz : ∀ i, z ≠ y i) :
    (descPochhammer K (r + 1)).eval z / (∏ i, (z - y i)) =
      1 + ∑ i : Fin (r + 1),
        ((descPochhammer K (r + 1)).eval (y i) /
          ∏ j ∈ univ.erase i, (y i - y j)) / (z - y i) := by
  let p := descPochhammer K (r + 1)
  let q : Polynomial K := ∏ i, (Polynomial.X - Polynomial.C (y i))
  have hp : p.Monic := monic_descPochhammer K (r + 1)
  have hq : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hpdeg : p.degree = (r + 1 : ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero]
    simp [p, descPochhammer_natDegree]
  have hqdeg : q.degree = (r + 1 : ℕ) := by
    simp [q, degree_prod, degree_X_sub_C]
  have hs : (p - q).degree < (r + 1 : ℕ) := by
    rw [← hpdeg]
    exact degree_sub_lt_left (hpdeg.trans hqdeg.symm) hp.ne_zero
      (hp.leadingCoeff.trans hq.leadingCoeff.symm)
  have hEval (x : K) : q.eval x = ∏ i, (x - y i) := by simp [q, eval_prod]
  have hRoot (i : Fin (r + 1)) : q.eval (y i) = 0 := by
    rw [hEval]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hProd : ∏ i, (z - y i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  change p.eval z / _ = _
  calc
    _ = 1 + (p - q).eval z / (∏ i, (z - y i)) := by
      rw [eval_sub, hEval, sub_div, div_self hProd, add_sub_cancel]
    _ = _ := by
      rw [interpolation_partialFractions r y hy z hz (p - q) hs]
      simp [eval_sub, hRoot, p]

theorem descPochhammer_eval_add (a b : ℕ) (x : K) :
    (descPochhammer K (a + b)).eval x =
      (descPochhammer K a).eval x * (descPochhammer K b).eval (x - a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, descPochhammer_succ_right,
      descPochhammer_succ_right K b, eval_mul, eval_mul, ih, eval_sub, eval_X,
      eval_sub, eval_X, eval_natCast, eval_natCast, Nat.cast_add]
    ring

theorem power_eq_stirling_descPochhammer (m : ℕ) (x : K) :
    x ^ m = ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) *
      (descPochhammer K j).eval x := by
  let f := fun j => (descPochhammer K j).eval x
  have hstep (j : ℕ) : f j * x = f (j + 1) + j * f j := by
    simp only [f, descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    ring
  change x ^ m = ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) * f j
  induction m with
  | zero => simp [f]
  | succ m ih =>
    have hs : (∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) * f j) * x =
        ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) * (f (j + 1) + j * f j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [← hstep, mul_assoc]
    have hshift :
        ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) * (j * f j) =
          ∑ i ∈ range (m + 1), (Nat.stirlingSecond m (i + 1) : K) * ((i + 1 : ℕ) * f (i + 1)) := by
      rw [sum_range_succ', sum_range_succ (fun i =>
        (Nat.stirlingSecond m (i + 1) : K) * ((i + 1 : ℕ) * f (i + 1))),
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_add_one m)]
      simp
    rw [pow_succ, ih, hs, sum_range_succ' (fun j => (Nat.stirlingSecond (m + 1) j : K) * f j)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero, mul_add, sum_add_distrib]
    rw [hshift, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [Nat.stirlingSecond_succ_succ]
    push_cast
    ring

theorem oneRowQuotient_eq_residue_sum (r m : ℕ) (y : Fin (r + 1) → K)
    (hy : Function.Injective y) :
    oneRowQuotient r (m + 1) y = ∑ i : Fin (r + 1),
      ((descPochhammer K (r + 1)).eval (y i) / ∏ j ∈ univ.erase i, (y i - y j)) *
        (descPochhammer K m).eval (y i - (r + 1 : ℕ)) := by
  rw [oneRowQuotient_eq_dividedDifference r (m + 1) y hy]
  apply sum_congr rfl
  intro i _
  rw [show r + (m + 1) = (r + 1) + m by omega, descPochhammer_eval_add]
  ring

end MO313612Probe

end

section

open Finset PowerSeries
open scoped PowerSeries

namespace MO313612Specialization

section Universal

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Coefficients of the unit-constant solution of the power-sum differential equation.
Index zero in q denotes the first power sum. -/
noncomputable def powerSumCoeff (q : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 =>
    algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) *
      ∑ i ∈ range (n + 1), q i * powerSumCoeff q (n - i)
termination_by n => n
decreasing_by exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)

noncomputable def powerSumSolution (q : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk (powerSumCoeff q)

private theorem inverseSucc_mul (n : ℕ) :
    algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
  rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀, map_one]
  exact_mod_cast Nat.succ_ne_zero n

theorem powerSumSolution_constantCoeff (q : ℕ → A) :
    PowerSeries.constantCoeff (powerSumSolution q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, powerSumSolution, PowerSeries.coeff_mk, powerSumCoeff]

theorem powerSumSolution_derivative (q : ℕ → A) :
    d⁄dX A (powerSumSolution q) = PowerSeries.mk q * powerSumSolution q := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [powerSumSolution, PowerSeries.coeff_mk]
  rw [powerSumCoeff]
  have hCast : (n : A) + 1 = ((n + 1 : ℕ) : A) := (Nat.cast_add_one n).symm
  rw [mul_right_comm, hCast, inverseSucc_mul, one_mul]

theorem powerSumSolution_unique (q : ℕ → A) (f : A⟦X⟧)
    (h₀ : PowerSeries.constantCoeff f = 1) (hd : d⁄dX A f = PowerSeries.mk q * f) :
    f = powerSumSolution q := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, h₀, powerSumSolution_constantCoeff]
    | succ n =>
      have hCoeff (g : A⟦X⟧) (hg : d⁄dX A g = PowerSeries.mk q * g) :
          PowerSeries.coeff (n + 1) g * ((n + 1 : ℕ) : A) =
            ∑ i ∈ range (n + 1), q i * PowerSeries.coeff (n - i) g := by
        have ht := congrArg (PowerSeries.coeff n) hg
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ht
        simpa using ht
      have heq := (hCoeff f hd).trans <| Eq.trans (sum_congr rfl fun i _ => by
        rw [ih (n - i) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _))])
        (hCoeff _ (powerSumSolution_derivative q)).symm
      have hScaled := congrArg
        (fun t : A => t * algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹)) heq
      have hInv : ((n + 1 : ℕ) : A) *
          algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) = 1 := by
        rw [mul_comm, inverseSucc_mul]
      simpa only [mul_assoc, hInv, mul_one] using hScaled

/-- The coefficients are actual polynomials in the independent formal power-sum coordinates. -/
noncomputable def universalGenerator : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  powerSumSolution MvPolynomial.X

theorem map_universalGenerator (q : ℕ → A) :
    PowerSeries.map (MvPolynomial.aeval q).toRingHom universalGenerator =
      powerSumSolution q := by
  ext n
  simp only [PowerSeries.coeff_map, universalGenerator, powerSumSolution, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [powerSumCoeff]
    | succ n =>
      change MvPolynomial.aeval q (powerSumCoeff MvPolynomial.X (n + 1)) =
        powerSumCoeff q (n + 1)
      rw [powerSumCoeff, powerSumCoeff, map_mul, AlgHom.commutes, map_sum]
      refine congrArg
        (fun t : A => algebraMap ℚ A (((n + 1 : ℕ) : ℚ)⁻¹) * t) (sum_congr rfl ?_)
      intro i _
      rw [map_mul, MvPolynomial.aeval_X]
      exact congrArg (fun t : A => q i * t)
        (ih (n - i) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)))

end Universal

section Product

variable {A : Type*} [CommRing A] [Algebra ℚ A]

noncomputable def geometric (a : A) : A⟦X⟧ :=
  PowerSeries.mk fun k => a ^ k

noncomputable def linearFactor (a : A) : A⟦X⟧ := 1 - PowerSeries.C a * PowerSeries.X

@[simp] theorem geometric_constantCoeff (a : A) : PowerSeries.constantCoeff (geometric a) = 1 := by
  simp [geometric]

@[simp] theorem linearFactor_constantCoeff (a : A) : PowerSeries.constantCoeff (linearFactor a) = 1 := by
  simp [linearFactor]

theorem linearFactor_mul_geometric (a : A) : linearFactor a * geometric a = 1 := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    unfold linearFactor
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    rw [← pow_one (PowerSeries.X : A⟦X⟧), PowerSeries.coeff_X_pow_mul]
    simp [geometric, PowerSeries.coeff_mk, PowerSeries.coeff_one, pow_succ']

theorem derivative_linearFactor (a : A) :
    d⁄dX A (linearFactor a) = -(PowerSeries.C a) := by
  simp [linearFactor, Derivation.leibniz, smul_eq_mul]

theorem derivative_geometric (a : A) :
    d⁄dX A (geometric a) = PowerSeries.C a * geometric a ^ 2 := by
  have h := congrArg (d⁄dX A) (linearFactor_mul_geometric a)
  rw [Derivation.leibniz, derivative_linearFactor, PowerSeries.derivative_one] at h
  simp only [smul_eq_mul] at h
  have hm : linearFactor a * d⁄dX A (geometric a) = PowerSeries.C a * geometric a := by
    linear_combination h
  calc
    _ = geometric a * (linearFactor a * d⁄dX A (geometric a)) := by
      rw [← mul_assoc, mul_comm (geometric a), linearFactor_mul_geometric, one_mul]
    _ = _ := by rw [hm]; ring

noncomputable def ratioFactor (a b : A) : A⟦X⟧ :=
  linearFactor b * geometric a

noncomputable def factorLogDerivative (a b : A) : A⟦X⟧ :=
  PowerSeries.C a * geometric a - PowerSeries.C b * geometric b

theorem ratioFactor_derivative (a b : A) :
    d⁄dX A (ratioFactor a b) = factorLogDerivative a b * ratioFactor a b := by
  unfold ratioFactor factorLogDerivative
  rw [Derivation.leibniz, derivative_geometric, derivative_linearFactor]
  simp only [smul_eq_mul]
  have h : geometric b * linearFactor b = 1 := by
    rw [mul_comm, linearFactor_mul_geometric]
  linear_combination (PowerSeries.C b * geometric a) * h

theorem derivative_prod_of_log {ι : Type*} (s : Finset ι) (f l : ι → A⟦X⟧)
    (h : ∀ i, d⁄dX A (f i) = l i * f i) :
    d⁄dX A (∏ i ∈ s, f i) = (∑ i ∈ s, l i) * (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, Derivation.leibniz, h, ih, smul_eq_mul]
    ring

/-- The power sums of the translated variables with the translated zero configuration subtracted. -/
def finiteShiftedPowers {ι : Type*} (s : Finset ι) (a b : ι → A) (k : ℕ) : A :=
  ∑ i ∈ s, (a i ^ (k + 1) - b i ^ (k + 1))

theorem powerSumSolution_eq_finiteProduct {ι : Type*} (s : Finset ι) (a b : ι → A) :
    powerSumSolution (finiteShiftedPowers s a b) = ∏ i ∈ s, ratioFactor (a i) (b i) := by
  symm
  apply powerSumSolution_unique
  · simp [ratioFactor, map_prod]
  · rw [derivative_prod_of_log _ _ _ (fun i => ratioFactor_derivative (a i) (b i))]
    congr 1
    ext n
    simp only [map_sum, factorLogDerivative, map_sub, PowerSeries.coeff_C_mul, geometric, PowerSeries.coeff_mk,
      finiteShiftedPowers]
    simp only [pow_succ']


/-- Okounkov–Olshanski (1.12), with the i=1 coordinate represented by Fin index zero. -/
def originalShiftedPowers {r : ℕ} (x : Fin r → A) : ℕ → A :=
  finiteShiftedPowers univ
    (fun i : Fin r => x i - ((i.val + 1 : ℕ) : A))
    (fun i => -((i.val + 1 : ℕ) : A))

/-- The universal coefficients, evaluated in the original shifted powers, give the
finite-variable generating product with inverse factors interpreted in formal power series. -/
theorem map_originalShiftedPowers {r : ℕ} (x : Fin r → A) :
    PowerSeries.map (MvPolynomial.aeval (originalShiftedPowers x)).toRingHom
        universalGenerator =
      ∏ i : Fin r, ratioFactor (x i - ((i.val + 1 : ℕ) : A)) (-((i.val + 1 : ℕ) : A)) := by
  rw [map_universalGenerator]
  exact powerSumSolution_eq_finiteProduct univ _ _

/-- The numerator and denominator factors used in the original reciprocal variable expansion. -/
theorem originalRatioFactor_mul_denominator (a b : A) :
    ratioFactor (a - b) (-b) * (1 + PowerSeries.C (b - a) * PowerSeries.X) =
      1 + PowerSeries.C b * PowerSeries.X := by
  have hd : (1 + PowerSeries.C (b - a) * PowerSeries.X : A⟦X⟧) = linearFactor (a - b) := by
    simp [linearFactor, map_sub]
    ring
  rw [hd, ratioFactor, mul_assoc, mul_comm (geometric _), linearFactor_mul_geometric, mul_one]
  simp [linearFactor]

end Product

/-- The first power sum is one and all higher power sums vanish. -/
def firstPowerOnly (n : ℕ) : ℚ := if n = 0 then 1 else 0

theorem specialize_firstPowerOnly :
    PowerSeries.map (MvPolynomial.aeval firstPowerOnly).toRingHom universalGenerator =
      PowerSeries.exp ℚ := by
  rw [map_universalGenerator]
  symm
  apply powerSumSolution_unique
  · simp
  · have hc : PowerSeries.mk firstPowerOnly = 1 := by
      ext n
      simp [firstPowerOnly, PowerSeries.coeff_one]
    simp [hc, PowerSeries.derivative_exp]

end MO313612Specialization

end

section
namespace MO313612Probe

open Finset PowerSeries MO313612Specialization

section Inversion

variable {A B : Type*} [Ring A] [Ring B]

/-- Invert the unit-triangular Stirling transform in any coefficient ring. -/
noncomputable def inverseStirling (c : ℕ → A) : ℕ → A :=
  Nat.lt_wfRel.wf.fix fun n previous =>
    c n - ∑ k : Fin n, previous k k.isLt * (Nat.stirlingSecond n k : A)

theorem inverseStirling_eq (c : ℕ → A) (n : ℕ) :
    inverseStirling c n = c n -
      ∑ k ∈ range n, inverseStirling c k * (Nat.stirlingSecond n k : A) := by
  conv_lhs => rw [inverseStirling, WellFounded.fix_eq]
  simp only [← Fin.sum_univ_eq_sum_range]
  rfl

theorem inverseStirling_unique (c u : ℕ → A)
    (hu : ∀ n, ∑ k ∈ range (n + 1), u k * (Nat.stirlingSecond n k : A) = c n) :
    inverseStirling c = u := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [inverseStirling_eq]
    rw [← hu n, sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, mul_one]
    have hSum : (∑ k ∈ range n, inverseStirling c k * (Nat.stirlingSecond n k : A)) =
        ∑ k ∈ range n, u k * (Nat.stirlingSecond n k : A) := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [hSum, add_sub_cancel_left]

theorem map_inverseStirling (φ : A →+* B) (c : ℕ → A) (n : ℕ) :
    φ (inverseStirling c n) = inverseStirling (fun k => φ (c k)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [inverseStirling_eq, inverseStirling_eq, map_sub, map_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [map_mul, map_natCast, ih k (mem_range.mp hk)]

end Inversion

/-- The universal shifted complete functions, expressed in the shifted power-sum coordinates. -/
noncomputable def universalRowTail : ℕ → MvPolynomial ℕ ℚ :=
  inverseStirling fun n => PowerSeries.coeff (n + 1) universalGenerator

theorem universalRowTail_firstPowerOnly (n : ℕ) :
    (MvPolynomial.aeval firstPowerOnly) (universalRowTail n) = specializedRowTail n := by
  have hMap :
      (fun k => (MvPolynomial.aeval firstPowerOnly)
        (PowerSeries.coeff (k + 1) universalGenerator)) =
        (fun k => (((k + 1).factorial : ℚ)⁻¹)) := by
    funext k
    have h := congrArg (PowerSeries.coeff (k + 1)) specialize_firstPowerOnly
    simpa [PowerSeries.coeff_map, PowerSeries.coeff_exp] using h
  have hInv : inverseStirling (fun k => (((k + 1).factorial : ℚ)⁻¹)) = specializedRowTail := by
    apply inverseStirling_unique
    intro k
    rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, mul_one, specializedRowTail_eq k]
    ring
  unfold universalRowTail
  change (MvPolynomial.aeval firstPowerOnly).toRingHom (inverseStirling _ n) = _
  rw [map_inverseStirling]
  exact congrFun (hMap ▸ hInv) n

end MO313612Probe

end

section
namespace MO313612Probe

open Finset
open MO313612Specialization
open scoped PowerSeries

section Rational

variable {K : Type*} [Field K]

/-- Residue of the normalized shifted rational product, at the original shifted coordinate. -/
noncomputable def shiftedResidue (r : ℕ) (b : Fin (r + 1) → K) (i : Fin (r + 1)) : K :=
  (descPochhammer K (r + 1)).eval (b i + (r + 1 : ℕ)) /
    ∏ j ∈ univ.erase i, (b i - b j)

theorem shifted_fraction_decomposition (r : ℕ) (b : Fin (r + 1) → K)
    (hb : Function.Injective b) (t : K) (ht : t ≠ 0)
    (hden : ∀ i, 1 - b i * t ≠ 0) :
    (∏ i : Fin (r + 1), (1 + ((i.val + 1 : ℕ) : K) * t) / (1 - b i * t)) =
      1 + t * ∑ i : Fin (r + 1), shiftedResidue r b i / (1 - b i * t) := by
  let y : Fin (r + 1) → K := fun i => b i + (r + 1 : ℕ)
  let z : K := t⁻¹ + (r + 1 : ℕ)
  have hy : Function.Injective y := fun i j hij => hb (add_right_cancel hij)
  have hsubtract (i : Fin (r + 1)) : z - y i = t⁻¹ * (1 - b i * t) := by
    dsimp [z, y]
    field_simp [ht] <;> ring
  have hz (i : Fin (r + 1)) : z ≠ y i := by
    apply sub_ne_zero.mp
    rw [hsubtract]
    exact mul_ne_zero (inv_ne_zero ht) (hden i)
  have hfact (i : Fin (r + 1)) :
      z - ((r - i.val : ℕ) : K) =
        t⁻¹ * (1 + ((i.val + 1 : ℕ) : K) * t) := by
    dsimp [z]
    have hi : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    push_cast
    field_simp [ht] <;> ring
  have hnum : (descPochhammer K (r + 1)).eval z =
      (t⁻¹) ^ (r + 1) * ∏ i : Fin (r + 1), (1 + ((i.val + 1 : ℕ) : K) * t) := by
    rw [descPochhammer_eval_eq_prod_range,
      ← Finset.prod_range_reflect (fun j => z - (j : K)) (r + 1)]
    simp only [Nat.add_sub_cancel]
    rw [← Fin.prod_univ_eq_prod_range
      (fun j : ℕ => z - ((r - j : ℕ) : K)) (r + 1)]
    simp_rw [hfact]
    rw [Finset.prod_mul_distrib]
    simp
  have hdprod : (∏ i : Fin (r + 1), (z - y i)) =
      (t⁻¹) ^ (r + 1) * ∏ i : Fin (r + 1), (1 - b i * t) := by
    simp_rw [hsubtract]
    rw [Finset.prod_mul_distrib]
    simp
  have hres (i : Fin (r + 1)) :
      (descPochhammer K (r + 1)).eval (y i) /
        (∏ j ∈ univ.erase i, (y i - y j)) = shiftedResidue r b i := by
    unfold shiftedResidue
    have hsub (j : Fin (r + 1)) : y i - y j = b i - b j := by dsimp [y]; ring
    simp_rw [hsub]
    rfl
  calc
    _ = (descPochhammer K (r + 1)).eval z / (∏ i, (z - y i)) := by
      rw [Finset.prod_div_distrib, hnum, hdprod,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero ht))]
    _ = 1 + ∑ i : Fin (r + 1), shiftedResidue r b i / (z - y i) := by
      rw [shiftedRational_decompose r y hy z hz]
      simp_rw [hres]
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hsubtract]
      field_simp [ht, hden i] <;> ring

end Rational

section Formal

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem shifted_formal_fraction_decomposition (r : ℕ) (b : Fin (r + 1) → K)
    (hb : Function.Injective b) :
    (∏ i : Fin (r + 1), ratioFactor (b i) (-((i.val + 1 : ℕ) : K))) =
      1 + PowerSeries.X *
        ∑ i : Fin (r + 1), PowerSeries.C (shiftedResidue r b i) * geometric (b i) := by
  let E := FractionRing (K⟦X⟧)
  let I : K⟦X⟧ →+* E := algebraMap (K⟦X⟧) E
  let g : K →+* E := I.comp PowerSeries.C
  let t : E := I PowerSeries.X
  let bE : Fin (r + 1) → E := fun i => g (b i)
  have hI : Function.Injective I := IsFractionRing.injective (K⟦X⟧) E
  have hg : Function.Injective g := hI.comp PowerSeries.C_injective
  have ht : t ≠ 0 := fun h => PowerSeries.X_ne_zero (hI (h.trans (map_zero I).symm))
  have hlin (a : K) : I (linearFactor a) = 1 - g a * t := by
    simp [linearFactor, g, t]
  have hne (a : K) : 1 - g a * t ≠ 0 := by
    rw [← hlin]
    intro h
    have h' := hI (h.trans (map_zero I).symm)
    have hz := congrArg PowerSeries.constantCoeff h'
    simpa using hz
  have hgeom (a : K) : I (geometric a) = (1 - g a * t)⁻¹ := by
    have h := congrArg I (linearFactor_mul_geometric a)
    rw [map_mul, map_one, hlin] at h
    rw [← one_div, eq_div_iff (hne a)]
    exact (mul_comm (I (geometric a)) (1 - g a * t)).trans h
  have hres (i : Fin (r + 1)) :
      g (shiftedResidue r b i) = shiftedResidue r bE i := by
    simp only [shiftedResidue, descPochhammer_eval_eq_prod_range, map_div₀, map_prod,
      map_sub, map_add, map_natCast, bE]
  apply hI
  simp only [map_prod, map_sum, map_add, map_mul, map_one]
  have hrat (i : Fin (r + 1)) :
      I (ratioFactor (b i) (-((i.val + 1 : ℕ) : K))) =
        (1 + ((i.val + 1 : ℕ) : E) * t) / (1 - bE i * t) := by
    rw [ratioFactor, map_mul, hlin, hgeom, div_eq_mul_inv]
    simp only [map_neg, map_natCast, bE]
    ring
  have hterm (i : Fin (r + 1)) :
      I (PowerSeries.C (shiftedResidue r b i)) * I (geometric (b i)) =
        shiftedResidue r bE i / (1 - bE i * t) := by
    change g (shiftedResidue r b i) * I (geometric (b i)) = _
    rw [hres, hgeom, div_eq_mul_inv]
  simp_rw [hrat, hterm]
  exact shifted_fraction_decomposition r bE (hg.comp hb) t ht (fun i => hne (b i))

/-- The coefficient of index m+1 of the finite shifted-power product. -/
theorem shifted_formal_fraction_coeff (r m : ℕ) (b : Fin (r + 1) → K)
    (hb : Function.Injective b) :
    PowerSeries.coeff (m + 1)
      (∏ i : Fin (r + 1), ratioFactor (b i) (-((i.val + 1 : ℕ) : K))) =
      ∑ i : Fin (r + 1), shiftedResidue r b i * (b i)^m := by
  rw [shifted_formal_fraction_decomposition r b hb]
  simp [map_sum, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, geometric,
    PowerSeries.coeff_one, PowerSeries.coeff_mk]

/-- The product coefficient is the Stirling transform of the original one-row quotients. -/
theorem shifted_formal_fraction_coeff_eq_stirling (r m : ℕ)
    (b : Fin (r + 1) → K) (hb : Function.Injective b) :
    PowerSeries.coeff (m + 1)
      (∏ i : Fin (r + 1), ratioFactor (b i) (-((i.val + 1 : ℕ) : K))) =
      ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) *
        ((descendingAlternant r (j + 1) (fun i => b i + (r + 1 : ℕ))) /
          descendingAlternant r 0 (fun i => b i + (r + 1 : ℕ))) := by
  let y : Fin (r + 1) → K := fun i => b i + (r + 1 : ℕ)
  have hy : Function.Injective y := fun i j hij => hb (add_right_cancel hij)
  have hs (i : Fin (r + 1)) : y i - ((r + 1 : ℕ) : K) = b i := by simp [y]
  have hd (i j : Fin (r + 1)) : y i - y j = b i - b j := by dsimp [y]; ring
  have hres (i : Fin (r + 1)) :
      (descPochhammer K (r + 1)).eval (y i) /
        (∏ j ∈ univ.erase i, (y i - y j)) = shiftedResidue r b i := by
    unfold shiftedResidue
    simp_rw [hd]
    rfl
  have hquot (j : ℕ) :
      descendingAlternant r (j + 1) y / descendingAlternant r 0 y =
        ∑ i : Fin (r + 1), shiftedResidue r b i * (descPochhammer K j).eval (b i) := by
    rw [descendingQuotient_eq_oneRowQuotient, oneRowQuotient_eq_residue_sum r j y hy]
    simp_rw [hs, hres]
  rw [shifted_formal_fraction_coeff r m b hb]
  change _ = ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : K) *
    (descendingAlternant r (j + 1) y / descendingAlternant r 0 y)
  simp_rw [power_eq_stirling_descPochhammer m, hquot, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Formal

end MO313612Probe

end

section

namespace MO313612Probe

open Finset PowerSeries MO313612Specialization
open scoped PowerSeries

variable {K : Type*} [Field K]

noncomputable def shiftNode (r : ℕ) (y : Fin (r + 1) → K) (i : Fin (r + 1)) : K :=
  y i - (r + 1 : ℕ)

noncomputable def shiftResidue (r : ℕ) (y : Fin (r + 1) → K) (i : Fin (r + 1)) : K :=
  (descPochhammer K (r + 1)).eval (y i) / ∏ j ∈ univ.erase i, (y i - y j)

noncomputable def residueSeries (r : ℕ) (y : Fin (r + 1) → K) : K⟦X⟧ :=
  1 + PowerSeries.X *
    ∑ i, PowerSeries.C (shiftResidue r y i) * geometric (shiftNode r y i)

theorem residueSeries_coeff_transform (r n : ℕ) (y : Fin (r + 1) → K)
    (hy : Function.Injective y) :
    PowerSeries.coeff (n + 1) (residueSeries r y) =
      ∑ k ∈ range (n + 1), oneRowQuotient r (k + 1) y * (Nat.stirlingSecond n k : K) := by
  simp only [residueSeries, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false,
    zero_add, PowerSeries.coeff_succ_X_mul, map_sum, PowerSeries.coeff_C_mul,
    geometric, PowerSeries.coeff_mk]
  calc
    _ = ∑ i : Fin (r + 1), ∑ k ∈ range (n + 1),
        shiftResidue r y i * ((Nat.stirlingSecond n k : K) *
          (descPochhammer K k).eval (shiftNode r y i)) := by
      apply sum_congr rfl
      intro i _
      rw [power_eq_stirling_descPochhammer n (shiftNode r y i), mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [oneRowQuotient_eq_residue_sum r k y hy, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold shiftResidue shiftNode
      ring

theorem inverseStirling_residueSeries (r n : ℕ) (y : Fin (r + 1) → K)
    (hy : Function.Injective y) :
    inverseStirling (fun k => PowerSeries.coeff (k + 1) (residueSeries r y)) n =
      oneRowQuotient r (n + 1) y := by
  apply congrFun (inverseStirling_unique _ _ ?_) n
  intro k
  exact (residueSeries_coeff_transform r k y hy).symm

variable [Algebra ℚ K]

/-- The ordinary coordinate in the original (descending-column) shifted Schur determinant. -/
noncomputable def ordinaryNodes (r : ℕ) (x : Fin (r + 1) → K) : Fin (r + 1) → K :=
  fun i => x i + (r : K) - (i.val : K)

theorem universalRowTail_originalCoordinates (r n : ℕ) (x : Fin (r + 1) → K)
    (hy : Function.Injective (ordinaryNodes r x)) :
    (MvPolynomial.aeval (originalShiftedPowers x)) (universalRowTail n) =
      descendingAlternant r (n + 1) (ordinaryNodes r x) /
        descendingAlternant r 0 (ordinaryNodes r x) := by
  let y := ordinaryNodes r x
  let b : Fin (r + 1) → K := fun i => x i - ((i.val + 1 : ℕ) : K)
  have hyb (i : Fin (r + 1)) : y i = b i + ((r + 1 : ℕ) : K) := by
    simp only [y, ordinaryNodes, b, Nat.cast_add, Nat.cast_one]
    ring
  have hb : Function.Injective b := by
    intro i j h
    apply hy
    change y i = y j
    rw [hyb, hyb, h]
  have hRes (i : Fin (r + 1)) : shiftedResidue r b i = shiftResidue r y i := by
    have hSub (j : Fin (r + 1)) : y i - y j = b i - b j := by rw [hyb, hyb]; ring
    simp only [shiftedResidue, shiftResidue, hSub, ← hyb]
  have hNode (i : Fin (r + 1)) : shiftNode r y i = b i := by
    rw [shiftNode, hyb, add_sub_cancel_right]
  have hGen : PowerSeries.map (MvPolynomial.aeval (originalShiftedPowers x)).toRingHom
      universalGenerator = residueSeries r y := by
    rw [map_originalShiftedPowers, show (∏ i, ratioFactor (x i - ((i.val + 1 : ℕ) : K))
      (-((i.val + 1 : ℕ) : K))) = ∏ i, ratioFactor (b i) (-((i.val + 1 : ℕ) : K)) by rfl,
      shifted_formal_fraction_decomposition r b hb]
    simp [residueSeries, ← hRes, hNode]
  rw [descendingQuotient_eq_oneRowQuotient]
  unfold universalRowTail
  change (MvPolynomial.aeval (originalShiftedPowers x)).toRingHom (inverseStirling _ n) = _
  rw [map_inverseStirling]
  have hSeq :
      (fun j => (MvPolynomial.aeval (originalShiftedPowers x)).toRingHom
        (PowerSeries.coeff (j + 1) universalGenerator)) =
      fun j => PowerSeries.coeff (j + 1) (residueSeries r y) := by
    funext j
    simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff (j + 1)) hGen
  rw [hSeq, inverseStirling_residueSeries r n y hy]

end MO313612Probe

end

section
namespace MO313612Probe

open Finset PowerSeries
open scoped PowerSeries

noncomputable def expFactor (j k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.exp ℚ ^ j * factorialSeries k

theorem expPowTerm (j n : ℕ) (x : ℝ) :
    (↑(PowerSeries.coeff n (PowerSeries.exp ℚ ^ j)) : ℝ) * x ^ n =
      ((j : ℝ) * x) ^ n / (n.factorial : ℝ) := by
  rw [PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  push_cast
  rw [mul_pow]
  ring

theorem factorialSeries_real_term (k n : ℕ) (x : ℝ) :
    (↑(PowerSeries.coeff n (factorialSeries k)) : ℝ) * x ^ n =
      factorialTerm k n x := by
  simp only [factorialSeries, PowerSeries.coeff_mk, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
    Rat.cast_natCast, factorialTerm]
  ring

theorem expFactorTerm (j k n : ℕ) (x : ℝ) :
    (↑(PowerSeries.coeff n (expFactor j k)) : ℝ) * x ^ n =
      ∑ p ∈ Finset.antidiagonal n,
        (((j : ℝ) * x) ^ p.1 / (p.1.factorial : ℝ)) * factorialTerm k p.2 x := by
  unfold expFactor
  rw [PowerSeries.coeff_mul, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [← expPowTerm, ← factorialSeries_real_term, Rat.cast_mul,
    ← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

theorem expFactor_summable_and_sum (j k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n => (↑(PowerSeries.coeff n (expFactor j k)) : ℝ) * x ^ n) ∧
    (∑' n, (↑(PowerSeries.coeff n (expFactor j k)) : ℝ) * x ^ n) =
      Real.exp ((j : ℝ) * x) * factorialSum k x := by
  let e (n : ℕ) : ℝ := ((j : ℝ) * x) ^ n / (n.factorial : ℝ)
  let f (n : ℕ) : ℝ := factorialTerm k n x
  let cv (n : ℕ) : ℝ := ∑ p ∈ Finset.antidiagonal n, e p.1 * f p.2
  have hENonnegative (n : ℕ) : 0 ≤ e n := by unfold e; positivity
  have hE : Summable e := Real.summable_pow_div_factorial ((j : ℝ) * x)
  have hF : Summable f := factorialTerm_summable k hx
  have he : Summable (fun n => ‖e n‖) := by
    simpa only [Real.norm_of_nonneg (hENonnegative _)] using hE
  have hf : Summable (fun n => ‖f n‖) := by
    change Summable (fun n => ‖factorialTerm k n x‖)
    simpa only [Real.norm_of_nonneg (factorialTerm_nonneg k _ hx)] using hF
  have hcv : Summable cv := summable_sum_mul_antidiagonal_of_summable_norm' he hE hf hF
  have hTerm (n : ℕ) :
      (↑(PowerSeries.coeff n (expFactor j k)) : ℝ) * x ^ n = cv n := expFactorTerm j k n x
  have hExp : (∑' n, e n) = Real.exp ((j : ℝ) * x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((j : ℝ) * x)).symm
  refine ⟨hcv.congr (fun n => (hTerm n).symm), ?_⟩
  calc
    _ = ∑' n, cv n := tsum_congr hTerm
    _ = (∑' n, e n) * ∑' n, f n :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm he hf).symm
    _ = _ := congrArg (fun a => a * factorialSum k x) hExp

theorem no_expFactor_relation
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℚ)
    (hS : S.Nonempty) (hc : ∀ p ∈ S, c p ≠ 0) :
    (∑ p ∈ S, PowerSeries.C (c p) * expFactor p.1 p.2) ≠ 0 := by
  intro hZero
  apply no_factorialSum_relation S (fun p => (c p : ℝ)) hS
    (fun p hp => Rat.cast_ne_zero.mpr (hc p hp))
  intro x hx
  have hs (p : ℕ × ℕ) :=
    (expFactor_summable_and_sum p.1 p.2 hx).1.mul_left (c p : ℝ)
  have hv (p : ℕ × ℕ) :
      (↑(c p) : ℝ) * (Real.exp (↑p.1 * x) * factorialSum p.2 x) =
        ∑' n, (c p : ℝ) * ((↑(PowerSeries.coeff n (expFactor p.1 p.2)) : ℝ) * x ^ n) := by
    rw [tsum_mul_left, (expFactor_summable_and_sum p.1 p.2 hx).2]
  simp_rw [hv]
  rw [← Summable.tsum_finsetSum (fun p _ => hs p)]
  have h (n : ℕ) : ∑ p ∈ S, (↑(c p) : ℝ) *
      ((↑(PowerSeries.coeff n (expFactor p.1 p.2)) : ℝ) * x ^ n) = 0 := by
    have hCoeff := congrArg (PowerSeries.coeff n) hZero
    simp only [map_sum, coeff_C_mul, map_zero] at hCoeff
    simp_rw [← mul_assoc, ← Rat.cast_mul]
    rw [← sum_mul, ← Rat.cast_sum, hCoeff, Rat.cast_zero, zero_mul]
  simp [h]

theorem no_polynomial_factorial_relation
    (d : ℕ) (p : ℕ → Polynomial ℚ) (hd : p d ≠ 0) :
    (∑ k ∈ range (d + 1), Polynomial.aeval (PowerSeries.exp ℚ) (p k) *
      factorialSeries k) ≠ 0 := by
  let M := (range (d + 1)).sup fun k => (p k).natDegree
  have hm (k : ℕ) (hk : k ∈ range (d + 1)) : (p k).natDegree < M + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (p k).natDegree) hk)
  let T := (range (M + 1)).product (range (d + 1))
  let c : ℕ × ℕ → ℚ := fun a => (p a.2).coeff a.1
  let S := T.filter fun a => c a ≠ 0
  have hPair : ((p d).natDegree, d) ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (hm d (self_mem_range_succ d)),
      self_mem_range_succ d⟩, ?_⟩
    change (p d).coeff (p d).natDegree ≠ 0
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hd
  have hSame :
      (∑ k ∈ range (d + 1), Polynomial.aeval (PowerSeries.exp ℚ) (p k) * factorialSeries k) =
        ∑ a ∈ S, PowerSeries.C (c a) * expFactor a.1 a.2 := by
    have hTerm (k : ℕ) (hk : k ∈ range (d + 1)) :
        Polynomial.aeval (PowerSeries.exp ℚ) (p k) * factorialSeries k =
          ∑ j ∈ range (M + 1), PowerSeries.C ((p k).coeff j) * expFactor j k := by
      rw [Polynomial.aeval_eq_sum_range' (hm k hk), sum_mul]
      apply sum_congr rfl
      intro j _
      simp [Algebra.smul_def, expFactor, mul_assoc]
    calc
      _ = ∑ k ∈ range (d + 1), ∑ j ∈ range (M + 1),
          PowerSeries.C ((p k).coeff j) * expFactor j k := by
        exact sum_congr rfl hTerm
      _ = ∑ a ∈ T, PowerSeries.C (c a) * expFactor a.1 a.2 := by
        change _ = ∑ a ∈ range (M + 1) ×ˢ range (d + 1),
          PowerSeries.C (c a) * expFactor a.1 a.2
        rw [Finset.sum_product_right]
      _ = _ := by
        change _ = ∑ a ∈ T.filter (fun a => c a ≠ 0), PowerSeries.C (c a) * expFactor a.1 a.2
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hc : c j = 0 <;> simp [hc]
  rw [hSame]
  exact no_expFactor_relation S c ⟨_, hPair⟩ fun a ha => (mem_filter.mp ha).2

end MO313612Probe

end

section
namespace MO313612Probe

open PowerSeries
open scoped PowerSeries

/-- The descending factorial polynomial evaluated at the ordinary derivative. -/
noncomputable def fallingDerivative (f : ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => f
  | k + 1 => d⁄dX ℚ (fallingDerivative f k) - PowerSeries.C (k : ℚ) * fallingDerivative f k

theorem derivative_exp_power (k : ℕ) :
    d⁄dX ℚ (PowerSeries.exp ℚ ^ k) = PowerSeries.C (k : ℚ) * PowerSeries.exp ℚ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, PowerSeries.derivative_exp, ih, Nat.cast_add_one,
      map_add, map_one]
    simp only [smul_eq_mul]
    ring

theorem fallingDerivative_pullback (f : ℚ⟦X⟧) (k : ℕ) :
    PowerSeries.exp ℚ ^ k * (((d⁄dX ℚ)^[k]) f).subst expSub =
      fallingDerivative (f.subst expSub) k := by
  induction k with
  | zero => simp [fallingDerivative]
  | succ k ih =>
    rw [fallingDerivative, ← ih, Derivation.leibniz, derivative_exp_power,
      PowerSeries.derivative_subst expSub_hasSubst, derivative_expSub, Function.iterate_succ_apply',
      pow_succ]
    simp only [smul_eq_mul]
    ring

noncomputable def powerSeriesDerivativeEnd : Module.End ℚ ℚ⟦X⟧ :=
  (d⁄dX ℚ).toLinearMap

theorem fallingDerivative_eq_aeval (f : ℚ⟦X⟧) (k : ℕ) :
    fallingDerivative f k =
      Polynomial.aeval powerSeriesDerivativeEnd (descPochhammer ℚ k) f := by
  induction k with
  | zero => simp [fallingDerivative]
  | succ k ih =>
    have hp : descPochhammer ℚ (k + 1) =
        (Polynomial.X - (k : Polynomial ℚ)) * descPochhammer ℚ k := by
      rw [descPochhammer_succ_right, mul_comm]
    rw [fallingDerivative, ih, hp, map_mul, map_sub,
      Polynomial.aeval_X, map_natCast, Module.End.mul_apply, LinearMap.sub_apply]
    simp [powerSeriesDerivativeEnd, nsmul_eq_mul]

theorem fallingDerivative_expand (f : ℚ⟦X⟧) (k d : ℕ) (hkd : k ≤ d) :
    fallingDerivative f k =
      ∑ i ∈ Finset.range (d + 1), PowerSeries.C ((descPochhammer ℚ k).coeff i) *
        ((d⁄dX ℚ)^[i]) f := by
  have hdeg : (descPochhammer ℚ k).natDegree < d + 1 := by
    simpa only [descPochhammer_natDegree] using Nat.lt_succ_of_le hkd
  rw [fallingDerivative_eq_aeval, Polynomial.aeval_eq_sum_range' hdeg powerSeriesDerivativeEnd]
  simp [LinearMap.sum_apply, Module.End.pow_apply, powerSeriesDerivativeEnd, Algebra.smul_def]

end MO313612Probe

end

section
-- and DFiniteNormalization.
namespace MO313612Probe

open Finset PowerSeries
open scoped PowerSeries

theorem aeval_translate_expSub (p : Polynomial ℚ) :
    Polynomial.aeval (PowerSeries.exp ℚ) (p.comp (Polynomial.X - 1)) =
      (p : ℚ⟦X⟧).subst expSub := by
  rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, map_one]
  exact (PowerSeries.subst_coe expSub_hasSubst p).symm

/-- A series whose exponential pullback is the factorial series cannot satisfy
a nonzero polynomial differential equation. -/
theorem no_pullback_ode (f : ℚ⟦X⟧) (hf : f.subst expSub = factorialSeries 0)
    (d : ℕ) (p : ℕ → Polynomial ℚ) (hp : p d ≠ 0) :
    (∑ k ∈ range (d+1), (p k : ℚ⟦X⟧) * (d⁄dX ℚ)^[k] f) ≠ 0 := by
  intro h
  let E := PowerSeries.exp ℚ
  let B (k : ℕ) := (p k).comp (Polynomial.X - 1) * Polynomial.X^(d-k)
  let Q (i : ℕ) := ∑ k ∈ range (d+1),
    B k * Polynomial.C ((descPochhammer ℚ k).coeff i)
  have hTop : (descPochhammer ℚ d).coeff d = 1 := by
    have hm : (descPochhammer ℚ d).leadingCoeff = 1 := monic_descPochhammer ℚ d
    rwa [← Polynomial.coeff_natDegree, descPochhammer_natDegree] at hm
  have hQ : Q d = (p d).comp (Polynomial.X - 1) := by
    dsimp [Q]
    rw [Finset.sum_eq_single d]
    · simp [B, hTop]
    · intro k hk hkd
      have hlt : k < d := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hk)) hkd
      have hZero : (descPochhammer ℚ k).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [descPochhammer_natDegree] using hlt)
      simp [hZero]
    · exact fun hMiss => False.elim (hMiss (self_mem_range_succ d))
  have hQne : Q d ≠ 0 := by
    rw [hQ]
    simpa [sub_eq_add_neg] using
      (Polynomial.comp_X_add_C_ne_zero_iff (p := p d) (t := (-1 : ℚ))).2 hp
  apply no_polynomial_factorial_relation d Q hQne
  have hSub := congrArg (PowerSeries.substAlgHom expSub_hasSubst) h
  simp only [map_sum, map_mul, map_zero, PowerSeries.coe_substAlgHom] at hSub
  have hTerm (k : ℕ) (hk : k ∈ range (d+1)) :
      E^d * ((p k : ℚ⟦X⟧).subst expSub * ((d⁄dX ℚ)^[k] f).subst expSub) =
        ∑ i ∈ range (d+1),
          Polynomial.aeval E (B k * Polynomial.C ((descPochhammer ℚ k).coeff i)) *
            factorialSeries i := by
    have hkd : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : E^d = E^(d-k) * E^k := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    calc
      _ = Polynomial.aeval E (B k) *
          (E^k * ((d⁄dX ℚ)^[k] f).subst expSub) := by
        dsimp only [B]
        rw [map_mul, map_pow, Polynomial.aeval_X, aeval_translate_expSub, he]
        ring
      _ = Polynomial.aeval E (B k) * fallingDerivative (factorialSeries 0) k := by
        rw [fallingDerivative_pullback, hf]
      _ = _ := by
        rw [fallingDerivative_expand _ _ _ hkd, Finset.mul_sum]
        simp only [iterated_derivative_factorialSeries, map_mul, Polynomial.aeval_C,
          ← PowerSeries.C_eq_algebraMap, mul_assoc]
  calc
    (∑ i ∈ range (d+1), Polynomial.aeval E (Q i) * factorialSeries i) =
      ∑ k ∈ range (d+1), ∑ i ∈ range (d+1),
        Polynomial.aeval E (B k * Polynomial.C ((descPochhammer ℚ k).coeff i)) *
          factorialSeries i := by
      simp only [Q, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = E^d * (∑ k ∈ range (d+1), (p k : ℚ⟦X⟧).subst expSub *
          ((d⁄dX ℚ)^[k] f).subst expSub) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => (hTerm k hk).symm
    _ = 0 := by rw [hSub, mul_zero]


/-- The ordinary generating series of the finite shifted-power-sum specialization
fails to be D-finite. -/
theorem specializedRow_not_dFinite :
    ¬ MO313612Normalization.DFinite (PowerSeries.mk specializedRow) := by
  intro h
  have hNormalized := MO313612Normalization.dFinite_shifted_borel h
  simp only [PowerSeries.coeff_mk] at hNormalized
  change MO313612Normalization.DFinite (shiftedEGF specializedRow) at hNormalized
  obtain ⟨d, p, hp, hz⟩ := hNormalized
  exact no_pullback_ode _ specializedRow_subst_expSub d p hp hz

end MO313612Probe

end

section
namespace MO313612Probe

open MO313612Specialization

/-- The single-row shifted Schur functions in the canonical shifted power-sum variables.
Coordinate i is the power sum of degree i+1. -/
noncomputable def universalShiftedComplete : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | n + 1 => universalRowTail n

/-- Specialize the first r power sums to q and the higher power sums to zero. -/
def finitePowerInput (r : ℕ) (q : Fin r → ℚ) : ℕ → ℚ :=
  fun i => if hi : i < r then q ⟨i, hi⟩ else 0

/-- The first (ordinary generating function) question of MathOverflow 313612. -/
noncomputable def finiteSpecializedSeries (r : ℕ) (q : Fin r → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => MvPolynomial.aeval (finitePowerInput r q) (universalShiftedComplete n)

theorem finiteSpecializedSeries_one :
    finiteSpecializedSeries 1 (fun _ => 1) = PowerSeries.mk specializedRow := by
  have hPower : finitePowerInput 1 (fun _ => 1) = firstPowerOnly := by
    funext n
    cases n <;> simp [finitePowerInput, firstPowerOnly]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [finiteSpecializedSeries, universalShiftedComplete, specializedRow]
  | succ n =>
    simp only [finiteSpecializedSeries, PowerSeries.coeff_mk, hPower, universalShiftedComplete,
      specializedRow]
    exact universalRowTail_firstPowerOnly n

theorem main :
    ∃ (r : ℕ) (q : Fin r → ℚ),
      ¬ MO313612Normalization.DFinite (finiteSpecializedSeries r q) := by
  refine ⟨1, fun _ => 1, ?_⟩
  rw [finiteSpecializedSeries_one]
  exact specializedRow_not_dFinite

end MO313612Probe

end

section
namespace MO313612Probe

open Finset PowerSeries
open scoped PowerSeries

/-- The ordinary generating series with coefficients in the complex field. -/
noncomputable def complexSpecializedSeries (r : ℕ) (q : Fin r → ℚ) : ℂ⟦X⟧ :=
  (finiteSpecializedSeries r q).map (algebraMap ℚ ℂ)

def ComplexDFinite (f : ℂ⟦X⟧) : Prop :=
  ∃ (d : ℕ) (p : ℕ → Polynomial ℂ), p d ≠ 0 ∧
    (∑ i ∈ range (d + 1), (p i : ℂ⟦X⟧) * ((d⁄dX ℂ)^[i]) f) = 0

theorem counterexampleOverComplex :
    ∃ (r : ℕ) (q : Fin r → ℚ), ¬ ComplexDFinite (complexSpecializedSeries r q) := by
  obtain ⟨r, q, h⟩ := main
  exact ⟨r, q, fun hODE => h (MO313612Normalization.dFinite_of_extension hODE)⟩

end MO313612Probe

end
namespace MO313612Probe

open Finset MO313612Specialization

theorem statement_powerSumCoeff_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (q : ℕ → A) (n : ℕ) :
    OMA.S_mo_313612.powerSumCoeff q n = powerSumCoeff q n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [OMA.S_mo_313612.powerSumCoeff, powerSumCoeff]
    | succ n =>
      rw [OMA.S_mo_313612.powerSumCoeff, powerSumCoeff]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih (n - i) (Nat.lt_succ_of_le (Nat.sub_le _ _))]

theorem statement_universalGenerator_eq :
    OMA.S_mo_313612.universalGenerator = universalGenerator := by
  ext n
  simp [OMA.S_mo_313612.universalGenerator, universalGenerator, powerSumSolution,
    statement_powerSumCoeff_eq]

theorem statement_universalRowTail_eq (n : ℕ) :
    OMA.S_mo_313612.universalRowTail n = universalRowTail n := by
  unfold OMA.S_mo_313612.universalRowTail universalRowTail
  rw [statement_universalGenerator_eq]
  rfl

/-- The published definition recovers the original determinant quotient at every
ordinary specialization for which its denominator is nonzero. -/
theorem statement_shiftedComplete_matches_original_determinant
    {K : Type*} [Field K] [Algebra ℚ K] (r n : ℕ) (x : Fin (r + 1) → K)
    (hy : Function.Injective (ordinaryNodes r x)) :
    (MvPolynomial.aeval (originalShiftedPowers x))
        (OMA.S_mo_313612.universalShiftedComplete (n + 1)) =
      descendingAlternant r (n + 1) (ordinaryNodes r x) /
        descendingAlternant r 0 (ordinaryNodes r x) := by
  rw [OMA.S_mo_313612.universalShiftedComplete, statement_universalRowTail_eq]
  exact universalRowTail_originalCoordinates r n x hy

theorem statement_finiteSpecializedSeries_eq (r : ℕ) (q : Fin r → ℚ) :
    OMA.S_mo_313612.finiteSpecializedSeries r q = finiteSpecializedSeries r q := by
  have hPower : OMA.S_mo_313612.finitePowerInput r q = finitePowerInput r q := rfl
  ext n
  cases n with
  | zero => simp [OMA.S_mo_313612.finiteSpecializedSeries, finiteSpecializedSeries,
      OMA.S_mo_313612.universalShiftedComplete, universalShiftedComplete]
  | succ n => simp [OMA.S_mo_313612.finiteSpecializedSeries, finiteSpecializedSeries,
      OMA.S_mo_313612.universalShiftedComplete, universalShiftedComplete,
      statement_universalRowTail_eq, hPower]

end MO313612Probe

theorem OMA.solution : type_of% @OMA.S_mo_313612.main := by
  obtain ⟨r, q, h⟩ := MO313612Probe.counterexampleOverComplex
  refine ⟨r, q, ?_⟩
  unfold OMA.S_mo_313612.complexSpecializedSeries
  rw [MO313612Probe.statement_finiteSpecializedSeries_eq]
  exact h
