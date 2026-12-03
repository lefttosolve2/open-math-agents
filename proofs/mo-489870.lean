import OMAStatements.S_mo_489870
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Wilson
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open OMA.S_mo_489870
open Finset Filter Polynomial PadicInt
open scoped BigOperators Topology Polynomial fwdDiff

namespace DworkProof

variable {p : ℕ} [hp : Fact p.Prime]

private noncomputable def block (p : ℕ) (k : ℕ) : ℤ[X] :=
  ∏ j ∈ range (p - 1), (C (p : ℤ) * (X + C (k : ℤ)) + C (j + 1 : ℤ))

private noncomputable def residual (p k : ℕ) : ℕ → ℤ[X] → ℤ[X]
  | 0, r => r
  | n + 1, r =>
    let s := residual p k n r
    s.comp (X + 1) + block p (k + n) * s

private lemma residual_add (p k n m : ℕ) (r : ℤ[X]) :
    residual p k (n + m) r = residual p (k + n) m (residual p k n r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc n m 1]
    simp only [residual, ih, Nat.add_assoc]

private lemma residual_scale (p k n : ℕ) (a : ℤ) (r : ℤ[X]) :
    residual p k n (C a * r) = C a * residual p k n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residual, ih, mul_comp, C_comp, mul_add]
    ring

private lemma block_eval (p k l : ℕ) :
    (block p k).eval (l : ℤ) =
      (∏ j ∈ range (p - 1), (p * (l + k) + j + 1) : ℕ) := by
  simp [block, eval_prod, Nat.cast_mul, Nat.cast_add, add_assoc]

private lemma block_eval_zero (p k : ℕ) :
    (block p k).eval (0 : ℤ) = (∏ j ∈ range (p - 1), (p * k + j + 1) : ℕ) := by
  simpa only [Nat.cast_zero, zero_add] using block_eval p k 0

private lemma block_mod (k : ℕ) :
    (block p k).map (Int.castRingHom (ZMod p)) = -1 := by
  calc
    _ = ∏ j ∈ range (p - 1), C ((j + 1 : ℕ) : ZMod p) := by
      simp only [block, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      apply Finset.prod_congr rfl
      intro j _
      change C ((p : ℤ) : ZMod p) * _ + C ((j + 1 : ℤ) : ZMod p) = _
      simp
    _ = C (((p - 1).factorial : ℕ) : ZMod p) := by
      rw [← map_prod, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
    _ = -1 := by rw [ZMod.wilsons_lemma, C_neg, C_1]

/-- Modulo `p` each step is a forward difference on polynomials. The `p`-fold
translation is the identity in characteristic `p`. -/
private lemma residual_one_block (k : ℕ) (r : ℤ[X]) :
    C (p : ℤ) ∣ residual p k p r := by
  let T : Module.End (ZMod p) (ZMod p)[X] :=
    { toFun := fun f => f.comp (X + 1)
      map_add' := by simp
      map_smul' := by
        intro a f
        simp [smul_eq_C_mul, mul_comp] }
  have hpow : ∀ (n : ℕ) (f : (ZMod p)[X]),
      (T ^ n) f = f.comp (X + C (n : ZMod p)) := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change (f.comp (X + C (n : ZMod p))).comp (X + 1) = _
      rw [comp_assoc]
      simp only [add_comp, X_comp, C_comp, Nat.cast_succ, C_add, C_1]
      congr 1
      ring
  have hT : T ^ p = 1 := by
    apply LinearMap.ext
    intro f
    simp [hpow]
  have hmap : ∀ n : ℕ, (residual p k n r).map (Int.castRingHom (ZMod p)) =
      ((T - 1) ^ n) (r.map (Int.castRingHom (ZMod p))) := by
    intro n
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      simp only [residual, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_mul,
        block_mod, neg_one_mul, Polynomial.map_X, Polynomial.map_one, ih,
        pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
      simp only [sub_eq_add_neg]
      rfl
  let : CharP (Module.End (ZMod p) (ZMod p)[X]) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.out.ne_zero
  have hz : (residual p k p r).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [hmap, sub_pow_char_of_commute (Commute.one_right T) (p := p), hT, one_pow, sub_self]
    rfl
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  have hi := congrArg (fun f : (ZMod p)[X] => f.coeff i) hz
  simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using hi

private lemma residual_dvd (n : ℕ) :
    C ((p : ℤ) ^ (n / p)) ∣ residual p 0 n 1 := by
  have hm : ∀ m : ℕ, C ((p : ℤ) ^ m) ∣ residual p 0 (m * p) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      obtain ⟨s, hs⟩ := residual_one_block (p := p) (m * p) r
      refine ⟨s, ?_⟩
      rw [Nat.succ_mul, residual_add, hr, residual_scale, zero_add, hs, pow_succ, C_mul, mul_assoc]
  obtain ⟨r, hr⟩ := hm (n / p)
  refine ⟨residual p (n / p * p) (n % p) r, ?_⟩
  have heq : n = n / p * p + n % p := by
    rw [Nat.mul_comm (n / p) p, Nat.div_add_mod]
  calc
    residual p 0 n 1 = residual p 0 (n / p * p + n % p) 1 := by rw [← heq]
    _ = _ := by rw [residual_add, hr, residual_scale, zero_add]

private lemma morita_zero : moritaValue p 0 = 1 := by simp [moritaValue]

private lemma morita_rec (n : ℕ) :
    moritaValue p n = -(((block p n).eval 0 : ℤ) : ℚ_[p]) * moritaValue p (n + 1) := by
  have hfact : (p * (n + 1)).factorial =
      (p * n).factorial * (∏ j ∈ range (p - 1), (p * n + j + 1)) * (p * (n + 1)) := by
    have hp' : p - 1 + 1 = p := Nat.succ_pred_eq_of_pos hp.out.pos
    have hf := Nat.factorial_mul_ascFactorial (p * n) (p - 1 + 1)
    rw [Nat.ascFactorial_eq_prod_range, prod_range_succ, ← mul_assoc] at hf
    simpa only [Nat.mul_succ, Nat.add_right_comm (p * n) 1, Nat.add_assoc, hp'] using hf.symm
  have hn₀ : ((p * n).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn₁ : ((p * (n + 1)).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [moritaValue, moritaValue, block_eval_zero p n]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hn₀ hn₁).2
  rw [hfact, Nat.factorial_succ, pow_succ]
  simp only [Nat.cast_mul, Nat.cast_succ, Int.cast_natCast]
  ring

private lemma norm_morita (n : ℕ) : ‖moritaValue p n‖ = 1 := by
  induction n with
  | zero => simp [morita_zero]
  | succ n ih =>
    have hblock : ‖(((block p n).eval 0 : ℤ) : ℚ_[p])‖ = 1 := by
      rw [block_eval_zero p n, Int.cast_natCast, Nat.cast_prod, norm_prod]
      apply prod_eq_one
      intro j hj
      rw [Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
      intro hd
      rw [Nat.add_assoc] at hd
      have hd' := (Nat.dvd_add_iff_right (dvd_mul_right p n)).2 hd
      exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd'))
        (by have := mem_range.mp hj; omega)
    rwa [morita_rec (p := p) n, norm_mul, norm_neg, hblock, one_mul] at ih

private noncomputable def delta (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  Δ_[1]^[n] (moritaValue p) 0

private lemma delta_eval (n l : ℕ) :
    Δ_[1]^[n] (moritaValue p) l =
      moritaValue p (l + n) * (((residual p 0 n 1).eval (l : ℤ) : ℤ) : ℚ_[p]) := by
  induction n generalizing l with
  | zero => simp [residual]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, residual,
      eval_add, eval_mul, eval_comp, eval_X, eval_one, Int.cast_add, Int.cast_mul]
    rw [morita_rec (p := p) (l + n), block_eval_zero p (l + n), block_eval p (0 + n) l]
    simp only [zero_add, add_assoc, Nat.cast_add, Nat.cast_one]
    rw [Nat.add_comm 1 n]
    ring

private lemma norm_delta_bound (n : ℕ) : ‖delta p n‖ ≤ ((p : ℝ)⁻¹) ^ (n / p) := by
  obtain ⟨r, hr⟩ := residual_dvd (p := p) n
  rw [delta, delta_eval, norm_mul, norm_morita, one_mul]
  have hd : (p ^ (n / p) : ℤ) ∣ (residual p 0 n 1).eval 0 :=
    ⟨r.eval 0, by simp [hr]⟩
  simpa only [zpow_neg, zpow_natCast, inv_pow, Nat.cast_zero] using (Padic.norm_int_le_pow_iff_dvd _ _).2 hd

private lemma norm_inv_nat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, ← zpow_neg, neg_neg, zpow_natCast]
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p)))

private noncomputable def quotientCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  delta p (n + 1) / (n + 1 : ℚ_[p])

private lemma delta_tendsto : Tendsto (delta p) atTop (𝓝 0) := by
  refine squeeze_zero_norm (norm_delta_bound (p := p)) ?_
  have hr : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp
    (Nat.tendsto_div_const_atTop hp.out.ne_zero)

private lemma quotientCoeff_tendsto : Tendsto (quotientCoeff p) atTop (𝓝 0) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hlim : Tendsto (fun m : ℕ => (p : ℝ) * ((m : ℝ) + 1) * r ^ m) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    convert h.const_mul (p : ℝ) using 1
    · funext m
      ring
    · rw [zero_add, mul_zero]
  have hrange : Tendsto (fun n : ℕ => (n + 1) / p) atTop atTop :=
    (Nat.tendsto_div_const_atTop hp.out.ne_zero).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun n => ?_) (hlim.comp hrange)
  have hinv : ‖((n : ℚ_[p]) + 1)⁻¹‖ ≤ (n : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using norm_inv_nat (p := p) (Nat.succ_ne_zero n)
  rw [quotientCoeff, div_eq_mul_inv, norm_mul]
  calc
    _ ≤ r ^ ((n + 1) / p) * ((n : ℝ) + 1) :=
      mul_le_mul (norm_delta_bound (p := p) (n + 1)) hinv (norm_nonneg _) (pow_nonneg hr₀ _)
    _ ≤ _ := by
      have hbound : (n : ℝ) + 1 ≤ (p : ℝ) * ((((n + 1) / p : ℕ) : ℝ) + 1) := by
        exact_mod_cast (Nat.lt_mul_div_succ (n + 1) hp.out.pos).le
      rw [mul_comm (r ^ _)]
      exact mul_le_mul_of_nonneg_right hbound (pow_nonneg hr₀ _)

private lemma delta_expCoeff (n : ℕ) :
    delta p n = (-(p : ℚ_[p])) ^ n * (n.factorial : ℚ_[p]) *
      (expCoeff p (n * p) : ℚ_[p]) := by
  have hp₀ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [delta, fwdDiff_iter_eq_sum_shift, expCoeff,
    Nat.mul_div_cancel _ hp.out.pos, Nat.mul_mod_left, Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hf : (n.choose j : ℚ_[p]) * (j.factorial : ℚ_[p]) *
      ((n - j).factorial : ℚ_[p]) = (n.factorial : ℚ_[p]) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  have hjf : (j.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnf : ((n - j).factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpf : ((p * j).factorial : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hindex : (j • (1 : ℕ)) = j := by simp
  rw [hindex, zero_add]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, moritaValue, add_zero, Rat.cast_div,
    Rat.cast_one, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
  simp only [neg_eq_neg_one_mul (p : ℚ_[p]), mul_pow]
  calc
    _ = ((-1 : ℚ_[p]) ^ (n - j) * (-1) ^ j) *
        ((n.choose j : ℚ_[p]) * (p : ℚ_[p]) ^ j * (j.factorial : ℚ_[p]) /
          ((p * j).factorial : ℚ_[p])) := by ring
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel hj', ← hf]
      have hpow : (p : ℚ_[p]) ^ n = (p : ℚ_[p]) ^ (n - j) * (p : ℚ_[p]) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj']
      rw [hpow]
      field_simp

private lemma normDworkTerm {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] (π : K) (hπ : π ^ (p - 1) = -(p : K)) (n : ℕ) :
    dworkTerm p π n =
      algebraMap ℚ_[p] K (2 * (-1) ^ n * quotientCoeff p n) := by
  have hp₀ : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hπ₀ : π ≠ 0 := by
    intro h
    have he : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
    rw [h, zero_pow he, eq_comm, neg_eq_zero] at hπ
    exact hp₀ hπ
  have hexp : π ^ ((n + 1) * p) = (-(p : K)) ^ (n + 1) * π ^ (n + 1) := by
    calc
      _ = (π ^ (p - 1) * π) ^ (n + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, ← pow_mul, Nat.mul_comm]
      _ = _ := by rw [hπ, mul_pow]
  have hn : (n + 1 : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc : quotientCoeff p n = (-(p : ℚ_[p])) ^ (n + 1) *
      (n.factorial : ℚ_[p]) * (expCoeff p ((n + 1) * p) : ℚ_[p]) := by
    rw [quotientCoeff, delta_expCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    apply (div_eq_iff hn).2
    ring
  rw [dworkTerm, dworkCoeff, hc, hexp]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast, map_ratCast]
  field_simp

local instance : IsBoundedSMul ℤ_[p] ℚ_[p] :=
  .of_norm_smul_le fun a b => by
    simp only [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul, PadicInt.norm_def, le_refl]

private lemma mahler_sum {a : ℕ → ℚ_[p]} (ha : Tendsto a atTop (𝓝 0)) (x : ℤ_[p]) :
    HasSum (fun n => (mahler n x : ℚ_[p]) * a n) (mahlerSeries a x) := by
  have h := ContinuousMap.hasSum_apply (hasSum_mahlerSeries ha) x
  simpa only [mahlerTerm_apply, Algebra.smul_def, PadicInt.algebraMap_apply] using h

private lemma mahler_mul_succ (x : ℤ_[p]) (n : ℕ) :
    (x : ℚ_[p]) * (mahler n (x - 1) : ℚ_[p]) =
      (n + 1 : ℚ_[p]) * (mahler (n + 1) x : ℚ_[p]) := by
  let f : ℤ_[p] → ℚ_[p] := fun y => (y : ℚ_[p]) * (mahler n (y - 1) : ℚ_[p])
  let g : ℤ_[p] → ℚ_[p] := fun y => (n + 1 : ℚ_[p]) * (mahler (n + 1) y : ℚ_[p])
  have hshift : Continuous (fun y : ℤ_[p] => y - 1) := continuous_sub_right 1
  have hf : Continuous f :=
    continuous_subtype_val.mul
      (continuous_subtype_val.comp ((mahler n).continuous.comp hshift))
  have hg : Continuous g :=
    continuous_const.mul (continuous_subtype_val.comp (mahler (n + 1)).continuous)
  apply congr_fun (PadicInt.denseRange_natCast.equalizer hf hg ?_) x
  funext m
  change f (m : ℤ_[p]) = g (m : ℤ_[p])
  cases m with
  | zero => simp [f, g, mahler_apply]
  | succ m =>
    have hm : (↑(m + 1) : ℤ_[p]) - 1 = (m : ℤ_[p]) := by simp
    have hchoose : (m + 1) * m.choose n = (n + 1) * (m + 1).choose (n + 1) := by
      rw [Nat.mul_comm (n + 1), Nat.choose_succ_right_eq, Nat.mul_comm (m + 1),
        Nat.choose_mul_succ_eq]
    have he : ((m : ℚ_[p]) + 1) * (m.choose n : ℚ_[p]) =
        ((n : ℚ_[p]) + 1) * ((m + 1).choose (n + 1) : ℚ_[p]) := by
      exact_mod_cast hchoose
    change (((m + 1 : ℕ) : ℤ_[p]) : ℚ_[p]) *
      (mahler n (((m + 1 : ℕ) : ℤ_[p]) - 1) : ℚ_[p]) =
        (n + 1 : ℚ_[p]) * (mahler (n + 1) ((m + 1 : ℕ) : ℤ_[p]) : ℚ_[p])
    rw [hm, mahler_natCast_eq, mahler_natCast_eq]
    simpa only [PadicInt.coe_natCast, Nat.cast_succ, PadicInt.coe_add, PadicInt.coe_one] using he

private lemma mahler_neg_one (n : ℕ) :
    (mahler n (-1 : ℤ_[p]) : ℚ_[p]) = (-1 : ℚ_[p]) ^ n := by
  rw [mahler_apply, Ring.choose_neg', Ring.multichoose_one, Units.smul_def, zsmul_one,
    Int.cast_negOnePow_natCast]
  simp

/-- Factoring out the argument leaves a second uniformly convergent Mahler
series whose value at zero gives the derivative. -/
private lemma mahler_split (x : ℤ_[p]) :
    mahlerSeries (delta p) x = 1 + (x : ℚ_[p]) * mahlerSeries (p := p) (quotientCoeff p) (x - 1) := by
  have hs := mahler_sum (delta_tendsto (p := p)) x
  have ht := mahler_sum (quotientCoeff_tendsto (p := p)) (x - 1)
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, ← ht.tsum_eq, ← tsum_mul_left]
  have hl : (mahler 0 x : ℚ_[p]) * delta p 0 = 1 := by
    simp [mahler_apply, delta, morita_zero]
  rw [hl]
  congr 1
  apply tsum_congr
  intro n
  have hn : (n + 1 : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← mul_assoc, mahler_mul_succ]
  simp only [quotientCoeff]
  field_simp

private noncomputable def unitPart (x : ℚ_[p]) : ℤ_[p] := by
  classical
  exact if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0

private lemma continuous_unitPart : Continuous (unitPart (p := p)) := by
  classical
  apply (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
    (Subtype.val : ℤ_[p] → ℚ_[p])).continuous_iff.2
  have h : frontier (Metric.closedBall (0 : ℚ_[p]) 1) = ∅ :=
    IsUltrametricDist.frontier_closedBall_eq_empty (0 : ℚ_[p]) one_ne_zero
  convert (continuous_id : Continuous (id : ℚ_[p] → ℚ_[p])).piecewise
    (s := Metric.closedBall (0 : ℚ_[p]) 1) (g := (fun _ => 0))
    (by simp [h]) continuous_const using 1
  funext x
  change (unitPart x : ℚ_[p]) = _
  by_cases hx : ‖x‖ ≤ 1 <;> simp [unitPart, Set.piecewise, Metric.mem_closedBall,
    dist_zero_right, hx]

private lemma unitPart_coe (x : ℤ_[p]) :
    unitPart (x : ℚ_[p]) = x := by
  classical
  have h : unitPart (x : ℚ_[p]) = (⟨(x : ℚ_[p]), x.property⟩ : ℤ_[p]) :=
    dif_pos (α := ℤ_[p]) x.property
  exact Eq.trans h (by cases x; rfl)

private lemma hasSum_dwork {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] (π : K) (hπ : π ^ (p - 1) = -(p : K)) :
    HasSum (dworkTerm p π)
      (algebraMap ℚ_[p] K (2 * mahlerSeries (p := p) (quotientCoeff p) (-1))) := by
  have hs := mahler_sum (quotientCoeff_tendsto (p := p)) (-1 : ℤ_[p])
  simp only [mahler_neg_one] at hs
  have hm := (hs.mul_left (2 : ℚ_[p])).map (algebraMap ℚ_[p] K)
    (continuous_algebraMap ℚ_[p] K)
  refine hm.congr ?_
  intro n
  simp only [Function.comp_apply, normDworkTerm (p := p) π hπ, mul_assoc]

private lemma solve (p : ℕ) [Fact p.Prime] :
    ∃ (Γ : ℚ_[p] → ℚ_[p]) (D : ℚ_[p]),
      ContinuousOn Γ (Metric.closedBall 0 ‖(p : ℚ_[p])‖) ∧
      (∀ n : ℕ, Γ (-(p : ℚ_[p]) * (n : ℚ_[p])) = moritaValue p n) ∧
      HasDerivAt Γ D 0 ∧
      ∀ (K : Type*) [NormedField K] [CharZero K] [CompleteSpace K] [IsAlgClosed K]
        [NormedAlgebra ℚ_[p] K] (π : K), π ^ (p - 1) = -(p : K) →
        HasSum (dworkTerm p π) (algebraMap ℚ_[p] K (-(2 : ℚ_[p]) * p * D)) := by
  have hp₀ : (-(p : ℚ_[p])) ≠ 0 :=
    neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero)
  let H : C(ℤ_[p], ℚ_[p]) := mahlerSeries (p := p) (quotientCoeff p)
  let q : ℚ_[p] → ℚ_[p] := fun x => x / (-(p : ℚ_[p]))
  let W : ℚ_[p] → ℚ_[p] := fun x => H (unitPart (q x) - 1)
  let Γ : ℚ_[p] → ℚ_[p] := fun x => 1 + q x * W x
  have hq : Continuous q := continuous_id.div_const _
  have hW : Continuous W :=
    H.continuous.comp ((continuous_unitPart.comp hq).sub continuous_const)
  have hu0 : unitPart (0 : ℚ_[p]) = 0 := unitPart_coe (0 : ℤ_[p])
  have hW0 : W 0 = H (-1) := by
    simp only [W, q, zero_div, hu0, zero_sub]
  refine ⟨Γ, H (-1) / (-(p : ℚ_[p])), (continuous_const.add (hq.mul hW)).continuousOn,
    ?_, ?_, ?_⟩
  · intro n
    have hqn : q (-(p : ℚ_[p]) * (n : ℚ_[p])) = (n : ℚ_[p]) := by
      change (-(p : ℚ_[p]) * (n : ℚ_[p])) / (-(p : ℚ_[p])) = _
      rw [mul_comm, mul_div_cancel_right₀ _ hp₀]
    dsimp only [Γ, W]
    rw [hqn]
    have hunit := unitPart_coe (n : ℤ_[p])
    rw [PadicInt.coe_natCast] at hunit
    rw [hunit]
    have hsplit := mahler_split (p := p) (n : ℤ_[p])
    rw [PadicInt.coe_natCast] at hsplit
    change 1 + (n : ℚ_[p]) * mahlerSeries (p := p) (quotientCoeff p) ((n : ℤ_[p]) - 1) = _
    rw [← hsplit, mahlerSeries_apply_nat (delta_tendsto (p := p)) le_rfl]
    simpa [delta] using
      (shift_eq_sum_fwdDiff_iter (1 : ℕ) (moritaValue p) n 0).symm
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hΓ0 : Γ 0 = 1 := by simp [Γ, q]
    simp only [zero_add, hΓ0, smul_eq_mul]
    have ht : Tendsto (fun x => W x / (-(p : ℚ_[p]))) (𝓝[≠] 0)
        (𝓝 (H (-1) / (-(p : ℚ_[p])))) := by
      rw [← hW0]
      exact ((hW.div_const _).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    have hne : ∀ᶠ x in 𝓝[≠] (0 : ℚ_[p]), x ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hne] with x hx
    dsimp [Γ, q]
    rw [add_sub_cancel_left]
    field_simp
  · intro K _ _ _ _ _ π hπ
    have hp_nz : (p : ℚ_[p]) ≠ 0 := neg_ne_zero.mp hp₀
    have he : -(2 : ℚ_[p]) * p * (H (-1) / (-(p : ℚ_[p]))) = 2 * H (-1) := by
      field_simp [hp_nz]
    rw [he]
    exact hasSum_dwork (p := p) π hπ

end DworkProof

theorem OMA.solution : type_of% @OMA.S_mo_489870.main :=
  DworkProof.solve
