import OMAStatements.S_mo_498281
import Mathlib

/-!
# An arithmetic certificate for a hypothetical failure of RH

A small value of the regularized zeta function sufficiently far to the
right is impossible under RH by Borel–Carathéodory. A nearby rational
point would have a sufficiently small value by the Schwarz lemma. For
the finite verifier we prove a truncation bound and approximate inverse
powers by products of nonexpanding rational multipliers.

The construction requires no lower bound for distances between zeros.
All conclusions about the existence of a certificate are conditional.
-/

-- Credit: @bigdegenenergy, PR #239117. Euler summation and the reference-line estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8aa9847cd2b227e01b3bb51b51386bf8c594d983/proofs/mo-182088.lean
namespace RHDisk
section
open Complex Real Filter MeasureTheory Set Metric Topology Asymptotics
open scoped ComplexConjugate
noncomputable def emTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (n : ℝ)..(n + 1 : ℝ), ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))

lemma emTerm_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    emTerm n s = (((n + 1 : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - (n + 1 : ℂ) ^ (-s)) / s := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℂ := fun x =>
    ((x : ℂ) ^ (1 - s) / (1 - s) - ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-s)) / s
  have hF : ∀ x ∈ uIcc (n : ℝ) (n + 1 : ℝ),
      HasDerivAt F (((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have hx_slit : (x : ℂ) ∈ slitPlane := Or.inl (by exact_mod_cast hx_pos)
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hx_slit).comp_ofReal
      simpa using hc
    have h1' : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
      have hdiv := h1.div_const (1 - s)
      have hsimp : (1 - s) * (x : ℂ) ^ (1 - s - 1) / (1 - s) = (x : ℂ) ^ (-s) := by
        rw [show (1 - s - 1 : ℂ) = -s by ring, mul_div_cancel_left₀ _ h1s]
      rwa [hsimp] at hdiv
    have h2 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) 1 x := by
      have : (fun t : ℝ => ((t - n : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) - (n : ℂ) := by
        ext t; push_cast; rfl
      rw [this]
      simpa using hof.sub_const (n : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hx_slit).comp_ofReal
      simpa using hc
    have h23 : HasDerivAt (fun t : ℝ => ((t - n : ℝ) : ℂ) * (t : ℂ) ^ (-s))
        (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * ((-s) * (x : ℂ) ^ (-s - 1))) x :=
      h2.mul h3
    have hfinal := (h1'.sub h23).div_const s
    have hsimp2 : ((x : ℂ) ^ (-s) - (1 * (x : ℂ) ^ (-s) + ((x - n : ℝ) : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))) / s =
        ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [show (-s - 1 : ℂ) = -(s + 1) by ring]
      field_simp [hs0]
      ring
    rwa [hsimp2] at hfinal
  have hint : IntervalIntegrable (fun x : ℝ => ((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) volume n (n + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine ContinuousOn.integrableOn_Icc fun x hx => ?_
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hn) hx.1
    have h1 : ContinuousAt (fun t : ℝ => ((t - n : ℝ) : ℂ)) x := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) x :=
      (continuousAt_cpow_const (Or.inl (by exact_mod_cast hx_pos))).comp Complex.continuous_ofReal.continuousAt
    exact (h1.mul h2).continuousWithinAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  rw [emTerm, heq]
  simp only [F]
  have hcast : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
  have hcastn : (((n : ℝ) : ℂ)) = (n : ℂ) := by push_cast; rfl
  rw [hcast, hcastn]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero,
    show ((n + 1 - (n : ℝ) : ℝ) : ℂ) = 1 by push_cast; ring, one_mul]
  field_simp [hs0, h1s]
  ring

lemma norm_emTerm_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖emTerm n s‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
  rw [emTerm]
  have hle : ∀ x ∈ uIoc (n : ℝ) (n + 1 : ℝ),
      ‖((x - n : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hx_pos : (0 : ℝ) < x := lt_trans hn_pos hx.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1]),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, neg_re, add_re, one_re]
    calc (x - n) * x ^ (-(s.re + 1))
        ≤ 1 * x ^ (-(s.re + 1)) := by
          gcongr; linarith [hx.2]
      _ = x ^ (-(s.re + 1)) := one_mul _
      _ ≤ (n : ℝ) ^ (-(s.re + 1)) := by
          rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_le_rpow hn_pos.le hx.1.le (by linarith))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [show |(n + 1 : ℝ) - n| = 1 by norm_num] using h

lemma riemannZeta₁_eq_emTerm_tsum {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta₁ s = s - s * (s - 1) * ∑' n : ℕ, emTerm (n + 1) s := by
  -- First prove for 1 < s.re
  have hgt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta₁ z = z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz; linarith
    have hz1 : z ≠ 1 := fun h => by subst h; simp at hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsum_em : Summable (fun n : ℕ => emTerm (n + 1) z) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℝ) ^ (-(z.re + 1)))) ?_ ?_
      · have := (Real.summable_nat_rpow_inv.mpr (show 1 < z.re + 1 by linarith)).comp_injective
          Nat.succ_injective
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n; exact_mod_cast norm_emTerm_le (Nat.succ_le_succ (Nat.zero_le n)) (by linarith)
    -- Partial sums telescope
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, emTerm (n + 1) z =
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ Finset.range N, ((n + 2 : ℂ) ^ (-z))) / z := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, emTerm_eq (Nat.succ_le_succ (Nat.zero_le N)) hz0 hz1,
          Finset.sum_range_succ]
        push_cast
        ring
    have hpow_lim : Tendsto (fun N : ℕ => ((N + 1 : ℂ) ^ (1 - z))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - z).re < 0 := by simp [sub_re]; linarith
      have : (fun N : ℕ => ‖((N + 1 : ℂ) ^ (1 - z))‖) = fun N : ℕ => ((N + 1 : ℝ) ^ (1 - z).re) := by
        ext N
        have hpos : (0 : ℝ) < N + 1 := by positivity
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos (1 - z)
      rw [this]
      have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hre)).comp hadd).congr fun N => by simp
    have hzeta_sum : HasSum (fun n : ℕ => ((n + 2 : ℂ) ^ (-z))) (riemannZeta z - 1) := by
      have h1 : HasSum (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) (riemannZeta z) := by
        rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
        have hs' : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) := by
          rwa [Complex.summable_one_div_nat_cpow]
        have hs'' : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ z) :=
          (hs'.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.succ_eq_add_one]
        exact hs''.hasSum
      have h2 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => 1 / (n + 1 : ℂ) ^ z)).mpr h1
      simpa [Finset.sum_range_one, Complex.cpow_neg, one_div, add_assoc, one_add_one_eq_two] using h2
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, emTerm (n + 1) z) atTop
        (𝓝 (∑' n : ℕ, emTerm (n + 1) z)) := hsum_em.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ =>
        ((((N + 1 : ℂ) ^ (1 - z) - 1) / (1 - z)) - ∑ n ∈ Finset.range N, ((n + 2 : ℂ) ^ (-z))) / z)
        atTop (𝓝 (((((0 : ℂ) - 1) / (1 - z)) - (riemannZeta z - 1)) / z)) :=
      (((hpow_lim.sub_const 1).div_const (1 - z)).sub hzeta_sum.tendsto_sum_nat).div_const z
    have heq := tendsto_nhds_unique hlim1 (hlim2.congr (fun N => (hpart N).symm))
    rw [heq]
    have hrz : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1)]
    rw [hrz]
    field_simp [hz0, h1z, sub_ne_zero.mpr hz1]
    ring
  -- Extend from 1 < z.re to {z | 0 < z.re ∧ z ≠ 1} by identity theorem!
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_conn : IsPreconnected U := by
    have hU_pc : IsPathConnected U := by
      refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, ?_⟩
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U (2 : ℂ) (2 + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; linarith
          · intro h
            have := congrArg Complex.re h
            simp [Complex.add_re] at this
            linarith
        have h2 : JoinedIn U (2 + I) (z.re + I) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg Complex.im h
            simp [Complex.add_im] at this
            linarith
        have h3 : JoinedIn U (z.re + I) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; nlinarith [hz.1]
          · intro h
            have hre := congrArg Complex.re h
            have him' := congrArg Complex.im h
            simp [Complex.add_re, Complex.add_im, him] at hre him'
            have hzr : z.re = 1 := by nlinarith
            exact hz.2 (Complex.ext hzr him)
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U (2 : ℂ) (2 + I * z.im) := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; linarith
          · intro h
            have := congrArg Complex.re h
            simp [Complex.add_re] at this
            linarith
        have h2 : JoinedIn U (2 + I * z.im) z := by
          refine JoinedIn.of_segment_subset ?_
          rintro w ⟨a, b, ha, hb, hab, rfl⟩
          refine ⟨?_, ?_⟩
          · simp [Complex.add_re]; rcases eq_or_lt_of_le hb with rfl | hb' <;> nlinarith [hz.1]
          · intro h
            have := congrArg Complex.im h
            simp [Complex.add_im] at this
            exact him (by nlinarith)
        exact h1.trans h2
    exact hU_pc.isConnected.isPreconnected
  have hRHS_diff : DifferentiableOn ℂ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    -- Show DifferentiableAt at each z₀ ∈ U by taking δ = z₀.re / 2
    intro z₀ hz₀
    apply DifferentiableAt.differentiableWithinAt
    set δ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀.1
    let V : Set ℂ := {z : ℂ | δ < z.re ∧ z ≠ 1}
    have hV_open : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    have hz₀_V : z₀ ∈ V := ⟨by simp only [δ]; linarith [hz₀.1], hz₀.2⟩
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' n : ℕ, emTerm (n + 1) z) V := by
      refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ => ((n + 1 : ℝ) ^ (-(δ + 1)))) ?_ ?_ hV_open ?_
      · have := (Real.summable_nat_rpow_inv.mpr (show 1 < δ + 1 by linarith)).comp_injective
          Nat.succ_injective
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1)]
      · intro n
        refine DifferentiableOn.congr (f := fun z =>
            (((n + 2 : ℂ) ^ (1 - z) - (n + 1 : ℂ) ^ (1 - z)) / (1 - z) - (n + 2 : ℂ) ^ (-z)) / z) ?_ ?_
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.symm
          have h1 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h2 : DifferentiableAt ℂ (fun w => (n + 1 : ℂ) ^ (1 - w)) z :=
            (hasDerivAt_const z (n + 1 : ℂ)).cpow ((hasDerivAt_const z 1).sub (hasDerivAt_id z))
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          have h3 : DifferentiableAt ℂ (fun w => (n + 2 : ℂ) ^ (-w)) z :=
            (hasDerivAt_const z (n + 2 : ℂ)).cpow (hasDerivAt_id z).neg
              (Or.inl (by norm_cast; positivity)) |>.differentiableAt
          exact (((h1.sub h2).div ((differentiableAt_const 1).sub differentiableAt_id) h1z).sub h3).div
            differentiableAt_id hz0 |>.differentiableWithinAt
        · intro z hz
          have hz0 : z ≠ 0 := fun h => by subst h; simp [V] at hz; linarith
          rw [emTerm_eq (Nat.succ_le_succ (Nat.zero_le n)) hz0 hz.2]
          push_cast; ring_nf
      · intro n z hz
        calc ‖emTerm (n + 1) z‖
            ≤ ((n + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) :=
              norm_emTerm_le (Nat.succ_le_succ (Nat.zero_le n)) (lt_trans hδ hz.1)
          _ = ((n + 1 : ℝ)) ^ (-(z.re + 1)) := by push_cast; rfl
          _ ≤ ((n + 1 : ℝ)) ^ (-(δ + 1)) := by
              have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hz.1])
    have hd := (htsum_diff z₀ hz₀_V).differentiableAt (hV_open.mem_nhds hz₀_V)
    exact differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hd)
  have heq : EqOn riemannZeta₁ (fun z => z - z * (z - 1) * ∑' n : ℕ, emTerm (n + 1) z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU_open)
      (hRHS_diff.analyticOnNhd hU_open) hU_conn (z₀ := (2 : ℂ)) ⟨by norm_num, by norm_num⟩ ?_
    refine eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    exact hgt1 z hz
  exact heq ⟨hs, hs1⟩

end

section
open Complex MeasureTheory Metric Set Filter Topology
open scoped Real Topology
/-! ### 1. Lower bound on `riemannZeta₁ (2 + I * T)` -/

lemma sum_inv_sq_tail_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) ≤ 3 / 4 := by
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by simp
    have h2 := h1.comp_injective (add_left_injective 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h2
  have hsplit : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) =
      (1 : ℝ) / ((0 + 2 : ℝ) ^ 2) + ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) := by
    simpa [Nat.cast_add] using hsumm.tsum_eq_zero_add
  rw [hsplit]
  have htail : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2) ≤ 1 / 2 := by
    have hsumm2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 + 2 : ℝ) ^ 2)) := by
      have h := hsumm.comp_injective (add_left_injective 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc] using h
    refine hsumm2.tsum_le_of_sum_range_le (fun N => ?_)
    have htel : ∀ k : ℕ, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2) ≤
        (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) := by
      intro k
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have heq : (1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ) =
          1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
        field_simp; ring
      rw [heq]
      have hle : ((k : ℝ) + 2) * ((k : ℝ) + 3) ≤ ((k : ℝ) + 1 + 2) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 + 2 : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ((1 : ℝ) / (k + 2 : ℝ) - (1 : ℝ) / (k + 3 : ℝ)) :=
          Finset.sum_le_sum (fun k _ => htel k)
      _ = (1 : ℝ) / (0 + 2 : ℝ) - (1 : ℝ) / (N + 2 : ℝ) := by
          have h3 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) = (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 2) := by
            intro k; push_cast; ring
          simp_rw [h3]
          simpa using Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) N
      _ ≤ 1 / 2 := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N + 2 : ℝ) := by positivity
          linarith
  linarith

lemma norm_riemannZeta_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hre : 1 < c.re := by simp [c]
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hc0 : c ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [c] at this
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ c‖ = (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp [Complex.zero_cpow hc0]
    | succ m =>
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos m)]
      have hcre : c.re = 2 := by simp [c]
      rw [hcre, Real.rpow_two]
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ c‖) := by
    simp_rw [hnorm_term]
    simp
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ c) := hsumm_norm.of_norm
  have h1 : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ c =
      (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c :=
    hsumm.tsum_eq_zero_add
  have hsumm1 : Summable (fun n : ℕ => (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c) :=
    hsumm.comp_injective (add_left_injective 1)
  have h2 : ∑' n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ c =
      (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c + ∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c := by
    simpa [add_assoc] using hsumm1.tsum_eq_zero_add
  have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ c = 0 := by simp [Complex.zero_cpow hc0]
  have hone : (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) ^ c = 1 := by simp
  rw [h1, h2, hzero, hone, zero_add]
  have htail_norm : ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ ≤ 3 / 4 := by
    have hsumm2 : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖) := by
      have h := hsumm_norm.comp_injective (add_left_injective 2)
      simpa [Function.comp_def] using h
    calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c‖ := norm_tsum_le_tsum_norm hsumm2
      _ = ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
          congr 1; ext n
          rw [hnorm_term (n + 2)]
          push_cast; rfl
      _ ≤ 3 / 4 := sum_inv_sq_tail_le
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ c))
  simp only [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

lemma norm_riemannZeta₁_two_add_I_ge (T : ℝ) : (1 / 4 : ℝ) ≤ ‖riemannZeta₁ (2 + (T : ℂ) * I)‖ := by
  set c : ℂ := 2 + (T : ℂ) * I
  have hc1 : c ≠ 1 := by intro h; have := congr_arg Complex.re h; simp [c] at this
  have hrel : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hc1), one_mul]
  rw [hrel, norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have := Complex.abs_re_le_norm (c - 1)
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    rw [hre, abs_of_pos one_pos] at this
    exact this
  have h2 := norm_riemannZeta_two_add_I_ge T
  nlinarith

/-! ### 2. Zero locations, conjugation symmetry, and non-identically-zero properties of `riemannZeta₁` -/

lemma riemannZeta₁_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) : riemannZeta₁ z ≠ 0 := by
  by_cases h1 : z = 1
  · subst h1; simp [riemannZeta₁_one]
  · intro h0
    have h := riemannZeta_eq_inv_sub_mul h1
    rw [h0, mul_zero] at h
    exact riemannZeta_ne_zero_of_one_le_re hz h

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma tailPower (k : ℕ) (hk : 1 ≤ k) :
    ∑' n : ℕ, (((n+k+1:ℕ):ℝ)^(-(3/2):ℝ)) ≤ 2 / Real.sqrt k := by
  let f : ℝ → ℝ := fun x => x ^ (-(3/2):ℝ)
  have pos : (0 : ℝ) < k := by positivity
  have anti : AntitoneOn f (Ici (k:ℝ)) :=
    fun _ hx _ _ le => Real.rpow_le_rpow_of_nonpos (pos.trans_le hx) le (by norm_num)
  have u := AntitoneOn.tsum_comp_add_le_integral k anti
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) pos)
    (fun t ht => Real.rpow_nonneg (pos.trans ht).le _)
  unfold f at u
  refine u.trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) pos,
    show -(3/2:ℝ)+1= -(1/2) by norm_num,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow]
  ring

lemma major (s : ℂ) (hs : 1/2 ≤ s.re) (n : ℕ) :
    ‖emTerm (n+1) s‖ ≤ ((n+1:ℕ):ℝ)^(-(3/2):ℝ) := by
  apply (norm_emTerm_le (Nat.succ_pos n) (s := s) (by linarith)).trans
  apply Real.rpow_le_rpow_of_exponent_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

lemma summ (s : ℂ) (hs : 1/2 ≤ s.re) :
    Summable (fun n : ℕ => ‖emTerm (n+1) s‖) := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (major s hs)
    (h.comp_injective Nat.succ_injective)

lemma tail (s : ℂ) (hs : 1/2 ≤ s.re) (k : ℕ) (hk : 1 ≤ k) :
    ‖∑' n : ℕ, emTerm (n+k+1) s‖ ≤ 2 / Real.sqrt k := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)
  have a : Summable (fun n : ℕ => ‖emTerm (n+k+1) s‖) :=
    (summ s hs).comp_injective (add_left_injective k)
  apply (norm_tsum_le_tsum_norm a).trans
  exact (a.tsum_le_tsum (fun n => major s hs (n+k))
    (h.comp_injective (Nat.succ_injective.comp (add_left_injective k)))).trans (tailPower k hk)

lemma em_all (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖∑' n : ℕ, emTerm (n+1) s‖ ≤ 3 := by
  have ssum : Summable (fun n : ℕ => emTerm (n+1) s) := (summ s hs).of_norm
  rw [ssum.tsum_eq_zero_add]
  apply (norm_add_le _ _).trans
  have a := major s hs 0
  have b := tail s hs 1 le_rfl
  norm_num at a b
  exact (add_le_add a b).trans (by norm_num)

lemma global (s : ℂ) (hs : 1/2 ≤ s.re) (T : ℝ) (hT : 8 ≤ T) (st : ‖s‖ ≤ T) :
    ‖riemannZeta₁ s‖ ≤ T^4 := by
  by_cases h : s = 1
  · rw [h, riemannZeta₁_one,norm_one]
    exact one_le_pow₀ (by linarith)
  rw [riemannZeta₁_eq_emTerm_tsum (by linarith) h]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul]
  have u : ‖s-1‖ ≤ T+1 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  calc
    _ ≤ T + T*(T+1)*3 := by gcongr; exact em_all s hs
    _ ≤ T^4 := by
      have x : 8 * T^2 ≤ T^4 := by
        nlinarith [mul_le_mul_of_nonneg_right (show 8 ≤ T^2 by nlinarith) (sq_nonneg T)]
      nlinarith

def partialValue (s : ℂ) (k : ℕ) : ℂ :=
  (s-1)*(∑ j ∈ Finset.range (k+1), ((j+1:ℕ):ℂ)^(-s)) + ((k:ℂ)+1)*((k:ℂ)+1)^(-s)

lemma telescoping (s : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1) (k : ℕ) :
    s - s*(s-1)*(∑ j ∈ Finset.range k, emTerm (j+1) s) = partialValue s k := by
  induction k with
  | zero => simp [partialValue]
  | succ k ih =>
    rw [Finset.sum_range_succ,mul_add,← sub_sub,ih,emTerm_eq (Nat.succ_pos k) hs hs1]
    unfold partialValue
    rw [Finset.sum_range_succ _ (k+1)]
    push_cast
    have t : ∀ z : ℂ, z ≠ 0 → z ^ (1-s) = z * z ^ (-s) :=
      fun z hz => by rw [sub_eq_add_neg,Complex.cpow_add _ _ hz,Complex.cpow_one]
    rw [t _ (by exact_mod_cast (show k+1+1 ≠ 0 by omega)),
      t _ (by exact_mod_cast (show k+1 ≠ 0 by omega))]
    have ne : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
    field_simp
    ring

lemma zeta_error (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) (k : ℕ) (hk : 1 ≤ k) :
    ‖riemannZeta₁ s - partialValue s k‖ ≤ ‖s‖*(‖s‖+1)*(2 / Real.sqrt k) := by
  have sn : s ≠ 0 := by intro e; rw [e,zero_re] at hs;norm_num at hs
  have su : Summable (fun n : ℕ => emTerm (n+1) s) := (summ s hs).of_norm
  rw [←telescoping s sn hs1,riemannZeta₁_eq_emTerm_tsum (by linarith) hs1,
    ← su.sum_add_tsum_nat_add k,mul_add,←sub_sub,sub_right_comm,sub_self,
    zero_sub,norm_neg,norm_mul,norm_mul]
  have u := norm_sub_le s 1
  rw [norm_one] at u
  exact mul_le_mul (mul_le_mul_of_nonneg_left u (norm_nonneg _)) (tail s hs k hk)
    (norm_nonneg _) (by positivity)

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

/-- The one-step multiplier has norm at most one. This prevents any
amplification of the local errors across a very long rational mesh. -/
lemma multiplier {s : ℂ} (hs : 1/2 ≤ s.re) {x : ℝ} (hx : 0 < x) (lo : ‖s‖^2 ≤ x) :
    ‖1 - s / (x:ℂ)‖ ≤ 1 := by
  have nx : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [show 1 - s / (x:ℂ) = ((x:ℂ)-s)/x by rw [sub_div,div_self nx],norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,div_le_one hx]
  have es : s.re * s.re + s.im * s.im ≤ x := by rwa [Complex.sq_norm,Complex.normSq_apply] at lo
  have e : ‖(x:ℂ)-s‖^2 ≤ x^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,ofReal_re,ofReal_im]
    nlinarith
  nlinarith [norm_nonneg ((x:ℂ)-s)]

def cp (s : ℂ) (x : ℝ) := (x:ℂ)^(-s)
def slope (s : ℂ) (x : ℝ) := -s * (x:ℂ)^(-s-1)

lemma cp_deriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cp s) (slope s x) x := by
  have mem : (x:ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  simpa only [mul_one] using!
    ((hasDerivAt_id (x:ℂ)).cpow_const (c := -s) mem).comp_ofReal

lemma slope_bound {s : ℂ} (hs : 1/2 ≤ s.re) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ‖slope s y - slope s x‖ ≤ ‖s‖ * (‖s‖+1) * ‖y-x‖ := by
  let d := fun t : ℝ => -s * ((-s-1) * (t:ℂ)^(-s-1-1))
  have diff : ∀ t ∈ Ici (1:ℝ), HasDerivWithinAt (slope s) (d t) (Ici 1) t := by
    intro t ht
    have pos : 0 < t := zero_lt_one.trans_le ht
    have mem : (t:ℂ) ∈ slitPlane := Or.inl (by simpa using pos)
    apply HasDerivAt.hasDerivWithinAt
    simpa only [mul_one] using!
      (((hasDerivAt_id (t:ℂ)).cpow_const (c := -s-1) mem).comp_ofReal.const_mul (-s))
  have bound (t : ℝ) (ht : t ∈ Ici (1:ℝ)) : ‖d t‖ ≤ ‖s‖ * (‖s‖+1) := by
    have pos : 0 < t := zero_lt_one.trans_le ht
    have l : ‖-s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le (-s) 1
    have q : t ^ (-s-1-1).re ≤ (1:ℝ) := by
      rw [← Real.rpow_zero t]
      exact Real.rpow_le_rpow_of_exponent_le ht (by simp;linarith)
    unfold d
    rw [norm_mul,norm_neg,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos pos]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) q).trans l)
      (norm_nonneg _)
  exact (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le diff bound hx hy

lemma step_remainder {s : ℂ} (hs : 1/2 ≤ s.re) {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ) :
    ‖cp s (x+δ) - cp s x - (δ:ℂ) * slope s x‖ ≤ ‖s‖ * (‖s‖+1) * δ^2 := by
  let f := fun t : ℝ => cp s t - (t:ℂ) * slope s x
  let S := Icc x (x+δ)
  have diff : ∀ t ∈ S, HasDerivWithinAt f (slope s t - slope s x) S t := by
    intro t ht
    have p := cp_deriv s (zero_lt_one.trans_le (hx.trans ht.1))
    have b : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_mul] using! p.sub (b.mul_const (slope s x))
  have bound (t : ℝ) (ht : t ∈ S) : ‖slope s t - slope s x‖ ≤ ‖s‖ * (‖s‖+1) * δ := by
    apply (slope_bound hs hx (hx.trans ht.1)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have b := (convex_Icc x (x+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    diff bound (show x ∈ S from ⟨le_rfl,by linarith⟩) (show x+δ ∈ S from ⟨by linarith,le_rfl⟩)
  rw [add_sub_cancel_left, Real.norm_of_nonneg hd.le,mul_assoc _ δ δ, ←sq] at b
  have eq : f (x+δ) - f x = cp s (x+δ) - cp s x - (δ:ℂ) * slope s x := by
    unfold f
    push_cast
    ring
  rw [eq] at b
  exact b

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma step_rule {s : ℂ} {x δ : ℝ} (hx : 1 ≤ x) (hd : 0 < δ) :
    cp s x + (δ:ℂ) * slope s x = cp s x * (1 - s / ((x:ℂ)/δ)) := by
  have nx : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have nd := ofReal_ne_zero.mpr hd.ne'
  unfold slope cp
  rw [Complex.cpow_sub _ _ nx,Complex.cpow_one]
  field_simp
  ring

lemma mesh {s : ℂ} (hs : 1/2 ≤ s.re) {D : ℕ} (hD : 0 < D) (lo : ‖s‖^2 ≤ D) (j : ℕ) :
    ‖cp s (1+(j:ℝ)/D) - ∏ i ∈ Finset.range j, (1 - s / ((D:ℂ) + i))‖ ≤
      j * (‖s‖*(‖s‖+1)*(1/(D:ℝ))^2) := by
  induction j with
  | zero => simp [cp]
  | succ j ih =>
    let x : ℝ := 1+(j:ℝ)/D
    let m := 1 - s / ((D:ℂ) + j)
    have nd : 0 < (D:ℝ) := by positivity
    have nj : 0 ≤ (j:ℝ) := by positivity
    have hx : 1 ≤ x := le_add_of_nonneg_right (by positivity)
    have hd : 0 < 1/(D:ℝ) := by positivity
    have ma : ‖m‖ ≤ 1 := by
      simpa [m] using multiplier hs (show (0:ℝ)<D+j by positivity) (by linarith)
    have er := step_remainder hs hx hd
    rw [sub_sub,step_rule hx hd] at er
    have rat : (x:ℂ) / ((1/(D:ℝ):ℝ):ℂ) = (D:ℂ)+j := by
      unfold x
      push_cast
      have : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
    rw [rat] at er
    rw [Finset.prod_range_succ,Nat.cast_succ,show 1+((j:ℝ)+1)/D = x + 1/(D:ℝ) by
      rw [add_div,←add_assoc]]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (cp s x * m) _).trans
    rw [← sub_mul,norm_mul]
    apply (add_le_add er ((mul_le_of_le_one_right (norm_nonneg _) ma).trans ih)).trans_eq
    ring

lemma approx_error {s : ℂ} (hs : 1/2 ≤ s.re) {D : ℕ} (hD : 0 < D) (lo : ‖s‖^2 ≤ D)
    {T : ℝ} (st : ‖s‖ ≤ T) {k j : ℕ} (jk : j ≤ k) :
    ‖((j+1:ℕ):ℂ)^(-s) - approx D (j+1) s‖ ≤ k * T * (T+1) / D := by
  have b := mesh hs hD lo (j*D)
  have nd : 0 < (D:ℝ) := by positivity
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ nd.ne',add_comm] at b
  unfold cp at b
  unfold approx
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  push_cast at b
  apply b.trans
  rw [show (j:ℝ)*D*(‖s‖*(‖s‖+1)*(1/(D:ℝ))^2) = j*‖s‖*(‖s‖+1)/D by field_simp]
  have : 0 ≤ T := (norm_nonneg _).trans st
  gcongr

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma rational_error {s : ℂ} (hs : 1/2 ≤ s.re) {P : ℕ} (hP : 0 < P)
    (lo : ‖s‖^2 ≤ (P:ℝ)^20) {T : ℝ} (st : ‖s‖ ≤ T) :
    ‖partialValue s (P^4) - checkValue P s‖ ≤
    (T+2)*((P:ℝ)^4+1)*((P:ℝ)^4*T*(T+1)/(P:ℝ)^20) := by
  let k := P^4
  let D := P^20
  let e := fun j : ℕ => ((j+1:ℕ):ℂ)^(-s) - approx D (j+1) s
  let E : ℝ := k*T*(T+1)/D
  have lo' : ‖s‖^2 ≤ (D:ℝ) := by simpa [D] using lo
  have nd : 0 < D := by unfold D; positivity
  have est (j : ℕ) (hj : j ≤ k) : ‖e j‖ ≤ E := approx_error hs nd lo' st hj
  have eq : partialValue s (P^4) - checkValue P s =
      (s-1)*(∑ j ∈ Finset.range (k+1), e j) + ((k:ℂ)+1)*e k := by
    simp only [partialValue,checkValue,e,k,D,Finset.sum_sub_distrib]
    push_cast
    ring
  have sb : ‖∑ j ∈ Finset.range (k+1), e j‖ ≤ ((k:ℝ)+1)*E := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ E (fun j hj =>
      est j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans_eq
    simp
  have sn : ‖s-1‖ ≤ T+1 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  have sk : ‖(k:ℂ)+1‖ ≤ (k:ℝ)+1 :=
    (norm_add_le _ _).trans_eq (by rw [norm_one,Complex.norm_natCast])
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul sn sb (norm_nonneg _) ((norm_nonneg _).trans sn))
    (mul_le_mul sk (est k le_rfl) (norm_nonneg _) (by positivity))).trans_eq
  unfold E k D
  push_cast
  ring

lemma cap_large (h : ℕ) : 256 ≤ (cap h:ℝ) := by
  have q : 2^8 ≤ cap h := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast (show 256 ≤ cap h from q)

lemma cap_height (h : ℕ) : (cap h:ℝ) = 256*(2:ℝ)^h := by
  unfold cap
  push_cast
  rw [pow_add]
  ring

lemma scale_lower (h d : ℕ) : (cap h:ℝ)^4 ≤ (scale h d:ℝ) := by
  unfold scale
  push_cast
  exact pow_le_pow_right₀ (by linarith [cap_large h]) (by omega)

lemma scale_d (h d : ℕ) : (d:ℝ) ≤ (scale h d:ℝ) := by
  have m : 1 < cap h := by exact_mod_cast (show (1:ℝ)<cap h by linarith [cap_large h])
  have l : d ≤ scale h d := (Nat.lt_pow_self m).le.trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  exact_mod_cast l

lemma scale_cap (h d : ℕ) : (cap h:ℝ) ≤ (scale h d:ℝ) := by
  apply le_trans _ (scale_lower h d)
  exact le_self_pow₀ (by linarith [cap_large h]) (by decide)
end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma two_costs {P T : ℝ} (t : 256 ≤ T) (p : T ≤ P) (big : T^4 ≤ P) :
    T*(T+1)*(2/P^2) + (T+2)*(P^4+1)*(P^4*T*(T+1)/P^20) ≤ 1/(4*P) := by
  have tp : 0 < T := by linarith
  have pp : 0 < P := by linarith
  have po : 1 ≤ P := by linarith
  have a : 16*(T*(T+1)) ≤ P := by
    apply le_trans _ big
    have m : 32*T^2 ≤ T^4 := by
      calc
        _ ≤ (T^2)*T^2 := by gcongr; nlinarith
        _ = T^4 := by ring
    nlinarith
  have u : T*(T+1)*(2/P^2) ≤ 1/(8*P) := by field_simp; linarith
  have v : (T+2)*(P^4+1)*(P^4*T*(T+1)/P^20) ≤ 1/(8*P) := by
    have k : P^4+1 ≤ 2*P^4 := by linarith [one_le_pow₀ po (n := 4)]
    have l : T+2 ≤ 2*P := by linarith
    have j : T*(T+1) ≤ P := by linarith
    rw [mul_assoc (P^4) T (T+1)]
    calc
      _ ≤ (2*P)*(2*P^4)*(P^4*P/P^20) := by gcongr
      _ = 4/P^10 := by field_simp;norm_num
      _ ≤ 1/(8*P) := by
        have : 32 ≤ P^9 := le_trans (by linarith : 32 ≤ P) (le_self_pow₀ po (by decide))
        field_simp
        linarith
  exact (add_le_add u v).trans_eq (by ring)

lemma effective (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) (h d : ℕ)
    (st : ‖s‖ ≤ cap h) :
    ‖riemannZeta₁ s - checkValue (scale h d) s‖ ≤ 1/(4*(scale h d:ℝ)) := by
  let P := scale h d
  have t := cap_large h
  have p := scale_cap h d
  have ph : 1 ≤ (P:ℝ) := by unfold P;linarith
  have np : 1 ≤ P := by exact_mod_cast ph
  have lo : ‖s‖^2 ≤ (P:ℝ)^20 :=
    (pow_le_pow_left₀ (norm_nonneg _) (st.trans p) 2).trans (pow_le_pow_right₀ ph (by decide))
  have u := zeta_error s hs hs1 (P^4) (one_le_pow₀ np)
  rw [Nat.cast_pow, show (P:ℝ)^4 = ((P:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at u
  apply (norm_sub_le_norm_sub_add_norm_sub _ (partialValue s (P^4)) _).trans
  apply le_trans _ (two_costs t p (scale_lower h d))
  apply add_le_add _ (rational_error hs (show 0<P by omega) lo st)
  apply u.trans
  gcongr

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

/-- Adapted from the proof of the logarithmic derivative estimate in
@bigdegenenergy's MO 182088. Here we keep the value at the centre. -/
lemma log_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ w ∈ ball (0:ℂ) (3/2), f w ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 (3/2)) ∧ L 0 = 0 ∧
      ∀ w ∈ ball (0:ℂ) (3/2), f w = f 0 * Complex.exp (L w) := by
  have diff : DifferentiableOn ℂ (fun w => deriv f w / f w) (ball 0 (3/2)) := by
    intro w hw
    exact (((hf.analyticAt w).deriv.differentiableAt).div (hf w)
      (hn w hw)).differentiableWithinAt
  obtain ⟨L₀, hL₀⟩ := diff.isExactOn_ball
  let L : ℂ → ℂ := fun w => L₀ w - L₀ 0
  have hL : L 0 = 0 := sub_self _
  have hd : ∀ w ∈ ball (0:ℂ) (3/2), HasDerivAt L (deriv f w / f w) w := by
    intro w hw
    simpa [L] using (hL₀ w hw).sub_const (L₀ 0)
  refine ⟨L,fun w hw => (hd w hw).differentiableAt.differentiableWithinAt,hL,?_⟩
  let φ : ℂ → ℂ := fun w => f w * Complex.exp (-L w)
  have der : ∀ w ∈ ball (0:ℂ) (3/2), deriv φ w = 0 := by
    intro w hw
    have hdφ : HasDerivAt φ
        (deriv f w * Complex.exp (-L w) + f w * (Complex.exp (-L w) * -(deriv f w / f w))) w :=
      (hf w).hasDerivAt.mul (hd w hw).neg.cexp
    rw [hdφ.deriv]
    field_simp [hn w hw]
    ring
  have dφ : DifferentiableOn ℂ φ (ball 0 (3/2)) :=
    fun w hw => ((hf w).mul (hd w hw).differentiableAt.neg.cexp).differentiableWithinAt
  intro w hw
  have heq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 (3/2)).isPreconnected dφ
    der hw (mem_ball_self (by norm_num : (0:ℝ)<3/2))
  simp only [φ,hL,neg_zero,Complex.exp_zero,mul_one] at heq
  rw [← heq,mul_assoc,←Complex.exp_add,neg_add_cancel, Complex.exp_zero,mul_one]

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

/-- The lower estimate uses no information about the spacing of zeros. -/
lemma away {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ∀ w ∈ ball (0:ℂ) (3/2), f w ≠ 0) (h0 : 1/4 ≤ ‖f 0‖)
    {h d : ℕ} (hd : 1 ≤ d)
    (ub : ∀ w ∈ ball (0:ℂ) (3/2), ‖f w‖ ≤ (cap h:ℝ)^4)
    {w : ℂ} (hw : ‖w‖ ≤ 3/2 - 1/(2*(d:ℝ))) :
    2/(scale h d:ℝ) < ‖f w‖ := by
  let T : ℝ := cap h
  have t : 256 ≤ T := cap_large h
  have ht : 1 < T := by linarith
  have pt : 0 < T := by linarith
  have dp : 0 < (d:ℝ) := by positivity
  have lp := Real.log_pos ht
  have ap : 0 < ‖f 0‖ := by linarith
  have m : -Real.log T ≤ Real.log ‖f 0‖ := by
    rw [←Real.log_inv]
    exact Real.log_le_log (by positivity)
      ((inv_le_inv₀ pt (by norm_num : (0:ℝ)<4)).mpr (by linarith) |>.trans
        (by simpa [one_div] using h0))
  obtain ⟨L,hl,l0,eq⟩ := log_ball hf hn
  have logs (v : ℂ) (hv : v ∈ ball (0:ℂ) (3/2)) :
      Real.log ‖f v‖ = Real.log ‖f 0‖ + (L v).re := by
    rw [eq v hv,norm_mul,Complex.norm_exp,Real.log_mul ap.ne' (Real.exp_pos _).ne',Real.log_exp]
  have maps : MapsTo L (ball 0 (3/2)) {z | z.re ≤ 5*Real.log T} := by
    intro v hv
    change (L v).re ≤ 5*Real.log T
    have e : Real.log ‖f v‖ ≤ Real.log (T^4) :=
      Real.log_le_log (norm_pos_iff.mpr (hn v hv)) (ub v hv)
    rw [Real.log_pow,logs v hv] at e
    norm_num at e
    linarith
  have gap : 0 < 1/(2*(d:ℝ)) := by positivity
  have wn : ‖w‖ < 3/2 := by linarith
  have wm := mem_ball_zero_iff.mpr wn
  have b : ‖L w‖ ≤ 30*(d:ℝ)*Real.log T := by
    calc
      _ ≤ 2*(5*Real.log T)*‖w‖/(3/2-‖w‖) :=
        Complex.borelCaratheodory_zero (by positivity) hl maps (by norm_num) wm l0
      _ ≤ 2*(5*Real.log T)*(3/2)/(1/(2*(d:ℝ))) := by gcongr; linarith
      _ = 30*(d:ℝ)*Real.log T := by field_simp;ring
  have z : -(30*(d:ℝ)*Real.log T) ≤ (L w).re :=
    (abs_le.mp ((abs_re_le_norm _).trans b)).1
  have ps : 0 < (scale h d:ℝ) := pt.trans_le (scale_cap h d)
  apply (Real.log_lt_log_iff (by positivity) (norm_pos_iff.mpr (hn w wm))).mp
  rw [Real.log_div (by norm_num) ps.ne',logs w wm]
  have eqs : Real.log (scale h d:ℝ) = 100*((d:ℝ)+1)*Real.log T := by
    unfold scale T
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [eqs]
  nlinarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ T)]

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma zeta_nz (rh : RiemannHypothesis) (s : ℂ) (hs : 1/2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases o : s = 1
  · simp [o,riemannZeta₁_one]
  intro z
  have a := rh s (by rw [riemannZeta_eq_inv_sub_mul o,z,mul_zero]) (by
    rintro ⟨n,e⟩
    rw [e] at hs
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]) o
  linarith

lemma lower (rh : RiemannHypothesis) {h d : ℕ} (hd : 1 ≤ d)
    {z : ℂ} (hs : 1/2 + 1/(2*(d:ℝ)) ≤ z.re) (zt : z.re < 1) (zi : |z.im| ≤ (cap h:ℝ)/2) :
    2/(scale h d:ℝ) < ‖riemannZeta₁ z‖ := by
  let c : ℂ := 2 + (z.im:ℂ)*I
  have cr : c.re = 2 := by simp [c]
  have ci : c.im = z.im := by simp [c]
  have cn : ‖c‖ ≤ 2 + (cap h:ℝ)/2 := by
    refine (Complex.norm_le_abs_re_add_abs_im c).trans ?_
    rw [cr,ci,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  let f := fun w => riemannZeta₁ (c+w)
  have df : Differentiable ℂ f :=
    differentiable_riemannZeta₁.comp (differentiable_const _ |>.add differentiable_id)
  have e (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) : 1/2 < (c+w).re := by
    rw [Complex.add_re,cr]
    linarith [(abs_le.mp (abs_re_le_norm w)).1,mem_ball_zero_iff.mp hw]
  have nz : ∀ w ∈ ball (0:ℂ) (3/2), f w ≠ 0 := fun w hw => zeta_nz rh _ (e w hw)
  have b0 : 1/4 ≤ ‖f 0‖ := by simpa [f,c] using norm_riemannZeta₁_two_add_I_ge z.im
  have ub (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) : ‖f w‖ ≤ (cap h:ℝ)^4 :=
    global _ (e w hw).le _ (by linarith [cap_large h])
      ((norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.mp hw,cap_large h]))
  have len : ‖z-c‖ ≤ 3/2 - 1/(2*(d:ℝ)) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,cr,ci,sub_self,abs_zero,abs_of_neg (by linarith : z.re - 2 < 0)]
    linarith
  simpa [f] using away df nz b0 hd ub len

lemma input_range {h d : ℕ} (hd : 1 ≤ d) {z : ℂ}
    (hs : 1/2 + 1/(2*(d:ℝ)) ≤ z.re) (zt : z.re < 1) (zi : |z.im| ≤ (cap h:ℝ)/2) :
    ‖riemannZeta₁ z - checkValue (scale h d) z‖ ≤ 1/(4*(scale h d:ℝ)) := by
  have sp : 1/2 ≤ z.re := le_trans (le_add_of_nonneg_right (by positivity)) hs
  apply effective z sp (by intro e; rw [e,one_re] at zt; exact lt_irrefl _ zt)
  apply (norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re)]
  linarith [cap_large h]

lemma sq_eq (z : ℂ) {P : ℝ} (hp : 0 < P) :
    Complex.normSq z * P^2 ≤ 1 ↔ ‖z‖ ≤ 1/P := by
  rw [Complex.normSq_eq_norm_sq,←mul_pow, le_div_iff₀ hp]
  constructor <;> intro g <;> nlinarith [mul_nonneg (norm_nonneg z) hp.le]

lemma sound (h d : ℕ) (a b : ℤ) (acc : accepts h d a b) : ¬ RiemannHypothesis := by
  let z := sample (scale h d) a b
  obtain ⟨hd,_,_,hs,zt,zi,hv⟩ := acc
  intro rh
  have lp := lower rh hd hs zt zi
  have ub := input_range hd hs zt zi
  have hp : 0 < (scale h d:ℝ) := by linarith [cap_large h,scale_cap h d]
  have l := (sq_eq _ hp).mp hv
  have r := (norm_le_norm_sub_add (riemannZeta₁ z) (checkValue (scale h d) z)).trans
    (add_le_add ub l)
  have bad := lp.trans_le r
  field_simp at bad
  norm_num at bad

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma grid_coord {P T : ℕ} (hp : 1 ≤ (P:ℝ)) (ht : 256 ≤ (T:ℝ)) {x : ℝ}
    (h : |x| ≤ (T:ℝ)/4) :
    ∃ a : ℤ, a.natAbs ≤ T*P^4 ∧ (a:ℝ)/(P:ℝ)^4 ≤ x ∧
      |(a:ℝ)/(P:ℝ)^4-x| ≤ 1/(P:ℝ)^4 := by
  have p : 0 < (P:ℝ)^4 := by positivity
  let a := ⌊x*(P:ℝ)^4⌋
  have le : (a:ℝ) ≤ x*(P:ℝ)^4 := Int.floor_le _
  have lt : x*(P:ℝ)^4 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have bound : |(a:ℝ)| ≤ T*(P:ℝ)^4 := by
    have m := mul_le_mul_of_nonneg_right h p.le
    have n := one_le_pow₀ hp (n := 4)
    rw [←abs_of_pos p, ←abs_mul, abs_of_pos p] at m
    obtain ⟨u,v⟩ := abs_le.mp m
    apply abs_le.mpr
    constructor <;> nlinarith
  refine ⟨a,?_,(div_le_iff₀ p).mpr le,?_⟩
  · have b : |a| ≤ ((T*P^4:ℕ):ℤ) := by exact_mod_cast bound
    exact_mod_cast (show (a.natAbs:ℤ) ≤ ((T*P^4:ℕ):ℤ) by rw [Int.natCast_natAbs];exact b)
  · rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ p).mpr le))]
    field_simp
    linarith

lemma sample_eq (P : ℕ) (a b : ℤ) :
    (sample P a b).re = (a:ℝ)/(P:ℝ)^4 ∧ (sample P a b).im = (b:ℝ)/(P:ℝ)^4 := by
  have eq : sample P a b = (((a:ℝ)/(P:ℝ)^4:ℝ):ℂ) + (((b:ℝ)/(P:ℝ)^4:ℝ):ℂ)*I := by
    unfold sample
    push_cast
    rfl
  simp only [eq,add_re,add_im,mul_re,mul_im,I_re,I_im,ofReal_im,ofReal_re]
  simp

lemma mesh_size {P T d : ℝ} (t : 256 ≤ T) (p : T ≤ P) (big : T^4 ≤ P)
    (hd : 0 < d) (dp : d ≤ P) :
    2/P^4 < 1/(2*d) ∧ T^4 / (1/(2*d)) * (2/P^4) ≤ 1/(4*P) := by
  have pp : 0 < P := by linarith
  have o : 1 ≤ P := by linarith
  constructor
  · calc
      _ < 1/(2*P) := by
        have : 4 < P^3 := lt_of_lt_of_le (by linarith : 4 < P) (le_self_pow₀ o (by decide))
        field_simp
        linarith
      _ ≤ 1/(2*d) := by gcongr
  · calc
      _ ≤ P / (1/(2*P)) * (2/P^4) := by gcongr
      _ ≤ 1/(4*P) := by field_simp;linarith

end
end RHDisk

namespace RHDisk
open OMA.S_mo_498281 Complex Set Metric Filter MeasureTheory
noncomputable section

lemma nearby {h d : ℕ} (hd : 1 ≤ d) (ρ : ℂ) (r0 : riemannZeta₁ ρ = 0)
    (rg : 1/2 + 1/(d:ℝ) ≤ ρ.re) (rt : ρ.re < 1) (ri : |ρ.im| ≤ (2:ℝ)^h)
    {z : ℂ} (distz : ‖z-ρ‖ ≤ 2/(scale h d:ℝ)^4) :
    ‖riemannZeta₁ z‖ ≤ 1/(4*(scale h d:ℝ)) := by
  have t := cap_large h
  have p := scale_cap h d
  have dp : 0 < (d:ℝ) := by positivity
  have g := mesh_size t p (scale_lower h d) dp (scale_d h d)
  have rpos : 0 < ρ.re := by linarith [show 0 < 1/(d:ℝ) by positivity]
  have sn : ‖ρ‖ ≤ 1+(cap h:ℝ)/4 := by
    apply (norm_le_abs_re_add_abs_im ρ).trans
    rw [abs_of_pos rpos]
    linarith [cap_height h]
  have mp : MapsTo riemannZeta₁ (ball ρ (1/(2*(d:ℝ))))
      (closedBall (riemannZeta₁ ρ) ((cap h:ℝ)^4)) := by
    intro s hs
    rw [mem_closedBall,r0,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hs
    have l : 1/(2*(d:ℝ)) ≤ 1/(d:ℝ) := by gcongr;linarith
    have le : 1/(d:ℝ) ≤ 1 := (div_le_one dp).mpr (by exact_mod_cast hd)
    have re := (abs_le.mp (abs_re_le_norm (s-ρ))).1
    rw [sub_re] at re
    exact global s (by linarith) _ (by linarith) (by linarith [norm_le_norm_sub_add s ρ])
  have mem : z ∈ ball ρ (1/(2*(d:ℝ))) := by
    rw [mem_ball,dist_eq_norm]
    exact distz.trans_lt g.1
  have b := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    differentiable_riemannZeta₁.differentiableOn mp mem
  rw [r0,dist_zero_right,dist_eq_norm] at b
  exact b.trans ((mul_le_mul_of_nonneg_left distz (by positivity)).trans g.2)

set_option maxHeartbeats 600000 in
lemma right (h d : ℕ) (hd : 1 ≤ d) (ρ : ℂ) (r0 : riemannZeta ρ = 0)
    (rg : 1/2 + 1/(d:ℝ) ≤ ρ.re) (rt : ρ.re < 1) (ri : |ρ.im| ≤ (2:ℝ)^h) :
    ∃ a b : ℤ, accepts h d a b := by
  let P := scale h d
  have t := cap_large h
  have p := scale_cap h d
  have ph : 1 ≤ (P:ℝ) := by unfold P;linarith
  have dp : 0 < (d:ℝ) := by positivity
  have g := (mesh_size t p (scale_lower h d) dp (scale_d h d)).1
  have rpos : 0 < ρ.re := by linarith [show 0 < 1/(d:ℝ) by positivity]
  have hr : |ρ.re| ≤ (cap h:ℝ)/4 := by rw [abs_of_pos rpos];linarith
  have hi : |ρ.im| ≤ (cap h:ℝ)/4 := by linarith [cap_height h]
  obtain ⟨a,ha,la,ea⟩ := grid_coord ph t hr
  obtain ⟨b,hb,_,eb⟩ := grid_coord ph t hi
  let z := sample P a b
  obtain ⟨ar,bi⟩ := sample_eq P a b
  rw [← ar] at ea la
  rw [← bi] at eb
  have err : ‖z-ρ‖ ≤ 2/(P:ℝ)^4 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im]
    exact (add_le_add ea eb).trans_eq (by ring)
  have le : 1/(d:ℝ) ≤ 1 := (div_le_one dp).mpr (by exact_mod_cast hd)
  have half : 1/(d:ℝ) = 2*(1/(2*(d:ℝ))) := by ring
  have q : 1/(P:ℝ)^4 < 1/(2*(d:ℝ)) := (div_lt_div_of_pos_right (by norm_num : (1:ℝ)<2) (show 0 < (P:ℝ)^4 by positivity)).trans g
  have zr : 1/2 + 1/(2*(d:ℝ)) ≤ z.re := by
    unfold z
    linarith only [q,half,rg,(abs_le.mp ea).1]
  have zt : z.re < 1 := la.trans_lt rt
  have zi : |z.im| ≤ (cap h:ℝ)/2 := by
    unfold z
    apply abs_le.mpr
    constructor <;> linarith only [q,le,t,half,(abs_le.mp eb).1,(abs_le.mp eb).2,(abs_le.mp hi).1,(abs_le.mp hi).2]
  refine ⟨a,b,hd,ha,hb,zr,zt,zi,?_⟩
  have rn : ρ ≠ 1 := by intro e;rw [e,one_re] at rt;exact lt_irrefl _ rt
  rw [riemannZeta_eq_inv_sub_mul rn] at r0
  have f0 : riemannZeta₁ ρ = 0 := (mul_eq_zero.mp r0).resolve_left (inv_ne_zero (sub_ne_zero.mpr rn))
  have c := nearby hd ρ f0 rg rt ri err
  have v := input_range hd zr zt zi
  have pp : 0 < (P:ℝ) := by linarith
  apply (sq_eq _ pp).mpr
  rw [norm_sub_rev] at v
  apply (norm_le_norm_sub_add _ (riemannZeta₁ z)).trans
  apply (add_le_add v c).trans
  change 1/(4*(P:ℝ)) + 1/(4*(P:ℝ)) ≤ 1/(P:ℝ)
  field_simp
  norm_num
end
end RHDisk

open RHDisk OMA.S_mo_498281 Complex

theorem OMA.solution : type_of% @OMA.S_mo_498281.main := by
  refine ⟨sound,?_⟩
  intro h d hd ρ r0 rp rt ri gap
  rcases le_abs.mp gap with a | a
  · exact right h d hd ρ r0 (by linarith) rt ri
  · have n (k : ℕ) : ρ ≠ -(k:ℂ) := by
      intro e
      rw [e,neg_re,natCast_re] at rp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have rn : ρ ≠ 1 := by intro e;rw [e,one_re] at rt;exact lt_irrefl _ rt
    have z : riemannZeta (1-ρ) = 0 := by rw [riemannZeta_one_sub n rn,r0,mul_zero]
    apply right h d hd _ z
    · rw [sub_re,one_re];linarith
    · rw [sub_re,one_re];linarith
    · simpa using ri
