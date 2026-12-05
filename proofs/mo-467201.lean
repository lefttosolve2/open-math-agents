import OMAStatements.S_mo_467201
import Mathlib

-- Credit: @Oceanswave

/-!
# Linear Independence of Dilated Periodic Waveforms via Fourier Selection Rules & Parseval

Proves `OMA.S_mo_467201.main`:
1. Defines Fourier coefficients `fc u m = (2 * π)⁻¹ * ∫ t in 0..2π, exp (-i m t) * u t`
   and bridges them to Mathlib's `fourierCoeff` on `AddCircle (2 * π)` so `∀ m, fc u m = 0 → u = 0`
   via `has_pointwise_sum_fourier_series_of_summable`.
2. Proves the exact dilation selection rule: for `d ≥ 1`, `fc (fun t => u (d * t)) m = fc u q`
   when `m = d * q` and `0` when `¬ (d : ℤ) ∣ m`.
3. Splits `f = g + h` into even (`g(t) = (f(t) + f(-t))/2`, `g(0) = f(0) ≠ 0`) and odd
   (`h(t) = (f(t) - f(-t))/2`, `h(π/2) ≠ 0` by injectivity on `[0, 2π)`) parts, each with
   zero mean and therefore a least positive nonzero Fourier index `k₁, k₂ ≥ 1`.
4. For any finite relation `∑ c_n f(n t) = 0`, evaluating the `0`-th Fourier coefficient forces
   `c_0 = 0`, and evaluating the `(d₀ * k₁)`-th and `(d₀ * k₂)`-th Fourier coefficients of the
   even/odd projections at minimal positive index `d₀` forces `c_d + c_{-d} = 0` and
   `c_d - c_{-d} = 0` for all `d ≥ 1`.
-/

namespace OMA.Whitepaper_Mo467201

open Real Complex MeasureTheory

private noncomputable def fc (u : ℝ → ℂ) (m : ℤ) : ℂ :=
  ((1 : ℝ) / (2 * π)) • ∫ t in (0 : ℝ)..(2 * π),
    Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * u t

private lemma two_pi_pos : (0 : ℝ) < 2 * π := by positivity

private lemma fc_eq_addCircle_fourierCoeff (u : ℝ → ℂ) (hu_per : Function.Periodic u (2 * π))
    (m : ℤ) :
    haveI : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
    fc u m = fourierCoeff (T := 2 * π) (hu_per.lift) m := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  rw [fourierCoeff_eq_intervalIntegral (T := 2 * π) (hu_per.lift) m 0]
  rw [zero_add]
  unfold fc
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [smul_eq_mul, Function.Periodic.lift_coe]
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma eq_zero_of_fc_eq_zero {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * π)) (hfc : ∀ m : ℤ, fc u m = 0) :
    ∀ t : ℝ, u t = 0 := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  let U : C(AddCircle (2 * π), ℂ) := ⟨hu_per.lift, hu_cont.quotient_lift _⟩
  have hU_fc : ∀ m : ℤ, fourierCoeff (T := 2 * π) U m = 0 := by
    intro m
    change fourierCoeff (T := 2 * π) hu_per.lift m = 0
    exact (fc_eq_addCircle_fourierCoeff u hu_per m).symm.trans (hfc m)
  have hsum : Summable (fourierCoeff (T := 2 * π) U) := by
    have hfun : fourierCoeff (T := 2 * π) U = 0 := funext hU_fc
    rw [hfun]
    exact summable_zero
  intro t
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (t : AddCircle (2 * π))
  have hzero : HasSum (fun i : ℤ => fourierCoeff (T := 2 * π) U i • fourier i (t : AddCircle (2 * π))) 0 := by
    have hfun : (fun i : ℤ => fourierCoeff (T := 2 * π) U i • fourier i (t : AddCircle (2 * π))) = 0 := by
      ext i; simp [hU_fc i]
    rw [hfun]
    exact hasSum_zero
  have heq : U (t : AddCircle (2 * π)) = 0 := hpt.unique hzero
  change hu_per.lift (t : AddCircle (2 * π)) = 0 at heq
  rwa [Function.Periodic.lift_coe] at heq

private lemma fc_add {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) (m : ℤ) :
    fc (fun t => u t + v t) m = fc u m + fc v m := by
  unfold fc
  have hcont : ∀ w : ℝ → ℂ, Continuous w →
      IntervalIntegrable (fun t : ℝ =>
        Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * w t) volume 0 (2 * π) := by
    intro w hw
    refine Continuous.intervalIntegrable ?_ _ _
    exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const _ |>.neg)).mul hw
  have hmul : ∀ t : ℝ,
      Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * (u t + v t) =
      Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * u t +
      Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * v t :=
    fun t => mul_add _ _ _
  simp_rw [hmul]
  rw [intervalIntegral.integral_add (hcont u hu) (hcont v hv), smul_add]

private lemma fc_smul (c : ℂ) (u : ℝ → ℂ) (m : ℤ) :
    fc (fun t => c * u t) m = c * fc u m := by
  unfold fc
  have hmul : ∀ t : ℝ,
      Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * (c * u t) =
      c * (Complex.exp (-(2 * π * Complex.I * (m : ℂ) * (t : ℂ) / (2 * π : ℂ))) * u t) :=
    fun t => by ring
  simp_rw [hmul]
  rw [intervalIntegral.integral_const_mul]
  simp only [Complex.real_smul]
  ring

private lemma fc_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℂ)
    (hu : ∀ i ∈ s, Continuous (u i)) (m : ℤ) :
    fc (fun t => ∑ i ∈ s, u i t) m = ∑ i ∈ s, fc (u i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold fc
    simp
  | insert a s ha ih =>
    have hcont_a : Continuous (u a) := hu a (Finset.mem_insert_self a s)
    have hcont_s : Continuous (fun t => ∑ i ∈ s, u i t) :=
      continuous_finsetSum s fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have heq : (fun t => ∑ i ∈ insert a s, u i t) = (fun t => u a t + ∑ i ∈ s, u i t) := by
      ext t; exact Finset.sum_insert ha
    rw [heq, fc_add hcont_a hcont_s, Finset.sum_insert ha, ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))]

private lemma fc_zero_of_const (c : ℂ) : fc (fun _ => c) 0 = c := by
  unfold fc
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero, one_mul,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  push_cast
  field_simp [h2pi]

private lemma fc_dilate_eq {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u (2 * π)) {d : ℕ} (hd : 0 < d) (m : ℤ) :
    fc (fun t => u ((d : ℝ) * t)) m =
      if (d : ℤ) ∣ m then fc u (m / (d : ℤ)) else 0 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast two_pi_pos.ne'
  have hker : ∀ (k : ℤ) (t : ℝ),
      -(2 * π * Complex.I * (k : ℂ) * (t : ℂ) / (2 * π : ℂ)) = -(Complex.I * (k : ℂ) * (t : ℂ)) := by
    intro k t
    field_simp [h2pi_ne]
  -- Split [0, 2π] into d subintervals [2π j / d, 2π (j+1) / d]
  let g : ℝ → ℂ := fun t => Complex.exp (-(Complex.I * (m : ℂ) * (t : ℂ))) * u ((d : ℝ) * t)
  have hg_cont : Continuous g := by
    refine (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul ?_
    exact hu_cont.comp (continuous_const.mul continuous_id)
  have hsplit :
      (∫ t in (0 : ℝ)..(2 * π), g t) =
        ∑ j ∈ Finset.range d,
          ∫ t in ((j : ℝ) * (2 * π / d))..(((j + 1 : ℕ) : ℝ) * (2 * π / d)), g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ => (j : ℝ) * (2 * π / d)) (f := g) (n := d)
      (fun j _ => hg_cont.intervalIntegrable _ _)
    rw [Nat.cast_zero, zero_mul, mul_div_cancel₀ _ hdR.ne'] at h
    exact h.symm
  -- Shift each subinterval j to [0, 2π/d], pulling out exp(-2π i m j / d)
  have hsub : ∀ j ∈ Finset.range d,
      (∫ t in ((j : ℝ) * (2 * π / d))..(((j + 1 : ℕ) : ℝ) * (2 * π / d)), g t) =
        Complex.exp (-(2 * π * Complex.I * (m : ℂ) / (d : ℂ))) ^ j *
          ∫ s in (0 : ℝ)..(2 * π / d), g s := by
    intro j _
    let a : ℝ := (j : ℝ) * (2 * π / d)
    have hhi : ((j + 1 : ℕ) : ℝ) * (2 * π / d) = 2 * π / d + a := by
      push_cast; ring
    have hlo : (j : ℝ) * (2 * π / d) = 0 + a := by simp [a]
    rw [hhi, hlo, ← intervalIntegral.integral_comp_add_right g a]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [g, a]
    have hu_shift : u ((d : ℝ) * (s + (j : ℝ) * (2 * π / d))) = u ((d : ℝ) * s) := by
      have harg : (d : ℝ) * (s + (j : ℝ) * (2 * π / d)) = (d : ℝ) * s + (j : ℝ) * (2 * π) := by
        field_simp [hdR.ne']
      rw [harg]
      exact hu_per.nat_mul j ((d : ℝ) * s)
    rw [hu_shift, ← mul_assoc]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hdC]
    ring
  have hfc_eq : fc (fun t => u ((d : ℝ) * t)) m =
      ((1 : ℝ) / (2 * π)) •
        ((∑ j ∈ Finset.range d, Complex.exp (-(2 * π * Complex.I * (m : ℂ) / (d : ℂ))) ^ j) *
          ∫ s in (0 : ℝ)..(2 * π / d), g s) := by
    unfold fc
    congr 1
    simp_rw [hker]
    change (∫ t in (0 : ℝ)..(2 * π), g t) = _
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.sum_mul]
  rw [hfc_eq]
  let ω : ℂ := Complex.exp (-(2 * π * Complex.I * (m : ℂ) / (d : ℂ)))
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hq_div : (d : ℤ) * q / (d : ℤ) = q :=
      Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hd.ne')
    rw [hq_div]
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hexp : -(2 * π * Complex.I * (((d : ℤ) * q : ℤ) : ℂ) / (d : ℂ)) =
          ((-q : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (-q)
    have hsum_d : (∑ j ∈ Finset.range d, ω ^ j) = (d : ℂ) := by
      simp [hω1]
    rw [hsum_d]
    -- Change of variable v = d * s on [0, 2π/d] → [0, 2π]
    have hch : (d : ℝ) * (2 * π / d) = 2 * π := mul_div_cancel₀ _ hdR.ne'
    have hsub_int := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ => Complex.exp (-(Complex.I * (q : ℂ) * (v : ℂ))) * u v)
      (a := (0 : ℝ)) (b := 2 * π / d) (c := (d : ℝ)) hdR.ne'
    rw [mul_zero, hch] at hsub_int
    have hg_match : ∀ s : ℝ, g s =
        Complex.exp (-(Complex.I * (q : ℂ) * (((d : ℝ) * s : ℝ) : ℂ))) * u ((d : ℝ) * s) := by
      intro s
      dsimp only [g]
      congr 2
      push_cast
      ring
    simp_rw [hg_match]
    rw [hsub_int]
    unfold fc
    simp_rw [hker]
    simp only [Complex.real_smul]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    push_cast
    field_simp [hdC]
  · have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hmq : (-(m : ℂ)) = (d : ℂ) * (k : ℂ) := by
        have h' : -(2 * π * Complex.I * (m : ℂ)) = (k : ℂ) * (2 * π * Complex.I) * (d : ℂ) := by
          have := congrArg (· * (d : ℂ)) hk
          rwa [neg_mul, div_mul_cancel₀ _ hdC] at this
        have h'' : (2 * π * Complex.I) * (-(m : ℂ)) = (2 * π * Complex.I) * ((d : ℂ) * (k : ℂ)) := by
          linear_combination h'
        exact mul_left_cancel₀ h2piI h''
      have hZ : -(m : ℤ) = (d : ℤ) * k := by exact_mod_cast hmq
      exact hdvd ⟨-k, by linear_combination -hZ⟩
    have hωd : ω ^ d = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hexp : (d : ℂ) * -(2 * π * Complex.I * (m : ℂ) / (d : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast
        field_simp [hdC]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    have hgeom : (∑ j ∈ Finset.range d, ω ^ j) = 0 := by
      have hmul := geom_sum_mul ω d
      rw [hωd, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hωne)
    rw [hgeom, zero_mul, smul_zero]

private lemma fc_neg_arg {u : ℝ → ℂ} (hu_per : Function.Periodic u (2 * π)) (m : ℤ) :
    fc (fun t => u (-t)) m = fc u (-m) := by
  unfold fc
  congr 1
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  have hker : ∀ (k : ℤ) (t : ℝ),
      -(2 * π * Complex.I * (k : ℂ) * (t : ℂ) / (2 * π : ℂ)) = -(Complex.I * (k : ℂ) * (t : ℂ)) := by
    intro k t; field_simp [h2pi_ne]
  simp_rw [hker]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun s : ℝ => Complex.exp (-(Complex.I * ((-m : ℤ) : ℂ) * (s : ℂ))) * u s)
    (a := (0 : ℝ)) (b := 2 * π) (d := 2 * π)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hu_t : u (2 * π - t) = u (-t) := by
    have : 2 * π - t = -t + 2 * π := by ring
    rw [this]
    exact hu_per (-t)
  rw [hu_t]
  congr 1
  have hexp :
      -(Complex.I * ((-m : ℤ) : ℂ) * ((2 * π - t : ℝ) : ℂ)) =
        -(Complex.I * (m : ℂ) * (t : ℂ)) + (m : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]

private lemma zero_of_dilated_relation {u : ℝ → ℂ}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u (2 * π))
    (hu_mean : fc u 0 = 0) (hu_sym : ∀ k : ℤ, fc u (-k) = fc u k ∨ fc u (-k) = -fc u k)
    (hu_nz : ∃ t : ℝ, u t ≠ 0)
    (S : Finset ℕ) (hS_pos : ∀ d ∈ S, 0 < d) (c : ℕ → ℂ)
    (hrel : ∀ t : ℝ, ∑ d ∈ S, c d * u ((d : ℝ) * t) = 0) :
    ∀ d ∈ S, c d = 0 := by
  -- First find a positive integer k₀ with fc u k₀ ≠ 0 (and minimal!)
  have hex_k : ∃ k : ℕ, 0 < k ∧ fc u (k : ℤ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ m : ℤ, fc u m = 0 := by
      intro m
      rcases lt_trichotomy m 0 with hlt | rfl | hgt
      · have hk : 0 < (-m).toNat := by omega
        have hkm : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have hneg0 : fc u (-m) = 0 := by rw [← hkm]; exact hall _ hk
        rcases hu_sym m with h | h
        · exact h.symm.trans hneg0
        · have : -fc u m = 0 := h.symm.trans hneg0
          exact neg_eq_zero.mp this
      · exact hu_mean
      · have hk : 0 < m.toNat := by omega
        have hkm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        rw [← hkm]
        exact hall _ hk
    obtain ⟨t, ht⟩ := hu_nz
    exact ht (eq_zero_of_fc_eq_zero hu_cont hu_per hzero t)
  classical
  let k₀ : ℕ := Nat.find hex_k
  have hk₀_spec : 0 < k₀ ∧ fc u (k₀ : ℤ) ≠ 0 := Nat.find_spec hex_k
  have hk₀_min : ∀ k : ℕ, 0 < k → k < k₀ → fc u (k : ℤ) = 0 := by
    intro k hk hlt
    by_contra hne
    exact Nat.find_min hex_k hlt ⟨hk, hne⟩
  -- Suppose some d ∈ S has c d ≠ 0; pick minimal such d₀!
  by_contra hnot
  push Not at hnot
  let T := S.filter (fun d => c d ≠ 0)
  have hT_ne : T.Nonempty := by
    obtain ⟨d, hdS, hcd⟩ := hnot
    exact ⟨d, Finset.mem_filter.mpr ⟨hdS, hcd⟩⟩
  let d₀ := T.min' hT_ne
  have hd₀_T : d₀ ∈ T := Finset.min'_mem T hT_ne
  have hd₀_S : d₀ ∈ S := (Finset.mem_filter.mp hd₀_T).1
  have hcd₀ : c d₀ ≠ 0 := (Finset.mem_filter.mp hd₀_T).2
  have hd₀_pos : 0 < d₀ := hS_pos d₀ hd₀_S
  have hd₀_min : ∀ d ∈ S, c d ≠ 0 → d₀ ≤ d := fun d hdS hcd =>
    Finset.min'_le T d (Finset.mem_filter.mpr ⟨hdS, hcd⟩)
  -- Take the (d₀ * k₀)-th Fourier coefficient of ∑ d ∈ S, c d * u (d * t) = 0
  have hfc0 : fc (fun t => ∑ d ∈ S, c d * u ((d : ℝ) * t)) ((d₀ * k₀ : ℕ) : ℤ) = 0 := by
    simp_rw [hrel]
    unfold fc
    simp
  rw [fc_finset_sum S (fun d t => c d * u ((d : ℝ) * t))
    (fun d _ => continuous_const.mul (hu_cont.comp (continuous_const.mul continuous_id)))] at hfc0
  have hterm : ∀ d ∈ S,
      fc (fun t => c d * u ((d : ℝ) * t)) ((d₀ * k₀ : ℕ) : ℤ) =
        if d = d₀ then c d₀ * fc u (k₀ : ℤ) else 0 := by
    intro d hdS
    rw [fc_smul, fc_dilate_eq hu_cont hu_per (hS_pos d hdS)]
    by_cases hdd : d = d₀
    · subst hdd
      rw [if_pos rfl, if_pos ⟨(k₀ : ℤ), by push_cast; ring⟩]
      congr 2
      push_cast
      exact Int.mul_ediv_cancel_left (k₀ : ℤ) (Int.natCast_ne_zero.mpr hd₀_pos.ne')
    · rw [if_neg hdd]
      by_cases hcd : c d = 0
      · rw [hcd, zero_mul]
      · have hd_gt : d₀ < d := lt_of_le_of_ne (hd₀_min d hdS hcd) (Ne.symm hdd)
        split_ifs with hdvd
        · obtain ⟨q, hq⟩ := hdvd
          have hdk : (d : ℤ) * q = (d₀ : ℤ) * (k₀ : ℤ) := by
            have : ((d₀ * k₀ : ℕ) : ℤ) = (d₀ : ℤ) * (k₀ : ℤ) := by push_cast; rfl
            linarith
          have hq_nat_pos : 0 < q := by
            have hprod_pos : (0 : ℤ) < (d₀ : ℤ) * (k₀ : ℤ) :=
              mul_pos (Nat.cast_pos.mpr hd₀_pos) (Nat.cast_pos.mpr hk₀_spec.1)
            have hd_posZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (hS_pos d hdS)
            nlinarith
          have hq_lt : q < (k₀ : ℤ) := by
            have hd_gtZ : (d₀ : ℤ) < (d : ℤ) := by exact_mod_cast hd_gt
            nlinarith
          have hdiv : ((d₀ * k₀ : ℕ) : ℤ) / (d : ℤ) = q := by
            rw [hq]
            exact Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr (hS_pos d hdS).ne')
          rw [hdiv]
          have hq_eq : q = (q.toNat : ℤ) := (Int.toNat_of_nonneg (le_of_lt hq_nat_pos)).symm
          rw [hq_eq, hk₀_min q.toNat (by omega) (by omega), mul_zero]
        · exact mul_zero _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S d₀, if_pos hd₀_S] at hfc0
  exact (mul_ne_zero hcd₀ hk₀_spec.2) hfc0

private lemma main_proof : type_of% @OMA.S_mo_467201.main := by
  intro f hf_cont hf_per hf_ne hf_inj hf_mean
  rw [linearIndependent_iff']
  intro s c hrel
  have hrel_pt : ∀ t : ℝ, ∑ n ∈ s, c n * f ((n : ℝ) * t) = 0 := by
    intro t
    have ht := congrFun hrel t
    simpa [Finset.sum_apply, smul_eq_mul] using ht
  -- Step 1: 0-th Fourier coefficient of f is 0
  have hf_fc0 : fc f 0 = 0 := by
    unfold fc
    simp [hf_mean]
  -- Step 2: Prove c 0 = 0 (if 0 ∈ s)
  have hc0 : (0 : ℤ) ∈ s → c 0 = 0 := by
    intro h0s
    have hfc_rel : fc (fun t => ∑ n ∈ s, c n * f ((n : ℝ) * t)) 0 = 0 := by
      simp_rw [hrel_pt]
      unfold fc
      simp
    rw [fc_finset_sum s (fun n t => c n * f ((n : ℝ) * t))
      (fun n _ => continuous_const.mul (hf_cont.comp (continuous_const.mul continuous_id)))] at hfc_rel
    have hterm : ∀ n ∈ s, fc (fun t => c n * f ((n : ℝ) * t)) 0 = if n = 0 then c 0 * f 0 else 0 := by
      intro n _
      rw [fc_smul]
      rcases lt_trichotomy n 0 with hlt | rfl | hgt
      · rw [if_neg hlt.ne]
        let d : ℕ := (-n).toNat
        have hd_pos : 0 < d := by omega
        have hn_eq : (n : ℝ) = -((d : ℝ)) := by
          have : (d : ℤ) = -n := Int.toNat_of_nonneg (by omega)
          have hR : (d : ℝ) = -(n : ℝ) := by exact_mod_cast this
          linarith
        have hfn : (fun t : ℝ => f ((n : ℝ) * t)) = (fun t : ℝ => f (-((d : ℝ) * t))) := by
          ext t; rw [hn_eq]; ring_nf
        have hneg_per : Function.Periodic (fun t => f (-t)) (2 * π) := fun t => by
          dsimp only
          have h := hf_per (-t - 2 * π)
          have h1 : -t - 2 * π + 2 * π = -t := by ring
          have h2 : -(t + 2 * π) = -t - 2 * π := by ring
          rw [h1] at h
          rw [h2]
          exact h.symm
        rw [hfn, fc_dilate_eq (u := fun t => f (-t)) (hf_cont.comp continuous_neg) hneg_per hd_pos 0]
        simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, fc_neg_arg hf_per, neg_zero, hf_fc0, mul_zero]
      · rw [if_pos rfl]
        simp only [Int.cast_zero, zero_mul, fc_zero_of_const]
      · rw [if_neg hgt.ne']
        let d : ℕ := n.toNat
        have hd_pos : 0 < d := by omega
        have hn_eq : (n : ℝ) = (d : ℝ) := by
          have : (d : ℤ) = n := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this.symm
        simp_rw [hn_eq]
        rw [fc_dilate_eq hf_cont hf_per hd_pos 0]
        simp [hf_fc0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s 0, if_pos h0s] at hfc_rel
    exact (mul_eq_zero.mp hfc_rel).resolve_right (hf_ne 0)
  -- Step 3: Even/odd split on positive integers S = {n.natAbs | n ∈ s, n ≠ 0}
  let S : Finset ℕ := (s.erase 0).image Int.natAbs
  have hS_pos : ∀ d ∈ S, 0 < d := by
    intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    exact Int.natAbs_pos.mpr (Finset.mem_erase.mp hn).1
  let cext : ℤ → ℂ := fun n => if n ∈ s then c n else 0
  have hrel_S : ∀ t : ℝ, ∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * t) + cext (-(d : ℤ)) * f (-((d : ℝ) * t))) = 0 := by
    intro t
    have h0 : ∑ n ∈ s.erase 0, c n * f ((n : ℝ) * t) = 0 := by
      by_cases h0s : (0 : ℤ) ∈ s
      · have hsplit := Finset.add_sum_erase s (fun n => c n * f ((n : ℝ) * t)) h0s
        rw [hc0 h0s, zero_mul, zero_add] at hsplit
        rw [hsplit]
        exact hrel_pt t
      · rw [Finset.erase_eq_of_notMem h0s]
        exact hrel_pt t
    rw [← h0]
    -- Partition s.erase 0 by natAbs
    have hpart :
        ∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * t) + cext (-(d : ℤ)) * f (-((d : ℝ) * t))) =
        ∑ d ∈ S, ∑ n ∈ (s.erase 0).filter (fun n => n.natAbs = d), c n * f ((n : ℝ) * t) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := hS_pos d hd
      have hne_pn : (d : ℤ) ≠ -(d : ℤ) := by omega
      have hfilt : (s.erase 0).filter (fun n => n.natAbs = d) =
          ({(d : ℤ), -(d : ℤ)} : Finset ℤ).filter (fun n => n ∈ s) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hns⟩, habs⟩
          refine ⟨?_, hns⟩
          rcases Int.natAbs_eq n with h | h
          · left; omega
          · right; omega
        · rintro ⟨rfl | rfl, hns⟩
          · exact ⟨⟨by omega, hns⟩, by simp⟩
          · exact ⟨⟨by omega, hns⟩, by simp⟩
      rw [hfilt, Finset.sum_filter, Finset.sum_pair hne_pn]
      simp [cext]
    rw [hpart, ← Finset.sum_fiberwise_of_maps_to (g := Int.natAbs) (fun n hn => Finset.mem_image_of_mem _ hn)]
  -- Even part g(t) = (f(t) + f(-t)) / 2, Odd part h(t) = (f(t) - f(-t)) / 2
  let g : ℝ → ℂ := fun t => (f t + f (-t)) / 2
  let h : ℝ → ℂ := fun t => (f t - f (-t)) / 2
  have hf_neg_per : ∀ t : ℝ, f (-(t + 2 * π)) = f (-t) := fun t => by
    have h := hf_per (-t - 2 * π)
    have h1 : -t - 2 * π + 2 * π = -t := by ring
    have h2 : -(t + 2 * π) = -t - 2 * π := by ring
    rw [h1] at h
    rw [h2]
    exact h.symm
  have hg_cont : Continuous g := ((hf_cont.add (hf_cont.comp continuous_neg)).div_const 2)
  have hh_cont : Continuous h := ((hf_cont.sub (hf_cont.comp continuous_neg)).div_const 2)
  have hg_per : Function.Periodic g (2 * π) := fun t => by dsimp only [g]; rw [hf_per t, hf_neg_per t]
  have hh_per : Function.Periodic h (2 * π) := fun t => by dsimp only [h]; rw [hf_per t, hf_neg_per t]
  have hg_fc : ∀ m : ℤ, fc g m = (fc f m + fc f (-m)) / 2 := by
    intro m
    have heq : g = (fun t => (1 / 2 : ℂ) * (f t + f (-t))) := by ext t; dsimp only [g]; ring
    have hneg_cont : Continuous (fun t => f (-t)) := hf_cont.comp continuous_neg
    rw [heq, fc_smul, fc_add (u := f) (v := fun t => f (-t)) hf_cont hneg_cont, fc_neg_arg hf_per]
    ring
  have hh_fc : ∀ m : ℤ, fc h m = (fc f m - fc f (-m)) / 2 := by
    intro m
    have heq : h = (fun t => (1 / 2 : ℂ) * (f t + (-1 : ℂ) * f (-t))) := by ext t; dsimp only [h]; ring
    have hneg_cont : Continuous (fun t => (-1 : ℂ) * f (-t)) := continuous_const.mul (hf_cont.comp continuous_neg)
    rw [heq, fc_smul, fc_add (u := f) (v := fun t => (-1 : ℂ) * f (-t)) hf_cont hneg_cont,
      fc_smul, fc_neg_arg hf_per]
    ring
  have hg_nz : ∃ t : ℝ, g t ≠ 0 := ⟨0, by dsimp only [g]; simp [hf_ne 0]⟩
  have hh_nz : ∃ t : ℝ, h t ≠ 0 := by
    refine ⟨π / 2, ?_⟩
    dsimp only [h]
    have hneg : f (-(π / 2)) = f (3 * π / 2) := by
      have := hf_per (-(π / 2))
      have heq : -(π / 2) + 2 * π = 3 * π / 2 := by ring
      rw [heq] at this
      exact this.symm
    rw [hneg]
    have hne_val : f (π / 2) ≠ f (3 * π / 2) := fun heq => by
      have h1 : π / 2 ∈ Set.Ico (0 : ℝ) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h2 : 3 * π / 2 ∈ Set.Ico (0 : ℝ) (2 * π) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hpi := hf_inj h1 h2 heq
      linarith [Real.pi_pos]
    exact div_ne_zero (sub_ne_zero.mpr hne_val) two_ne_zero
  have hg_rel : ∀ t : ℝ, ∑ d ∈ S, (cext (d : ℤ) + cext (-(d : ℤ))) * g ((d : ℝ) * t) = 0 := by
    intro t
    have h1 := hrel_S t
    have h2 := hrel_S (-t)
    have hcomb : (∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * t) + cext (-(d : ℤ)) * f (-((d : ℝ) * t))) +
        ∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * (-t)) + cext (-(d : ℤ)) * f (-((d : ℝ) * (-t))))) / 2 = 0 := by
      rw [h1, h2]; simp
    rw [← hcomb, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [g]
    have hm1 : (d : ℝ) * (-t) = -((d : ℝ) * t) := by ring
    rw [hm1, neg_neg]
    ring
  have hh_rel : ∀ t : ℝ, ∑ d ∈ S, (cext (d : ℤ) - cext (-(d : ℤ))) * h ((d : ℝ) * t) = 0 := by
    intro t
    have h1 := hrel_S t
    have h2 := hrel_S (-t)
    have hcomb : (∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * t) + cext (-(d : ℤ)) * f (-((d : ℝ) * t))) -
        ∑ d ∈ S, (cext (d : ℤ) * f ((d : ℝ) * (-t)) + cext (-(d : ℤ)) * f (-((d : ℝ) * (-t))))) / 2 = 0 := by
      rw [h1, h2]; simp
    rw [← hcomb, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [h]
    have hm1 : (d : ℝ) * (-t) = -((d : ℝ) * t) := by ring
    rw [hm1, neg_neg]
    ring
  have hsum_zero : ∀ d ∈ S, cext (d : ℤ) + cext (-(d : ℤ)) = 0 :=
    zero_of_dilated_relation hg_cont hg_per (by rw [hg_fc, neg_zero, hf_fc0]; simp)
      (fun k => Or.inl (by rw [hg_fc, hg_fc, neg_neg, add_comm])) hg_nz S hS_pos _ hg_rel
  have hsub_zero : ∀ d ∈ S, cext (d : ℤ) - cext (-(d : ℤ)) = 0 :=
    zero_of_dilated_relation hh_cont hh_per (by rw [hh_fc, neg_zero, hf_fc0]; simp)
      (fun k => Or.inr (by rw [hh_fc, hh_fc, neg_neg]; ring)) hh_nz S hS_pos _ hh_rel
  intro n hns
  by_cases hn0 : n = 0
  · subst hn0; exact hc0 hns
  · have hdS : n.natAbs ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hn0, hns⟩)
    have h1 := hsum_zero n.natAbs hdS
    have h2 := hsub_zero n.natAbs hdS
    have hcp : cext (n.natAbs : ℤ) = 0 := by
      have : (2 : ℂ) * cext (n.natAbs : ℤ) = 0 := by linear_combination h1 + h2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hcn : cext (-(n.natAbs : ℤ)) = 0 := by
      linear_combination h1 - hcp
    rcases Int.natAbs_eq n with h | h
    · have : cext n = 0 := by rwa [← h] at hcp
      simpa [cext, if_pos hns] using this
    · have : cext n = 0 := by rwa [← h] at hcn
      simpa [cext, if_pos hns] using this

end OMA.Whitepaper_Mo467201

theorem OMA.solution : type_of% @OMA.S_mo_467201.main :=
  OMA.Whitepaper_Mo467201.main_proof
