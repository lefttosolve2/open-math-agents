import OMAStatements.S_mo_207547
import Mathlib

open MeasureTheory Set Filter

namespace Mo207547Proof

lemma norm_sq_sum_exp (S : Finset ℤ) (r : ℤ → ℝ) (x t : ℝ) :
    ‖∑ k ∈ S, (r k : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))‖ ^ 2 =
      ∑ k ∈ S, ∑ j ∈ S, r k * r j * Real.cos (((k - j).natAbs : ℕ) * x) := by
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-Complex.I * (x : ℂ) * ((t + (j : ℝ) : ℝ) : ℂ)) =
      Complex.I * (x : ℂ) * ((t + (j : ℝ) : ℝ) : ℂ) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  have hexp :
      (r k : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)) *
        ((r j : ℂ) * Complex.exp (Complex.I * (x : ℂ) * ((t + (j : ℝ) : ℝ) : ℂ))) =
      ((r k * r j : ℝ) : ℂ) * Complex.exp ((((j - k : ℤ) : ℝ) * x : ℝ) * Complex.I) := by
    push_cast
    rw [show (r k : ℂ) * Complex.exp (-Complex.I * ↑x * (↑t + ↑k)) *
          ((r j : ℂ) * Complex.exp (Complex.I * ↑x * (↑t + ↑j))) =
        (r k : ℂ) * (r j : ℂ) *
          (Complex.exp (-Complex.I * ↑x * (↑t + ↑k)) * Complex.exp (Complex.I * ↑x * (↑t + ↑j))) by ring]
    rw [← Complex.exp_add]
    congr 2
    ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  rcases Int.natAbs_eq (k - j) with h | h
  · have h1 : ((j - k : ℤ) : ℝ) = -(((k - j).natAbs : ℕ) : ℝ) := by
      have hZ : (j - k : ℤ) = -((k - j).natAbs : ℤ) := by omega
      rw [hZ, Int.cast_neg, Int.cast_natCast]
    rw [h1, neg_mul, Real.cos_neg]
  · have h1 : ((j - k : ℤ) : ℝ) = (((k - j).natAbs : ℕ) : ℝ) := by
      have hZ : (j - k : ℤ) = ((k - j).natAbs : ℤ) := by omega
      rw [hZ, Int.cast_natCast]
    rw [h1]

lemma exp_neg_I_two_pi_int (n k : ℤ) :
    Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (k : ℂ)) = 1 := by
  have h : -Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (k : ℂ) =
      ((-(n * k) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-(n * k))

end Mo207547Proof

open Mo207547Proof OMA.S_mo_207547 in
theorem OMA.solution : type_of% @OMA.S_mo_207547.main := by
  intro φ hcs hL2
  -- Find `M : ℕ` such that `φ t = 0` for `|t| ≥ M`.
  have hbdd : Bornology.IsBounded (tsupport φ) := hcs.isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
  let M : ℕ := Nat.ceil (max R 0) + 1
  have hsupp : ∀ t : ℝ, M ≤ |t| → φ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have hball := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have hMgt : R < (M : ℝ) := by
      have h1 : R ≤ max R 0 := le_max_left _ _
      have h2 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
      have h3 : (M : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by simp [M]
      linarith
    linarith
  let S : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  have hS_card : ∀ k ∈ S, ∀ j ∈ S, (k - j).natAbs ≤ 2 * M + 2 := by
    intro k hk j hj
    rw [Finset.mem_Icc] at hk hj
    omega
  -- Define `N = 2 * M + 2` and coefficients `a : Fin (N + 1) → ℝ`
  let N : ℕ := 2 * M + 2
  let a : Fin (N + 1) → ℝ := fun m =>
    ∑ k ∈ S, ∑ j ∈ S,
      if (k - j).natAbs = (m : ℕ) then
        ∫ t in (0 : ℝ)..1, φ (t + (k : ℝ)) * φ (t + (j : ℝ))
      else 0
  refine ⟨N, a, fun x => ?_⟩
  -- Define the periodized function `ψ t`
  let ψ : ℝ → ℂ := fun t =>
    ∑ k ∈ S, (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))
  -- Show `ψ` is in `L^2` on `Ioc 0 1`
  have hshift_L2 : ∀ k : ℤ, MemLp (fun t : ℝ => φ (t + (k : ℝ))) 2 volume := fun k =>
    hL2.comp_measurePreserving (measurePreserving_add_right volume (k : ℝ))
  have hterm_L2 : ∀ k : ℤ,
      MemLp (fun t : ℝ => (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)))
        2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro k
    have hφk_res : MemLp (fun t : ℝ => φ (t + (k : ℝ))) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hshift_L2 k).restrict (Ioc (0 : ℝ) 1)
    have hφkC_meas : AEStronglyMeasurable (fun t : ℝ => (φ (t + (k : ℝ)) : ℂ))
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hφk_res.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)))
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      refine hφkC_meas.mul ?_
      exact (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))).aestronglyMeasurable
    refine hφk_res.mono hmeas (Filter.Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_real]
    have hnorm_exp : ‖Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ) =
          ((-x * (t + (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm_exp, mul_one]
  have hψ_L2 : MemLp ψ 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    memLp_finsetSum S (fun k _ => hterm_L2 k)
  -- Show `fourierCoeffOn (0 < 1) ψ n = fourierHat φ (x + 2πn)`
  have hfc : ∀ n : ℤ,
      fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) ψ n =
        fourierHat φ (x + 2 * Real.pi * (n : ℝ)) := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    have hcongr :
        (∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle (1 - 0 : ℝ)) • ψ t) =
        ∫ t in (0 : ℝ)..1, ∑ k ∈ S,
          (φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [ψ, smul_eq_mul, Finset.mul_sum, fourier_coe_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hf1 :
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑t / ↑((1 : ℝ) - 0)) =
          Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (t : ℂ)) := by
        congr 1; push_cast; ring
      rw [hf1]
      rw [show Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (t : ℂ)) *
            ((φ (t + (k : ℝ)) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))) =
          (φ (t + (k : ℝ)) : ℂ) *
            (Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) : ℝ) * (k : ℂ)) *
              Complex.exp (-Complex.I * (x : ℂ) * ((t + (k : ℝ) : ℝ) : ℂ))) by
        rw [exp_neg_I_two_pi_int n k, mul_one]; ring]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hcongr]
    -- Show each summand is integrable on `ℝ`
    have hint_full : Integrable (fun u : ℝ =>
        (φ u : ℂ) * Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))) volume := by
      have hφ1 : Integrable φ volume := by
        have hφ_ind : Set.indicator (Icc (-(M : ℝ)) (M : ℝ)) φ = φ := by
          ext u
          by_cases hu : u ∈ Icc (-(M : ℝ)) (M : ℝ)
          · exact Set.indicator_of_mem hu φ
          · rw [Set.indicator_of_notMem hu]
            symm
            apply hsupp u
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
            rcases hu with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
        rw [← hφ_ind, integrable_indicator_iff measurableSet_Icc]
        exact (hL2.restrict (Icc (-(M : ℝ)) (M : ℝ))).integrable one_le_two
      have hφ1C_meas : AEStronglyMeasurable (fun u : ℝ => (φ u : ℂ)) volume :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hφ1.aestronglyMeasurable
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => (φ u : ℂ) * Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ)))
          volume :=
        hφ1C_meas.mul
          (by fun_prop : Continuous fun u : ℝ =>
            Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))).aestronglyMeasurable
      refine hφ1.mono hmeas (Filter.Eventually.of_forall (fun u => ?_))
      rw [norm_mul, Complex.norm_real]
      have hne : ‖Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show -Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ) =
            ((-(x + 2 * Real.pi * (n : ℝ)) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hne, mul_one]
    let g : ℝ → ℂ := fun u =>
      (φ u : ℂ) * Complex.exp (-Complex.I * ((x + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (u : ℂ))
    change (∫ t in (0 : ℝ)..1, ∑ k ∈ S, g (t + (k : ℝ))) = ∫ u : ℝ, g u
    rw [intervalIntegral.integral_finsetSum]
    swap
    · intro k _
      exact (hint_full.comp_add_right (k : ℝ)).intervalIntegrable
    have hshift : ∑ k ∈ S, ∫ t in (0 : ℝ)..1, g (t + (k : ℝ)) =
        ∑ k ∈ S, ∫ u in (k : ℝ)..((k : ℝ) + 1), g u := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_comp_add_right g (k : ℝ), zero_add, add_comm 1 (k : ℝ)]
    rw [hshift]
    -- Re-index `S = Icc (-(M:ℤ)-1) (M+1)` as `range (2*M + 3)` and combine adjacent intervals!
    let K0 : ℤ := -(M : ℤ) - 1
    have hreindex : ∑ k ∈ S, ∫ u in (k : ℝ)..((k : ℝ) + 1), g u =
        ∑ i ∈ Finset.range (2 * M + 3), ∫ u in ((K0 : ℝ) + (i : ℝ))..((K0 : ℝ) + ((i + 1 : ℕ) : ℝ)), g u := by
      refine Finset.sum_bij (fun k _ => (k - K0).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_Icc] at hk1 hk2
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨K0 + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have h1 : (K0 : ℝ) + (((k - K0).toNat : ℕ) : ℝ) = (k : ℝ) := by
          have : K0 + ((k - K0).toNat : ℤ) = k := by omega
          exact_mod_cast this
        have h2 : (K0 : ℝ) + ((((k - K0).toNat + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
          push_cast; linarith
        rw [h1, h2]
    rw [hreindex]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun i : ℕ => (K0 : ℝ) + (i : ℝ)) (f := g) (n := 2 * M + 3)
      (fun i _ => hint_full.intervalIntegrable)
    rw [hadj]
    have ha : (K0 : ℝ) + ((0 : ℕ) : ℝ) = -((M : ℝ) + 1) := by
      dsimp only [K0]; push_cast; ring
    have hb : (K0 : ℝ) + ((2 * M + 3 : ℕ) : ℝ) = (M : ℝ) + 2 := by
      dsimp only [K0]; push_cast; ring
    rw [ha, hb, intervalIntegral.integral_of_le (by linarith)]
    symm
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    by_cases hu : u ∈ Ioc (-((M : ℝ) + 1)) ((M : ℝ) + 2)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have hge : (M : ℝ) ≤ |u| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
        rcases hu with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [g, hsupp u hge]
  -- Apply Parseval's identity `tsum_sq_fourierCoeffOn`
  have hparseval := tsum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hψ_L2
  simp only [sub_zero, inv_one, one_smul] at hparseval
  have htsum : (∑' n : ℤ, ‖fourierHat φ (x + 2 * Real.pi * (n : ℝ))‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖ψ t‖ ^ 2 := by
    rw [← hparseval]
    congr 1; ext n; rw [hfc n]
  rw [htsum]
  -- Expand `‖ψ t‖ ^ 2` and integrate term-by-term!
  have hexpand : ∀ t : ℝ, ‖ψ t‖ ^ 2 =
      ∑ k ∈ S, ∑ j ∈ S, φ (t + (k : ℝ)) * φ (t + (j : ℝ)) * Real.cos (((k - j).natAbs : ℕ) * x) :=
    fun t => norm_sq_sum_exp S (fun k => φ (t + (k : ℝ))) x t
  simp_rw [hexpand]
  have hint_prod : ∀ k j : ℤ,
      IntervalIntegrable (fun t : ℝ => φ (t + (k : ℝ)) * φ (t + (j : ℝ))) volume 0 1 := fun k j =>
    ((hshift_L2 k).integrable_mul (hshift_L2 j)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    have hfun_eq : (fun t : ℝ => ∑ j ∈ S, φ (t + (k : ℝ)) * φ (t + (j : ℝ)) * Real.cos (((k - j).natAbs : ℕ) * x)) =
        ∑ j ∈ S, fun t : ℝ => φ (t + (k : ℝ)) * φ (t + (j : ℝ)) * Real.cos (((k - j).natAbs : ℕ) * x) := by
      ext t; simp
    rw [hfun_eq]
    exact IntervalIntegrable.sum S (fun j _ => (hint_prod k j).mul_const _)
  have hint_inner :
      (∑ k ∈ S, ∫ t in (0 : ℝ)..1, ∑ j ∈ S,
        φ (t + (k : ℝ)) * φ (t + (j : ℝ)) * Real.cos (((k - j).natAbs : ℕ) * x)) =
      ∑ k ∈ S, ∑ j ∈ S,
        (∫ t in (0 : ℝ)..1, φ (t + (k : ℝ)) * φ (t + (j : ℝ))) * Real.cos (((k - j).natAbs : ℕ) * x) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hint_prod k j).mul_const _)]
    refine Finset.sum_congr rfl (fun j _ => intervalIntegral.integral_mul_const _ _)
  rw [hint_inner]
  -- Regroup the double sum by `m = (k - j).natAbs : Fin (N + 1)`
  symm
  dsimp only [a]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hlt : (k - j).natAbs < N + 1 := by
    have := hS_card k hk j hj; omega
  rw [Finset.sum_eq_single ⟨(k - j).natAbs, hlt⟩]
  · simp
  · intro m _ hm
    have hne : (k - j).natAbs ≠ (m : ℕ) := by
      intro heq; apply hm; ext; exact heq.symm
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim
