-- SPDX-License-Identifier: Apache-2.0
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2
import OMAExisting.DyadicBSD

/-!
The Mellin and dyadic tests for the upper bound in rational weak BSD.

The weighted-sample normalization follows SystAgProject's PR #116235.
Build `OMAExisting.DyadicBSD` from the reduction in PR #116235, commit
`e06a6121c027c04f40d0083e8a27c4cee6bdcd27`, by renaming
`OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2` to `OMA.DyadicBSD`.
Use the Mellin reduction from repair PR #121256 under its original name.
-/

open Complex Filter MeasureTheory Set
open scoped Topology BigOperators

namespace LeftToSolve.BSD

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

private theorem order_le_iff_frequent_sample_lower {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    (D : ℕ → ℕ) (r N : ℕ) (hN : D N ≠ 0) (hd : ∀ n ≥ N, D (n + 1) = 2 ^ r * D n) :
    meromorphicOrderAt L 1 ≤ ((r : ℤ) : WithTop ℤ) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c ≤ ‖(D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n)‖ := by
  let w (n : ℕ) : ℂ := ((2 : ℂ)⁻¹ ^ n) ^ r
  have hw (n : ℕ) : w n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
  have hwStep (n : ℕ) : (2 : ℂ) ^ r * w (n + 1) = w n := by
    simp [w, pow_succ (n := n), mul_pow]
  have hconst : ∀ n ≥ N, (D n : ℂ) * w n = (D N : ℂ) * w N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hd k hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm,
        hwStep k, mul_comm, ih]
  let C : ℂ := (D N : ℂ) * w N
  have hC : C ≠ 0 := mul_ne_zero (by exact_mod_cast hN) (hw N)
  have hCpos := norm_pos_iff.mpr hC
  let g : ℂ → ℂ := L / ((· - 1) ^ r)
  have hg : ∀ᶠ n in atTop, ‖g (1 + (2 : ℂ)⁻¹ ^ n)‖ =
      ‖(D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n)‖ / ‖C‖ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← norm_div]
    apply congrArg norm
    symm
    change (D n : ℂ) * L (1 + (2 : ℂ)⁻¹ ^ n) / C =
      L (1 + (2 : ℂ)⁻¹ ^ n) / (1 + (2 : ℂ)⁻¹ ^ n - 1) ^ r
    have he : (1 + (2 : ℂ)⁻¹ ^ n - 1) ^ r = w n := by simp [w]
    rw [he, div_eq_div_iff hC (hw n)]
    dsimp only [C]
    rw [← hconst n hn]
    ring
  have hShift : meromorphicOrderAt g 1 ≤ 0 ↔ meromorphicOrderAt L 1 ≤ ((r : ℤ) : WithTop ℤ) := by
    dsimp [g]
    rw [meromorphicOrderAt_div hL (by fun_prop), meromorphicOrderAt_pow_id_sub_const]
    cases h : meromorphicOrderAt L 1 with
    | top => simp
    | coe a =>
      change ((a - (r : ℤ) : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) ↔
        (a : WithTop ℤ) ≤ ((r : ℤ) : WithTop ℤ)
      simp only [WithTop.coe_le_coe, sub_nonpos]
  rw [← hShift]
  constructor
  · intro h
    have hLower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖g (1 + (2 : ℂ)⁻¹ ^ n)‖ := by
      rcases h.lt_or_eq with hlt | heq
      · have hInf := tendsto_norm_cobounded_atTop.comp
          ((tendsto_cobounded_of_meromorphicOrderAt_neg hlt).comp OMA.DyadicBSD.dyadicPoint_tendsto)
        exact ⟨1, one_pos, hInf.eventually (eventually_ge_atTop 1)⟩
      · obtain ⟨a, ha, haLim⟩ :=
          tendsto_ne_zero_of_meromorphicOrderAt_eq_zero (hL.div (by fun_prop)) heq
        have haPos := norm_pos_iff.mpr ha
        have hLim := (haLim.comp OMA.DyadicBSD.dyadicPoint_tendsto).norm
        exact ⟨‖a‖ / 2, by positivity,
          (hLim.eventually (lt_mem_nhds (half_lt_self haPos))).mono (fun _ hn ↦ hn.le)⟩
    obtain ⟨c, hc, hLower⟩ := hLower
    refine ⟨c * ‖C‖, mul_pos hc hCpos, (hLower.and hg).frequently.mono ?_⟩
    intro n ⟨hn, he⟩
    rw [he] at hn
    exact (le_div_iff₀ hCpos).mp hn
  · rintro ⟨c, hc, hLower⟩
    by_contra! h
    have hLim : Tendsto (fun n : ℕ ↦ ‖g (1 + (2 : ℂ)⁻¹ ^ n)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using ((tendsto_zero_of_meromorphicOrderAt_pos h).comp
        OMA.DyadicBSD.dyadicPoint_tendsto).norm
    have hFrequent := (hLower.and_eventually hg).mono
      (fun _ ⟨hn, he⟩ ↦ he ▸ div_le_div_of_nonneg_right hn hCpos.le)
    exact hFrequent ((hLim.eventually (gt_mem_nhds (div_pos hc hCpos))).mono
      (fun _ hn ↦ not_le_of_gt hn))

private theorem tailMoment_ofReal {P : WeakFEPair ℂ}
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0) (n : ℕ) :
    (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) =
      ((∫ t in Ioi (1 : ℝ), Real.log t ^ n * (P.f t).re : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hf : (((P.f t).re : ℝ) : ℂ) = P.f t := by
    apply Complex.ext
    · simp
    · simp [hReal t (zero_lt_one.trans ht)]
  change Real.log t ^ n • P.f t = ((Real.log t ^ n * (P.f t).re : ℝ) : ℂ)
  rw [Complex.ofReal_mul, hf, Complex.real_smul]

private theorem exists_tailMoment_iff_exists_nonzero_derivative
    {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0) (r : ℕ) (hε : P.ε = (-1 : ℂ) ^ r) :
    (∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
      (∀ i, n i ≤ r + 1) ∧ (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ r) ∧
      (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0) ↔
      ∃ n ≤ r, iteratedDeriv n P.Λ 1 ≠ 0 := by
  have hSquare {n : ℕ} (h : (-1 : ℂ) ^ n = (-1 : ℂ) ^ r) : P.ε * (-1 : ℂ) ^ n = 1 := by
    rw [hε, h, ← mul_pow]
    norm_num
  constructor
  · rintro ⟨m, n, c, hn, hp, hMoment⟩
    have hb (i : Fin m) : n i ≤ r := by
      have hNot : n i ≠ r + 1 := by
        intro he
        have h := hp i
        rw [he, pow_succ, mul_neg_one] at h
        exact pow_ne_zero r (show (-1 : ℂ) ≠ 0 by norm_num)
          (by linear_combination (-1 / 2 : ℂ) * h)
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne (hn i) hNot)
    exact exists_nonzero_central_derivative_of_tail_moment hP hk hSelf n hb
      (fun i ↦ hSquare (hp i)) c hMoment
  · rintro ⟨n, hn, hnonzero⟩
    have hRef (s : ℂ) : P.Λ (2 - s) = P.ε * P.Λ s := by
      have h := P.functional_equation s
      rw [hk, hP.symm_Λ_eq, hSelf, ← hP.Λ_eq] at h
      simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h
    have hp := root_number_eq_sign_of_nonzero_central_derivative hRef hnonzero
    rw [hε] at hp
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSquare hp,
      tailMoment_ofReal hReal] at hnonzero
    refine ⟨1, fun _ ↦ n, fun _ ↦ 1, fun _ ↦ hn.trans (Nat.le_succ r), fun _ ↦ hp, ?_⟩
    simp only [Fin.sum_univ_one, one_mul]
    intro h
    exact hnonzero (by rw [h, Complex.ofReal_zero, mul_zero])

private theorem analyticOrderAt_le_iff_exists_nonzero_derivative {Λ : ℂ → ℂ}
    (hΛ : AnalyticAt ℂ Λ 1) (r : ℕ) :
    analyticOrderAt Λ 1 ≤ (r : ℕ∞) ↔ ∃ n ≤ r, iteratedDeriv n Λ 1 ≠ 0 := by
  calc
    analyticOrderAt Λ 1 ≤ (r : ℕ∞) ↔ ¬ ((r + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt Λ 1 := by
      rw [Nat.cast_add_one, ENat.natCast_add_one_le_iff, not_lt]
    _ ↔ ∃ n ≤ r, iteratedDeriv n Λ 1 ≠ 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΛ]
      simp only [not_forall, exists_prop, Nat.lt_succ_iff]

private theorem order_le_iff_tail_moment
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (hMatch : ∀ s : ℂ, 3 / 2 < s.re →
      P.Λ s = (Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
          (Complex.Gammaℂ s / 2)) * E.LSeries s)
    (hReal : ∀ t : ℝ, 0 < t → (P.f t).im = 0)
    (hε : P.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point)
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    let r := Module.finrank ℤ E.Point
    meromorphicOrderAt L 1 ≤ ((r : ℤ) : WithTop ℤ) ↔
      ∃ (m : ℕ) (n : Fin m → ℕ) (c : Fin m → ℝ),
        (∀ i, n i ≤ r + 1) ∧ (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ r) ∧
        (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (P.f t).re)) ≠ 0 := by
  let r := Module.finrank ℤ E.Point
  let U (s : ℂ) := (Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2))⁻¹
  have hA : HasseWeil.HasAnalyticContinuation E (U * P.Λ) :=
    analyticContinuation_of_completed_agreement E N hP hMatch
  have hU : AnalyticAt ℂ U 1 := (reciprocalCompletionFactor_differentiable N).analyticAt 1
  have hU1 : U 1 ≠ 0 := inv_ne_zero (completionFactor_ne_zero_of_re_pos N (by norm_num))
  have hΛ := hP.differentiable_Λ.analyticAt 1
  have hOrd : analyticOrderAt (U * P.Λ) 1 = analyticOrderAt P.Λ 1 := by
    rw [analyticOrderAt_mul hU hΛ, hU.analyticOrderAt_eq_zero.mpr hU1, zero_add]
  change meromorphicOrderAt L 1 ≤ ((r : ℤ) : WithTop ℤ) ↔ _
  rw [← meromorphicOrderAt_congr (hA.hasMeromorphicContinuation.unique hL 1),
    (hA.1 1).meromorphicOrderAt_eq, hOrd,
    exists_tailMoment_iff_exists_nonzero_derivative hP hk hSelf hReal r hε,
    ← analyticOrderAt_le_iff_exists_nonzero_derivative hΛ]
  rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) r, ENat.map_natCast_strictMono.le_iff_le]

private theorem dyadic_lower_iff_order_le
    (E : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ E.Point]
    (L : ℂ → ℂ) (hL : HasseWeil.HasMeromorphicContinuation E L) :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c ≤
      ‖(Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) : ℂ) *
        L (1 + (2 : ℂ)⁻¹ ^ n)‖) ↔ meromorphicOrderAt L 1 ≤ ((Module.finrank ℤ E.Point : ℤ) : WithTop ℤ) := by
  let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  obtain ⟨N, hN⟩ := OMA.DyadicBSD.card_quotient_range_nsmul_pow_succ (A := E.Point)
  have hpos : D N ≠ 0 := by
    change (nsmulAddMonoidHom (α := E.Point) (2 ^ N)).range.index ≠ 0
    rw [OMA.DyadicBSD.index_range_nsmul_eq]
    exact mul_ne_zero (OMA.DyadicBSD.relIndex_torsion_bound _).1 (by positivity)
  exact (order_le_iff_frequent_sample_lower (hL.1 1) D _ N hpos hN).symm

/-- Once the Mellin model and the sign are supplied, the moment certificate and
the dyadic lower bound encode the same upper bound on the central order. -/
theorem mellin_H4_iff_dyadic_H4 (hmw : OMA.DyadicBSD.H1) (hModel : H1) (hParity : H2) :
    H4 ↔ OMA.DyadicBSD.H4 := by
  constructor
  · intro hMoment E hE L hL
    let : Module.Finite ℤ E.Point := hmw E
    obtain ⟨N, P, hN, hP, hk, hSelf, hMatch, hReal⟩ := hModel E
    have hε := hParity E N P hN hP hk hSelf hMatch
    exact (dyadic_lower_iff_order_le E L hL).mpr
      ((order_le_iff_tail_moment E N hP hk hSelf hMatch hReal hε L hL).mpr
        (hMoment E N P hN hP hk hSelf hMatch hReal hε))
  · intro hDyadic E hE N P hN hP hk hSelf hMatch hReal hε
    let : Module.Finite ℤ E.Point := hmw E
    have hL := (analyticContinuation_of_completed_agreement E N hP hMatch).hasMeromorphicContinuation
    exact (order_le_iff_tail_moment E N hP hk hSelf hMatch hReal hε _ hL).mp
      ((dyadic_lower_iff_order_le E _ hL).mp (hDyadic E _ hL))

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.mellin_H4_iff_dyadic_H4
