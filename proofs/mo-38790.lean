import OMAStatements.S_mo_38790
import Mathlib

open OMA.S_mo_38790
open scoped NNReal ENNReal

lemma coeff_nonneg (k : ℕ) (n : ℤ) : 0 ≤ coeff k n := by
  induction k generalizing n with
  | zero =>
    simp [coeff]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [coeff]
    have h1 := ih (n + 1)
    have h2 := ih (n - 1)
    positivity

lemma coeff_le_one (k : ℕ) (n : ℤ) : coeff k n ≤ 1 := by
  induction k generalizing n with
  | zero =>
    simp [coeff]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [coeff]
    have h1 : coeff k (n + 1) ≤ 1 := ih (n + 1)
    have h2 : coeff k (n - 1) ≤ 1 := ih (n - 1)
    have hden : 0 < 2 * ((k : ℝ) + 1 + (n : ℝ)^2) := by positivity
    rw [div_le_one hden]
    nlinarith [sq_nonneg (n : ℝ)]

lemma coeff_neg (k : ℕ) (n : ℤ) : coeff k (-n) = coeff k n := by
  induction k generalizing n with
  | zero =>
    simp [coeff]
  | succ k ih =>
    simp only [coeff]
    have h1 : -n + 1 = -(n - 1) := by ring
    have h2 : -n - 1 = -(n + 1) := by ring
    rw [h1, h2, ih (n - 1), ih (n + 1)]
    simp only [Int.cast_neg, neg_sq]
    ring

lemma summable_term (n : ℤ) (t : ℝ) : Summable (fun k => term (coeff · n) k t) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
  simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  have hc0 : 0 ≤ coeff k n := coeff_nonneg k n
  have hc1 : coeff k n ≤ 1 := coeff_le_one k n
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [abs_of_nonneg hc0, abs_of_pos hfac]
  calc coeff k n / (k.factorial : ℝ) * |t| ^ k
      ≤ 1 / (k.factorial : ℝ) * |t| ^ k := by gcongr
    _ = |t| ^ k / (k.factorial : ℝ) := by ring

noncomputable def pseries (n : ℤ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k => coeff k n / (k.factorial : ℝ))

lemma pseries_radius (n : ℤ) : (pseries n).radius = ⊤ := by
  by_contra hne
  have hlt : (pseries n).radius < ⊤ := lt_top_iff_ne_top.mpr hne
  let r : ℝ≥0 := (pseries n).radius.toNNReal + 1
  have hr_gt : (pseries n).radius < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hne]
    exact_mod_cast lt_add_one (pseries n).radius.toNNReal
  have h_bdd : BddAbove (Set.range fun k : ℕ => (r : ℝ) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (r : ℝ)).tendsto_atTop_zero.bddAbove_range
  obtain ⟨C, hC⟩ := h_bdd
  have hr_le : (r : ℝ≥0∞) ≤ (pseries n).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound (pseries n) C fun k => ?_
    have hk : (r : ℝ) ^ k / (k.factorial : ℝ) ≤ C := hC ⟨k, rfl⟩
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hc0 : 0 ≤ coeff k n := coeff_nonneg k n
    have hc1 : coeff k n ≤ 1 := coeff_le_one k n
    have hnorm : ‖pseries n k‖ = coeff k n / (k.factorial : ℝ) := by
      simp [pseries, abs_of_nonneg hc0]
    rw [hnorm]
    calc coeff k n / (k.factorial : ℝ) * (r : ℝ) ^ k
        ≤ 1 / (k.factorial : ℝ) * (r : ℝ) ^ k := by gcongr
      _ = (r : ℝ) ^ k / (k.factorial : ℝ) := by ring
      _ ≤ C := hk
  exact not_lt_of_ge hr_le hr_gt

lemma hasFPowerSeriesOnBall_solution (n : ℤ) :
    HasFPowerSeriesOnBall (OMA.S_mo_38790.solution n) (pseries n) 0 ⊤ := by
  have hrad : 0 < (pseries n).radius := by rw [pseries_radius]; exact ENNReal.zero_lt_top
  have hp := (pseries n).hasFPowerSeriesOnBall hrad
  rw [pseries_radius] at hp
  convert hp using 1
  ext t
  simp only [OMA.S_mo_38790.solution, term, pseries, FormalMultilinearSeries.sum,
    FormalMultilinearSeries.ofScalars_apply_eq]
  congr 1

lemma summable_deriv_bound (R : ℝ) :
    Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else R ^ k / ((k - 1).factorial : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  refine ((Real.summable_pow_div_factorial R).mul_right R).congr fun n => ?_
  simp [Nat.add_comm 1 n, pow_succ]
  ring

lemma hasDerivAt_solution (n : ℤ) (t : ℝ) :
    HasDerivAt (OMA.S_mo_38790.solution n)
      (∑' k, coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let φ : ℝ → ℝ := fun y => R * Real.sin y
  let f : ℕ → ℝ → ℝ := fun k y => term (coeff · n) k (φ y)
  let f' : ℕ → ℝ → ℝ := fun k y =>
    coeff k n / (k.factorial : ℝ) * ((k : ℝ) * (φ y) ^ (k - 1) * (R * Real.cos y))
  let u : ℕ → ℝ := fun k => if k = 0 then 0 else R ^ k / ((k - 1).factorial : ℝ)
  have hu : Summable u := summable_deriv_bound R
  have h_deriv : ∀ k : ℕ, ∀ y : ℝ, HasDerivAt (f k) (f' k y) y := by
    intro k y
    have hφ : HasDerivAt φ (R * Real.cos y) y := (Real.hasDerivAt_sin y).const_mul R
    have hpow : HasDerivAt (fun y => (φ y) ^ k) ((k : ℝ) * (φ y) ^ (k - 1) * (R * Real.cos y)) y :=
      hφ.pow k
    simpa [f, f', term, mul_assoc] using hpow.const_mul (coeff k n / (k.factorial : ℝ))
  have h_bound : ∀ k : ℕ, ∀ y : ℝ, ‖f' k y‖ ≤ u k := by
    intro k y
    cases k with
    | zero => simp [f', u]
    | succ k =>
      simp only [f', u, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Real.norm_eq_abs,
        abs_mul, abs_div, abs_pow]
      have hφ_le : |φ y| ≤ R := by
        calc |R * Real.sin y| = R * |Real.sin y| := by rw [abs_mul, abs_of_pos hR]
          _ ≤ R * 1 := by gcongr; exact Real.abs_sin_le_one y
          _ = R := mul_one R
      have hcos_le : |R * Real.cos y| ≤ R := by
        calc |R * Real.cos y| = R * |Real.cos y| := by rw [abs_mul, abs_of_pos hR]
          _ ≤ R * 1 := by gcongr; exact Real.abs_cos_le_one y
          _ = R := mul_one R
      have hc0 : 0 ≤ coeff (k + 1) n := coeff_nonneg (k + 1) n
      have hc1 : coeff (k + 1) n ≤ 1 := coeff_le_one (k + 1) n
      have hfac : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
      rw [abs_of_nonneg hc0, abs_of_pos hfac, abs_of_pos hR,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℕ))]
      have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac_eq]
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc coeff (k + 1) n / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * |φ y| ^ k * (R * |Real.cos y|))
          ≤ 1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * R ^ k * (R * 1)) := by gcongr; exact Real.abs_cos_le_one y
        _ = R ^ (k + 1) / (k.factorial : ℝ) := by rw [pow_succ]; field_simp
  have h_sum0 : Summable (fun k => f k 0) := summable_term n (φ 0)
  let y₀ : ℝ := Real.arcsin (t / R)
  have ht_lt_R : |t| < R := by simp [R]
  have hdiv_lt : |t / R| < 1 := by
    rw [abs_div, abs_of_pos hR, div_lt_one hR]
    exact ht_lt_R
  have hφ_y₀ : φ y₀ = t := by
    simp only [φ, y₀]
    rw [Real.sin_arcsin (by linarith [neg_abs_le (t / R)]) (by linarith [le_abs_self (t / R)])]
    field_simp
  have hcos_pos : 0 < Real.cos y₀ := by
    rw [Real.cos_arcsin]
    have hsq : (t / R) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
    exact Real.sqrt_pos.mpr (by linarith)
  have h_tsum := hasDerivAt_tsum hu h_deriv h_bound h_sum0 y₀
  have h_eq_comp : (fun y => ∑' k, f k y) = fun y => OMA.S_mo_38790.solution n (φ y) := rfl
  rw [h_eq_comp] at h_tsum
  have harcsin : HasDerivAt (fun x => Real.arcsin (x / R))
      ((1 / Real.sqrt (1 - (t / R) ^ 2)) * (1 / R)) t := by
    have h1 : HasDerivAt (fun x => x / R) (1 / R) t := (hasDerivAt_id t).div_const R
    exact (Real.hasDerivAt_arcsin (by linarith [neg_abs_le (t / R), hdiv_lt])
      (by linarith [le_abs_self (t / R), hdiv_lt])).comp t h1
  have h_comp := h_tsum.comp t harcsin
  have h_ev : (fun x => OMA.S_mo_38790.solution n (φ (Real.arcsin (x / R)))) =ᶠ[nhds t]
      OMA.S_mo_38790.solution n := by
    have hmem : Set.Ioo (-R) R ∈ nhds t := Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    filter_upwards [hmem] with x hx
    congr 1
    simp only [φ]
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hR]; linarith [hx.1]) (by rw [div_le_iff₀ hR]; linarith [hx.2])]
    field_simp
  refine (h_comp.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  have hf'_summ : Summable (fun k => f' k y₀) := Summable.of_norm_bounded hu fun k => h_bound k y₀
  rw [hf'_summ.tsum_eq_zero_add]
  have hf'0 : f' 0 y₀ = 0 := by simp [f']
  rw [hf'0, zero_add]
  have hcos_eq : Real.cos y₀ = Real.sqrt (1 - (t / R) ^ 2) := Real.cos_arcsin (t / R)
  have hsqrt_ne : Real.sqrt (1 - (t / R) ^ 2) ≠ 0 := by
    rw [← hcos_eq]; exact hcos_pos.ne'
  rw [← tsum_mul_right]
  congr 1
  ext k
  simp only [f', Nat.succ_sub_one, hφ_y₀, hcos_eq]
  have hfac_eq : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_eq]
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
  have h_eq_sq : (R ^ 2 - t ^ 2) / R ^ 2 = 1 - (t / R) ^ 2 := by field_simp
  rw [h_eq_sq, mul_div_cancel_right₀ _ hsqrt_ne]

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  refine ⟨OMA.S_mo_38790.solution, fun n => ⟨?_, fun t _ => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · simp only [OMA.S_mo_38790.solution, term]
    rw [tsum_eq_single 0]
    · simp [coeff]
    · intro k hk
      simp [zero_pow hk]
  · exact (summable_term n t).hasSum
  · exact (hasFPowerSeriesOnBall_solution n).analyticAt_of_mem (Metric.mem_eball.mpr (edist_lt_top t 0))
  · simp only [OMA.S_mo_38790.solution, term, coeff_neg]
  · rw [(hasDerivAt_solution n t).deriv]
    have hs_n : Summable (fun k => term (coeff · n) k t) := summable_term n t
    have hs_n1 : Summable (fun k => term (coeff · (n + 1)) k t) := summable_term (n + 1) t
    have hs_n2 : Summable (fun k => term (coeff · (n - 1)) k t) := summable_term (n - 1) t
    have hd : Summable (fun k => coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
      have hc0 : 0 ≤ coeff (k + 1) n := coeff_nonneg (k + 1) n
      have hc1 : coeff (k + 1) n ≤ 1 := coeff_le_one (k + 1) n
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [abs_of_nonneg hc0, abs_of_pos hfac]
      calc coeff (k + 1) n / (k.factorial : ℝ) * |t| ^ k
          ≤ 1 / (k.factorial : ℝ) * |t| ^ k := by gcongr
        _ = |t| ^ k / (k.factorial : ℝ) := by ring
    have h_sol_split : OMA.S_mo_38790.solution n t =
        term (coeff · n) 0 t + ∑' k, term (coeff · n) (k + 1) t := hs_n.tsum_eq_zero_add
    have h0_zero : (n : ℝ) ^ 2 * term (coeff · n) 0 t = 0 := by
      simp [term, coeff]
    rw [h_sol_split, mul_add, h0_zero, zero_add]
    have hs_n_shift : Summable (fun k => (n : ℝ) ^ 2 * term (coeff · n) (k + 1) t) :=
      ((summable_nat_add_iff 1).mpr hs_n).mul_left _
    have hd_mul : Summable (fun k => t * (coeff (k + 1) n / (k.factorial : ℝ) * t ^ k)) :=
      hd.mul_left t
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs_n_shift.tsum_add hd_mul]
    dsimp only [OMA.S_mo_38790.solution]
    rw [← hs_n1.tsum_add hs_n2, ← tsum_mul_left]
    congr 1
    ext k
    simp only [term, coeff]
    have hfac_eq : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hden : 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac_eq]
    field_simp
    rw [pow_succ]
    ring
