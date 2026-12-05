import OMAStatements.S_mo_421572

namespace OMA.X_mo_421572

open MeasureTheory OMA.S_mo_421572 Real Finset

theorem point_le (g : ℝ → ℝ) (hg : Continuous g) (x0 : ℝ) :
    ENNReal.ofReal |g x0| ≤ supNorm g := by
  unfold supNorm
  rw [eLpNorm_exponent_top]
  by_contra hlt
  rw [not_le] at hlt
  set c := eLpNormEssSup g volume
  have hae := ae_le_eLpNormEssSup (f := g) (μ := volume)
  have hU : IsOpen {x | c < ‖g x‖ₑ} := isOpen_lt continuous_const hg.enorm
  have hx0 : x0 ∈ {x | c < ‖g x‖ₑ} := by
    simp only [Set.mem_setOf_eq, Real.enorm_eq_ofReal_abs]; exact hlt
  have hpos := hU.measure_pos volume ⟨x0, hx0⟩
  have hzero : volume {x | c < ‖g x‖ₑ} = 0 := by
    rw [ae_iff] at hae; simpa [not_le] using hae
  exact hpos.ne' hzero

theorem le_bound (g : ℝ → ℝ) (B : ℝ) (h : ∀ x, |g x| ≤ B) :
    supNorm g ≤ ENNReal.ofReal B := by
  unfold supNorm
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (fun x => by
    simpa [Real.norm_eq_abs] using h x))

/-- The lacunary test function. -/
noncomputable def fN (N : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Icc 1 N, sin (2 ^ k * x) / 2 ^ k

theorem hasDeriv_fN (N : ℕ) (x : ℝ) :
    HasDerivAt (fN N) (∑ k ∈ Icc 1 N, cos (2 ^ k * x)) x := by
  unfold fN
  have : ∀ k ∈ Icc 1 N, HasDerivAt (fun y => sin (2 ^ k * y) / 2 ^ k) (cos (2 ^ k * x)) x := by
    intro k _
    have h1 := ((hasDerivAt_id x).const_mul ((2 : ℝ) ^ k)).sin.div_const ((2 : ℝ) ^ k)
    have e : cos (2 ^ k * id x) * (2 ^ k * 1) / 2 ^ k = cos (2 ^ k * x) := by
      simp only [id, mul_one]
      field_simp
    exact h1.congr_deriv e
  have := HasDerivAt.fun_sum this
  simpa using this

theorem deriv_fN (N : ℕ) : deriv (fN N) = fun x => ∑ k ∈ Icc 1 N, cos (2 ^ k * x) := by
  funext x; exact (hasDeriv_fN N x).deriv

theorem cos_two_pow (m : ℕ) : cos (2 ^ m * (2 * π / 3)) = -1 / 2 := by
  induction m with
  | zero =>
    have : 2 * π / 3 = π - π / 3 := by ring
    rw [pow_zero, one_mul, this, cos_pi_sub, cos_pi_div_three]; ring
  | succ m ih =>
    rw [pow_succ, show 2 ^ m * 2 * (2 * π / 3) = 2 * (2 ^ m * (2 * π / 3)) by ring, cos_two_mul, ih]
    ring

theorem omegaD_lower (N j : ℕ) (hj : 1 ≤ j) (h : ℝ) (hh : (2 * π / 3) / 2 ^ j ≤ h) :
    ENNReal.ofReal (3 / 2 * ((N + 1 - j : ℕ) : ℝ)) ≤ omegaD (fN N) h := by
  set v := (2 * π / 3) / 2 ^ j with hvdef
  have hvpos : 0 < v := by positivity
  have hv : |v| ≤ h := by rw [abs_of_pos hvpos]; exact hh
  refine le_trans ?_ (le_iSup₂_of_le v hv le_rfl)
  refine le_trans ?_ (point_le _ (by rw [deriv_fN]; fun_prop) 0)
  rw [deriv_fN]
  simp only [zero_add]
  apply ENNReal.ofReal_le_ofReal
  have hS : ∑ k ∈ Icc 1 N, cos (2 ^ k * v) - ∑ k ∈ Icc 1 N, cos (2 ^ k * (0 : ℝ)) =
      -∑ k ∈ Icc 1 N, (1 - cos (2 ^ k * v)) := by
    simp only [mul_zero, cos_zero, Finset.sum_sub_distrib]; ring
  rw [hS, abs_neg]
  have hnn : ∀ k ∈ Icc 1 N, 0 ≤ 1 - cos (2 ^ k * v) := fun k _ => by
    linarith [cos_le_one (2 ^ k * v)]
  rw [abs_of_nonneg (sum_nonneg hnn)]
  have hsub : Icc j N ⊆ Icc 1 N := Finset.Icc_subset_Icc hj le_rfl
  calc 3 / 2 * ((N + 1 - j : ℕ) : ℝ) = ∑ k ∈ Icc j N, (3 / 2 : ℝ) := by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
    _ = ∑ k ∈ Icc j N, (1 - cos (2 ^ k * v)) := by
        refine sum_congr rfl fun k hk => ?_
        have hk' : j ≤ k := (mem_Icc.mp hk).1
        have e : (2 : ℝ) ^ k * v = 2 ^ (k - j) * (2 * π / 3) := by
          have : (2 : ℝ) ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hk']
          rw [this, hvdef]; field_simp
        rw [e, cos_two_pow]; norm_num
    _ ≤ ∑ k ∈ Icc 1 N, (1 - cos (2 ^ k * v)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)

/-- The dyadic intervals used in the lower bound. -/
noncomputable def Ij (j : ℕ) : Set ℝ := Set.Ico ((2 * π / 3) / 2 ^ j) (2 * ((2 * π / 3) / 2 ^ j))

theorem Ij_sub (j : ℕ) (hj : 3 ≤ j) : Ij j ⊆ Set.Ioo 0 1 := by
  intro h ⟨h1, h2⟩
  have hp := pi_lt_d2
  have h8 : (8 : ℝ) ≤ 2 ^ j := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hv : 0 < (2 * π / 3) / 2 ^ j := by positivity
  refine ⟨lt_of_lt_of_le hv h1, lt_of_lt_of_le h2 ?_⟩
  rw [mul_div_assoc', div_le_one (by positivity)]
  nlinarith

theorem Ij_disj (j j' : ℕ) (hjj : j < j') : Disjoint (Ij j) (Ij j') := by
  rw [Set.disjoint_left]
  intro h ⟨h1, _⟩ ⟨_, h2'⟩
  have : 2 * ((2 * π / 3) / 2 ^ j') ≤ (2 * π / 3) / 2 ^ j := by
    have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) hjj
    rw [pow_succ] at hp
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pi_pos]
  linarith

theorem lower_piece (N j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (3 / 4 * ((N + 1 - j : ℕ) : ℝ)) ≤
      ∫⁻ h in Ij j, (omegaD (fN N) h) ^ (1 : ℝ) / ENNReal.ofReal h := by
  set v := (2 * π / 3) / 2 ^ j with hvdef
  have hvpos : 0 < v := by positivity
  set c := 3 / 2 * ((N + 1 - j : ℕ) : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hle : ∀ h ∈ Ij j, ENNReal.ofReal (c / (2 * v)) ≤
      (omegaD (fN N) h) ^ (1 : ℝ) / ENNReal.ofReal h := by
    intro h ⟨h1, h2⟩
    rw [ENNReal.rpow_one]
    have hlow := omegaD_lower N j hj h h1
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    calc ENNReal.ofReal c / ENNReal.ofReal (2 * v) ≤ omegaD (fN N) h / ENNReal.ofReal (2 * v) :=
          ENNReal.div_le_div_right hlow _
      _ ≤ omegaD (fN N) h / ENNReal.ofReal h :=
          ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal h2.le) _
  calc ENNReal.ofReal (3 / 4 * ((N + 1 - j : ℕ) : ℝ))
      = ENNReal.ofReal (c / (2 * v)) * volume (Ij j) := by
        unfold Ij
        rw [Real.volume_Ico, ← hvdef, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ = ∫⁻ h in Ij j, ENNReal.ofReal (c / (2 * v)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ h in Ij j, (omegaD (fN N) h) ^ (1 : ℝ) / ENNReal.ofReal h := by
        apply lintegral_mono_ae
        exact (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall hle)

theorem sup_fN (N : ℕ) : supNorm (fN N) ≤ ENNReal.ofReal N := by
  apply le_bound
  intro x
  unfold fN
  calc |∑ k ∈ Icc 1 N, sin (2 ^ k * x) / 2 ^ k| ≤ ∑ k ∈ Icc 1 N, |sin (2 ^ k * x) / 2 ^ k| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 N, (1 : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), div_le_one (by positivity)]
        exact le_trans (abs_sin_le_one _) h1
    _ = N := by simp

theorem second_diff (N : ℕ) (x v : ℝ) :
    2 * fN N x - fN N (x + v) - fN N (x - v) =
      ∑ k ∈ Icc 1 N, sin (2 ^ k * x) * (2 - 2 * cos (2 ^ k * v)) / 2 ^ k := by
  unfold fN
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, mul_sub, sin_add, sin_sub]
  ring

theorem term_bound (k : ℕ) (x v h : ℝ) (hv : |v| ≤ h) :
    |sin (2 ^ k * x) * (2 - 2 * cos (2 ^ k * v)) / 2 ^ k| ≤
      min (4 / 2 ^ k) (2 ^ k * h ^ 2) := by
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  have hc1 := cos_le_one (2 ^ k * v)
  have hc2 := neg_one_le_cos (2 ^ k * v)
  have hc3 : 1 - (2 ^ k * v) ^ 2 / 2 ≤ cos (2 ^ k * v) := one_sub_sq_div_two_le_cos
  have hs := abs_sin_le_one (2 ^ k * x)
  have hv2 : v ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [abs_div, abs_mul, abs_of_pos ha, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 * cos (2 ^ k * v))]
  have hA : |sin (2 ^ k * x)| * (2 - 2 * cos (2 ^ k * v)) ≤ 2 - 2 * cos (2 ^ k * v) := by
    have : 0 ≤ 2 - 2 * cos (2 ^ k * v) := by linarith
    nlinarith [abs_nonneg (sin (2 ^ k * x))]
  rw [le_min_iff]
  constructor
  · rw [div_le_div_iff_of_pos_right ha]; linarith
  · rw [div_le_iff₀ ha]
    have : 2 - 2 * cos (2 ^ k * v) ≤ (2 ^ k) ^ 2 * h ^ 2 := by nlinarith
    nlinarith

theorem omega2_bound (N : ℕ) (h : ℝ) :
    omega2 (fN N) h ≤ ENNReal.ofReal (∑ k ∈ Icc 1 N, min (4 / 2 ^ k) (2 ^ k * h ^ 2)) := by
  refine iSup₂_le fun v hv => le_bound _ _ fun x => ?_
  rw [second_diff]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ => term_bound k x v h hv)

theorem tail (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∫⁻ h in Set.Ioi t, ENNReal.ofReal (4 / (a * h ^ 2)) = ENNReal.ofReal (4 / (a * t)) := by
  have e : ∀ h ∈ Set.Ioi t, ENNReal.ofReal (4 / (a * h ^ 2)) =
      ENNReal.ofReal (4 / a * h ^ (-2 : ℝ)) := by
    intro h hh
    have hp : 0 < h := lt_trans ht hh
    congr 1
    rw [rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e]
  have hint : IntegrableOn (fun h : ℝ => 4 / a * h ^ (-2 : ℝ)) (Set.Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ht).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ht]
    norm_num
    rw [rpow_neg_one]
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun h hh => ?_)
    have hp : 0 < h := lt_trans ht hh
    positivity

theorem piece_upper' (a : ℝ) (ha : 0 < a) :
    ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (min (4 / (a * h ^ 2)) a) ≤ 4 := by
  have ht : 0 < 2 / a := by positivity
  have hU : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 (2 / a) ∪ Set.Ioi (2 / a) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi ht.le]; exact Set.Ioo_subset_Ioi_self
  have h1 : ∫⁻ h in Set.Ioc 0 (2 / a), ENNReal.ofReal (min (4 / (a * h ^ 2)) a) ≤
      ENNReal.ofReal (a * (2 / a - 0)) := by
    calc ∫⁻ h in Set.Ioc 0 (2 / a), ENNReal.ofReal (min (4 / (a * h ^ 2)) a)
        ≤ ∫⁻ h in Set.Ioc 0 (2 / a), ENNReal.ofReal a :=
          lintegral_mono fun h => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (a * (2 / a - 0)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul ha.le]
  have h2 : ∫⁻ h in Set.Ioi (2 / a), ENNReal.ofReal (min (4 / (a * h ^ 2)) a) ≤
      ENNReal.ofReal (4 / (a * (2 / a))) := by
    rw [← tail a (2 / a) ha ht]
    exact lintegral_mono fun h => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  calc ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (min (4 / (a * h ^ 2)) a)
      ≤ ∫⁻ h in Set.Ioc 0 (2 / a) ∪ Set.Ioi (2 / a), ENNReal.ofReal (min (4 / (a * h ^ 2)) a) :=
        lintegral_mono_set hU
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (a * (2 / a - 0)) + ENNReal.ofReal (4 / (a * (2 / a))) := add_le_add h1 h2
    _ = 4 := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have : a * (2 / a - 0) + 4 / (a * (2 / a)) = 4 := by
          field_simp; norm_num
        rw [this]; norm_num

theorem piece_upper (k : ℕ) :
    ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (min (4 / (2 ^ k * h ^ 2)) (2 ^ k)) ≤ 4 :=
  piece_upper' _ (by positivity)

theorem besov_upper (N : ℕ) : besovNorm 1 (fN N) ≤ ENNReal.ofReal (5 * N) := by
  unfold besovNorm
  simp only [div_one, ENNReal.rpow_one]
  have hint : ∫⁻ h in Set.Ioo (0 : ℝ) 1, omega2 (fN N) h / ENNReal.ofReal h / ENNReal.ofReal h ≤
      ENNReal.ofReal (4 * N) := by
    calc ∫⁻ h in Set.Ioo (0 : ℝ) 1, omega2 (fN N) h / ENNReal.ofReal h / ENNReal.ofReal h
        ≤ ∫⁻ h in Set.Ioo (0 : ℝ) 1, ∑ k ∈ Icc 1 N,
            ENNReal.ofReal (min (4 / (2 ^ k * h ^ 2)) (2 ^ k)) := by
          apply lintegral_mono_ae
          refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall ?_)
          intro h ⟨h0, _⟩
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          calc omega2 (fN N) h / ENNReal.ofReal h / ENNReal.ofReal h
              ≤ ENNReal.ofReal (∑ k ∈ Icc 1 N, min (4 / 2 ^ k) (2 ^ k * h ^ 2)) /
                  ENNReal.ofReal h / ENNReal.ofReal h := by
                gcongr; exact omega2_bound N h
            _ = ENNReal.ofReal ((∑ k ∈ Icc 1 N, min (4 / 2 ^ k) (2 ^ k * h ^ 2)) / h / h) := by
                rw [ENNReal.ofReal_div_of_pos h0, ENNReal.ofReal_div_of_pos h0]
            _ = ENNReal.ofReal (∑ k ∈ Icc 1 N, min (4 / (2 ^ k * h ^ 2)) (2 ^ k)) := by
                congr 1
                rw [div_div, sum_div]
                refine sum_congr rfl fun k _ => ?_
                rw [← min_div_div_right (by positivity : (0 : ℝ) ≤ h * h)]
                congr 1
                · field_simp
                · field_simp
      _ = ∑ k ∈ Icc 1 N, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (min (4 / (2 ^ k * h ^ 2)) (2 ^ k)) := by
          rw [lintegral_finsetSum]
          intro k _
          fun_prop
      _ ≤ ∑ k ∈ Icc 1 N, (4 : ENNReal) := sum_le_sum fun k _ => piece_upper k
      _ = ENNReal.ofReal (4 * N) := by
          simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp [mul_comm]
  calc supNorm (fN N) + ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        omega2 (fN N) h / ENNReal.ofReal h / ENNReal.ofReal h
      ≤ ENNReal.ofReal N + ENNReal.ofReal (4 * N) := add_le_add (sup_fN N) hint
    _ = ENNReal.ofReal (5 * N) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

theorem besovD_lower (M : ℕ) :
    ENNReal.ofReal (3 / 4 * M * (M + 1)) ≤ besovNormD 1 (fN (2 * M + 2)) := by
  unfold besovNormD
  rw [div_one, ENNReal.rpow_one]
  refine le_trans ?_ le_add_self
  have hd : (↑(Icc 3 (M + 2)) : Set ℕ).PairwiseDisjoint Ij := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ij_disj i j h
    · exact (Ij_disj j i h).symm
  calc ENNReal.ofReal (3 / 4 * M * (M + 1))
      ≤ ∑ j ∈ Icc 3 (M + 2), ENNReal.ofReal (3 / 4 * ((2 * M + 2 + 1 - j : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc 3 / 4 * (M : ℝ) * (M + 1) = ∑ j ∈ Icc 3 (M + 2), (3 / 4 * ((M : ℝ) + 1)) := by
              rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
              rw [show M + 2 + 1 - 3 = M by omega]
              ring
          _ ≤ _ := by
              refine sum_le_sum fun j hj => ?_
              have hj' := (mem_Icc.mp hj).2
              have : ((M + 1 : ℕ) : ℝ) ≤ ((2 * M + 2 + 1 - j : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M + 1 ≤ 2 * M + 2 + 1 - j)
              push_cast at this
              linarith
    _ ≤ ∑ j ∈ Icc 3 (M + 2), ∫⁻ h in Ij j, (omegaD (fN (2 * M + 2)) h) ^ (1 : ℝ) /
          ENNReal.ofReal h :=
        sum_le_sum fun j hj => lower_piece _ j (by have := (mem_Icc.mp hj).1; omega)
    _ = ∫⁻ h in ⋃ j ∈ Icc 3 (M + 2), Ij j, (omegaD (fN (2 * M + 2)) h) ^ (1 : ℝ) /
          ENNReal.ofReal h :=
        (lintegral_biUnion_finset hd (fun j _ => measurableSet_Ico) _).symm
    _ ≤ _ := lintegral_mono_set (Set.iUnion₂_subset fun j hj => Ij_sub j (mem_Icc.mp hj).1)

theorem contDiff_fN (N : ℕ) : ContDiff ℝ 1 (fN N) := by
  unfold fN
  apply ContDiff.sum
  intro k _
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _

end OMA.X_mo_421572

open OMA.X_mo_421572 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421572.main) := by
  intro H
  obtain ⟨C, hC, hf⟩ := H 1 le_rfl
  set M : ℕ := Nat.ceil (14 * (C : ℝ)) + 1 with hMdef
  have h1 := (hf (fN (2 * M + 2)) (contDiff_fN _)).1
  have hl := besovD_lower M
  have hu := besov_upper (2 * M + 2)
  have key : ENNReal.ofReal (3 / 4 * M * (M + 1)) ≤
      ENNReal.ofReal ((C : ℝ) * (5 * ((2 * M + 2 : ℕ) : ℝ))) := by
    calc ENNReal.ofReal (3 / 4 * M * (M + 1)) ≤ _ := hl
      _ ≤ _ := h1
      _ ≤ (C : ENNReal) * ENNReal.ofReal (5 * ((2 * M + 2 : ℕ) : ℝ)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (C : ℝ)), ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have hC' : (0 : ℝ) < C := hC
  have hM : 14 * (C : ℝ) < M := by
    have := Nat.le_ceil (14 * (C : ℝ))
    rw [hMdef]; push_cast; linarith
  push_cast at key
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  have hP := mul_lt_mul_of_pos_right hM hM0
  nlinarith
