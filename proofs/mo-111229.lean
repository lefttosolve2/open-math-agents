import OMAStatements.S_mo_111229

namespace OMA.S_mo_111229_proof

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

private def bump1 (u : ℝ) : ℝ :=
  if |u| < 1 then (1 - u ^ 2) ^ 2 else 0

private def bump1Deriv (u : ℝ) : ℝ :=
  if |u| < 1 then -4 * u * (1 - u ^ 2) else 0

private lemma bump1_zero : bump1 0 = 1 := by
  norm_num [bump1]

private lemma bump1_nonneg (u : ℝ) : 0 ≤ bump1 u := by
  unfold bump1
  split_ifs
  · positivity
  · exact le_rfl

private lemma bump1_le_one (u : ℝ) : bump1 u ≤ 1 := by
  unfold bump1
  split_ifs with h
  · have h1 : |u| ≤ 1 := h.le
    have hu : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have h0 : 0 ≤ 1 - u ^ 2 := by linarith
    have h2 : 1 - u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · exact zero_le_one

private lemma bump1_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : bump1 u = 0 := by
  unfold bump1
  rw [if_neg (not_lt_of_ge hu)]

private lemma bump1Deriv_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : bump1Deriv u = 0 := by
  unfold bump1Deriv
  rw [if_neg (not_lt_of_ge hu)]

private lemma abs_bump1Deriv_le (u : ℝ) : |bump1Deriv u| ≤ 4 := by
  unfold bump1Deriv
  split_ifs with h
  · have h1 : |u| ≤ 1 := h.le
    have h2 : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have h3 : 0 ≤ 1 - u ^ 2 := by linarith
    have h4 : 1 - u ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg h3]
    calc 4 * |u| * (1 - u ^ 2)
        ≤ 4 * 1 * 1 := by
          apply mul_le_mul _ h4 h3 (by norm_num)
          linarith
      _ = 4 := by ring
  · norm_num

private lemma hasDerivAt_poly (u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * u * (1 - u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * u)) u := by
    have h0 := HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_pow 2 u)
    have hval : -((2 : ℕ) * u ^ (2 - 1)) = -(2 * u) := by norm_num
    rwa [hval] at h0
  have h2 := HasDerivAt.comp u (hasDerivAt_pow 2 (1 - u ^ 2)) h1
  have hval2 : ((2 : ℕ) : ℝ) * (1 - u ^ 2) ^ (2 - 1) * -(2 * u) = -4 * u * (1 - u ^ 2) := by
    norm_num
    ring
  rwa [hval2] at h2

private lemma hasDerivAt_bump1 (u : ℝ) : HasDerivAt bump1 (bump1Deriv u) u := by
  rcases lt_trichotomy |u| 1 with hlt | h_eq | hgt
  · have hev : bump1 =ᶠ[𝓝 u] fun t : ℝ => (1 - t ^ 2) ^ 2 := by
      have hopen : IsOpen {t : ℝ | |t| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with t ht
      unfold bump1
      rw [if_pos ht]
    have hd : HasDerivAt bump1 (-4 * u * (1 - u ^ 2)) u :=
      (hasDerivAt_poly u).congr_of_eventuallyEq hev
    have hbd : bump1Deriv u = -4 * u * (1 - u ^ 2) := by
      unfold bump1Deriv
      rw [if_pos hlt]
    rw [hbd]
    exact hd
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < c / 4 by linarith)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have h0 : bump1 u = 0 := bump1_eq_zero_of_one_le_abs (le_of_eq h_eq.symm)
    have h0' : bump1Deriv u = 0 := bump1Deriv_eq_zero_of_one_le_abs (le_of_eq h_eq.symm)
    simp only [h0, h0', smul_zero, sub_zero, Real.norm_eq_abs]
    have hbound : |bump1 (u + h)| ≤ 4 * |h| ^ 2 := by
      unfold bump1
      split_ifs with hlt
      · have hu2 : u ^ 2 = 1 := by rw [← sq_abs, h_eq, one_pow]
        have hfac : 1 - (u + h) ^ 2 = -h * (u + (u + h)) := by
          calc 1 - (u + h) ^ 2 = u ^ 2 - (u + h) ^ 2 := by rw [hu2]
            _ = -h * (u + (u + h)) := by ring
        have h2 : |u + (u + h)| ≤ 2 := by
          calc |u + (u + h)| ≤ |u| + |u + h| := abs_add_le u (u + h)
            _ ≤ 1 + 1 := by linarith
            _ = 2 := by norm_num
        have habs : |1 - (u + h) ^ 2| ≤ 2 * |h| := by
          rw [hfac, abs_mul, abs_neg]
          calc |h| * |u + (u + h)| ≤ |h| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg h)
            _ = 2 * |h| := by ring
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        calc |1 - (u + h) ^ 2| ^ 2
            ≤ (2 * |h|) ^ 2 := by nlinarith [abs_nonneg (1 - (u + h) ^ 2), abs_nonneg h]
          _ = 4 * |h| ^ 2 := by ring
      · rw [abs_zero]
        positivity
    calc |bump1 (u + h)|
        ≤ 4 * |h| ^ 2 := hbound
      _ = (4 * |h|) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
  · have hev : bump1 =ᶠ[𝓝 u] fun _ : ℝ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | (1 : ℝ) < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      unfold bump1
      rw [if_neg (not_lt_of_gt ht)]
    have hd : HasDerivAt bump1 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    have hbd : bump1Deriv u = 0 := by
      unfold bump1Deriv
      rw [if_neg (not_lt_of_gt hgt)]
    rw [hbd]
    exact hd

private lemma continuous_bump1Deriv : Continuous bump1Deriv := by
  unfold bump1Deriv
  refine Continuous.if ?_
    ((continuous_const.mul continuous_id).mul (continuous_const.sub (continuous_pow 2)))
    continuous_const
  intro a ha
  have ha1 : |a| = 1 := frontier_lt_subset_eq continuous_abs continuous_const ha
  have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha1, one_pow]
  rw [ha2]
  ring

private lemma contDiff_bump1 : ContDiff ℝ 1 bump1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_bump1 u).differentiableAt, ?_⟩
  rw [deriv_eq hasDerivAt_bump1]
  exact continuous_bump1Deriv

private def phi (r : ℝ) (p : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, bump1 ((x i - p i) / r)

private lemma contDiff_phi (r : ℝ) (p : Fin 3 → ℝ) : ContDiff ℝ 1 (phi r p) := by
  unfold phi
  refine contDiff_prod fun i _ => ?_
  exact contDiff_bump1.fun_comp (((contDiff_apply ℝ ℝ i).sub contDiff_const).div_const r)

private lemma phi_self (r : ℝ) (p : Fin 3 → ℝ) : phi r p p = 1 := by
  simp [phi, bump1_zero]

private lemma phi_nonneg (r : ℝ) (p x : Fin 3 → ℝ) : 0 ≤ phi r p x :=
  Finset.prod_nonneg fun _ _ => bump1_nonneg _

private lemma phi_le_one (r : ℝ) (p x : Fin 3 → ℝ) : phi r p x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => bump1_nonneg _) (fun _ _ => bump1_le_one _)

private lemma phi_eq_zero_of_notMem_ball {r : ℝ} (hr : 0 < r) (p x : Fin 3 → ℝ)
    (hx : x ∉ Metric.ball p r) : phi r p x = 0 := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
  obtain ⟨i, hi⟩ := not_forall.mp hx
  have hle : r ≤ |x i - p i| := by
    rw [Real.dist_eq] at hi
    exact le_of_not_gt hi
  have h1 : 1 ≤ |(x i - p i) / r| := by
    rw [abs_div, abs_of_pos hr, one_le_div hr]
    exact hle
  unfold phi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bump1_eq_zero_of_one_le_abs h1)

private lemma hasFDerivAt_coord_bump (r : ℝ) (p x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun y : Fin 3 → ℝ => bump1 ((y i - p i) / r))
      (bump1Deriv ((x i - p i) / r) •
        (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) x := by
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y i - p i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.sub_const (p i)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => (y i - p i) / r)
      (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
    simpa only [div_eq_mul_inv] using h1.mul_const r⁻¹
  exact (hasDerivAt_bump1 ((x i - p i) / r)).comp_hasFDerivAt x h2

private lemma hasFDerivAt_phi (r : ℝ) (p x : Fin 3 → ℝ) :
    HasFDerivAt (phi r p)
      (∑ i : Fin 3,
        (∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r)) •
          (bump1Deriv ((x i - p i) / r) •
            (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))) x := by
  unfold phi
  exact HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun i (y : Fin 3 → ℝ) => bump1 ((y i - p i) / r))
    (g' := fun i => bump1Deriv ((x i - p i) / r) •
      (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))
    (fun i _ => hasFDerivAt_coord_bump r p x i)

private lemma fderiv_phi_eq_zero_of_notMem_ball {r : ℝ} (hr : 0 < r) (p x : Fin 3 → ℝ)
    (hx : x ∉ Metric.ball p r) : fderiv ℝ (phi r p) x = 0 := by
  rw [(hasFDerivAt_phi r p x).fderiv]
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hx
  have hle : r ≤ |x i₀ - p i₀| := by
    rw [Real.dist_eq] at hi₀
    exact le_of_not_gt hi₀
  have h1 : 1 ≤ |(x i₀ - p i₀) / r| := by
    rw [abs_div, abs_of_pos hr, one_le_div hr]
    exact hle
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hii : i = i₀
  · subst hii
    rw [bump1Deriv_eq_zero_of_one_le_abs h1, zero_smul, smul_zero]
  · have hprod : ∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i₀⟩)
        (bump1_eq_zero_of_one_le_abs h1)
    rw [hprod, zero_smul]

private lemma norm_fderiv_phi_le {r : ℝ} (hr : 0 < r) (p x : Fin 3 → ℝ) :
    ‖fderiv ℝ (phi r p) x‖ ≤ 12 / r := by
  rw [(hasFDerivAt_phi r p x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ‖((∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r)) •
          (bump1Deriv ((x i - p i) / r) •
            (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))) v‖ ≤
        (4 / r) * ‖v‖ := by
    intro i _
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
    have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r) :=
      Finset.prod_nonneg fun _ _ => bump1_nonneg _
    have hprod1 : ∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => bump1_nonneg _) (fun _ _ => bump1_le_one _)
    have hderiv : |bump1Deriv ((x i - p i) / r)| ≤ 4 := abs_bump1Deriv_le _
    have hv : |v i| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
    rw [abs_of_nonneg hprod0]
    calc (∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r)) *
            (|bump1Deriv ((x i - p i) / r)| * (r⁻¹ * |v i|))
        ≤ 1 * (4 * (r⁻¹ * ‖v‖)) := by
          apply mul_le_mul hprod1 _ (by positivity) zero_le_one
          apply mul_le_mul hderiv _ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)
      _ = (4 / r) * ‖v‖ := by
          rw [div_eq_mul_inv]
          ring
  calc ∑ i ∈ (Finset.univ : Finset (Fin 3)),
          ‖((∏ j ∈ Finset.univ.erase i, bump1 ((x j - p j) / r)) •
              (bump1Deriv ((x i - p i) / r) •
                (r⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i))) v‖
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin 3)), (4 / r) * ‖v‖ := Finset.sum_le_sum hterm
    _ = (12 / r) * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          ring

private def halfPt : Fin 3 → ℝ := fun _ => (1 / 2 : ℝ)

private def E0 : Set (Fin 3 → ℝ) := Metric.ball halfPt (1 / 2)

private lemma isOpen_E0 : IsOpen E0 := Metric.isOpen_ball

private lemma isBounded_E0 : Bornology.IsBounded E0 := Metric.isBounded_ball

private lemma mem_E0_iff (x : Fin 3 → ℝ) : x ∈ E0 ↔ ∀ i : Fin 3, 0 < x i ∧ x i < 1 := by
  rw [E0, Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  refine forall_congr' fun i => ?_
  simp only [Real.dist_eq, halfPt, abs_sub_lt_iff]
  constructor <;> intro h <;> constructor <;> linarith

private lemma volume_E0 : volume E0 = 1 := by
  rw [E0, Real.volume_pi_ball halfPt (by norm_num : (0 : ℝ) < 1 / 2), Fintype.card_fin]
  have h : (2 * (1 / 2 : ℝ)) ^ 3 = 1 := by norm_num
  rw [h, ENNReal.ofReal_one]

private lemma volume_frontier_E0 : volume (frontier E0) = 0 := by
  have hsub : frontier E0 ⊆
      ⋃ i : Fin 3, ({x : Fin 3 → ℝ | x i = 0} ∪ {x : Fin 3 → ℝ | x i = 1}) := by
    intro x hx
    rw [isOpen_E0.frontier_eq] at hx
    have hcl : x ∈ Metric.closedBall halfPt (1 / 2) :=
      Metric.closure_ball_subset_closedBall hx.1
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hcl
    have hnot : ¬ ∀ i : Fin 3, dist (x i) (halfPt i) < 1 / 2 := by
      intro hall
      exact hx.2 (Metric.mem_ball.mpr ((dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hall))
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hle : |x i - 1 / 2| ≤ 1 / 2 := by
      simpa only [Real.dist_eq, halfPt] using hcl i
    have hge : 1 / 2 ≤ |x i - 1 / 2| := by
      simp only [Real.dist_eq, halfPt] at hi
      exact le_of_not_gt hi
    have heq : |x i - 1 / 2| = 1 / 2 := le_antisymm hle hge
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with h1 | h1
    · exact Or.inr (show x i = 1 by linarith)
    · exact Or.inl (show x i = 0 by linarith)
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i => ?_
  refine measure_union_null ?_ ?_
  · exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i (0 : ℝ)
  · exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i (1 : ℝ)

private noncomputable def enumRatNat : ℕ → (Fin 3 → ℚ) × ℕ :=
  Classical.choose (exists_surjective_nat ((Fin 3 → ℚ) × ℕ))

private lemma enumRatNat_surjective : Function.Surjective enumRatNat :=
  Classical.choose_spec (exists_surjective_nat ((Fin 3 → ℚ) × ℕ))

private noncomputable def center (k : ℕ) : Fin 3 → ℝ :=
  fun i => ((enumRatNat k).1 i : ℝ)

private def radius (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1)

private lemma radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private lemma two_mul_radius (k : ℕ) : 2 * radius k = (1 / 2 : ℝ) ^ k := by
  unfold radius
  rw [pow_succ]
  ring

private noncomputable def seqF (k : ℕ) : (Fin 3 → ℝ) → ℝ :=
  phi (radius k) (center k)

private lemma contDiff_seqF (k : ℕ) : ContDiff ℝ 1 (seqF k) :=
  contDiff_phi (radius k) (center k)

private lemma exists_ge_center_eq (q : Fin 3 → ℚ) (N : ℕ) :
    ∃ k ≥ N, center k = fun i => (q i : ℝ) := by
  have hsurj : ∀ m : ℕ, ∃ k : ℕ, enumRatNat k = (q, m) :=
    fun m => enumRatNat_surjective (q, m)
  choose g hg using hsurj
  have hginj : Function.Injective g := by
    intro m₁ m₂ h
    have h1 : (q, m₁) = (q, m₂) := by rw [← hg m₁, ← hg m₂, h]
    exact (Prod.mk.inj h1).2
  by_contra h
  have hsub : (Finset.range (N + 1)).image g ⊆ Finset.range N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, _, rfl⟩
    refine Finset.mem_range.mpr ?_
    by_contra hge
    have hge' : N ≤ g m := le_of_not_gt hge
    apply h
    refine ⟨g m, hge', ?_⟩
    ext i
    simp [center, hg m]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hginj, Finset.card_range, Finset.card_range] at hcard
  omega

private lemma setIntegral_le_of_support_ball {g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_zero : ∀ x, x ∉ Metric.ball p r → g x = 0)
    (hg_le : ∀ x, g x ≤ M) :
    ∫ x in E0, g x ≤ M * (2 * r) ^ 3 := by
  have hE0_meas : MeasurableSet E0 := isOpen_E0.measurableSet
  have heq : ∫ x in E0, g x = ∫ x in E0 ∩ Metric.ball p r, g x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE0_meas inter_subset_left
    intro x hx
    exact hg_zero x (fun hball => hx.2 ⟨hx.1, hball⟩)
  have hball_vol : volume (Metric.ball p r) = ENNReal.ofReal ((2 * r) ^ 3) := by
    rw [Real.volume_pi_ball p hr, Fintype.card_fin]
  have hball_lt_top : volume (Metric.ball p r) < ⊤ := by
    rw [hball_vol]
    exact ENNReal.ofReal_lt_top
  have hinter_lt_top : volume (E0 ∩ Metric.ball p r) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt hball_lt_top
  have hnorm : ‖∫ x in E0 ∩ Metric.ball p r, g x‖ ≤ M * volume.real (E0 ∩ Metric.ball p r) := by
    apply norm_setIntegral_le_of_norm_le_const hinter_lt_top
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
    exact hg_le x
  have hvol_le : volume.real (E0 ∩ Metric.ball p r) ≤ (2 * r) ^ 3 := by
    calc volume.real (E0 ∩ Metric.ball p r)
        ≤ volume.real (Metric.ball p r) :=
          measureReal_mono inter_subset_right hball_lt_top.ne
      _ = (2 * r) ^ 3 := by
          rw [measureReal_def, hball_vol, ENNReal.toReal_ofReal (by positivity)]
  calc ∫ x in E0, g x
      = ∫ x in E0 ∩ Metric.ball p r, g x := heq
    _ ≤ ‖∫ x in E0 ∩ Metric.ball p r, g x‖ :=
        (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ M * volume.real (E0 ∩ Metric.ball p r) := hnorm
    _ ≤ M * (2 * r) ^ 3 := mul_le_mul_of_nonneg_left hvol_le hM

private lemma tendsto_L2_seqF :
    Tendsto (fun k => ∫ x in E0, (seqF k x) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k => (1 / 8 : ℝ) ^ k)
    (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ?_
  · have hle : ∫ x in E0, (seqF k x) ^ 2 ≤ 1 * (2 * radius k) ^ 3 := by
      refine setIntegral_le_of_support_ball (p := center k) (radius_pos k) zero_le_one
        (fun _ => sq_nonneg _) (fun x hx => ?_) (fun x => ?_)
      · dsimp only [seqF]
        rw [phi_eq_zero_of_notMem_ball (radius_pos k) (center k) x hx]
        norm_num
      · have h0 : 0 ≤ seqF k x := phi_nonneg _ _ _
        have h1 : seqF k x ≤ 1 := phi_le_one _ _ _
        nlinarith
    calc ∫ x in E0, (seqF k x) ^ 2
        ≤ 1 * (2 * radius k) ^ 3 := hle
      _ = (1 / 8 : ℝ) ^ k := by
          rw [two_mul_radius, one_mul, ← pow_mul, mul_comm k 3, pow_mul]
          have h18 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
          rw [h18]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_grad_seqF :
    Tendsto (fun k => ∫ x in E0, ‖fderiv ℝ (seqF k) x‖ ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun k => 576 * (1 / 2 : ℝ) ^ k)
    (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ?_
  · have hr : 0 < radius k := radius_pos k
    have hle : ∫ x in E0, ‖fderiv ℝ (seqF k) x‖ ^ 2 ≤
        (12 / radius k) ^ 2 * (2 * radius k) ^ 3 := by
      refine setIntegral_le_of_support_ball (p := center k) hr (sq_nonneg _)
        (fun _ => sq_nonneg _) (fun x hx => ?_) (fun x => ?_)
      · dsimp only [seqF]
        rw [fderiv_phi_eq_zero_of_notMem_ball hr (center k) x hx, norm_zero]
        norm_num
      · have h0 : 0 ≤ ‖fderiv ℝ (seqF k) x‖ := norm_nonneg _
        have h1 : ‖fderiv ℝ (seqF k) x‖ ≤ 12 / radius k :=
          norm_fderiv_phi_le hr (center k) x
        nlinarith
    calc ∫ x in E0, ‖fderiv ℝ (seqF k) x‖ ^ 2
        ≤ (12 / radius k) ^ 2 * (2 * radius k) ^ 3 := hle
      _ = 576 * (1 / 2 : ℝ) ^ k := by
          have hrne : radius k ≠ 0 := hr.ne'
          have h1 : (12 / radius k) ^ 2 * (2 * radius k) ^ 3 = 1152 * radius k := by
            field_simp [hrne]
            ring
          rw [h1, show 1152 * radius k = 576 * (2 * radius k) by ring, two_mul_radius]
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (576 : ℝ)

private lemma ae_tendsto_seqF :
    ∀ᵐ x ∂(volume.restrict E0), Tendsto (fun k => seqF k x) atTop (𝓝 0) := by
  apply ae_restrict_of_ae
  have hsum : (∑' k : ℕ, volume (Metric.ball (center k) (radius k))) ≠ ∞ := by
    have hvol : ∀ k : ℕ,
        volume (Metric.ball (center k) (radius k)) = (ENNReal.ofReal (1 / 8)) ^ k := by
      intro k
      rw [Real.volume_pi_ball (center k) (radius_pos k), Fintype.card_fin, two_mul_radius]
      have h1 : ((1 / 2 : ℝ) ^ k) ^ 3 = (1 / 8 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 3, pow_mul]
        have h18 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
        rw [h18]
      rw [h1, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    simp_rw [hvol]
    have hlt : (∑' k : ℕ, (ENNReal.ofReal (1 / 8)) ^ k) < ∞ :=
      tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num))
    exact hlt.ne
  filter_upwards [ae_eventually_notMem hsum] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hx] with k hk
  exact (phi_eq_zero_of_notMem_ball (radius_pos k) (center k) x hk).symm

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_111229.main) := by
  intro hmain
  obtain ⟨A, hA_props, hA_unif, hA_frontier⟩ :=
    hmain 3 (by norm_num) E0 isOpen_E0 isBounded_E0 volume_frontier_E0
      seqF contDiff_seqF tendsto_L2_seqF tendsto_grad_seqF ae_tendsto_seqF
  have hlower : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ENNReal.ofReal (1 / 2) ≤ volume (frontier (E0 \ A ε)) := by
    intro ε hε hε_half
    obtain ⟨hA_closed, hA_sub, hA_vol⟩ := hA_props ε hε
    have hA_u : TendstoUniformlyOn seqF (fun _ => (0 : ℝ)) atTop (A ε) := hA_unif ε hε
    have hrat_notMem : ∀ q : Fin 3 → ℚ, (fun i => (q i : ℝ)) ∉ A ε := by
      intro q hq
      have hlim : Tendsto (fun k => seqF k (fun i => (q i : ℝ))) atTop (𝓝 0) :=
        hA_u.tendsto_at hq
      have hev : ∀ᶠ k in atTop, seqF k (fun i => (q i : ℝ)) ∈ Metric.ball (0 : ℝ) (1 / 2) :=
        hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hkN, hck⟩ := exists_ge_center_eq q N
      have hball : seqF k (fun i => (q i : ℝ)) ∈ Metric.ball (0 : ℝ) (1 / 2) := hN k hkN
      have hval : seqF k (fun i => (q i : ℝ)) = 1 := by
        unfold seqF
        rw [hck]
        exact phi_self (radius k) (fun i => (q i : ℝ))
      rw [hval, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
      norm_num at hball
    have hE0_sub_cl : E0 ⊆ closure (E0 \ A ε) := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro δ hδ
      have hx01 : ∀ i : Fin 3, 0 < x i ∧ x i < 1 := (mem_E0_iff x).mp hx
      have hex : ∀ i : Fin 3, ∃ q : ℚ,
          max (0 : ℝ) (x i - δ) < (q : ℝ) ∧ (q : ℝ) < min (1 : ℝ) (x i + δ) := by
        intro i
        have hi := hx01 i
        have hlt : max (0 : ℝ) (x i - δ) < min (1 : ℝ) (x i + δ) :=
          max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
        exact exists_rat_btwn hlt
      choose q hq using hex
      refine ⟨fun i => (q i : ℝ), ⟨?_, hrat_notMem q⟩, ?_⟩
      · rw [mem_E0_iff]
        intro i
        have hi := hq i
        exact ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans_le (min_le_left _ _)⟩
      · rw [dist_pi_lt_iff hδ]
        intro i
        have hi := hq i
        have h1 : x i - δ < (q i : ℝ) := (le_max_right _ _).trans_lt hi.1
        have h2 : (q i : ℝ) < x i + δ := hi.2.trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
    have hA_sub_fr : A ε ⊆ frontier (E0 \ A ε) := by
      intro x hx
      have hopen : IsOpen (E0 \ A ε) := isOpen_E0.sdiff hA_closed
      rw [hopen.frontier_eq]
      exact ⟨hE0_sub_cl (hA_sub hx), fun h => h.2 hx⟩
    have h1 : (1 : ℝ≥0∞) ≤ volume (frontier (E0 \ A ε)) + ENNReal.ofReal ε := by
      calc (1 : ℝ≥0∞) = volume E0 := volume_E0.symm
        _ ≤ volume (A ε ∪ (E0 \ A ε)) := measure_mono fun x hx => by
            by_cases hxA : x ∈ A ε
            · exact Or.inl hxA
            · exact Or.inr ⟨hx, hxA⟩
        _ ≤ volume (A ε) + volume (E0 \ A ε) := measure_union_le _ _
        _ ≤ volume (frontier (E0 \ A ε)) + ENNReal.ofReal ε :=
            add_le_add (measure_mono hA_sub_fr) hA_vol
    have hhalf_add : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [h12, ENNReal.ofReal_one]
    have hsum_le : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        volume (frontier (E0 \ A ε)) + ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
          = 1 := hhalf_add
        _ ≤ volume (frontier (E0 \ A ε)) + ENNReal.ofReal ε := h1
        _ ≤ volume (frontier (E0 \ A ε)) + ENNReal.ofReal (1 / 2) :=
            add_le_add le_rfl (ENNReal.ofReal_le_ofReal hε_half.le)
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum_le
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    rw [← Set.Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ENNReal.ofReal (1 / 2) ≤ volume (frontier (E0 \ A ε)) := by
    filter_upwards [hmem] with ε hε
    exact hlower ε hε.1 hε.2
  have hle0 : ENNReal.ofReal (1 / 2) ≤ (0 : ℝ≥0∞) := ge_of_tendsto hA_frontier hev
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hle0 hpos

end

end OMA.S_mo_111229_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111229.main) :=
  OMA.S_mo_111229_proof.disproof_aux
