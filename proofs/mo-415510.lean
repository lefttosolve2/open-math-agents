import OMAStatements.S_mo_415510

namespace OMA.P_mo_415510

open OMA.S_mo_415510

private lemma denom_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (t : ℝ) :
    0 < 1 - x ^ 2 * Real.sin t ^ 2 := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hsin : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  have hsin0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  nlinarith

private lemma integrand_continuousOn {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - x ^ 2 * Real.sin t ^ 2))
      (Set.Icc 0 (Real.pi / 2)) := by
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt.continuousOn
  · intro t _
    exact ne_of_gt (Real.sqrt_pos.mpr (denom_pos hx0 hx1 t))

private lemma K_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < K x := by
  unfold K
  have hlt : (0 : ℝ) < Real.pi / 2 := by positivity
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
    continuousOn_const (integrand_continuousOn hx0 hx1)
    (fun t _ => by positivity)
    ⟨0, Set.left_mem_Icc.mpr hlt.le, by
      have : 0 < Real.sqrt (1 - x ^ 2 * Real.sin 0 ^ 2) :=
        Real.sqrt_pos.mpr (denom_pos hx0 hx1 0)
      positivity⟩
  simpa using h

private lemma K_strictMono {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    K x < K y := by
  unfold K
  have hx1 : x < 1 := hxy.trans hy1
  have hy0 : 0 < y := hx0.trans hxy
  have hlt : (0 : ℝ) < Real.pi / 2 := by positivity
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
    (integrand_continuousOn hx0 hx1) (integrand_continuousOn hy0 hy1) ?_ ?_
  · intro t _
    have hle : 1 - y ^ 2 * Real.sin t ^ 2 ≤ 1 - x ^ 2 * Real.sin t ^ 2 := by
      have hsin0 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
      have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith
      nlinarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (denom_pos hy0 hy1 t))
      (Real.sqrt_le_sqrt hle)
  · refine ⟨Real.pi / 2, Set.right_mem_Icc.mpr hlt.le, ?_⟩
    simp only [Real.sin_pi_div_two, one_pow, mul_one]
    have hlt2 : 1 - y ^ 2 < 1 - x ^ 2 := by nlinarith
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_lt_sqrt (by nlinarith) hlt2)

private lemma ratio_strictAnti {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy1 : y < 1) :
    ratio y < ratio x := by
  unfold ratio
  have hx1 : x < 1 := hxy.trans hy1
  have hy0 : 0 < y := hx0.trans hxy
  have hsx0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsy0 : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hsx1 : Real.sqrt (1 - x ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]; nlinarith
  have hsy_lt_sx : Real.sqrt (1 - y ^ 2) < Real.sqrt (1 - x ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hK1 : K x < K y := K_strictMono hx0 hxy hy1
  have hK2 : K (Real.sqrt (1 - y ^ 2)) < K (Real.sqrt (1 - x ^ 2)) :=
    K_strictMono hsy0 hsy_lt_sx hsx1
  have hKx0 : 0 < K x := K_pos hx0 hx1
  have hKy0 : 0 < K y := K_pos hy0 hy1
  have hKsx0 : 0 < K (Real.sqrt (1 - x ^ 2)) := K_pos hsx0 hsx1
  have hKsy0 : 0 < K (Real.sqrt (1 - y ^ 2)) := K_pos hsy0 (hsy_lt_sx.trans hsx1)
  have hnum : K (Real.sqrt (1 - y ^ 2)) ^ 2 < K (Real.sqrt (1 - x ^ 2)) ^ 2 := by nlinarith
  have hden : K x ^ 2 < K y ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (sq_pos_of_pos hKy0) (sq_pos_of_pos hKx0)]
  nlinarith

private lemma exists_tight_rat (z : ℝ) (k : ℕ) :
    ∃ q : ℚ, |(q : ℝ) - z| < (1 / 2 : ℝ) ^ (k + 1) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  rcases exists_rat_btwn (show z - (1 / 2 : ℝ) ^ (k + 1) < z + (1 / 2 : ℝ) ^ (k + 1) by linarith)
    with ⟨q, h1, h2⟩
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end OMA.P_mo_415510

theorem OMA.solution : type_of% @OMA.S_mo_415510.main := by
  rintro ⟨stop, hstop⟩
  let x₀ : ℝ := 1 / Real.sqrt 2
  have hx₀0 : 0 < x₀ := by positivity
  have hx₀1 : x₀ < 1 := by
    dsimp [x₀]
    rw [div_lt_one (by positivity)]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq : Real.sqrt (1 - x₀ ^ 2) = x₀ := by
    dsimp [x₀]
    have h1 : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  have hrat₀ : OMA.S_mo_415510.PosRat (OMA.S_mo_415510.ratio x₀) := by
    refine ⟨1, one_pos, ?_⟩
    unfold OMA.S_mo_415510.ratio
    rw [hsq, div_self (ne_of_gt (sq_pos_of_pos (OMA.P_mo_415510.K_pos hx₀0 hx₀1)))]
    norm_num
  let a : ℕ → ℚ := fun k => Classical.choose (OMA.P_mo_415510.exists_tight_rat x₀ k)
  have ha_tight : ∀ k, |(a k : ℝ) - x₀| < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k => Classical.choose_spec (OMA.P_mo_415510.exists_tight_rat x₀ k)
  have ha_name : OMA.S_mo_415510.Name a x₀ := by
    intro k
    have h1 := ha_tight k
    have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
    linarith
  rcases (hstop x₀ a hx₀0 hx₀1 ha_name).1 with ⟨n, b, hnb⟩
  have hb_true : b = true := ((hstop x₀ a hx₀0 hx₀1 ha_name).2 n b hnb).mpr hrat₀
  subst hb_true
  let δ : ℝ := min (x₀ / 2) (min ((1 - x₀) / 2) ((1 / 2 : ℝ) ^ (n + 1)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hall : ∀ y ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      OMA.S_mo_415510.PosRat (OMA.S_mo_415510.ratio y) := by
    intro y hy
    have hy0 : 0 < y := by
      have : δ ≤ x₀ / 2 := min_le_left _ _
      linarith [hy.1]
    have hy1 : y < 1 := by
      have : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hy.2]
    have hδn : δ ≤ (1 / 2 : ℝ) ^ (n + 1) := (min_le_right _ _).trans (min_le_right _ _)
    let a' : ℕ → ℚ := fun k =>
      if k < n then a k else Classical.choose (OMA.P_mo_415510.exists_tight_rat y k)
    have ha'_name : OMA.S_mo_415510.Name a' y := by
      intro k
      dsimp [a']
      split_ifs with hk
      · have h1 := ha_tight k
        have h2 : |x₀ - y| < δ := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have htri : |(a k : ℝ) - y| ≤ |(a k : ℝ) - x₀| + |x₀ - y| := by
          simpa [sub_add_sub_cancel] using abs_add_le ((a k : ℝ) - x₀) (x₀ - y)
        have h2pow : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
          rw [pow_succ]; ring
        linarith
      · have h1 := Classical.choose_spec (OMA.P_mo_415510.exists_tight_rat y k)
        have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]
        linarith
    have hprefix : List.ofFn (fun i : Fin n => a' i) = List.ofFn (fun i : Fin n => a i) := by
      congr 1
      funext i
      simp [a', i.isLt]
    rw [← hprefix] at hnb
    exact ((hstop y a' hy0 hy1 ha'_name).2 n true hnb).mp rfl
  let f : Set.Ioo (x₀ - δ) (x₀ + δ) → ℚ := fun y => Classical.choose (hall y.1 y.2)
  have hf_eq : ∀ y : Set.Ioo (x₀ - δ) (x₀ + δ), (f y : ℝ) = OMA.S_mo_415510.ratio y.1 :=
    fun y => (Classical.choose_spec (hall y.1 y.2)).2
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ hEq
    by_contra hne
    have hneq : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    have hrat_eq : OMA.S_mo_415510.ratio y₁.1 = OMA.S_mo_415510.ratio y₂.1 := by
      rw [← hf_eq y₁, ← hf_eq y₂, hEq]
    have hy₁0 : 0 < y₁.1 := by linarith [y₁.2.1, min_le_left (x₀ / 2) (min ((1 - x₀) / 2) ((1 / 2 : ℝ) ^ (n + 1)))]
    have hy₂0 : 0 < y₂.1 := by linarith [y₂.2.1, min_le_left (x₀ / 2) (min ((1 - x₀) / 2) ((1 / 2 : ℝ) ^ (n + 1)))]
    have hy₁1 : y₁.1 < 1 := by
      have : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [y₁.2.2]
    have hy₂1 : y₂.1 < 1 := by
      have : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [y₂.2.2]
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact ne_of_lt (OMA.P_mo_415510.ratio_strictAnti hy₁0 hlt hy₂1) hrat_eq.symm
    · exact ne_of_lt (OMA.P_mo_415510.ratio_strictAnti hy₂0 hgt hy₁1) hrat_eq
  have hcnt : Countable (Set.Ioo (x₀ - δ) (x₀ + δ)) := hf_inj.countable
  have hle : Cardinal.mk (Set.Ioo (x₀ - δ) (x₀ + δ)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Cardinal.mk_Ioo_real (by linarith : x₀ - δ < x₀ + δ)] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
