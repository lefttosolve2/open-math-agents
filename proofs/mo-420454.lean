import OMAStatements.S_mo_420454

open Filter Set
open scoped Topology Matrix
open OMA.S_mo_420454

theorem OMA.solution : type_of% @OMA.S_mo_420454.main := by
  rintro ⟨T, hT, hcomponent⟩
  let meridian (t : ℝ) : Cartesian := ![0, t, 2]
  let r (t : ℝ) : ℝ := radius (meridian t)
  let q (t : ℝ) : ℝ := evalTensor (T (meridian t)) (meridian t) ![-1, 0, 0]
  let F (t : ℝ) : ℝ := r t ^ 2 * q t
  have hmeridian : Continuous meridian := by
    fun_prop
  have hrformula (t : ℝ) : r t = Real.sqrt (t ^ 2 + 4) := by
    have htwo : meridian t 2 = 2 := rfl
    norm_num [r, radius, htwo, show meridian t 0 = 0 from rfl,
      show meridian t 1 = t from rfl]
  have hr (t : ℝ) : 1 < r t := by
    rw [hrformula]
    have hh : Real.sqrt (t ^ 2 + 4) ^ 2 = t ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    have hp := Real.sqrt_nonneg (t ^ 2 + 4)
    nlinarith [sq_nonneg t]
  have hrcontinuous : Continuous r := by
    have heq : r = fun t => Real.sqrt (t ^ 2 + 4) := funext hrformula
    rw [heq]
    fun_prop
  have hTcontinuous : Continuous (T ∘ meridian) :=
    hT.comp_continuous hmeridian (fun t => hr t)
  have hqcontinuous : Continuous q := by
    have hentry (i j : Fin 3) : Continuous (fun t => (T ∘ meridian) t i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp hTcontinuous)
    have hcoordinate (i : Fin 3) : Continuous (fun t => meridian t i) :=
      (continuous_apply i).comp hmeridian
    unfold q evalTensor
    exact continuous_finset_sum _ (fun i _ =>
      continuous_finset_sum _ (fun j _ =>
        ((hcoordinate i).mul (hentry i j)).mul continuous_const))
  have hFcontinuous : Continuous F := by
    unfold F
    fun_prop
  have hrelation (t : ℝ) (ht : t ≠ 0) : t * F t = |t| := by
    have h := hcomponent (meridian t) (hr t) (by simpa [meridian] using ht)
    have hrne : r t ≠ 0 := by linarith [hr t]
    have hcalc :
        evalTensor (T (meridian t)) (radial (meridian t)) (azimuthal (meridian t)) =
          t * q t / r t := by
      have hang : azimuthal (meridian t) = fun j =>
          t * (![(-1 : ℝ), 0, 0] : Cartesian) j := by
        funext j
        fin_cases j <;> change _ = _ <;> norm_num [azimuthal, meridian]
      unfold q
      rw [hang]
      unfold evalTensor
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold radial
      change _ = t * (meridian t i * T (meridian t) i j *
        (![(-1 : ℝ), 0, 0] : Cartesian) j) * (r t)⁻¹
      change meridian t i / r t * _ * _ = _
      ring
    rw [hcalc] at h
    change t * q t / r t =
      Real.sqrt (meridian t 0 ^ 2 + meridian t 1 ^ 2) / r t ^ 3 at h
    simp [meridian, Real.sqrt_sq_eq_abs] at h
    field_simp [hrne] at h
    unfold F
    nlinarith only [h]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F t = 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h := hrelation t ht'.ne'
    rw [abs_of_pos ht'] at h
    exact mul_left_cancel₀ ht'.ne' (by simpa using h)
  have hneg : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), F t = -1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < 0 := ht
    have h := hrelation t ht'.ne
    rw [abs_of_neg ht'] at h
    exact mul_left_cancel₀ ht'.ne (by simpa using h)
  have hplus : F 0 = 1 :=
    tendsto_nhds_unique hFcontinuous.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' (hpos.mono fun _ h => h.symm))
  have hminus : F 0 = -1 :=
    tendsto_nhds_unique hFcontinuous.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' (hneg.mono fun _ h => h.symm))
  linarith
