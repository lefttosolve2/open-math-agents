import OMAStatements.S_mo_465870

namespace MO465870

open MeasureTheory Set

noncomputable def clockStart : ℝ := 1 / 3
noncomputable def clockEnd : ℝ := clockStart + 1 / 10000

private noncomputable def clockCoordinate (t : ℝ) : ℝ := 10000 * (t - clockStart)

/-- A continuous density of mass one supported on the transition interval. -/
noncomputable def clockVelocity (t : ℝ) : ℝ :=
  60000 * max 0 (clockCoordinate t) * max 0 (1 - clockCoordinate t)

/-- A differentiable clock equal to zero before the transition and one afterward. -/
noncomputable def smoothClock (t : ℝ) : ℝ :=
  ∫ u in clockStart..t, clockVelocity u

theorem clockStart_le_clockEnd : clockStart ≤ clockEnd := by
  unfold clockEnd
  linarith

theorem clockVelocity_continuous : Continuous clockVelocity := by
  unfold clockVelocity clockCoordinate
  fun_prop

theorem clockVelocity_nonneg (t : ℝ) : 0 ≤ clockVelocity t := by
  unfold clockVelocity
  exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)

theorem clockVelocity_left (t : ℝ) (ht : t ≤ clockStart) : clockVelocity t = 0 := by
  have h : clockCoordinate t ≤ 0 := by
    unfold clockCoordinate
    linarith
  simp [clockVelocity, max_eq_left h]

theorem clockVelocity_right (t : ℝ) (ht : clockEnd ≤ t) : clockVelocity t = 0 := by
  have h : 1 - clockCoordinate t ≤ 0 := by
    unfold clockCoordinate
    unfold clockEnd at ht
    linarith
  simp [clockVelocity, max_eq_left h]

theorem smoothClock_deriv (t : ℝ) : HasDerivAt smoothClock (clockVelocity t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    (clockVelocity_continuous.intervalIntegrable _ _)
    (clockVelocity_continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    clockVelocity_continuous.continuousAt

theorem smoothClock_continuous : Continuous smoothClock :=
  (show Differentiable ℝ smoothClock from fun t => (smoothClock_deriv t).differentiableAt).continuous

theorem smoothClock_contDiff : ContDiff ℝ 1 smoothClock := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (smoothClock_deriv t).differentiableAt, by
    simpa only [(show deriv smoothClock = clockVelocity from
      funext fun t => (smoothClock_deriv t).deriv)] using clockVelocity_continuous⟩

theorem smoothClock_left (t : ℝ) (ht : t ≤ clockStart) : smoothClock t = 0 := by
  unfold smoothClock
  rw [intervalIntegral.integral_symm (a := t) (b := clockStart)]
  have h : (∫ u in t..clockStart, clockVelocity u) = 0 := by
    calc
      (∫ u in t..clockStart, clockVelocity u) = ∫ _u in t..clockStart, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro u hu
        exact clockVelocity_left u hu.2
      _ = 0 := by simp
  simp [h]

private noncomputable def clockPolynomial (t : ℝ) : ℝ :=
  3 * clockCoordinate t ^ 2 - 2 * clockCoordinate t ^ 3

private theorem clockPolynomial_deriv (t : ℝ) (ht : t ∈ Icc clockStart clockEnd) :
    HasDerivAt clockPolynomial (clockVelocity t) t := by
  have h₀ : 0 ≤ clockCoordinate t := by
    unfold clockCoordinate
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1)
  have h₁ : clockCoordinate t ≤ 1 := by
    have ht' := ht.2
    unfold clockCoordinate
    unfold clockEnd at ht'
    linarith
  have hcoord : HasDerivAt clockCoordinate 10000 t := by
    change HasDerivAt (fun u : ℝ => 10000 * (u - clockStart)) 10000 t
    have hinner : HasDerivAt (fun u : ℝ => u - clockStart) 1 t :=
      (hasDerivAt_id' t).sub_const clockStart
    have houter := hasDerivAt_const_mul (x := t - clockStart) (10000 : ℝ)
    simpa only [Function.comp_def, one_smul] using houter.scomp t hinner
  have hPoly := ((hcoord.pow 2).const_mul 3).sub ((hcoord.pow 3).const_mul 2)
  unfold clockPolynomial
  convert! hPoly using 1
  simp only [clockVelocity, max_eq_right h₀, max_eq_right (sub_nonneg.mpr h₁)]
  ring

theorem clockVelocity_mass :
    (∫ t in clockStart..clockEnd, clockVelocity t) = 1 := by
  have h : (∫ t in clockStart..clockEnd, clockVelocity t) =
      clockPolynomial clockEnd - clockPolynomial clockStart := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le clockStart_le_clockEnd]
      exact clockPolynomial_deriv
    · exact clockVelocity_continuous.intervalIntegrable _ _
  rw [h]
  norm_num [clockPolynomial, clockCoordinate, clockEnd, clockStart]

theorem smoothClock_right (t : ℝ) (ht : clockEnd ≤ t) : smoothClock t = 1 := by
  have h : (∫ u in clockEnd..t, clockVelocity u) = 0 := by
    calc
      (∫ u in clockEnd..t, clockVelocity u) = ∫ _u in clockEnd..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht]
        intro u hu
        exact clockVelocity_right u hu.1
      _ = 0 := by simp
  unfold smoothClock
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (clockVelocity_continuous.intervalIntegrable clockStart clockEnd)
    (clockVelocity_continuous.intervalIntegrable clockEnd t), clockVelocity_mass, h, add_zero]

theorem clockVelocity_integral_from_zero (t : ℝ) :
    (∫ u in (0 : ℝ)..t, clockVelocity u) = smoothClock t := by
  calc
    (∫ u in (0 : ℝ)..t, clockVelocity u) = smoothClock t - smoothClock 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => smoothClock_deriv u)
        (clockVelocity_continuous.intervalIntegrable _ _)
    _ = smoothClock t := by
      rw [smoothClock_left 0 (by norm_num [clockStart]), sub_zero]

theorem clockVelocity_mass_unit :
    (∫ u in (0 : ℝ)..1, clockVelocity u) = 1 := by
  rw [clockVelocity_integral_from_zero, smoothClock_right _ (by norm_num [clockEnd, clockStart])]

theorem smoothClock_monotone : Monotone smoothClock := by
  apply monotone_of_deriv_nonneg (fun t => (smoothClock_deriv t).differentiableAt)
  intro t
  rw [(smoothClock_deriv t).deriv]
  exact clockVelocity_nonneg t

theorem smoothClock_mem_Icc (t : ℝ) : smoothClock t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · by_cases ht : t ≤ clockStart
    · simp [smoothClock_left t ht]
    · simpa [smoothClock_left clockStart le_rfl] using
        smoothClock_monotone (le_of_not_ge ht)
  · by_cases ht : clockEnd ≤ t
    · simp [smoothClock_right t ht]
    · simpa [smoothClock_right clockEnd le_rfl] using
        smoothClock_monotone (le_of_not_ge ht)

end MO465870

namespace MO465870
open OMA.S_mo_465870
open scoped Matrix.Norms.Elementwise

private noncomputable def frequency : ℝ := 5 * Real.pi / 4

private noncomputable def amplitude : ℝ := 3 * Real.pi / 4

noncomputable def baseA (s : ℝ) : ℝ := amplitude * Real.cos (2 * frequency * s)

noncomputable def baseB (s : ℝ) : ℝ := amplitude * Real.sin (2 * frequency * s)

theorem continuous_baseA : Continuous baseA := by unfold baseA; fun_prop

theorem continuous_baseB : Continuous baseB := by unfold baseB; fun_prop

noncomputable def baseGA (s : ℝ) : ℝ := (3 / 5) * Real.sin (2 * frequency * s)

noncomputable def baseGB (s : ℝ) : ℝ := (3 / 5) * (1 - Real.cos (2 * frequency * s))

private theorem cos_mul_deriv (c s : ℝ) :
    HasDerivAt (fun t => Real.cos (c * t)) (-Real.sin (c * s) * c) s := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_cos (c * s)).comp s ((hasDerivAt_id s).const_mul c)

private theorem sin_mul_deriv (c s : ℝ) :
    HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * s) * c) s := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_sin (c * s)).comp s ((hasDerivAt_id s).const_mul c)

theorem baseGA_deriv (s : ℝ) : HasDerivAt baseGA (2 * baseA s) s := by
  have h : 2 * baseA s = (3 / 5 : ℝ) * (Real.cos (2 * frequency * s) * (2 * frequency)) := by
    unfold baseA frequency amplitude
    ring
  rw [h]
  exact (sin_mul_deriv (2 * frequency) s).const_mul (3 / 5)

theorem baseGB_deriv (s : ℝ) : HasDerivAt baseGB (2 * baseB s) s := by
  have h : 2 * baseB s = (3 / 5 : ℝ) * (0 - (-Real.sin (2 * frequency * s) * (2 * frequency))) := by
    unfold baseB frequency amplitude
    ring
  rw [h]
  exact ((hasDerivAt_const s (1 : ℝ)).sub (cos_mul_deriv (2 * frequency) s)).const_mul (3 / 5)

@[simp] theorem baseGA_zero : baseGA 0 = 0 := by simp [baseGA]

@[simp] theorem baseGB_zero : baseGB 0 = 0 := by simp [baseGB]

theorem baseGA_one : baseGA 1 = 3 / 5 := by
  have h : 2 * frequency * 1 = Real.pi / 2 + 2 * Real.pi := by unfold frequency; ring
  simp [baseGA, h, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]

private noncomputable def rotation (s : ℝ) : Mat :=
  !![Real.cos (frequency * s), -Real.sin (frequency * s);
    Real.sin (frequency * s), Real.cos (frequency * s)]

private noncomputable def oscillation (s : ℝ) : Mat :=
  !![Real.cos (Real.pi * s) + (3 / 4) * Real.sin (Real.pi * s),
    (5 / 4) * Real.sin (Real.pi * s);
    -(5 / 4) * Real.sin (Real.pi * s),
    Real.cos (Real.pi * s) - (3 / 4) * Real.sin (Real.pi * s)]

private noncomputable def rotationGen : Mat := !![0, -frequency; frequency, 0]

private noncomputable def oscillationGen : Mat := !![amplitude, frequency; -frequency, -amplitude]

private noncomputable def diagonalGen : Mat := !![amplitude, 0; 0, -amplitude]

noncomputable def baseX (s : ℝ) : Mat := rotation s * oscillation s

noncomputable def baseGram (s : ℝ) : Mat := baseX s * (baseX s).transpose

private theorem rotation_deriv (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => rotation u i j) ((rotation s * rotationGen) i j) s := by
  have hc := cos_mul_deriv frequency s
  have hs := sin_mul_deriv frequency s
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotationGen, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hc.congr_deriv (by ring)
  · exact hs.neg.congr_deriv (by ring)
  · exact hs.congr_deriv (by ring)
  · exact hc.congr_deriv (by ring)

private theorem oscillation_deriv (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => oscillation u i j) ((oscillationGen * oscillation s) i j) s := by
  have hc := cos_mul_deriv Real.pi s
  have hs := sin_mul_deriv Real.pi s
  fin_cases i <;> fin_cases j <;>
    simp [oscillation, oscillationGen, Matrix.mul_apply, Fin.sum_univ_two,
      frequency, amplitude]
  · exact (hc.add (hs.const_mul (3 / 4))).congr_deriv (by ring)
  · exact (hs.const_mul (5 / 4)).congr_deriv (by ring)
  · exact (hs.const_mul (5 / 4)).neg.congr_deriv (by ring)
  · exact (hc.sub (hs.const_mul (3 / 4))).congr_deriv (by ring)

private theorem rotation_action (s : ℝ) :
    coefficient baseA baseB s * rotation s = rotation s * diagonalGen := by
  have hd : 2 * frequency * s = frequency * s + frequency * s := by ring
  have hcos : Real.cos (2 * frequency * s) =
      Real.cos (frequency * s) ^ 2 - Real.sin (frequency * s) ^ 2 := by
    rw [hd, Real.cos_add]
    ring
  have hsin : Real.sin (2 * frequency * s) =
      2 * Real.sin (frequency * s) * Real.cos (frequency * s) := by
    rw [hd, Real.sin_add]
    ring
  have hc := congrArg (fun q : ℝ => amplitude * Real.cos (frequency * s) * q)
    (Real.sin_sq_add_cos_sq (frequency * s))
  have hs := congrArg (fun q : ℝ => amplitude * Real.sin (frequency * s) * q)
    (Real.sin_sq_add_cos_sq (frequency * s))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient, baseA, baseB, hcos, hsin, rotation, diagonalGen,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hc | linear_combination hs | linear_combination -hc

private theorem generator_sum : rotationGen + oscillationGen = diagonalGen := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationGen, oscillationGen, diagonalGen]

theorem baseX_deriv (s : ℝ) (i j : Fin 2) :
    HasDerivAt (fun u => baseX u i j) ((coefficient baseA baseB s * baseX s) i j) s := by
  have hd := ((rotation_deriv s i 0).mul (oscillation_deriv s 0 j)).add
    ((rotation_deriv s i 1).mul (oscillation_deriv s 1 j))
  have hmat : rotation s * rotationGen * oscillation s +
      rotation s * (oscillationGen * oscillation s) =
        coefficient baseA baseB s * baseX s := by
    unfold baseX
    rw [← Matrix.mul_assoc (rotation s) oscillationGen (oscillation s),
      ← Matrix.add_mul, ← Matrix.mul_add, generator_sum, ← rotation_action,
      Matrix.mul_assoc]
  have hf : (fun u => baseX u i j) =
      (fun u => rotation u i 0 * oscillation u 0 j + rotation u i 1 * oscillation u 1 j) := by
    funext u
    simp [baseX, Matrix.mul_apply, Fin.sum_univ_two]
  have hd' : (coefficient baseA baseB s * baseX s) i j =
      (rotation s * rotationGen) i 0 * oscillation s 0 j +
        rotation s i 0 * (oscillationGen * oscillation s) 0 j +
      ((rotation s * rotationGen) i 1 * oscillation s 1 j +
        rotation s i 1 * (oscillationGen * oscillation s) 1 j) := by
    rw [← hmat]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hf, hd']
  exact hd

theorem baseX_continuous : Continuous baseX := by
  exact continuous_pi fun i => continuous_pi fun j =>
    continuous_iff_continuousAt.mpr fun s => (baseX_deriv s i j).continuousAt

@[simp] theorem baseX_zero : baseX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [baseX, rotation, oscillation, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem baseGram_zero : baseGram 0 = 1 := by simp [baseGram]

private theorem rotation_orthogonal (s : ℝ) : rotation s * (rotation s).transpose = 1 := by
  have h := Real.sin_sq_add_cos_sq (frequency * s)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

@[simp] theorem baseGram_one : baseGram 1 = 1 := by
  have h : oscillation 1 = -(1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oscillation]
  simp [baseGram, baseX, h, rotation_orthogonal]

private theorem rotation_abs (s : ℝ) (i j : Fin 2) : |rotation s i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.abs_cos_le_one, Real.abs_sin_le_one]

private theorem oscillation_abs (s : ℝ) (i j : Fin 2) : |oscillation s i j| ≤ 2 := by
  have hc := Real.abs_cos_le_one (Real.pi * s)
  have hs := Real.abs_sin_le_one (Real.pi * s)
  have ha := abs_add_le (Real.cos (Real.pi * s)) ((3 / 4 : ℝ) * Real.sin (Real.pi * s))
  have hd := abs_sub (Real.cos (Real.pi * s)) ((3 / 4 : ℝ) * Real.sin (Real.pi * s))
  fin_cases i <;> fin_cases j <;>
    simp [oscillation, abs_mul] at * <;> linarith

private theorem baseX_abs (s : ℝ) (i j : Fin 2) : |baseX s i j| ≤ 4 := by
  have hh (k : Fin 2) : |rotation s i k * oscillation s k j| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul (rotation_abs s i k) (oscillation_abs s k j) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  simp only [baseX, Matrix.mul_apply, Fin.sum_univ_two]
  linarith [abs_add_le (rotation s i 0 * oscillation s 0 j) (rotation s i 1 * oscillation s 1 j),
    hh 0, hh 1]

theorem abs_baseGram_sub_one_le (s : ℝ) (i j : Fin 2) :
    |baseGram s i j - (1 : Mat) i j| ≤ 33 := by
  have hh (k : Fin 2) : |baseX s i k * baseX s j k| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul (baseX_abs s i k) (baseX_abs s j k) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have hB : |baseGram s i j| ≤ 32 := by
    simp only [baseGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    linarith [abs_add_le (baseX s i 0 * baseX s j 0) (baseX s i 1 * baseX s j 1), hh 0, hh 1]
  have hI : |(1 : Mat) i j| ≤ 1 := by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  linarith [abs_sub (baseGram s i j) ((1 : Mat) i j)]

end MO465870

namespace MO465870

open OMA.S_mo_465870
open MeasureTheory Set

noncomputable def clockA (t : ℝ) : ℝ := clockVelocity t * baseA (smoothClock t)

noncomputable def clockB (t : ℝ) : ℝ := clockVelocity t * baseB (smoothClock t)

noncomputable def clockX (t : ℝ) : Mat := baseX (smoothClock t)

theorem clockA_continuous : Continuous clockA :=
  clockVelocity_continuous.mul (continuous_baseA.comp smoothClock_continuous)

theorem clockB_continuous : Continuous clockB :=
  clockVelocity_continuous.mul (continuous_baseB.comp smoothClock_continuous)

theorem clockX_continuous : Continuous clockX :=
  baseX_continuous.comp smoothClock_continuous

private theorem clock_coefficient (t : ℝ) :
    coefficient clockA clockB t =
      clockVelocity t • coefficient baseA baseB (smoothClock t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coefficient, clockA, clockB, mul_neg]

private theorem clock_zero : smoothClock 0 = 0 :=
  smoothClock_left 0 (by norm_num [clockStart])

theorem clockedOrderedExponential : IsOrderedExponential clockA clockB clockX := by
  refine ⟨clockX_continuous.continuousOn, by simp [clockX, clock_zero], ?_⟩
  intro t _ i j
  rw [clock_coefficient, smul_mul_assoc]
  exact ((baseX_deriv (smoothClock t) i j).scomp t (smoothClock_deriv t)).hasDerivWithinAt

private theorem clockGA_deriv (t : ℝ) :
    HasDerivAt (fun u => baseGA (smoothClock u)) (2 * clockA t) t := by
  have h := (baseGA_deriv (smoothClock t)).scomp t (smoothClock_deriv t)
  have he : 2 * clockA t = clockVelocity t • (2 * baseA (smoothClock t)) := by
    simp only [clockA, smul_eq_mul]
    ring
  exact he ▸ h

private theorem clockGB_deriv (t : ℝ) :
    HasDerivAt (fun u => baseGB (smoothClock u)) (2 * clockB t) t := by
  have h := (baseGB_deriv (smoothClock t)).scomp t (smoothClock_deriv t)
  have he : 2 * clockB t = clockVelocity t • (2 * baseB (smoothClock t)) := by
    simp only [clockB, smul_eq_mul]
    ring
  exact he ▸ h

theorem primitive_clockA (t : ℝ) : primitive clockA t = baseGA (smoothClock t) := by
  rw [primitive, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => clockGA_deriv u)
    ((continuous_const.mul clockA_continuous).intervalIntegrable 0 t)
  simpa [clock_zero] using h

theorem primitive_clockB (t : ℝ) : primitive clockB t = baseGB (smoothClock t) := by
  rw [primitive, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => clockGB_deriv u)
    ((continuous_const.mul clockB_continuous).intervalIntegrable 0 t)
  simpa [clock_zero] using h

theorem clockGram_left (t : ℝ) (ht : t ≤ clockStart) :
    clockX t * (clockX t).transpose = 1 := by
  change baseGram (smoothClock t) = 1
  rw [smoothClock_left t ht]
  exact baseGram_zero

theorem clockGram_right (t : ℝ) (ht : clockEnd ≤ t) :
    clockX t * (clockX t).transpose = 1 := by
  change baseGram (smoothClock t) = 1
  rw [smoothClock_right t ht]
  exact baseGram_one

theorem clockGram_bound (t : ℝ) (i j : Fin 2) :
    |(clockX t * (clockX t).transpose) i j - (1 : Mat) i j| ≤ 33 :=
  abs_baseGram_sub_one_le (smoothClock t) i j

end MO465870

namespace OMA.S_mo_465870

open Set MeasureTheory intervalIntegral

/-- The mean-centered integral representation of variance on the unit interval. -/
private theorem unitVariance_eq_centered (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
    unitVariance u = ∫ t in (0 : ℝ)..1, (u t - (∫ x in (0 : ℝ)..1, u x)) ^ 2 := by
  let m : ℝ := ∫ x in (0 : ℝ)..1, u x
  have hsq : IntervalIntegrable (fun t => u t ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hmul : IntervalIntegrable (fun t => (2 * m) * u t) volume 0 1 :=
    (continuousOn_const.mul hu).intervalIntegrable_of_Icc zero_le_one
  change unitVariance u = ∫ t in (0 : ℝ)..1, (u t - m) ^ 2
  have hpoly : (fun t => (u t - m) ^ 2) = fun t => u t ^ 2 - (2 * m) * u t + m ^ 2 := by
    funext t
    ring
  rw [hpoly, integral_add (hsq.sub hmul) intervalIntegrable_const, integral_sub hsq hmul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  unfold unitVariance
  simp only [sub_zero, one_smul]
  change (∫ t in (0 : ℝ)..1, u t ^ 2) - m ^ 2 =
    (∫ t in (0 : ℝ)..1, u t ^ 2) - (2 * m) * m + m ^ 2
  ring

theorem unitVariance_nonneg (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
    0 ≤ unitVariance u := by
  rw [unitVariance_eq_centered u hu]
  exact integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem unitVariance_ge_of_plateaus (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1))
    (hleft : ∀ t ∈ Icc (0 : ℝ) (1 / 3), u t = 0)
    (hright : ∀ t ∈ Icc (2 / 3 : ℝ) 1, u t = 3 / 5) :
    3 / 50 ≤ unitVariance u := by
  let m : ℝ := ∫ x in (0 : ℝ)..1, u x
  let w : ℝ → ℝ := fun t => (u t - m) ^ 2
  have hw : ContinuousOn w (Icc 0 1) := (hu.sub continuousOn_const).pow 2
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable w volume a b :=
    (hw.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have h01 : IntervalIntegrable w volume 0 (1 / 3) := hi le_rfl (by norm_num) (by norm_num)
  have h12 : IntervalIntegrable w volume (1 / 3) (2 / 3) :=
    hi (by norm_num) (by norm_num) (by norm_num)
  have h23 : IntervalIntegrable w volume (2 / 3) 1 := hi (by norm_num) (by norm_num) le_rfl
  have hsplit : (∫ t in (0 : ℝ)..(1 / 3), w t) + (∫ t in (1 / 3 : ℝ)..(2 / 3), w t) +
      (∫ t in (2 / 3 : ℝ)..1, w t) = ∫ t in (0 : ℝ)..1, w t := by
    rw [integral_add_adjacent_intervals h01 h12, integral_add_adjacent_intervals (h01.trans h12) h23]
  have hleftInt : (∫ t in (0 : ℝ)..(1 / 3), w t) = (1 / 3 : ℝ) * m ^ 2 := by
    calc
      (∫ t in (0 : ℝ)..(1 / 3), w t) = ∫ _ in (0 : ℝ)..(1 / 3), m ^ 2 := by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)] at ht
        simp [w, hleft t ht]
      _ = (1 / 3 : ℝ) * m ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hrightInt : (∫ t in (2 / 3 : ℝ)..1, w t) = (1 / 3 : ℝ) * (3 / 5 - m) ^ 2 := by
    calc
      (∫ t in (2 / 3 : ℝ)..1, w t) = ∫ _ in (2 / 3 : ℝ)..1, ((3 / 5 : ℝ) - m) ^ 2 := by
        apply integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (2 / 3 : ℝ) ≤ 1)] at ht
        simp [w, hright t ht]
      _ = (1 / 3 : ℝ) * (3 / 5 - m) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1
        norm_num
  have hmid : 0 ≤ ∫ t in (1 / 3 : ℝ)..(2 / 3), w t :=
    integral_nonneg_of_forall (by norm_num) fun t => sq_nonneg _
  rw [unitVariance_eq_centered u hu]
  change 3 / 50 ≤ ∫ t in (0 : ℝ)..1, w t
  rw [← hsplit, hleftInt, hrightInt]
  nlinarith [sq_nonneg (m - (3 / 10 : ℝ))]

end OMA.S_mo_465870

namespace MO465870

open OMA.S_mo_465870 MeasureTheory Set
open scoped Matrix.Norms.Elementwise Interval

private def matrixEntry (i j : Fin 2) : Mat →L[ℝ] ℝ :=
  (LinearMap.mkContinuous
    { toFun := fun M : Mat ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1)
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_entry_le_entrywise_sup_norm M)

private theorem integral_entry {F : ℝ → Mat} {a b : ℝ}
    (hF : Continuous F) (i j : Fin 2) :
    (∫ t in a..b, F t) i j = ∫ t in a..b, F t i j :=
  ((matrixEntry i j).intervalIntegral_comp_comm (hF.intervalIntegrable a b)).symm

private theorem integral_on_small_interval {g : ℝ → ℝ} (hg : Continuous g)
    {l r C : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hleft : ∀ t, t ≤ l → g t = 0) (hright : ∀ t, r ≤ t → g t = 0)
    (hbound : ∀ t ∈ Icc l r, |g t| ≤ C) :
    |∫ t in (0 : ℝ)..1, g t| ≤ C * (r-l) := by
  have h1 : (∫ t in (0 : ℝ)..l, g t) = 0 := by
    calc
      (∫ t in (0 : ℝ)..l, g t) = ∫ _ in (0 : ℝ)..l, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hl]
        exact fun t ht ↦ hleft t ht.2
      _ = 0 := by simp
  have h2 : (∫ t in r..(1 : ℝ), g t) = 0 := by
    calc
      (∫ t in r..(1 : ℝ), g t) = ∫ _ in r..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hr]
        exact fun t ht ↦ hright t ht.1
      _ = 0 := by simp
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 l) (hg.intervalIntegrable l r)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 r) (hg.intervalIntegrable r 1)
  rw [h1, zero_add] at hs1
  rw [h2, add_zero, ← hs1] at hs2
  rw [← hs2]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := l) (b := r) (C := C)
      (fun t ht ↦ by
        rw [uIoc_of_le hlr] at ht
        simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2⟩))

theorem determinant_lt_of_short_transition (X : ℝ → Mat) (hX : Continuous X)
    (hL : ∀ t ≤ (1 / 3 : ℝ), X t * (X t).transpose = 1)
    (hR : ∀ t ≥ (1 / 3 + 1 / 10000 : ℝ), X t * (X t).transpose = 1)
    (hB : ∀ t : ℝ, ∀ i j : Fin 2,
      |(X t * (X t).transpose) i j - (1 : Mat) i j| ≤ 33) :
    determinantIntegral X < 1 + 3 / 50 := by
  let G : ℝ → Mat := fun t ↦ X t * (X t).transpose
  let Z : Mat := ∫ t in (0 : ℝ)..1, G t
  have hG : Continuous G := by
    dsimp [G]
    exact hX.mul (continuous_id.matrix_transpose.comp hX)
  have hentries (i j : Fin 2) : |Z i j - (1 : Mat) i j| ≤ (33 / 10000 : ℝ) := by
    have hEntry : Continuous (fun t ↦ G t i j) :=
      (matrixEntry i j).continuous.comp hG
    have hg : Continuous (fun t ↦ G t i j - (1 : Mat) i j) := hEntry.sub continuous_const
    have h := integral_on_small_interval hg
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (show (1 / 3 : ℝ) ≤ 1 / 3 + 1 / 10000 by norm_num)
      (show (1 / 3 + 1 / 10000 : ℝ) ≤ 1 by norm_num)
      (fun t ht ↦ by
        have hGt : G t = 1 := hL t ht
        rw [hGt, sub_self])
      (fun t ht ↦ by
        have hGt : G t = 1 := hR t ht
        rw [hGt, sub_self])
      (fun t _ ↦ hB t i j)
    rw [intervalIntegral.integral_sub (hEntry.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), ← integral_entry hG] at h
    have hlen : (33 : ℝ) * (1 / 3 + 1 / 10000 - 1 / 3) = 33 / 10000 := by ring
    simpa only [Z, intervalIntegral.integral_const, sub_zero, one_smul, hlen] using h
  let d : ℝ := 33 / 10000
  have hd : 0 ≤ d := by norm_num [d]
  have hdiag (i : Fin 2) : |Z i i| ≤ 1 + d := by
    calc
      |Z i i| = |(Z i i - (1 : Mat) i i) + (1 : Mat) i i| := by ring_nf
      _ ≤ |Z i i - (1 : Mat) i i| + |(1 : Mat) i i| := abs_add_le _ _
      _ ≤ _ := by simpa [d, add_comm] using add_le_add_right (hentries i i) 1
  have h01 : |Z 0 1| ≤ d := by simpa [d, Matrix.one_apply] using hentries 0 1
  have h10 : |Z 1 0| ≤ d := by simpa [d, Matrix.one_apply] using hentries 1 0
  have hp : Z 0 0 * Z 1 1 ≤ (1 + d) * (1 + d) := by
    calc
      Z 0 0 * Z 1 1 ≤ |Z 0 0 * Z 1 1| := le_abs_self _
      _ = |Z 0 0| * |Z 1 1| := abs_mul _ _
      _ ≤ (1 + d) * (1 + d) := mul_le_mul (hdiag 0) (hdiag 1) (abs_nonneg _) (by positivity)
  have hn : -(Z 0 1 * Z 1 0) ≤ d * d := by
    calc
      _ ≤ |Z 0 1 * Z 1 0| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul h01 h10 (abs_nonneg _) hd
  change Z.det < _
  rw [Matrix.det_fin_two]
  norm_num [d] at hp hn
  linarith

end MO465870

namespace MO465870

open OMA.S_mo_465870 Set

theorem counterexample :
    determinantIntegral clockX < 1 + secondCoefficient clockA clockB := by
  have hGA : Continuous (primitive clockA) := by
    have h : Continuous baseGA := continuous_iff_continuousAt.mpr fun t ↦
      (baseGA_deriv t).continuousAt
    rw [show primitive clockA = baseGA ∘ smoothClock from funext primitive_clockA]
    exact h.comp smoothClock_continuous
  have hGB : Continuous (primitive clockB) := by
    have h : Continuous baseGB := continuous_iff_continuousAt.mpr fun t ↦
      (baseGB_deriv t).continuousAt
    rw [show primitive clockB = baseGB ∘ smoothClock from funext primitive_clockB]
    exact h.comp smoothClock_continuous
  have hleft : ∀ t ∈ Icc (0 : ℝ) (1 / 3), primitive clockA t = 0 := by
    intro t ht
    rw [primitive_clockA, smoothClock_left t ht.2, baseGA_zero]
  have hright : ∀ t ∈ Icc (2 / 3 : ℝ) 1, primitive clockA t = 3 / 5 := by
    intro t ht
    have hEnd : clockEnd ≤ (2 / 3 : ℝ) := by norm_num [clockEnd, clockStart]
    rw [primitive_clockA, smoothClock_right t (hEnd.trans ht.1), baseGA_one]
  have hVA := unitVariance_ge_of_plateaus (primitive clockA) hGA.continuousOn hleft hright
  have hVB := unitVariance_nonneg (primitive clockB) hGB.continuousOn
  have hdet := determinant_lt_of_short_transition clockX clockX_continuous
    clockGram_left clockGram_right clockGram_bound
  exact hdet.trans_le (by unfold secondCoefficient; linarith)

end MO465870

open MO465870

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465870.main) := by
  intro h
  exact (not_le_of_gt counterexample)
    (h clockA clockB clockA_continuous.continuousOn clockB_continuous.continuousOn
      clockX clockedOrderedExponential)
