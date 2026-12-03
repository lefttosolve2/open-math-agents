import OMAStatements.S_mo_507587

/-!
# A counterexample to the square-symmetric Bernstein inequality

Imagine laying one rippled sheet over another, with the ripples on the two sheets running
at right angles. The weight below chooses how much of each sheet to show. Reflecting the
picture or turning it by a quarter turn leaves the picture unchanged. At a special point
the weight selects just the horizontal wave, precisely where that wave has its steepest slope.

Write Cₙ(t) = cos(2πnt). The weight w(x,y) = (2 + C₂(y) − C₂(x))/4 lies in [0,1].
The signal w C₇(x) + (1−w) C₇(y) therefore lies in [−1,1]. Each product has frequencies
of norm at most 2+7=9. Fourier inversion checks this against the actual Schwartz-test
definition in the statement. At (1/4,0) the horizontal derivative is 14π, strictly larger
than the proposed bound 9√2 π.
-/

open OMA.S_mo_507587 MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff

noncomputable section

namespace SquareWave

def tone (n : ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  Real.cos (2 * Real.pi * (n * x i))

def weight (x : Plane) : ℝ := (2 + tone 2 1 x - tone 2 0 x) / 4

def signal (x : Plane) : ℝ :=
  weight x * tone 7 0 x + (1 - weight x) * tone 7 1 x

-- Functions whose product with the Fourier transform of this test has zero integral.
private def vanishes (t : SchwartzMap Plane ℂ) (f : Plane → ℂ) : Prop :=
  Integrable (fun x => f x * (𝓕 t) x) ∧ (∫ x, f x * (𝓕 t) x) = 0

private lemma vanish_add {t : SchwartzMap Plane ℂ} {f g : Plane → ℂ}
    (hf : vanishes t f) (hg : vanishes t g) : vanishes t (fun x => f x + g x) := by
  unfold vanishes at *
  simp only [add_mul, integral_add hf.1 hg.1, hf.2, hg.2, add_zero, and_true]
  exact hf.1.add hg.1

private lemma vanish_scale {t : SchwartzMap Plane ℂ} {f : Plane → ℂ}
    (c : ℂ) (hf : vanishes t f) : vanishes t (fun x => c * f x) := by
  unfold vanishes at *
  simp only [mul_assoc, integral_const_mul, hf.2, mul_zero, and_true]
  exact hf.1.const_mul c

private def wave (v x : Plane) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪x, v⟫ : ℝ) : ℂ) * Complex.I)

private lemma vanish_wave {t : SchwartzMap Plane ℂ} {v : Plane} (hv : t v = 0) :
    vanishes t (wave v) := by
  constructor
  · have h := (Real.fourierIntegral_convergent_iff (μ := volume)
        (f := ((𝓕 t : SchwartzMap Plane ℂ) : Plane → ℂ)) (-v)).mpr (𝓕 t : SchwartzMap Plane ℂ).integrable
    simpa [wave, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul] using h
  · change (∫ x : Plane, Complex.exp _ * (𝓕 t) x) = 0
    have h := congrArg (fun q : SchwartzMap Plane ℂ => q v) (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) t)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    simpa [smul_eq_mul, hv] using h

private def cosine (v x : Plane) : ℂ := (Real.cos (2 * Real.pi * ⟪x, v⟫) : ℝ)

private lemma vanish_cosine {t : SchwartzMap Plane ℂ} {R : ℝ}
    (hd : Disjoint (tsupport (t : Plane → ℂ)) (Metric.closedBall 0 R))
    (v : Plane) (hv : ‖v‖ ≤ R) : vanishes t (cosine v) := by
  have zero_at (w : Plane) (hw : ‖w‖ ≤ R) : t w = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact Set.disjoint_left.mp hd hmem (by simpa using hw)
  have h := vanish_scale (1/2 : ℂ) (vanish_add (vanish_wave (zero_at v hv))
    (vanish_wave (zero_at (-v) (by simpa using hv))))
  convert h using 1
  funext x
  simp [cosine, wave, Complex.ofReal_cos, Complex.cos]
  ring_nf

private lemma vanish_pair {t : SchwartzMap Plane ℂ} {R : ℝ}
    (hd : Disjoint (tsupport (t : Plane → ℂ)) (Metric.closedBall 0 R))
    (v w : Plane) (hvw : ‖v‖ + ‖w‖ ≤ R) :
    vanishes t (fun x => cosine v x * cosine w x) := by
  have h := vanish_scale (1/2 : ℂ)
    (vanish_add (vanish_cosine hd (v+w) ((norm_add_le _ _).trans hvw))
      (vanish_cosine hd (v-w) ((norm_sub_le _ _).trans hvw)))
  convert h using 1
  funext x
  simp only [cosine, inner_add_right, inner_sub_right, mul_add, mul_sub, Real.cos_add,
    Real.cos_sub, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private lemma tone_as_cosine (n : ℝ) (i : Fin 2) (x : Plane) :
    (tone n i x : ℂ) = cosine (EuclideanSpace.single i n) x := by
  simp [tone, cosine, EuclideanSpace.inner_single_right]

theorem signal_band : frequencyBall signal 9 := by
  intro t _ hd
  have atom (i : Fin 2) : vanishes t (fun x => (tone 7 i x : ℂ)) := by
    simpa only [tone_as_cosine] using
      vanish_cosine hd (EuclideanSpace.single i 7) (by simp [EuclideanSpace.single]; norm_num)
  have pair (i j : Fin 2) :
      vanishes t (fun x => (tone 2 i x : ℂ) * (tone 7 j x : ℂ)) := by
    simpa only [tone_as_cosine] using vanish_pair hd
      (EuclideanSpace.single i 2) (EuclideanSpace.single j 7)
      (by simp [EuclideanSpace.single]; norm_num)
  have h := vanish_add (vanish_scale (1/2 : ℂ) (vanish_add (atom 0) (atom 1)))
    (vanish_scale (1/4 : ℂ) (vanish_add (vanish_add (pair 1 0) (pair 0 1))
      (vanish_scale (-1) (vanish_add (pair 1 1) (pair 0 0)))))
  have hh : vanishes t (fun x => (signal x : ℂ)) := by
    convert h using 1
    funext x
    simp only [signal, weight, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  exact hh.2

theorem signal_smooth : ContDiff ℝ ∞ signal := by
  have coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).contDiff
  unfold signal weight tone
  fun_prop (disch := assumption)

theorem signal_symmetry : squareSymmetric signal := by
  constructor
  · intro x y
    simp [signal, weight, tone, mul_neg]
  · intro x y
    simp [signal, weight, tone]
    ring

theorem signal_bound (x : Plane) : |signal x| ≤ 1 := by
  have ht (n : ℝ) (i : Fin 2) : |tone n i x| ≤ 1 := abs_le.mpr
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have h0 := abs_le.mp (ht 2 0)
  have h1 := abs_le.mp (ht 2 1)
  have hw0 : 0 ≤ weight x := by unfold weight; linarith
  have hw1 : 0 ≤ 1 - weight x := by unfold weight; linarith
  calc
    |signal x| ≤ |weight x * tone 7 0 x| + |(1-weight x) * tone 7 1 x| := abs_add_le _ _
    _ = weight x * |tone 7 0 x| + (1-weight x) * |tone 7 1 x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hw1]
    _ ≤ weight x * 1 + (1-weight x) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (ht 7 0) hw0)
        (mul_le_mul_of_nonneg_left (ht 7 1) hw1)
    _ = 1 := by ring

private def axisVector : Plane := EuclideanSpace.single 0 1
private def cutWeight (s : ℝ) : ℝ := (3-Real.cos (2*Real.pi*(2*s)))/4

private lemma signal_slice (s : ℝ) : signal (s • axisVector) =
    cutWeight s * Real.cos (2 * Real.pi * (7*s)) + (1-cutWeight s) := by
  simp [signal, weight, tone, axisVector, cutWeight]
  ring

theorem signal_slope :
    (fderiv ℝ signal ((1/4 : ℝ) • axisVector)) axisVector = 14 * Real.pi := by
  let t : ℝ := 1/4
  have hcos (n : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (2*Real.pi*(n*s)))
      (-Real.sin (2*Real.pi*(n*t)) * (2*Real.pi*n)) t := by
    simpa using (((hasDerivAt_id t).const_mul n).const_mul (2*Real.pi)).cos
  have hlow : HasDerivAt cutWeight 0 t := by
    have h := ((hasDerivAt_const t (3 : ℝ)).sub (hcos 2)).div_const 4
    rw [show 2 * Real.pi * (2*t) = Real.pi by dsimp [t]; ring, Real.sin_pi] at h
    unfold cutWeight
    simpa [Pi.sub_apply] using! h
  have hs : Real.sin (2*Real.pi*(7*t)) = -1 := by
    rw [show 2*Real.pi*(7*t) = -(Real.pi/2) + 2*Real.pi + 2*Real.pi by dsimp [t]; ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hw : cutWeight t = 1 := by
    unfold cutWeight
    rw [show 2 * Real.pi * (2*t) = Real.pi by dsimp [t]; ring, Real.cos_pi]
    norm_num
  have hslice : HasDerivAt (fun s : ℝ => signal (s • axisVector)) (14*Real.pi) t := by
    simp_rw [signal_slice]
    have h := (hlow.mul (hcos 7)).add ((hasDerivAt_const t (1 : ℝ)).sub hlow)
    simpa [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hs, hw, show 2 * Real.pi * 7 = 14 * Real.pi by ring] using! h
  have hax : HasDerivAt (fun s : ℝ => s • axisVector) axisVector t := by
    simpa using (hasDerivAt_id t).smul_const axisVector
  have hd : DifferentiableAt ℝ signal (t • axisVector) :=
    (signal_smooth.differentiable (by norm_num)).differentiableAt
  have hl : HasFDerivAt signal (fderiv ℝ signal (t • axisVector)) (t • axisVector) := hd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => signal (s • axisVector)) ((fderiv ℝ signal (t • axisVector)) axisVector) t := by
    simpa only [Function.comp_apply, Function.comp_def] using!
      (HasFDerivAt.comp_hasDerivAt (l := signal) (l' := fderiv ℝ signal (t • axisVector))
        (f := fun s : ℝ => s • axisVector) t hl hax)
  exact hcomp.unique hslice

end SquareWave

open SquareWave

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507587.main) := by
  intro h
  have bound := h 9 1 signal (by norm_num) (by norm_num) signal_smooth
    signal_symmetry signal_band signal_bound ((1/4 : ℝ) • axisVector) 0
  change |(fderiv ℝ signal _) axisVector| ≤ _ at bound
  rw [signal_slope, abs_of_pos (by positivity : 0 < 14 * Real.pi)] at bound
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have gap : 9 * Real.sqrt 2 < 14 := by linarith
  nlinarith [mul_lt_mul_of_pos_right gap Real.pi_pos]
