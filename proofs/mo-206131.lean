import OMAStatements.S_mo_206131
import Mathlib

-- Problem: A variation on the local Günther inequality
-- Upstream: formal-conjectures statements/mo-206131.lean:0 (declaration OMA.S_mo_206131.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Disproof. The pointwise (second) half of the conclusion fails for k = 3.
-- Metric: g = exp(c^2 (x1^2 + x2^2 + x3^2)) * identity on the tube where that factor is < c^2,
-- with c = 100003/100000. Its sectional curvature is at most -1 there, the radial curvature on
-- the axis is -c^2, the normal Jacobi matrix is (sinh(c (t - r)) / c) * identity, and at r = 0,
-- t = 5 the differential expression of the candle function is smaller than the hyperbolic one.

open OMA.S_mo_206131

noncomputable def gE (c : ℝ) (x : Point 3) : ℝ :=
  Real.exp (c ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

noncomputable def gM (c : ℝ) : MetricField 3 :=
  fun x => gE c x • (1 : Matrix (Index 3) (Index 3) ℝ)

def yh (x : Point 3) (i : Index 3) : ℝ := if i = 0 then 0 else x i

def dl (a b : Index 3) : ℝ := if a = b then 1 else 0

def pj (m i : Index 3) : ℝ := if m = i ∧ i ≠ 0 then 1 else 0

noncomputable def pjL (i : Index 3) : Point 3 →L[ℝ] ℝ :=
  if i = 0 then 0 else ContinuousLinearMap.proj i

def ysq (x : Point 3) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

noncomputable def Rcf (c : ℝ) (x : Point 3) (l h i j : Index 3) : ℝ :=
  c ^ 2 * (dl l j * pj i h - dl j h * pj i l - dl l i * pj j h + dl i h * pj j l) +
  c ^ 4 * (dl l i * (yh x j * yh x h - dl j h * ysq x) - dl l j * (yh x i * yh x h - dl i h * ysq x)
    + yh x l * (dl j h * yh x i - dl i h * yh x j))

noncomputable def gU (c : ℝ) : Set (Point 3) := {x | gE c x < c ^ 2}

noncomputable def gJ (c : ℝ) : JacobiField 3 :=
  fun r t => (Real.sinh (c * (t - r)) / c) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma gE_pos (c : ℝ) (x : Point 3) : 0 < gE c x := Real.exp_pos _

lemma gE_hasFDerivAt (c : ℝ) (x : Point 3) :
    HasFDerivAt (gE c)
      ((gE c x * (c ^ 2)) • ((2 * x 1) • (ContinuousLinearMap.proj 1 : Point 3 →L[ℝ] ℝ)
        + (2 * x 2) • (ContinuousLinearMap.proj 2 : Point 3 →L[ℝ] ℝ)
        + (2 * x 3) • (ContinuousLinearMap.proj 3 : Point 3 →L[ℝ] ℝ))) x := by
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Index 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Index 3) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Index 3) x
  have := ((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).const_mul (c ^ 2)).exp
  unfold gE
  refine this.congr_fderiv ?_
  ext v
  simp
  ring

lemma cd_gE (c : ℝ) (x : Point 3) (m : Index 3) :
    coordinateDeriv m (gE c) x = 2 * c ^ 2 * yh x m * gE c x := by
  unfold coordinateDeriv
  rw [(gE_hasFDerivAt c x).fderiv]
  fin_cases m <;> simp [yh] <;> ring

lemma cd_gM (c : ℝ) (x : Point 3) (m i j : Index 3) :
    coordinateDeriv m (fun y => gM c y i j) x = dl i j * (2 * c ^ 2 * yh x m * gE c x) := by
  by_cases hij : i = j
  · subst hij
    have : (fun y => gM c y i i) = gE c := by
      funext y; simp [gM]
    rw [this, cd_gE]; simp [dl]
  · have : (fun y => gM c y i j) = fun _ => (0 : ℝ) := by
      funext y; simp [gM, hij]
    rw [this]; simp [dl, hij, coordinateDeriv]

lemma gM_inv (c : ℝ) (x : Point 3) :
    (gM c x)⁻¹ = (gE c x)⁻¹ • (1 : Matrix (Index 3) (Index 3) ℝ) := by
  apply Matrix.inv_eq_right_inv
  have := (gE_pos c x).ne'
  simp [gM, this]

lemma christoffel_gM (c : ℝ) (l i j : Index 3) :
    christoffel (gM c) l i j =
      fun x => c ^ 2 * (dl l j * yh x i + dl l i * yh x j - dl i j * yh x l) := by
  funext x
  have hE := (gE_pos c x).ne'
  unfold christoffel
  simp only [cd_gM, gM_inv]
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, dl, yh, Matrix.one_apply] <;> field_simp

lemma pjL_single (m i : Index 3) : pjL i (Pi.single m (1 : ℝ)) = pj m i := by
  unfold pjL pj
  by_cases hi : i = 0
  · simp [hi]
  · by_cases hm : m = i
    · subst hm; simp [hi]
    · have hm' : i ≠ m := fun h => hm h.symm
      simp [hi, hm, hm']

lemma yh_hasFDerivAt (x : Point 3) (i : Index 3) :
    HasFDerivAt (fun y : Point 3 => yh y i) (pjL i) x := by
  unfold yh pjL
  by_cases hi : i = 0
  · simp [hi, hasFDerivAt_const]
  · simp only [hi, if_false]
    exact hasFDerivAt_apply i x

lemma cd_christoffel (c : ℝ) (x : Point 3) (m l i j : Index 3) :
    coordinateDeriv m (christoffel (gM c) l i j) x =
      c ^ 2 * (dl l j * pj m i + dl l i * pj m j - dl i j * pj m l) := by
  rw [christoffel_gM]
  unfold coordinateDeriv
  have H := ((((yh_hasFDerivAt x i).const_mul (dl l j)).add
    ((yh_hasFDerivAt x j).const_mul (dl l i))).sub
    ((yh_hasFDerivAt x l).const_mul (dl i j))).const_mul (c ^ 2)
  have H' : HasFDerivAt (fun y : Point 3 =>
      c ^ 2 * (dl l j * yh y i + dl l i * yh y j - dl i j * yh y l))
      (c ^ 2 • (dl l j • pjL i + dl l i • pjL j - dl i j • pjL l)) x := H
  rw [H'.fderiv]
  simp [pjL_single]

set_option maxHeartbeats 4000000 in
lemma curvature_gM (c : ℝ) (x : Point 3) (l h i j : Index 3) :
    curvature (gM c) l h i j x = Rcf c x l h i j := by
  unfold curvature
  rw [cd_christoffel, cd_christoffel]
  simp only [christoffel_gM]
  fin_cases l <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, dl, yh, pj, Rcf, ysq] <;> ring

lemma inner_gM (c : ℝ) (x a b : Point 3) :
    OMA.S_mo_206131.inner (gM c) x a b = gE c x * ∑ i, a i * b i := by
  unfold OMA.S_mo_206131.inner
  simp [gM, Matrix.one_apply, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 4000000 in
lemma sec_poly (c : ℝ) (x u v : Point 3) :
    ∑ l, curvatureVector (gM c) x u v v l * u l =
      -(c ^ 2 * ((∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2))
      - c ^ 2 * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2)
      - c ^ 4 * ((u 0 * v 1 * x 2 - u 0 * v 2 * x 1 - u 1 * v 0 * x 2 + u 2 * v 0 * x 1) ^ 2
        + (u 0 * v 1 * x 3 - u 0 * v 3 * x 1 - u 1 * v 0 * x 3 + u 3 * v 0 * x 1) ^ 2
        + (u 0 * v 2 * x 3 - u 0 * v 3 * x 2 - u 2 * v 0 * x 3 + u 3 * v 0 * x 2) ^ 2
        + (u 1 * v 2 * x 3 - u 1 * v 3 * x 2 - u 2 * v 1 * x 3 + u 2 * v 3 * x 1
            + u 3 * v 1 * x 2 - u 3 * v 2 * x 1) ^ 2) := by
  simp only [curvatureVector, curvature_gM]
  simp [Fin.sum_univ_succ, dl, yh, pj, Rcf, ysq]
  ring

lemma cs_poly (u v : Point 3) :
    0 ≤ (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 := by
  have : (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 0 * v 3 - u 3 * v 0) ^ 2
      + (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [this]
  positivity

lemma sec_gM (c : ℝ) (x u v : Point 3) (hx : gE c x < c ^ 2) :
    OMA.S_mo_206131.inner (gM c) x (curvatureVector (gM c) x u v v) u ≤
      - (OMA.S_mo_206131.inner (gM c) x u u * OMA.S_mo_206131.inner (gM c) x v v
        - OMA.S_mo_206131.inner (gM c) x u v ^ 2) := by
  simp only [inner_gM]
  rw [sec_poly]
  have hE := gE_pos c x
  have hQ := cs_poly u v
  set Q := (∑ i, u i * u i) * (∑ i, v i * v i) - (∑ i, u i * v i) ^ 2 with hQdef
  have h1 : 0 ≤ c ^ 2 * ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2
      + (u 2 * v 3 - u 3 * v 2) ^ 2) := by positivity
  have h2 : 0 ≤ c ^ 4 * ((u 0 * v 1 * x 2 - u 0 * v 2 * x 1 - u 1 * v 0 * x 2 + u 2 * v 0 * x 1) ^ 2
        + (u 0 * v 1 * x 3 - u 0 * v 3 * x 1 - u 1 * v 0 * x 3 + u 3 * v 0 * x 1) ^ 2
        + (u 0 * v 2 * x 3 - u 0 * v 3 * x 2 - u 2 * v 0 * x 3 + u 3 * v 0 * x 2) ^ 2
        + (u 1 * v 2 * x 3 - u 1 * v 3 * x 2 - u 2 * v 1 * x 3 + u 2 * v 3 * x 1
            + u 3 * v 1 * x 2 - u 3 * v 2 * x 1) ^ 2) := by positivity
  have h3 : 0 ≤ gE c x * Q * (c ^ 2 - gE c x) :=
    mul_nonneg (mul_nonneg hE.le hQ) (by linarith)
  nlinarith [mul_nonneg hE.le h1, mul_nonneg hE.le h2]

lemma yh_axis (t : ℝ) (i : Index 3) : yh (axis (k := 3) t) i = 0 := by
  unfold yh axis
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

lemma gE_axis (c t : ℝ) : gE c (axis (k := 3) t) = 1 := by
  simp [gE, axis]

lemma gE_contDiff (c : ℝ) : ContDiff ℝ ⊤ (gE c) := by
  unfold gE
  fun_prop

lemma fermi_gM (c : ℝ) (hc : 1 < c) (I : Set ℝ) : FermiMetric (gM c) (gU c) I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt (gE_contDiff c).continuous continuous_const
  · intro i j
    apply ContDiff.contDiffOn
    have : (fun x => gM c x i j) = fun x => gE c x * (1 : Matrix (Index 3) (Index 3) ℝ) i j := by
      funext x; simp [gM]
    rw [this]
    exact (gE_contDiff c).mul contDiff_const
  · intro x _
    refine ⟨fun i j => ?_, fun u hu => ?_⟩
    · simp [gM, Matrix.one_apply, eq_comm]
    · rw [inner_gM]
      apply mul_pos (gE_pos c x)
      obtain ⟨i, hi0⟩ := Function.ne_iff.mp hu
      have hi : u i ≠ 0 := by simpa using hi0
      have h1 : 0 < u i * u i := mul_self_pos.mpr hi
      have h2 : u i * u i ≤ ∑ j, u j * u j :=
        Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j))
          (Finset.mem_univ i)
      linarith
  · intro t _
    refine ⟨?_, ?_, ?_⟩
    · show gE c (axis t) < c ^ 2
      rw [gE_axis]; nlinarith
    · simp [gM, gE_axis]
    · intro i j l
      rw [cd_gM, yh_axis]; ring
  · intro x hx u v
    exact sec_gM c x u v hx

lemma radial_gM (c t : ℝ) :
    radialCurvature (gM c) t = (-(c ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  unfold radialCurvature
  rw [curvature_gM]
  have hy : ysq (axis (k := 3) t) = 0 := by simp [ysq, axis]
  fin_cases i <;> fin_cases j <;> simp [Rcf, dl, pj, yh_axis, hy]

lemma hd_sinh (c r t A : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun u => Real.sinh (c * (u - r)) / c * A) (Real.cosh (c * (t - r)) * A) t := by
  have h := ((((hasDerivAt_id' t).sub_const r).const_mul c).sinh.div_const c).mul_const A
  refine h.congr_deriv ?_
  field_simp

lemma hd_cosh (c r t A : ℝ) :
    HasDerivAt (fun u => Real.cosh (c * (u - r)) * A) (c * Real.sinh (c * (t - r)) * A) t := by
  have h := ((((hasDerivAt_id' t).sub_const r).const_mul c).cosh).mul_const A
  refine h.congr_deriv ?_
  ring

lemma jac_gJ (c : ℝ) (hc : c ≠ 0) (I : Set ℝ) : IsNormalJacobi (gM c) I (gJ c) := by
  have hf : ∀ (r : ℝ) (i j : Fin 3), (fun u => gJ c r u i j) =
      fun u => Real.sinh (c * (u - r)) / c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro r i j; funext u; simp [gJ]
  refine ⟨fun i j => ?_, fun r _ => ⟨?_, fun i j => ?_, fun t _ i j => ?_⟩⟩
  · apply ContDiff.contDiffOn
    have : (fun p : ℝ × ℝ => gJ c p.1 p.2 i j) =
        fun p => Real.sinh (c * (p.2 - p.1)) / c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      funext p; simp [gJ]
    rw [this]
    fun_prop
  · simp [gJ]
  · rw [hf, (hd_sinh c r r _ hc).deriv]
    simp
  · have hd1 : (fun s => deriv (fun u => gJ c r u i j) s) =
        fun s => Real.cosh (c * (s - r)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      funext s; rw [hf]; exact (hd_sinh c r s _ hc).deriv
    rw [hd1, (hd_cosh c r t _).deriv, radial_gM]
    simp [gJ]
    field_simp
    ring

lemma candle_gJ (c : ℝ) :
    candle (gJ c) = fun r t => (Real.sinh (c * (t - r)) / c) ^ 3 := by
  funext r t
  simp [candle, gJ]

lemma hyperbolic_eq :
    hyperbolic 3 = fun r t => (Real.sinh (1 * (t - r)) / 1) ^ 3 := by
  funext r t
  simp [hyperbolic]

lemma dexp_sinh (c : ℝ) (hc : c ≠ 0) (r t : ℝ) :
    differentialExpression 3 (fun r t => (Real.sinh (c * (t - r)) / c) ^ 3) r t =
      3 * (Real.sinh (c * (t - r)) / c) *
        (2 * Real.cosh (c * (t - r)) ^ 2 + c ^ 2 * (Real.sinh (c * (t - r)) / c) ^ 2
          - 6 * (Real.sinh (c * (t - r)) / c) * Real.cosh (c * (t - r))
          + 3 * (Real.sinh (c * (t - r)) / c) ^ 2) := by
  have e1 : ∀ p s : ℝ, deriv (fun u => (Real.sinh (c * (u - p)) / c) ^ 3) s =
      3 * (Real.sinh (c * (s - p)) / c) ^ 2 * Real.cosh (c * (s - p)) := by
    intro p s
    have h := ((((hasDerivAt_id' s).sub_const p).const_mul c).sinh.div_const c).pow 3
    have h2 : HasDerivAt (fun u => (Real.sinh (c * (u - p)) / c) ^ 3)
        (3 * (Real.sinh (c * (s - p)) / c) ^ 2 * Real.cosh (c * (s - p))) s := by
      refine h.congr_deriv ?_
      push_cast
      field_simp
    exact h2.deriv
  have hs : ∀ p : ℝ, HasDerivAt (fun p => Real.sinh (c * (t - p)) / c)
      (-Real.cosh (c * (t - p))) p := by
    intro p
    have h := (((hasDerivAt_id' p).const_sub t).const_mul c).sinh.div_const c
    refine h.congr_deriv ?_
    field_simp
  have hcs : ∀ p : ℝ, HasDerivAt (fun p => Real.cosh (c * (t - p)))
      (-(c * Real.sinh (c * (t - p)))) p := by
    intro p
    have h := (((hasDerivAt_id' p).const_sub t).const_mul c).cosh
    refine h.congr_deriv ?_
    ring
  have e2 : deriv (fun p => 3 * (Real.sinh (c * (t - p)) / c) ^ 2 * Real.cosh (c * (t - p))) r =
      -(6 * (Real.sinh (c * (t - r)) / c) * Real.cosh (c * (t - r)) ^ 2
        + 3 * c ^ 2 * (Real.sinh (c * (t - r)) / c) ^ 3) := by
    have h := (((hs r).pow 2).const_mul 3).mul (hcs r)
    have h2 : HasDerivAt (fun p => 3 * (Real.sinh (c * (t - p)) / c) ^ 2 * Real.cosh (c * (t - p)))
        (-(6 * (Real.sinh (c * (t - r)) / c) * Real.cosh (c * (t - r)) ^ 2
        + 3 * c ^ 2 * (Real.sinh (c * (t - r)) / c) ^ 3)) r := by
      refine h.congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast
      field_simp
      ring
    exact h2.deriv
  have e3 : deriv (fun p => (Real.sinh (c * (t - p)) / c) ^ 3) r =
      -(3 * (Real.sinh (c * (t - r)) / c) ^ 2 * Real.cosh (c * (t - r))) := by
    have h := (hs r).pow 3
    have h2 : HasDerivAt (fun p => (Real.sinh (c * (t - p)) / c) ^ 3)
        (-(3 * (Real.sinh (c * (t - r)) / c) ^ 2 * Real.cosh (c * (t - r)))) r := by
      refine h.congr_deriv ?_
      push_cast
      ring
    exact h2.deriv
  unfold differentialExpression
  simp only [e1]
  rw [e2, e3]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
lemma num_core (a b : ℝ) (ha : 148.41315905 < a) (ha' : a < 148.41315915)
    (hb : 148.435421 < b) (hb' : b < 148.4354245) :
    3 * ((b - b⁻¹) / 2 / (100003 / 100000)) *
        (2 * ((b + b⁻¹) / 2) ^ 2 + (100003 / 100000) ^ 2 * ((b - b⁻¹) / 2 / (100003 / 100000)) ^ 2
          - 6 * ((b - b⁻¹) / 2 / (100003 / 100000)) * ((b + b⁻¹) / 2)
          + 3 * ((b - b⁻¹) / 2 / (100003 / 100000)) ^ 2)
      < 3 * ((a - a⁻¹) / 2 / 1) *
        (2 * ((a + a⁻¹) / 2) ^ 2 + 1 ^ 2 * ((a - a⁻¹) / 2 / 1) ^ 2
          - 6 * ((a - a⁻¹) / 2 / 1) * ((a + a⁻¹) / 2)
          + 3 * ((a - a⁻¹) / 2 / 1) ^ 2) := by
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  obtain ⟨ia, hia⟩ : ∃ ia : ℝ, ia = a⁻¹ := ⟨_, rfl⟩
  obtain ⟨ib, hib⟩ : ∃ ib : ℝ, ib = b⁻¹ := ⟨_, rfl⟩
  rw [← hia, ← hib]
  have hai : a * ia = 1 := by rw [hia]; exact mul_inv_cancel₀ hapos.ne'
  have hbi : b * ib = 1 := by rw [hib]; exact mul_inv_cancel₀ hbpos.ne'
  have hia0 : 0 < ia := by rw [hia]; positivity
  have hib0 : 0 < ib := by rw [hib]; positivity
  have hia_lo : 0.006737946996 < ia := by nlinarith [mul_pos (sub_pos.mpr ha') hia0]
  have hia_hi : ia < 0.006737947002 := by nlinarith [mul_pos (sub_pos.mpr ha) hia0]
  have hib_lo : 0.006736936303 < ib := by nlinarith [mul_pos (sub_pos.mpr hb') hib0]
  have hib_hi : ib < 0.006736936463 := by nlinarith [mul_pos (sub_pos.mpr hb) hib0]
  have B1 : 2 * ((b + ib) / 2) ^ 2 + (100003 / 100000) ^ 2 * ((b - ib) / 2 / (100003 / 100000)) ^ 2
          - 6 * ((b - ib) / 2 / (100003 / 100000)) * ((b + ib) / 2)
          + 3 * ((b - ib) / 2 / (100003 / 100000)) ^ 2
        = 3 * (-ib + (b + ib) / 2 * (3 / 100003)) ^ 2 + (2 - 3 / (100003 / 100000) ^ 2) := by
    linear_combination (2 - 3 / (100003 / 100000 : ℝ) ^ 2) * hbi
  have B2 : 2 * ((a + ia) / 2) ^ 2 + 1 ^ 2 * ((a - ia) / 2 / 1) ^ 2
          - 6 * ((a - ia) / 2 / 1) * ((a + ia) / 2)
          + 3 * ((a - ia) / 2 / 1) ^ 2 = 3 * ia ^ 2 - 1 := by
    linear_combination (-1 : ℝ) * hai
  rw [B1, B2]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (b - ib) / 2 / (100003 / 100000) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = -ib + (b + ib) / 2 * (3 / 100003) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (a - ia) / 2 / 1 := ⟨_, rfl⟩
  rw [← hS, ← hd, ← hs]
  have hS_lo : 74.2121156 < S := by rw [hS]; linarith
  have hS0 : 0 < S := by linarith
  have hd_lo : -0.004510371 < d := by rw [hd]; linarith
  have hd_hi : d < 0 := by rw [hd]; linarith
  have hd2 : d ^ 2 < 0.00002034345 := by nlinarith
  have hs_hi : s < 74.2032107 := by rw [hs]; linarith
  have hs0 : 0 < s := by rw [hs]; linarith
  have hE2 : 0.000045399929 < ia ^ 2 := by nlinarith
  have hy0 : 3 * 0.00002034345 + (2 - 3 / (100003 / 100000 : ℝ) ^ 2) < 0 := by norm_num
  have hg : 3 * 0.000045399929 - 1 < (0 : ℝ) := by norm_num
  have L1 : S * (3 * d ^ 2 + (2 - 3 / (100003 / 100000) ^ 2))
      < S * (3 * 0.00002034345 + (2 - 3 / (100003 / 100000 : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_left (by linarith) hS0
  have L2 : S * (3 * 0.00002034345 + (2 - 3 / (100003 / 100000 : ℝ) ^ 2))
      < 74.2121156 * (3 * 0.00002034345 + (2 - 3 / (100003 / 100000 : ℝ) ^ 2)) :=
    mul_lt_mul_of_neg_right hS_lo hy0
  have R1 : s * (3 * 0.000045399929 - 1) < s * (3 * ia ^ 2 - 1) :=
    mul_lt_mul_of_pos_left (by linarith) hs0
  have R2 : 74.2032107 * (3 * 0.000045399929 - 1) < s * (3 * 0.000045399929 - 1) :=
    mul_lt_mul_of_neg_right hs_hi hg
  have N : (74.2121156 : ℝ) * (3 * 0.00002034345 + (2 - 3 / (100003 / 100000 : ℝ) ^ 2))
      < 74.2032107 * (3 * 0.000045399929 - 1) := by norm_num
  have T1 : 3 * S * (3 * d ^ 2 + (2 - 3 / (100003 / 100000) ^ 2))
      = 3 * (S * (3 * d ^ 2 + (2 - 3 / (100003 / 100000) ^ 2))) := by ring
  have T2 : 3 * s * (3 * ia ^ 2 - 1) = 3 * (s * (3 * ia ^ 2 - 1)) := by ring
  rw [T1, T2]
  linarith

lemma exp5_bounds : 148.41315905 < Real.exp 5 ∧ Real.exp 5 < 148.41315915 := by
  have e5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    have h := Real.exp_one_pow 5
    rw [h]
    norm_num
  rw [e5]
  constructor
  · calc (148.41315905 : ℝ) < 2.7182818283 ^ 5 := by norm_num
      _ < Real.exp 1 ^ 5 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  · calc Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (148.41315915 : ℝ) := by norm_num

lemma expb_bounds : 148.435421 < Real.exp (5 + 3 / 20000) ∧
    Real.exp (5 + 3 / 20000) < 148.4354245 := by
  obtain ⟨ha, ha'⟩ := exp5_bounds
  rw [Real.exp_add]
  have hp := Real.exp_pos (3 / 20000 : ℝ)
  have hz1 : (1 : ℝ) + 3 / 20000 ≤ Real.exp (3 / 20000) := by
    have := Real.add_one_le_exp (3 / 20000 : ℝ)
    linarith
  have hz2 : Real.exp (3 / 20000) ≤ 20000 / 19997 := by
    have h := Real.add_one_le_exp (-(3 / 20000 : ℝ))
    rw [Real.exp_neg] at h
    have h3 := mul_le_mul_of_nonneg_right h hp.le
    rw [inv_mul_cancel₀ hp.ne'] at h3
    linarith
  constructor
  · calc (148.435421 : ℝ) < 148.41315905 * (1 + 3 / 20000) := by norm_num
      _ < Real.exp 5 * Real.exp (3 / 20000) := mul_lt_mul ha hz1 (by norm_num) (Real.exp_pos 5).le
  · calc Real.exp 5 * Real.exp (3 / 20000) < 148.41315915 * (20000 / 19997) :=
          mul_lt_mul ha' hz2 hp (by norm_num)
      _ < (148.4354245 : ℝ) := by norm_num

lemma num_final :
    3 * (Real.sinh ((100003 / 100000) * (5 - 0)) / (100003 / 100000)) *
        (2 * Real.cosh ((100003 / 100000) * (5 - 0)) ^ 2
          + (100003 / 100000) ^ 2 * (Real.sinh ((100003 / 100000) * (5 - 0)) / (100003 / 100000)) ^ 2
          - 6 * (Real.sinh ((100003 / 100000) * (5 - 0)) / (100003 / 100000))
              * Real.cosh ((100003 / 100000) * (5 - 0))
          + 3 * (Real.sinh ((100003 / 100000) * (5 - 0)) / (100003 / 100000)) ^ 2)
      < 3 * (Real.sinh (1 * (5 - 0)) / 1) *
        (2 * Real.cosh (1 * (5 - 0)) ^ 2 + 1 ^ 2 * (Real.sinh (1 * (5 - 0)) / 1) ^ 2
          - 6 * (Real.sinh (1 * (5 - 0)) / 1) * Real.cosh (1 * (5 - 0))
          + 3 * (Real.sinh (1 * (5 - 0)) / 1) ^ 2) := by
  have h5 : (1 : ℝ) * (5 - 0) = 5 := by norm_num
  have hy : (100003 / 100000 : ℝ) * (5 - 0) = 5 + 3 / 20000 := by norm_num
  rw [h5, hy]
  simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  exact num_core (Real.exp 5) (Real.exp (5 + 3 / 20000)) exp5_bounds.1 exp5_bounds.2
    expb_bounds.1 expb_bounds.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206131.main) := by
  intro h
  have hc1 : (1 : ℝ) < 100003 / 100000 := by norm_num
  have hc0 : (100003 / 100000 : ℝ) ≠ 0 := by norm_num
  have H := h 3 (by norm_num) 5 (-1) 6 (by norm_num) (by norm_num) (by norm_num)
    (gU (100003 / 100000)) (gM (100003 / 100000)) (gJ (100003 / 100000))
    (fermi_gM _ hc1 _) (jac_gJ _ hc0 _)
    (by
      intro r _ t _ hrt
      rw [candle_gJ]
      have hpos : 0 < Real.sinh (100003 / 100000 * (t - r)) :=
        Real.sinh_pos_iff.mpr (mul_pos (by norm_num) (sub_pos.mpr hrt))
      positivity)
  have H2 := H.2 0 ⟨le_refl _, by norm_num⟩ 5 ⟨by norm_num, le_refl _⟩ (by norm_num)
  rw [candle_gJ, hyperbolic_eq, dexp_sinh _ hc0, dexp_sinh 1 one_ne_zero] at H2
  exact absurd H2 (not_le.mpr num_final)
