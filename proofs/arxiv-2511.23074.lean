import OMAStatements.S_arxiv_2511_23074

namespace OMA.EckerProof
open OMA.S_arxiv_2511_23074 MeasureTheory
open scoped BigOperators

private abbrev E := Space 2
private noncomputable def radial (x : E) : ℝ := x 0 ^ 2 + x 1 ^ 2
private noncomputable def inner2 (x v : E) : ℝ := x 0 * v 0 + x 1 * v 1
private noncomputable def s (t : ℝ) := 1-t
private noncomputable def tau (t : ℝ) := 15/16-t
private noncomputable def w : Flow 2 where
  level t x := radial x - 2 * s t
  f t x := radial x / (4 * s t) + Real.log (s t / tau t)
  move t x := fun i => Real.sqrt (s t) * x i

private theorem slopeQuad (k b : ℝ) (x v : E) :
    lineDerivative (fun z => k * radial z + b) x v = 2*k*inner2 x v := by
  have line (i : Fin 2) : HasDerivAt (fun h : ℝ => x i + h * v i) (v i) 0 := by
    simpa only [Pi.add_def, id_eq,one_mul,zero_add] using (hasDerivAt_const (0:ℝ) (x i)).add ((hasDerivAt_id (0:ℝ)).mul_const (v i))
  have h := (((line 0).pow 2).add ((line 1).pow 2)).const_mul k
  convert (h.add_const b).deriv using 1 <;> simp [lineDerivative,radial,inner2] <;> ring <;> simp

private theorem secondQuad (k b : ℝ) (x v : E) :
    secondOnLine (fun z => k * radial z + b) x v = 2*k*radial v := by
  simp only [secondOnLine,slopeQuad]
  have line (i : Fin 2) : HasDerivAt (fun h : ℝ => (x i + h * v i) * v i) (v i*v i) 0 := by
    simpa only [Pi.add_def,id_eq,one_mul,zero_add] using (((hasDerivAt_const (0:ℝ) (x i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (v i))).mul_const (v i))
  convert (((line 0).add (line 1)).const_mul (2*k)).deriv using 1 <;>
    simp [lineDerivative,radial,inner2] <;> ring <;> simp

private theorem gradQuad (k b : ℝ) (x : E) (i : Fin 2) :
    spaceGradient (fun z => k * radial z + b) x i = 2*k*x i := by
  simp only [spaceGradient,slopeQuad]
  fin_cases i <;> simp [inner2,Pi.single_apply]

private theorem lapQuad (k b : ℝ) (x : E) :
    spaceLaplacian (fun z => k * radial z + b) x = 4*k := by
  simp only [spaceLaplacian,Fin.sum_univ_two,secondQuad]
  norm_num [radial,Pi.single_apply] <;> ring

private theorem gl (t : ℝ) : w.level t = fun z => 1 * radial z + -(2*s t) := by
  funext z
  simp [w,sub_eq_add_neg]

private theorem gf (t : ℝ) : w.f t = fun z => (4*s t)⁻¹ * radial z + Real.log (s t/tau t) := by
  funext z
  simp [w,div_eq_inv_mul]

private theorem factor (t : ℝ) (x : E) : radial (w.move t x) = (Real.sqrt (s t))^2 * radial x := by
  dsimp [radial,w]; ring

private theorem gradl (t : ℝ) (x : E) (i : Fin 2) : spaceGradient (w.level t) x i = 2*x i := by
  rw [gl,gradQuad]; ring

private theorem gradf (t : ℝ) (x : E) (i : Fin 2) : spaceGradient (w.f t) x i = 2*(4*s t)⁻¹*x i := by
  rw [gf,gradQuad]

private theorem lapf (t : ℝ) (x : E) : spaceLaplacian (w.f t) x = 4*(4*s t)⁻¹ := by
  rw [gf,lapQuad]

private theorem coordBound (x : E) (i : Fin 2) (hr : radial x ≤ 2) : |x i| ≤ 2 := by
  have h : x i ^ 2 ≤ radial x := by
    fin_cases i
    · change x 0 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
      linarith [sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
      linarith [sq_nonneg (x 0)]
  apply abs_le.mpr
  constructor <;> nlinarith only [h,hr,sq_nonneg (x i + 1),sq_nonneg (x i - 1)]

private theorem admiss : Admissible (3/4) (15/16) w := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro x hx; ext i; simp [w,s]
  intro t ht
  have hs : 0 < s t := by dsimp [s]; linarith [ht.2]
  have hτ : 0 < tau t := by dsimp [tau]; linarith [ht.2]
  have hsqrt := Real.sq_sqrt hs.le
  have hp := Real.sqrt_pos.2 hs
  have hc : Continuous radial := by unfold radial; fun_prop
  refine ⟨⟨0,?_⟩,⟨2,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · change radial 0 - 2*s t < 0
    simp [radial]; linarith
  · intro x hx i
    change radial x - 2*s t < 0 at hx
    apply coordBound x i
    dsimp [s] at hx
    linarith [ht.1]
  · exact isOpen_lt (hc.sub continuous_const) continuous_const
  · exact isClosed_le (hc.sub continuous_const) continuous_const
  · intro x hx
    change ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => radial p.2 - 2*s p.1) _ ∧
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × E => radial p.2 / (4*s p.1) + Real.log (s p.1/tau p.1)) _
    have hs' : s t ≠ 0 := hs.ne'
    have ht' : tau t ≠ 0 := hτ.ne'
    have hd : 4 * s t ≠ 0 := by positivity
    have hr : s t / tau t ≠ 0 := by positivity
    unfold radial
    simp only [s,tau] at hs hτ hs' ht' hd hr ⊢
    constructor <;> fun_prop (disch := first | assumption | positivity)
  · intro x hx
    change radial x - 2*s t = 0 at hx
    have hr : 0 < radial x := by linarith
    have hg : (fun i => spaceGradient (w.level t) x i) = fun i => 2*x i := funext (gradl t x)
    have hs2 : radial (spaceGradient (w.level t) x) = 4 * radial x := by
      simp only [radial,gradl]; ring
    have hdot : dot (spaceGradient (w.level t) x) (spaceGradient (w.level t) x) = 4 * radial x := by
      simp only [dot,Fin.sum_univ_two,gradl,radial]; ring
    dsimp only
    refine ⟨by rw [hdot]; positivity,?_⟩
    rw [hdot]
    have hh : secondOnLine (w.level t) x (spaceGradient (w.level t) x) = 8 * radial x := by
      conv_lhs => arg 1; rw [gl]
      rw [secondQuad,hs2]; ring
    have hl : spaceLaplacian (w.level t) x = 4 := by rw [gl,lapQuad]; norm_num
    rw [hh,hl]
    have hm : dot (spaceGradient (w.level t) x) (spaceGradient (w.f t) x) = 4 * (4*s t)⁻¹ * radial x := by
      simp only [dot,Fin.sum_univ_two,gradl,gradf,radial]; ring
    rw [hm]
    field_simp [hr.ne',hs.ne']
    nlinarith [(mul_eq_zero.mpr (Or.inl hx) : (radial x - 2*s t) * radial x = 0)]
  · intro x hx
    have ds : HasDerivAt s (-1) t := by
      change HasDerivAt (fun r : ℝ => 1-r) (-1) t
      exact (hasDerivAt_id t).const_sub 1
    have dtau : HasDerivAt tau (-1) t := by
      change HasDerivAt (fun r : ℝ => 15/16-r) (-1) t
      exact (hasDerivAt_id t).const_sub (15/16)
    have hd := ((hasDerivAt_const t (radial x)).div (ds.const_mul 4) (show 4*s t ≠ 0 by positivity)).add
      ((ds.div dtau hτ.ne').log (show s t / tau t ≠ 0 by positivity))
    have hd' := hd.deriv
    simp only [Pi.add_def,Pi.div_def] at hd'
    change deriv (fun r => radial x / (4*s r) + Real.log (s r/tau r)) t + _ = _
    rw [hd',lapf]
    simp only [dot,Fin.sum_univ_two,gradf,radial,Nat.cast_ofNat]
    change _ = _ + 2 / (2 * tau t)
    field_simp [hs.ne',hτ.ne']; ring
  · refine ⟨?_,?_,?_⟩
    · intro x hx
      change radial x - 2*s 0 < 0 at hx
      change radial (w.move t x) - 2*s t < 0
      rw [factor,hsqrt]; norm_num [s] at hx
      nlinarith [mul_lt_mul_of_pos_left hx hs]
    · intro x hx y hy hxy; ext i
      have H := congrFun hxy i
      change Real.sqrt (s t) * x i = Real.sqrt (s t) * y i at H
      exact mul_left_cancel₀ hp.ne' H
    · intro x hx
      change radial x - 2*s t < 0 at hx
      refine ⟨fun i => x i / Real.sqrt (s t),?_,?_⟩
      · change radial _ - 2*s 0 < 0
        have hrad : radial (fun i => x i / Real.sqrt (s t)) = radial x / s t := by
          simp only [radial,div_pow,hsqrt]; ring
        rw [hrad]; norm_num [s]; apply (div_lt_iff₀ hs).mpr; linarith
      · ext i; dsimp [w]; field_simp
  · intro y hy i
    have ds : HasDerivAt s (-1) t := by
      change HasDerivAt (fun r : ℝ => 1-r) (-1) t
      exact (hasDerivAt_id t).const_sub 1
    have hd := (ds.sqrt hs.ne').mul_const (y i)
    change HasDerivAt (fun r => Real.sqrt (s r) * y i) _ t
    rw [gradf]
    have hv : -(2 * (4*s t)⁻¹ * (Real.sqrt (s t) * y i)) =
        -1 / (2 * Real.sqrt (s t)) * y i := by
      field_simp [hp.ne',hs.ne']
      nlinarith [congrArg (fun z : ℝ => z * y i) hsqrt]
    exact hv.symm ▸ hd


private noncomputable def score (t : ℝ) (y : E) : ℝ :=
  (2-radial y/4)*(tau t/s t) + radial y/4 + Real.log (s t/tau t) - 2

private noncomputable def weight (y : E) := Real.exp (-w.f 0 y)

private theorem scoreEq (t : ℝ) (hs : 0 < s t) :
    weightedEntropy (15/16) w t = ∫ y in domain w 0, score t y * weight y := by
  apply setIntegral_congr_fun (admiss.2.2.2 0 (by norm_num)).2.2.1.measurableSet
  intro y hy
  apply congrArg (· * weight y)
  let x := w.move t y
  have hdot : dot (spaceGradient (w.f t) x) (spaceGradient (w.f t) x) = 4*(4*s t)⁻¹^2*radial x := by
    simp only [dot,Fin.sum_univ_two,gradf,radial]; ring
  change 2 * tau t * spaceLaplacian (w.f t) x - tau t * dot (spaceGradient (w.f t) x) (spaceGradient (w.f t) x)
    + w.f t x - 2 = _
  rw [lapf,hdot]
  change _ - _ * (_ * _ * radial (w.move t y)) +
    (radial (w.move t y) / (4*s t) + Real.log (s t/tau t)) - 2 = _
  rw [factor,Real.sq_sqrt hs.le]
  unfold score
  field_simp [hs.ne']
  ring

private theorem timeGap {y : E} (hy : y ∈ domain w 0) : score (3/4) y < score 0 y := by
  change radial y - 2*s 0 < 0 at hy
  norm_num [s] at hy
  have hg := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)
  have he : Real.log (4/3) - Real.log (16/15) = Real.log (5/4) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  norm_num [score,tau,s]
  linarith

private theorem entropyDrop : entropy (15/16) w (3/4) < entropy (15/16) w 0 := by
  let D := domain w 0
  have hd := admiss.2.2.2 0 (by norm_num)
  have hD : IsOpen D := hd.2.2.1
  have hn : D.Nonempty := hd.1
  have hsub : D ⊆ Set.Icc (fun _ : Fin 2 => (-2:ℝ)) (fun _ => 2) := by
    intro y hy
    change radial y - 2*s 0 < 0 at hy
    norm_num [s] at hy
    constructor
    · intro i; exact (abs_le.mp (coordBound y i (by linarith))).1
    · intro i; exact (abs_le.mp (coordBound y i (by linarith))).2
  have integ (t : ℝ) : IntegrableOn (fun y => score t y * weight y) D := by
    have hc : Continuous (fun y => score t y * weight y) := by
      unfold score weight w radial
      fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hpos (y : E) (hy : y ∈ D) :
      0 < score 0 y * weight y - score (3/4) y * weight y := by
    exact sub_pos.mpr (mul_lt_mul_of_pos_right (timeGap hy) (Real.exp_pos _))
  have hae : 0 ≤ᵐ[volume.restrict D] (fun y => score 0 y * weight y - score (3/4) y * weight y) :=
    (ae_restrict_iff' hD.measurableSet).2 (Filter.Eventually.of_forall fun y hy => (hpos y hy).le)
  have hi := (setIntegral_pos_iff_support_of_nonneg_ae hae ((integ 0).sub (integ (3/4)))).2
    ((hD.measure_pos volume hn).trans_le (measure_mono
      (show D ⊆ Function.support (fun y => score 0 y * weight y - score (3/4) y * weight y) ∩ D
        from fun y hy => ⟨(hpos y hy).ne',hy⟩)))
  rw [integral_sub (integ 0) (integ (3/4))] at hi
  have massInt : IntegrableOn weight D := by
    have hw : Continuous weight := by unfold weight w radial; fun_prop
    exact (hw.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
  have hm : 0 < ∫ y in D, weight y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun y => (Real.exp_pos (-w.f 0 y)).le)) massInt).2
    exact (hD.measure_pos volume hn).trans_le (measure_mono (fun y hy => ⟨(Real.exp_pos _).ne',hy⟩))
  unfold entropy
  refine add_lt_add_of_lt_of_le ?_ le_rfl
  apply div_lt_div_of_pos_right _ hm
  rw [scoreEq _ (by norm_num [s]),scoreEq _ (by norm_num [s])]
  exact sub_pos.mp hi

end OMA.EckerProof

open OMA.EckerProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_23074.main) := by
  intro h
  exact entropyDrop.not_ge (h 1 (by decide) (3/4) (15/16) w admiss
    (show (0:ℝ) ∈ Set.Icc 0 (3/4) by norm_num)
    (show (3/4:ℝ) ∈ Set.Icc 0 (3/4) by norm_num) (by norm_num))
