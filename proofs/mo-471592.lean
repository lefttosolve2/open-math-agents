import OMAStatements.S_mo_471592

open OMA.S_mo_471592 Filter MeasureTheory
open scoped Topology ENNReal

namespace Wells

abbrev A := Ambient 1

noncomputable def L : A →L[ℝ] ℝ := ContinuousLinearMap.proj 0

noncomputable def t (x : A) : ℝ := L x - 1/2

noncomputable def F (x : A) : ℝ := (1/4) * t x ^ 4 - (1/32) * t x ^ 2

noncomputable def G (x : A) : ℝ := (1/3) * t x ^ 3 - (1/16) * t x

noncomputable def P (a : ℝ) (x : A) : ℝ := F x + a * G x

lemma ud : UniqueDiffOn ℝ (cube 1) := by
  have h : cube 1 = Set.univ.pi (fun _ : Fin 1 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [cube, Set.mem_Icc, Pi.le_def]
  rw [h]
  exact UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)

lemma smoothF : ContDiff ℝ 2 F := by
  unfold F t
  fun_prop

lemma smoothG : ContDiff ℝ 2 G := by
  unfold G t
  fun_prop

lemma smoothP (a : ℝ) : ContDiff ℝ 2 (P a) := by
  exact smoothF.add (smoothG.const_smul a)

lemma dt (x : A) : HasFDerivAt t L x := L.hasFDerivAt.sub_const _

lemma dP (a : ℝ) (x : A) : HasFDerivAt (P a)
    (((t x + a) * (t x ^ 2 - 1/16)) • L) x := by
  have h : HasFDerivAt (P a) _ x :=
    ((((dt x).pow 4).const_mul (1/4)).sub (((dt x).pow 2).const_mul (1/32))).add
      (((((dt x).pow 3).const_mul (1/3)).sub ((dt x).const_mul (1/16))).const_mul a)
  convert! h using 1
  ext1 v
  simp [smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

lemma second (a : ℝ) (x : A) : HasFDerivAt
    (fun y => (t y + a) * (t y ^ 2 - 1/16))
    ((3 * t x ^ 2 + 2 * a * t x - 1/16) • L) x := by
  have h : HasFDerivAt (fun y => (t y + a) * (t y ^ 2 - 1/16)) _ x :=
    ((dt x).add_const a).mul (((dt x).pow 2).sub_const (1/16))
  convert! h using 1
  ext1 v
  simp [smul_apply, smul_eq_mul, nsmul_eq_mul]
  ring

lemma hess (a : ℝ) (x : A) (hx : x ∈ cube 1) :
    (hessian (P a) x).det = 3 * t x ^ 2 + 2 * a * t x - 1/16 := by
  rw [Matrix.det_fin_one]
  change iteratedFDerivWithin ℝ 2 (P a) (cube 1) x ![Pi.single 0 1, Pi.single 0 1] = _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ud (smoothP a).contDiffAt hx,
    iteratedFDeriv_two_apply]
  have he : fderiv ℝ (P a) = fun y => ((t y + a) * (t y ^ 2 - 1/16)) • L :=
    funext fun y => (dP a y).fderiv
  rw [he, ((second a x).smul_const L).fderiv]
  simp [L, smul_eq_mul]

lemma crit (a : ℝ) (x : A) (hx : x ∈ cube 1) :
    fderivWithin ℝ (P a) (cube 1) x = 0 ↔ (t x + a) * (t x ^ 2 - 1/16) = 0 := by
  rw [(dP a x).hasFDerivWithinAt.fderivWithin (ud x hx)]
  constructor
  · intro h
    have hh := congrArg (fun b : A →L[ℝ] ℝ => b (fun _ => 1)) h
    simpa [L, smul_eq_mul, smul_apply] using hh
  · intro h
    rw [h, zero_smul]

lemma morse : IsMorseOnCube (P 0) := by
  intro x hx h
  have hh : t x = 0 ∨ t x ^ 2 = 1/16 := by
    simpa [add_zero, mul_eq_zero, sub_eq_zero] using (crit 0 x hx).mp h
  rw [hess 0 x hx]
  rcases hh with hh | hh <;> rw [hh] <;> norm_num

lemma eig (M : Matrix (Fin 1) (Fin 1) ℝ) (h : M.IsHermitian) (i : Fin 1) :
    h.eigenvalues i = M.det := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [Fin.prod_univ_one] using h.det_eq_prod_eigenvalues.symm

lemma index_zero (M : Matrix (Fin 1) (Fin 1) ℝ) (h : M.IsHermitian) :
    Nat.card {i : Fin 1 // h.eigenvalues i < 0} = 0 ↔ 0 ≤ M.det := by
  rw [Finite.card_eq_zero_iff]
  constructor
  · intro he
    exact le_of_not_gt fun hn => he.false ⟨0, by rwa [eig]⟩
  · intro hp
    exact ⟨fun i => (not_lt_of_ge hp) (by simpa only [eig] using i.property)⟩

lemma limit_value {y : ℝ} (hy : y ∈ Y 0 (P 0)) : y = -1/1024 := by
  obtain ⟨x, hx, hxy, hc, hh, hi⟩ := hy
  have hd := (index_zero _ hh).mp hi
  rw [hess 0 x hx] at hd
  have hcrit : t x = 0 ∨ t x ^ 2 = 1/16 := by
    simpa [add_zero, mul_eq_zero, sub_eq_zero] using (crit 0 x hx).mp hc
  rcases hcrit with h | h
  · norm_num [h] at hd
  · rw [← hxy]
    unfold P F
    rw [show t x ^ 4 = (t x ^ 2) ^ 2 by ring, h]
    norm_num

lemma mem_value (a : ℝ) (x : A) (hx : x ∈ cube 1) (ht : t x ^ 2 = 1/16)
    (hp : 0 ≤ 3 * t x ^ 2 + 2 * a * t x - 1/16) : P a x ∈ Y 0 (P a) := by
  have hh : (hessian (P a) x).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [show j = i from Subsingleton.elim _ _]
    simp
  refine ⟨x, hx, rfl, (crit a x hx).mpr (by rw [ht, sub_self, mul_zero]), hh, ?_⟩
  exact (index_zero _ hh).mpr (by rwa [hess a x hx])

noncomputable def aseq (n : ℕ) : ℝ := (1/8) * (1/2)^n

lemma a_pos (n : ℕ) : 0 < aseq n := by
  unfold aseq
  positivity

lemma a_small (n : ℕ) : aseq n ≤ 1/8 := by
  unfold aseq
  exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

lemma two_values (n : ℕ) : ∃ u v : ↥(Y 0 (P (aseq n))), u ≠ v := by
  let lo : A := fun _ => 1/4
  let hi : A := fun _ => 3/4
  have hlo : lo ∈ cube 1 := by norm_num [cube, lo, Set.mem_Icc, Pi.le_def]
  have hhi : hi ∈ cube 1 := by norm_num [cube, hi, Set.mem_Icc, Pi.le_def]
  have tl : t lo = -1/4 := by norm_num [t, L, lo]
  have th : t hi = 1/4 := by norm_num [t, L, hi]
  have ml := mem_value (aseq n) lo hlo (by rw [tl]; norm_num) (by
    rw [tl]; linarith [a_small n])
  have mh := mem_value (aseq n) hi hhi (by rw [th]; norm_num) (by
    rw [th]; linarith [a_pos n])
  refine ⟨⟨_, ml⟩, ⟨_, mh⟩, ?_⟩
  intro he
  have he' := congrArg Subtype.val he
  change P (aseq n) lo = P (aseq n) hi at he'
  norm_num [P, F, G, tl, th] at he'
  linarith [a_pos n]

lemma sob : SobolevConverges (fun n => P (aseq n)) (P 0) := by
  intro j hj
  have hj' : (j : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
  let s := cube 1
  let μ : Measure A := volume.restrict s
  let D := iteratedFDerivWithin ℝ j G s
  have hs : IsCompact s := isCompact_Icc
  have hmeas : MeasurableSet s := hs.measurableSet
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have hc : ContinuousOn D s := smoothG.contDiffOn.continuousOn_iteratedFDerivWithin hj' ud
  obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hc.norm).bddAbove
  have hfin : eLpNorm D 2 μ ≠ ⊤ := by
    have hbound : ∀ᵐ x ∂μ, ‖D x‖ ≤ ‖max C 0‖ := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure A)) hmeas] with x hx
      rw [Real.norm_of_nonneg (le_max_right C 0)]
      exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left C 0)
    exact ne_top_of_le_ne_top (memLp_const (max C 0) (μ := μ) (p := 2)).eLpNorm_ne_top
      (eLpNorm_mono_ae hbound)
  have heq (n : ℕ) :
      eLpNorm (fun x => iteratedFDerivWithin ℝ j (P (aseq n)) s x -
        iteratedFDerivWithin ℝ j (P 0) s x) 2 μ = ‖aseq n‖ₑ * eLpNorm D 2 μ := by
    rw [← eLpNorm_const_smul]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure A)) hmeas] with x hx
    have hf : ContDiffWithinAt ℝ j F s x := (smoothF.of_le hj').contDiffWithinAt
    have hg : ContDiffWithinAt ℝ j G s x := (smoothG.of_le hj').contDiffWithinAt
    have h0 : P 0 = F := by funext x; simp [P]
    change iteratedFDerivWithin ℝ j (F + fun y => aseq n • G y) s x -
      iteratedFDerivWithin ℝ j (P 0) s x = aseq n • D x
    rw [h0, iteratedFDerivWithin_add_apply hf (hg.const_smul _) ud hx]
    change iteratedFDerivWithin ℝ j F s x + iteratedFDerivWithin ℝ j (aseq n • G) s x -
      iteratedFDerivWithin ℝ j F s x = aseq n • D x
    rw [iteratedFDerivWithin_const_smul_apply hg ud hx]
    exact add_sub_cancel_left _ _
  have ha : Tendsto aseq atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
    change Tendsto (fun n : ℕ => (1/8 : ℝ) * (1/2 : ℝ)^n) atTop (𝓝 0)
    simpa only [mul_zero] using hh.const_mul (1/8 : ℝ)
  have hh : Tendsto (fun n => ‖aseq n‖ₑ) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_enorm.tendsto (0 : ℝ)).comp ha
  have hlim : Tendsto (fun n => ‖aseq n‖ₑ * eLpNorm D 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hh (Or.inr hfin)
  exact hlim.congr fun n => (heq n).symm

end Wells

open Wells in
theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  intro h
  have hm := h 1 0 (P 0) (fun n => P (aseq n)) (by norm_num)
    (smoothP 0).contDiffOn morse (fun n => (smoothP (aseq n)).contDiffOn) sob
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm 1 zero_lt_one)
  obtain ⟨e, _⟩ := hN N le_rfl
  obtain ⟨u, v, huv⟩ := two_values N
  apply huv
  apply e.symm.injective
  apply Subtype.ext
  exact (limit_value (e.symm u).property).trans (limit_value (e.symm v).property).symm
