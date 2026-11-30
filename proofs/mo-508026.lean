import OMAStatements.S_mo_508026

open Set OnePoint OMA.S_mo_508026

private noncomputable def shellData (z : LogShell) : G :=
  (⟨Real.exp (2 * z.val.1.re),
      Real.exp_pos _, by linarith [z.property, Real.exp_pos (2 * z.val.2.re)]⟩,
    z.val.1.im, z.val.2.im)

private noncomputable def shellPoint (x : G) : LogShell :=
  ⟨(Complex.equivRealProdCLM.symm (Real.log (x.1 : ℝ) / 2, x.2.1),
    Complex.equivRealProdCLM.symm (Real.log (1 - (x.1 : ℝ)) / 2, x.2.2)), by
    simp only [Complex.equivRealProdCLM_symm_apply_re]
    rw [show 2 * (Real.log (x.1 : ℝ) / 2) = Real.log (x.1 : ℝ) by ring,
      show 2 * (Real.log (1 - (x.1 : ℝ)) / 2) = Real.log (1 - (x.1 : ℝ)) by ring,
      Real.exp_log x.1.property.1, Real.exp_log (sub_pos.mpr x.1.property.2)]
    ring⟩

private theorem shell_complement (z : LogShell) :
    1 - Real.exp (2 * z.val.1.re) = Real.exp (2 * z.val.2.re) := by
  linarith [z.property]

private noncomputable def shellChart : LogShell ≃ₜ G where
  toFun := shellData
  invFun := shellPoint
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext <;> apply Complex.ext <;>
      simp [shellPoint, shellData, shell_complement, Real.log_exp]
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [shellData, shellPoint, Complex.equivRealProdCLM_symm_apply_re]
      rw [show 2 * (Real.log (x.1 : ℝ) / 2) = Real.log (x.1 : ℝ) by ring,
        Real.exp_log x.1.property.1]
    · simp [shellData, shellPoint]
  continuous_toFun := by
    unfold shellData
    fun_prop
  continuous_invFun := by
    have h₁ : Continuous (fun x : G => Real.log (x.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).log fun x => x.1.property.1.ne'
    have h₂ : Continuous (fun x : G => Real.log (1 - (x.1 : ℝ))) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).log
        fun x => (sub_pos.mpr x.1.property.2).ne'
    unfold shellPoint
    apply Continuous.subtype_mk
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      ((h₁.div_const 2).prodMk continuous_snd.fst)).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
      ((h₂.div_const 2).prodMk continuous_snd.snd))

private theorem shellChart_mem (z : LogShell) (p q : ℝ) :
    Complex.exp ((p : ℂ) * z.val.1) = Complex.exp ((q : ℂ) * z.val.2) ↔
      shellChart z ∈ K p q := by
  change _ ↔ (Real.exp (2 * z.val.1.re)) ^ p =
    (1 - Real.exp (2 * z.val.1.re)) ^ q ∧ _
  rw [shell_complement, ← Real.exp_mul, ← Real.exp_mul, Real.exp_injective.eq_iff,
    Complex.exp_eq_exp_iff_exists_int]
  change (∃ j : ℤ, (p : ℂ) * z.val.1 = (q : ℂ) * z.val.2 + j * (2 * Real.pi * Complex.I)) ↔
    (2 * z.val.1.re) * p = (2 * z.val.2.re) * q ∧
      ∃ j : ℤ, p * z.val.1.im - q * z.val.2.im = 2 * Real.pi * j
  constructor
  · rintro ⟨j, hj⟩
    have hre := congrArg Complex.re hj
    have him := congrArg Complex.im hj
    norm_num [Complex.mul_re, Complex.mul_im] at hre him
    exact ⟨by linarith only [hre], j, by linarith only [him]⟩
  · rintro ⟨hre, j, him⟩
    refine ⟨j, Complex.ext ?_ ?_⟩
    · norm_num [Complex.mul_re, Complex.mul_im]
      linarith only [hre]
    · norm_num [Complex.mul_re, Complex.mul_im]
      linarith only [him]

private noncomputable def radiusHomeo : Radius ≃ₜ ℝ := by
  let sigmoid (x : ℝ) : Radius := ⟨Real.sigmoid x, Real.sigmoid_pos x, Real.sigmoid_lt_one x⟩
  have hmono : StrictMono sigmoid := Real.sigmoid_strictMono
  have hsurj : Function.Surjective sigmoid := by
    intro x
    have hx : (x : ℝ) ∈ range Real.sigmoid := Real.range_sigmoid ▸ x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩
  exact ((OrderIso.ofSurjective (OrderEmbedding.ofStrictMono sigmoid hmono) hsurj).toHomeomorph).symm

private theorem onePoint_connected_of_lines {X : Type*} [TopologicalSpace X]
    (hline : ∀ x : X, ∃ (f : ℝ → X) (g : X → ℝ),
      Continuous f ∧ Continuous g ∧ Function.LeftInverse g f ∧ x ∈ range f) :
    ConnectedSpace (OnePoint X) := by
  refine connectedSpace_iff_connectedComponent.mpr ⟨∞, eq_univ_of_univ_subset ?_⟩
  intro y _
  induction y using OnePoint.rec with
  | infty => exact mem_connectedComponent
  | coe x =>
    obtain ⟨f, g, hf, hg, hgf, t₀, ht₀⟩ := hline x
    let f' : ℝ → OnePoint X := fun t => ↑(f t)
    have hinfty : ∞ ∈ closure (range f') := by
      rw [mem_closure_iff]
      intro U hU hinU
      have hc := (OnePoint.isOpen_def.mp hU).1 hinU
      obtain ⟨b, hb⟩ := hc.bddAbove_image hg.continuousOn
      refine ⟨f' (b + 1), ?_, ⟨b + 1, rfl⟩⟩
      by_contra hnot
      have hle : g (f (b + 1)) ≤ b := hb ⟨f (b + 1), hnot, rfl⟩
      rw [hgf] at hle
      linarith
    have hconnected := (isPreconnected_range (OnePoint.continuous_coe.comp hf)).closure
    exact hconnected.subset_connectedComponent hinfty
      (subset_closure ⟨t₀, congrArg OnePoint.some ht₀⟩)

private theorem knot_connected (p q : ℝ) : ConnectedSpace (OnePoint (K p q)) := by
  apply onePoint_connected_of_lines
  intro x
  obtain ⟨hrad, j, hj⟩ := x.property
  by_cases hq : q = 0
  · subst q
    let f (t : ℝ) : K p 0 := ⟨(x.val.1, x.val.2.1, t), hrad, j, by simpa using hj⟩
    refine ⟨f, fun y => y.val.2.2, ?_, by fun_prop, fun _ => rfl, x.val.2.2, ?_⟩
    · unfold f
      fun_prop
    · exact Subtype.ext rfl
  · let f (t : ℝ) : K p q :=
      ⟨(x.val.1, t, x.val.2.2 + p * (t - x.val.2.1) / q), hrad, j, by
        change p * t - q * (x.val.2.2 + p * (t - x.val.2.1) / q) = _
        calc
          _ = p * x.val.2.1 - q * x.val.2.2 := by field_simp; ring
          _ = _ := hj⟩
    refine ⟨f, fun y => y.val.2.1, ?_, by fun_prop, fun _ => rfl, x.val.2.1, ?_⟩
    · unfold f
      fun_prop
    · apply Subtype.ext
      simp [f]

private theorem knot_empty (p q : ℝ) (hpq : p * q ≤ 0)
    (hn : ¬ (p = 0 ∧ q = 0)) : K p q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨r, a, b⟩ ⟨hr, _⟩
  change (r : ℝ) ^ p = (1 - (r : ℝ)) ^ q at hr
  have h₁ := r.property.1
  have h₂ : 0 < 1 - (r : ℝ) := sub_pos.mpr r.property.2
  have hl := Real.log_neg h₁ r.property.2
  have hr' := Real.log_neg h₂ (by linarith)
  rw [Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂, Real.exp_injective.eq_iff] at hr
  have hsq : (Real.log (r : ℝ) * p) ^ 2 ≤ 0 := by
    calc
      _ = (Real.log (r : ℝ) * p) * (Real.log (1 - (r : ℝ)) * q) := by rw [← hr, pow_two]
      _ = (p * q) * (Real.log (r : ℝ) * Real.log (1 - (r : ℝ))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpq
        (mul_nonneg_of_nonpos_of_nonpos hl.le hr'.le)
  have hz : Real.log (r : ℝ) * p = 0 := by nlinarith
  exact hn ⟨(mul_eq_zero.mp hz).resolve_left hl.ne,
    (mul_eq_zero.mp (hr.symm.trans hz)).resolve_left hr'.ne⟩

private theorem positive_radial_root {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ r : Radius, ∀ x : Radius, (x : ℝ) ^ p = (1 - (x : ℝ)) ^ q ↔ x = r := by
  let f (x : ℝ) := x ^ p - (1 - x) ^ q
  have hf : Continuous f := (Real.continuous_rpow_const hp.le).sub
    ((Real.continuous_rpow_const hq.le).comp (continuous_const.sub continuous_id))
  have h0 : f 0 = -1 := by simp [f, Real.zero_rpow hp.ne']
  have h1 : f 1 = 1 := by simp [f, Real.zero_rpow hq.ne']
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f 0) (f 1) by simp [h0, h1])
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by
    rintro rfl
    linarith)
  have hr1 : r < 1 := lt_of_le_of_ne hr.2 (by
    rintro rfl
    linarith)
  have hmono (x y : Radius) (hxy : x < y) : f x < f y := by
    have hxy' : (x : ℝ) < (y : ℝ) := hxy
    have hl := Real.rpow_lt_rpow x.property.1.le hxy' hp
    have hr := Real.rpow_lt_rpow (sub_nonneg.mpr y.property.2.le)
      (show 1 - (y : ℝ) < 1 - (x : ℝ) by linarith) hq
    exact sub_lt_sub hl hr
  let rr : Radius := ⟨r, hr0, hr1⟩
  refine ⟨rr, fun x => ?_⟩
  rw [← sub_eq_zero]
  change f x = 0 ↔ x = rr
  have hrr : f (rr : ℝ) = 0 := hfr
  rw [← hrr]
  exact (show StrictMono (fun x : Radius => f x) from hmono).injective.eq_iff

private theorem radial_root {p q : ℝ} (hpq : 0 < p * q) :
    ∃ r : Radius, ∀ x : Radius, (x : ℝ) ^ p = (1 - (x : ℝ)) ^ q ↔ x = r := by
  rcases mul_pos_iff.mp hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact positive_radial_root hp hq
  · obtain ⟨r, hr⟩ := positive_radial_root (neg_pos.mpr hp) (neg_pos.mpr hq)
    refine ⟨r, fun x => ?_⟩
    rw [← hr x, Real.rpow_neg x.property.1.le,
      Real.rpow_neg (sub_nonneg.mpr x.property.2.le), inv_inj]

theorem OMA.solution : type_of% @OMA.S_mo_508026.main := by
  let e := radiusHomeo.prodCongr (Homeomorph.refl (ℝ × ℝ))
  refine ⟨⟨shellChart, shellChart_mem⟩, ⟨e⟩, ⟨e.onePointCongr.trans ?_⟩, ?_⟩
  · apply onePointEquivSphereOfFinrankEq
    simp [Module.finrank_prod]
  · intro p q
    refine ⟨knot_connected p q, ?_, knot_empty p q, ?_⟩
    · rintro ⟨rfl, rfl⟩
      ext x
      simp [K]
    · intro hpq
      obtain ⟨r, hr⟩ := radial_root hpq
      exact ⟨r, fun x => and_congr_left' (hr x.1)⟩
