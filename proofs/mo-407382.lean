import OMAStatements.S_mo_407382

open scoped Manifold ContDiff Matrix BigOperators
open OMA.S_mo_407382 Filter Topology

namespace OMA.S_mo_407382_Proof

/-! ## Section 1: Basic `SL2C`, `BorelSL2`, `GLBundle`, and `ExtBundle` overlap identities -/

private theorem diagHom_injective : Function.Injective diagHom := by
  intro u v huv
  have h := congrArg (fun g : SL2C => g.1 0 0) huv
  exact Units.ext (by
    change Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)] 0 0 =
      Matrix.diagonal ![(v : ℂ), ((v⁻¹ : ℂˣ) : ℂ)] 0 0 at h
    simpa using h)

private noncomputable def overlapBorel (z : ℂ) (hz : z ≠ 0) : BorelSL2 :=
  ⟨⟨Matrix.of ![![z, -1], ![0, z⁻¹]], by
      rw [Matrix.det_fin_two]
      simp [mul_inv_cancel₀ hz]⟩,
    rfl⟩

private theorem leviHom_overlapBorel (z : ℂ) (hz : z ≠ 0) :
    leviHom (overlapBorel z hz) = Units.mk0 z hz :=
  Units.ext rfl

private theorem mat1_eq_mat0_inv_mul (z : ℂ) (hz : z ≠ 0) :
    mat1 z = mat0 z⁻¹ * (overlapBorel z hz).1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [mat1, mat0, overlapBorel, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hz]

private theorem chart1_eq_chart0_inv (z : ℂ) (hz : z ≠ 0) :
    chart1 z = chart0 z⁻¹ := by
  change QuotientGroup.mk (s := BorelSL2) (mat1 z) =
    QuotientGroup.mk (s := BorelSL2) (mat0 z⁻¹)
  rw [QuotientGroup.eq]
  have h := mat1_eq_mat0_inv_mul z hz
  rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact (overlapBorel z hz)⁻¹.2

private theorem glLift1_eq_glLift0_inv (z : ℂ) (hz : z ≠ 0) :
    glLift1 z = glRightAct (glLift0 z⁻¹) (Units.mk0 z hz) := by
  change Quotient.mk glSetoid (mat1 z, 1) =
    Quotient.mk glSetoid (mat0 z⁻¹, 1 * Units.mk0 z hz)
  refine Quotient.sound ⟨(overlapBorel z hz)⁻¹, ?_, ?_⟩
  · dsimp only
    rw [mat1_eq_mat0_inv_mul z hz, mul_assoc, Subgroup.coe_inv, mul_inv_cancel, mul_one]
  · dsimp only
    rw [map_inv, leviHom_overlapBorel, one_mul, inv_mul_cancel]

private theorem glRightAct_injective (q : GLBundle) :
    Function.Injective (glRightAct q) := by
  refine Quotient.inductionOn q fun p u v huv => ?_
  have hrel : glSetoid.r (p.1, p.2 * u) (p.1, p.2 * v) := Quotient.exact huv
  rcases hrel with ⟨b, h1, h2⟩
  have hb1 : b.1 = 1 := mul_left_cancel (h1.symm.trans (mul_one p.1).symm)
  have hb : b = 1 := Subtype.ext hb1
  rw [hb, map_one, one_mul] at h2
  exact mul_left_cancel h2

private theorem extMk_eq_of_eq_fiber {H : Type} [Group H] (φ : ℂˣ →* H)
    (q : GLBundle) {h₁ h₂ : H}
    (h : Quotient.mk (extSetoid φ) (q, h₁) = Quotient.mk (extSetoid φ) (q, h₂)) :
    h₁ = h₂ := by
  rcases Quotient.exact h with ⟨u, h1, h2⟩
  have hu : u = 1 := glRightAct_injective q (h1.symm.trans
    (Quotient.inductionOn q fun p =>
      congrArg (Quotient.mk glSetoid) (Prod.ext rfl (mul_one p.2).symm)))
  rw [hu, map_one, one_mul] at h2
  exact h2

private theorem overlap_of_section {H : Type} [Group H] {φ : ℂˣ →* H}
    {P : (ℂ → H) → Prop} (hs : HasRegularSection φ P) :
    ∃ h₀ h₁ : ℂ → H, P h₀ ∧ P h₁ ∧
      ∀ (z : ℂ) (hz : z ≠ 0), h₀ z⁻¹ = φ (Units.mk0 z hz) * h₁ z := by
  rcases hs with ⟨s, h₀, h₁, _, hP₀, hP₁, hs₀, hs₁⟩
  refine ⟨h₀, h₁, hP₀, hP₁, fun z hz => ?_⟩
  have hEq : Quotient.mk (extSetoid φ) (glLift0 z⁻¹, h₀ z⁻¹) =
      Quotient.mk (extSetoid φ) (glLift1 z, h₁ z) := by
    rw [← hs₀ z⁻¹, ← hs₁ z, chart1_eq_chart0_inv z hz]
  have hShift : Quotient.mk (extSetoid φ) (glLift1 z, h₁ z) =
      Quotient.mk (extSetoid φ) (glLift0 z⁻¹, φ (Units.mk0 z hz) * h₁ z) := by
    rw [glLift1_eq_glLift0_inv z hz]
    exact Quotient.sound ⟨(Units.mk0 z hz)⁻¹,
      Quotient.inductionOn (glLift0 z⁻¹) fun p =>
        congrArg (Quotient.mk glSetoid)
          (Prod.ext rfl (by rw [mul_assoc, mul_inv_cancel, mul_one])),
      by rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul]⟩
  exact extMk_eq_of_eq_fiber φ (glLift0 z⁻¹) (hEq.trans hShift)

/-! ## Section 2: Part 2 — Smooth section for `diagHom : ℂˣ →* SL2C` -/

private noncomputable def denom (a b : ℂ) : ℂ :=
  ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ)

private theorem denom_ne_zero {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : denom a b ≠ 0 := by
  have hpos : 0 < Complex.normSq a + Complex.normSq b := by
    rcases h with ha | hb
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb)
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

private noncomputable def smoothLift (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : SL2C :=
  ⟨Matrix.of ![![starRingEnd ℂ a / denom a b, starRingEnd ℂ b / denom a b], ![-b, a]], by
    rw [Matrix.det_fin_two]
    have hd : denom a b ≠ 0 := denom_ne_zero h
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : starRingEnd ℂ a * a = (Complex.normSq a : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h2 : starRingEnd ℂ b * b = (Complex.normSq b : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    calc starRingEnd ℂ a / denom a b * a - starRingEnd ℂ b / denom a b * -b
        = (starRingEnd ℂ a * a + starRingEnd ℂ b * b) / denom a b := by ring
      _ = denom a b / denom a b := by
          rw [h1, h2]
          congr 1
          simp [denom]
      _ = 1 := div_self hd⟩

private theorem smoothLift_scale (u : ℂˣ) (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    smoothLift ((u : ℂ) * a) ((u : ℂ) * b)
      (h.imp (mul_ne_zero u.ne_zero) (mul_ne_zero u.ne_zero)) =
    (diagHom u)⁻¹ * smoothLift a b h := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have hcu : starRingEnd ℂ (u : ℂ) ≠ 0 := map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr hu
  have hnorm : (Complex.normSq (u : ℂ) : ℂ) = (u : ℂ) * starRingEnd ℂ (u : ℂ) :=
    (Complex.mul_conj (u : ℂ)).symm
  have hd : denom ((u : ℂ) * a) ((u : ℂ) * b) =
      ((u : ℂ) * starRingEnd ℂ (u : ℂ)) * denom a b := by
    simp only [denom, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
    rw [← hnorm]
    ring
  have hinv_eq : (diagHom u)⁻¹ = diagHom u⁻¹ := (map_inv diagHom u).symm
  ext i j
  rw [hinv_eq, Matrix.SpecialLinearGroup.coe_mul]
  change (smoothLift ((u : ℂ) * a) ((u : ℂ) * b) _).1 i j =
    (Matrix.diagonal ![((u⁻¹ : ℂˣ) : ℂ), (((u⁻¹)⁻¹ : ℂˣ) : ℂ)] * (smoothLift a b h).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [smoothLift, Matrix.mul_apply, Fin.sum_univ_two, hd, map_mul,
      Units.val_inv_eq_inv_val] <;>
    field_simp [hu, hcu, denom_ne_zero h]

private theorem sl2_col0_ne_zero (g : SL2C) : g.1 0 0 ≠ 0 ∨ g.1 1 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hd := g.2
  rw [Matrix.det_fin_two, h.1, h.2] at hd
  simp at hd

private noncomputable def smoothSection : SL2C ⧸ BorelSL2 → ExtBundle diagHom :=
  Quotient.lift
    (fun g : SL2C =>
      Quotient.mk (extSetoid diagHom)
        (Quotient.mk glSetoid (g, 1), smoothLift (g.1 0 0) (g.1 1 0) (sl2_col0_ne_zero g)))
    fun g₁ g₂ hrel => by
      have hbmem : g₁⁻¹ * g₂ ∈ BorelSL2 := QuotientGroup.leftRel_apply.mp hrel
      let b : BorelSL2 := ⟨g₁⁻¹ * g₂, hbmem⟩
      have hb0 : b.1.1 1 0 = 0 := b.2
      have hg2 : g₂ = g₁ * b.1 := by simp [b]
      have hc0 : g₂.1 0 0 = ((leviHom b : ℂˣ) : ℂ) * g₁.1 0 0 := by
        rw [hg2, Matrix.SpecialLinearGroup.coe_mul]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0, leviHom, mul_comm]
      have hc1 : g₂.1 1 0 = ((leviHom b : ℂˣ) : ℂ) * g₁.1 1 0 := by
        rw [hg2, Matrix.SpecialLinearGroup.coe_mul]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hb0, leviHom, mul_comm]
      have hLift : smoothLift (g₂.1 0 0) (g₂.1 1 0) (sl2_col0_ne_zero g₂) =
          (diagHom (leviHom b))⁻¹ * smoothLift (g₁.1 0 0) (g₁.1 1 0) (sl2_col0_ne_zero g₁) := by
        have h' := smoothLift_scale (leviHom b) (g₁.1 0 0) (g₁.1 1 0) (sl2_col0_ne_zero g₁)
        convert h' using 2
      have hgl : Quotient.mk glSetoid (g₂, (1 : ℂˣ)) =
          glRightAct (Quotient.mk glSetoid (g₁, 1)) (leviHom b) :=
        Quotient.sound ⟨b⁻¹,
          by dsimp only; rw [hg2, mul_assoc, Subgroup.coe_inv, mul_inv_cancel, mul_one],
          by dsimp only; rw [map_inv, one_mul, inv_mul_cancel]⟩
      refine Quotient.sound (s := extSetoid diagHom) ⟨leviHom b, hgl, ?_⟩
      dsimp only
      rw [hLift, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem contDiff_normSq_add_one :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (1 : ℂ) + (Complex.normSq z : ℂ)) := by
  have hns : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => Complex.normSq z) := by
    have : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := by
      ext z; exact Complex.normSq_apply z
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.comp hns)

private theorem hasSmoothSection_diagHom : HasRegularSection diagHom IsSmoothSL2Map := by
  let h₀ : ℂ → SL2C := fun w => smoothLift 1 w (Or.inl one_ne_zero)
  let h₁ : ℂ → SL2C := fun z => smoothLift z 1 (Or.inr one_ne_zero)
  have hconj : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => starRingEnd ℂ z) :=
    Complex.conjCLE.contDiff
  have hd_ne : ∀ z : ℂ, (1 : ℂ) + (Complex.normSq z : ℂ) ≠ 0 := fun z => by
    have : (0 : ℝ) < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
    exact_mod_cast ne_of_gt this
  have hden0 : ∀ w : ℂ, denom 1 w = (1 : ℂ) + (Complex.normSq w : ℂ) := fun w => by
    simp [denom]
  have hden1 : ∀ z : ℂ, denom z 1 = (1 : ℂ) + (Complex.normSq z : ℂ) := fun z => by
    simp [denom, add_comm]
  refine ⟨smoothSection, h₀, h₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Quotient.inductionOn x fun g => rfl
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [h₀, smoothLift, Matrix.of_apply, map_one, hden0]
    · simp_rw [div_eq_mul_inv]
      exact contDiff_const.mul (contDiff_normSq_add_one.inv hd_ne)
    · simp_rw [div_eq_mul_inv]
      exact hconj.mul (contDiff_normSq_add_one.inv hd_ne)
    · exact contDiff_id.neg
    · exact contDiff_const
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [h₁, smoothLift, Matrix.of_apply, map_one, hden1]
    · simp_rw [div_eq_mul_inv]
      exact hconj.mul (contDiff_normSq_add_one.inv hd_ne)
    · simp_rw [div_eq_mul_inv]
      exact contDiff_const.mul (contDiff_normSq_add_one.inv hd_ne)
    · exact contDiff_const
    · exact contDiff_id
  · intro w; rfl
  · intro z; rfl

/-! ## Section 3: Complex Lie group adjoint action and Maurer-Cartan helpers -/

section ComplexLie

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace H] [ChartedSpace E H] [Group H] [LieGroup 𝓘(ℂ, E) ∞ H]

private noncomputable def Ad (h : H) : E →L[ℂ] E :=
  mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : H => h * x * h⁻¹) 1

omit [FiniteDimensional ℂ E] in
private theorem conjAct_contMDiff (h : H) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : H => h * x * h⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

omit [FiniteDimensional ℂ E] in
private theorem conjAct_mdifferentiableAt (h : H) (x : H) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun y : H => h * y * h⁻¹) x :=
  (conjAct_contMDiff (E := E) h).mdifferentiable (by simp) x

private noncomputable abbrev mfdC (f : ℂ → H) (z : ℂ) : ℂ →L[ℂ] E :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z

private noncomputable abbrev mfdCC (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f z

omit [FiniteDimensional ℂ E] [LieGroup 𝓘(ℂ, E) ∞ H] in
private theorem Ad_one : Ad (E := E) (1 : H) = ContinuousLinearMap.id ℂ E := by
  unfold Ad
  have : (fun x : H => (1 : H) * x * (1 : H)⁻¹) = id := by
    ext x; simp
  rw [this, mfderiv_id]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem Ad_mul (h₁ h₂ : H) :
    Ad (E := E) (h₁ * h₂) = (Ad (E := E) h₁).comp (Ad (E := E) h₂) := by
  unfold Ad
  have hcomp : (fun x : H => (h₁ * h₂) * x * (h₁ * h₂)⁻¹) =
      (fun x => h₁ * x * h₁⁻¹) ∘ (fun x => h₂ * x * h₂⁻¹) := by
    ext x; simp [mul_assoc]
  have h1 : (h₂ * (1 : H) * h₂⁻¹) = 1 := by simp
  rw [hcomp]
  have := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
    (1 : H) (conjAct_mdifferentiableAt (E := E) h₁ (h₂ * 1 * h₂⁻¹))
    (conjAct_mdifferentiableAt (E := E) h₂ 1)
  rw [h1] at this
  exact this

omit [FiniteDimensional ℂ E] in
private theorem Ad_inv (h : H) :
    Ad (E := E) h⁻¹ * Ad (E := E) h = 1 := by
  change (Ad (E := E) h⁻¹).comp (Ad (E := E) h) = ContinuousLinearMap.id ℂ E
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

omit [FiniteDimensional ℂ E] in
private theorem Ad_mul_inv (h : H) :
    Ad (E := E) h * Ad (E := E) h⁻¹ = 1 := by
  change (Ad (E := E) h).comp (Ad (E := E) h⁻¹) = ContinuousLinearMap.id ℂ E
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

omit [FiniteDimensional ℂ E] in
private theorem Ad_comp_differentiableAt {f : ℂ → H} {z₀ : ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f z₀) :
    DifferentiableAt ℂ (fun z : ℂ => Ad (E := E) (f z)) z₀ := by
  let e : OpenPartialHomeomorph H E := chartAt E (1 : H)
  let F : ℂ × E → E := fun p => e (f p.1 * e.symm p.2 * (f p.1)⁻¹)
  have h1mem : (1 : H) ∈ e.source := mem_chart_source E (1 : H)
  have he1_tgt : e 1 ∈ e.target := e.map_source h1mem
  have hsymm_cmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) (1 : H)).contMDiffAt
      (extChartAt_target_mem_nhds' (I := 𝓘(ℂ, E)) (x := (1 : H))
        (by simp [e, he1_tgt]))
  have hfst : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ∞ Prod.fst (z₀, e 1) := contMDiffAt_fst
  have hsnd : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞ Prod.snd (z₀, e 1) := contMDiffAt_snd
  have hinner : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞
      (fun p : ℂ × E => f p.1 * e.symm p.2 * (f p.1)⁻¹) (z₀, e 1) :=
    ((hf.comp (z₀, e 1) hfst).mul (hsymm_cmd.comp (z₀, e 1) hsnd)).mul
      (hf.comp (z₀, e 1) hfst).inv
  have hval : f z₀ * e.symm (e 1) * (f z₀)⁻¹ = 1 := by
    rw [e.left_inv h1mem, mul_one, mul_inv_cancel]
  have he_cmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e (f z₀ * e.symm (e 1) * (f z₀)⁻¹) := by
    rw [hval]
    exact contMDiffAt_extChartAt (I := 𝓘(ℂ, E)) (x := (1 : H)) (n := ∞)
  have hF_cmd : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) ∞ F (z₀, e 1) :=
    he_cmd.comp (z₀, e 1) hinner
  have hF_cd : ContDiffAt ℂ ∞ F (z₀, e 1) := by
    have h2 := (contMDiffAt_iff.mp hF_cmd).2
    simp only [extChartAt_prod, extChartAt_model_space_eq_id,
      ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ,
      PartialEquiv.refl_coe, Function.id_comp] at h2
    exact h2
  have hcd : ContDiffAt ℂ ∞ (fun z : ℂ => fderiv ℂ (fun y : E => F (z, y)) (e 1)) z₀ :=
    hF_cd.fderiv (g := fun _ : ℂ => e 1) contDiffAt_const (m := ∞) (by simp)
  have heq : ∀ z : ℂ, Ad (E := E) (f z) = fderiv ℂ (fun y : E => F (z, y)) (e 1) := by
    intro z
    have hfz1 : f z * (1 : H) * (f z)⁻¹ = 1 := by simp
    unfold Ad mfderiv
    simp only [conjAct_mdifferentiableAt (E := E) (f z) 1, ↓reduceIte,
      extChartAt_coe, modelWithCornersSelf_coe]
    have hch : chartAt E (f z * (1 : H) * (f z)⁻¹) = e := by rw [hfz1]
    change fderivWithin ℂ (chartAt E (f z * 1 * (f z)⁻¹) ∘ (fun x : H => f z * x * (f z)⁻¹) ∘
        e.symm) (Set.range (𝓘(ℂ, E))) (e 1) = fderiv ℂ (fun y : E => F (z, y)) (e 1)
    rw [hch, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rfl
  simpa [heq] using hcd.differentiableAt (by simp)

omit [FiniteDimensional ℂ E] in
private theorem Ad_comp_contMDiff {f : ℂ → H} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ f) :
    Differentiable ℂ (fun z : ℂ => Ad (E := E) (f z)) :=
  fun z₀ => Ad_comp_differentiableAt (E := E) (hf z₀)

omit [FiniteDimensional ℂ E] in
private theorem leftLogDeriv_differentiable {h : ℂ → H}
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ h) :
    Differentiable ℂ (fun z : ℂ => mfdC (E := E) (fun u : ℂ => h z * (h u)⁻¹) z 1) := by
  intro z₀
  let e : OpenPartialHomeomorph H E := chartAt E (1 : H)
  let F : ℂ × ℂ → E := fun p => e (h p.1 * (h p.2)⁻¹)
  have hinner : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, E) ∞
      (fun p : ℂ × ℂ => h p.1 * (h p.2)⁻¹) (z₀, z₀) :=
    ((hh z₀).comp (z₀, z₀) contMDiffAt_fst).mul
      ((hh z₀).comp (z₀, z₀) contMDiffAt_snd).inv
  have hval : h z₀ * (h z₀)⁻¹ = 1 := mul_inv_cancel _
  have he_cmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e (h z₀ * (h z₀)⁻¹) := by
    rw [hval]
    exact contMDiffAt_extChartAt (I := 𝓘(ℂ, E)) (x := (1 : H)) (n := ∞)
  have hF_cmd : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, E) ∞ F (z₀, z₀) :=
    he_cmd.comp (z₀, z₀) hinner
  have hF_cd : ContDiffAt ℂ ∞ F (z₀, z₀) := by
    have h2 := (contMDiffAt_iff.mp hF_cmd).2
    simp only [extChartAt_prod, extChartAt_model_space_eq_id,
      ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ,
      PartialEquiv.refl_coe, Function.id_comp] at h2
    convert h2
    all_goals rfl
  have hcd : ContDiffAt ℂ ∞ (fun z : ℂ => fderiv ℂ (fun u : ℂ => F (z, u)) z) z₀ :=
    hF_cd.fderiv contDiffAt_id (m := ∞) (by simp)
  have heq : ∀ z : ℂ,
      mfdC (E := E) (fun u : ℂ => h z * (h u)⁻¹) z 1 =
      fderiv ℂ (fun u : ℂ => F (z, u)) z 1 := by
    intro z
    have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun u : ℂ => h z * (h u)⁻¹) z :=
      (contMDiff_const.mul hh.inv).mdifferentiable (by simp) z
    have hzz : h z * (h z)⁻¹ = 1 := mul_inv_cancel _
    have hch : chartAt E (h z * (h z)⁻¹) = e := by rw [hzz]
    unfold mfdC mfderiv
    simp only [hmd, ↓reduceIte, extChartAt_coe, modelWithCornersSelf_coe]
    change fderivWithin ℂ (chartAt E (h z * (h z)⁻¹) ∘ (fun u : ℂ => h z * (h u)⁻¹) ∘ id)
        (Set.range (𝓘(ℂ, ℂ))) z 1 = fderiv ℂ (fun u : ℂ => F (z, u)) z 1
    rw [hch, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rfl
  have hd : DifferentiableAt ℂ (fun z : ℂ => fderiv ℂ (fun u : ℂ => F (z, u)) z 1) z₀ :=
    (hcd.differentiableAt (by simp)).clm_apply (differentiableAt_const 1)
  simpa [heq] using hd

private theorem circleIntegral_inv_sq_comp_inv {a : ℂ → ℂ} (ha : Differentiable ℂ a) :
    (∮ z in C(0, 1), (z⁻¹) ^ 2 * a z⁻¹) = 0 := by
  have ha0 : (∮ w in C(0, 1), a w) = 0 :=
    ha.diffContOnCl.circleIntegral_eq_zero zero_le_one
  have hcongr : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ • (((circleMap 0 1 θ)⁻¹) ^ 2 * a (circleMap 0 1 θ)⁻¹) =
      deriv (circleMap 0 1) (-θ) • a (circleMap 0 1 (-θ)) := by
    intro θ
    rw [deriv_circleMap, deriv_circleMap, circleMap_zero, circleMap_zero]
    simp only [smul_eq_mul, one_mul, Complex.ofReal_one, Complex.ofReal_neg, neg_mul]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    rw [show (2 : ℕ) * -((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_add]
    have hcancel : Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) *
            a (Complex.exp (-((θ : ℂ) * Complex.I))))
        = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) *
            (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I *
              a (Complex.exp (-((θ : ℂ) * Complex.I)))) := by ring
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.I *
            a (Complex.exp (-((θ : ℂ) * Complex.I))) := by rw [hcancel, one_mul]
  unfold circleIntegral
  simp_rw [hcongr]
  rw [intervalIntegral.integral_comp_neg (f := fun θ : ℝ =>
    deriv (circleMap 0 1) θ • a (circleMap 0 1 θ))]
  simp only [neg_zero]
  have hper : Function.Periodic
      (fun θ : ℝ => deriv (circleMap 0 1) θ • a (circleMap 0 1 θ)) (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap, periodic_circleMap 0 1 θ]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add] at hshift
  rw [hshift]
  exact ha0

omit [FiniteDimensional ℂ E] in
private theorem mfderiv_mul_one_one :
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) (fun p : H × H => p.1 * p.2) (1, 1) =
    ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E := by
  let L : E × E →L[ℂ] E :=
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) (fun p : H × H => p.1 * p.2) (1, 1)
  have hm : MDifferentiableAt (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E)
      (fun p : H × H => p.1 * p.2) (1, 1) :=
    (contMDiff_mul (I := 𝓘(ℂ, E)) (n := ∞) (G := H)).mdifferentiable (by simp) (1, 1)
  have h1 : ∀ u : E, L (u, 0) = u := by
    intro u
    have hinl : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E))
        (fun x : H => (x, (1 : H))) 1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hcomp := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E).prod 𝓘(ℂ, E))
      (I'' := 𝓘(ℂ, E)) (g := fun p : H × H => p.1 * p.2) (f := fun x : H => (x, (1 : H)))
      (1 : H) hm hinl
    have hid : ((fun p : H × H => p.1 * p.2) ∘ fun x : H => (x, (1 : H))) = id := by
      ext x; simp
    have hdinl : (mfderiv 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E))
        (fun x : H => (x, (1 : H))) 1 : E →L[ℂ] E × E) u = (u, 0) := by
      have := mfderiv_prodMk (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
        (mdifferentiableAt_id (x := (1 : H))) (mdifferentiableAt_const (c := (1 : H)))
      rw [mfderiv_id, mfderiv_const] at this
      exact congrArg (fun f : E →L[ℂ] E × E => f u) this
    rw [← hdinl]
    exact (congrArg (fun f : E →L[ℂ] E => f u) hcomp).symm.trans (by rw [hid, mfderiv_id]; rfl)
  have h2 : ∀ v : E, L (0, v) = v := by
    intro v
    have hinr : MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E))
        (fun y : H => ((1 : H), y)) 1 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have hcomp := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E).prod 𝓘(ℂ, E))
      (I'' := 𝓘(ℂ, E)) (g := fun p : H × H => p.1 * p.2) (f := fun y : H => ((1 : H), y))
      (1 : H) hm hinr
    have hid : ((fun p : H × H => p.1 * p.2) ∘ fun y : H => ((1 : H), y)) = id := by
      ext y; simp
    have hdinr : (mfderiv 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, E))
        (fun y : H => ((1 : H), y)) 1 : E →L[ℂ] E × E) v = (0, v) := by
      have := mfderiv_prodMk (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
        (mdifferentiableAt_const (c := (1 : H))) (mdifferentiableAt_id (x := (1 : H)))
      rw [mfderiv_const, mfderiv_id] at this
      exact congrArg (fun f : E →L[ℂ] E × E => f v) this
    rw [← hdinr]
    exact (congrArg (fun f : E →L[ℂ] E => f v) hcomp).symm.trans (by rw [hid, mfderiv_id]; rfl)
  ext ⟨u, v⟩
  have hsplit : (u, v) = (u, (0 : E)) + ((0 : E), v) := by ext <;> simp
  change L (u, v) = u + v
  rw [hsplit, map_add, h1 u, h2 v]

omit [FiniteDimensional ℂ E] in
private theorem mfderiv_mul_at_one {α β : ℂ → H} {z : ℂ}
    (hα : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) α z)
    (hβ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) β z)
    (hα1 : α z = 1) (hβ1 : β z = 1) :
    mfdC (E := E) (fun u => α u * β u) z 1 =
      mfdC (E := E) α z 1 + mfdC (E := E) β z 1 := by
  have hm : MDifferentiableAt (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E)
      (fun p : H × H => p.1 * p.2) (α z, β z) :=
    (contMDiff_mul (I := 𝓘(ℂ, E)) (n := ∞) (G := H)).mdifferentiable (by simp) (α z, β z)
  have hcomp := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E).prod 𝓘(ℂ, E))
    (I'' := 𝓘(ℂ, E)) (g := fun p : H × H => p.1 * p.2) (f := fun u => (α u, β u)) z hm
    (hα.prodMk hβ)
  have hmul := mfderiv_mul_one_one (E := E) (H := H)
  have hcomp1 := congrArg (fun f : ℂ →L[ℂ] E => f (1 : ℂ)) hcomp
  rw [hα1, hβ1] at hcomp1
  have hpair : (mfderiv 𝓘(ℂ, ℂ) (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (fun u => (α u, β u)) z :
      ℂ →L[ℂ] E × E) (1 : ℂ) = (mfdC (E := E) α z 1, mfdC (E := E) β z 1) :=
    congrArg (fun f : ℂ →L[ℂ] E × E => f (1 : ℂ)) (mfderiv_prodMk hα hβ)
  have hstep : mfdC (E := E) (fun u => α u * β u) z 1 =
      (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E) (fun p : H × H => p.1 * p.2) (1, 1) :
        E × E →L[ℂ] E)
      ((mfderiv 𝓘(ℂ, ℂ) (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (fun u => (α u, β u)) z :
        ℂ →L[ℂ] E × E) (1 : ℂ)) := hcomp1
  rw [hstep, hmul, hpair]
  rfl

private theorem eq_zero_of_entire_neg_pow {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u₀ u₁ : ℂ → F} {k : ℕ} (hk : 0 < k)
    (hu₀ : Differentiable ℂ u₀) (hu₁ : Differentiable ℂ u₁)
    (hrel : ∀ z : ℂ, z ≠ 0 → u₁ z = z ^ (-(k : ℤ)) • u₀ z⁻¹) :
    ∀ z : ℂ, u₁ z = 0 := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hu₀.continuous.continuousOn
  have hM₀_nonneg : 0 ≤ M₀ := by
    have := hM₀ 0 (Metric.mem_closedBall_self zero_le_one)
    exact le_trans (norm_nonneg _) this
  have hbound_out : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖u₁ z‖ ≤ M₀ / ‖z‖ := by
    intro z hz
    have hzn : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    have hinv_mem : z⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ hz
    have hu0_bd : ‖u₀ z⁻¹‖ ≤ M₀ := hM₀ z⁻¹ hinv_mem
    have hnorm_eq : ‖u₁ z‖ = ‖z‖ ^ (-(k : ℤ)) * ‖u₀ z⁻¹‖ := by
      rw [hrel z hzn, norm_smul, norm_zpow]
    have hpow_le : ‖z‖ ^ (-(k : ℤ)) ≤ ‖z‖⁻¹ := by
      rw [zpow_neg, zpow_natCast]
      have hk1 : 1 ≤ k := hk
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hz) (by
        calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖z‖ ^ k := pow_le_pow_right₀ hz hk1)
    rw [hnorm_eq, div_eq_mul_inv, mul_comm M₀ ‖z‖⁻¹]
    exact mul_le_mul hpow_le hu0_bd (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hu₁.continuous.continuousOn
  have hb : Bornology.IsBounded (Set.range u₁) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max M₀ M₁, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ 1
    · exact le_trans (hM₁ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
        (le_max_right _ _)
    · push Not at hz
      have h1 : ‖u₁ z‖ ≤ M₀ / ‖z‖ := hbound_out z (le_of_lt hz)
      have h2 : M₀ / ‖z‖ ≤ M₀ := div_le_self hM₀_nonneg (le_of_lt hz)
      exact le_trans (le_trans h1 h2) (le_max_left _ _)
  obtain ⟨c, hc⟩ := hu₁.exists_eq_const_of_bounded hb
  have hc0 : c = 0 := by
    by_contra hne
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    let R : ℝ := max 1 (M₀ / ‖c‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_nonneg : 0 ≤ R := le_trans zero_le_one hR1
    have hR2 : M₀ / ‖c‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hbd := hbound_out (R : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hR_nonneg])
    rw [congrFun hc (R : ℂ), Function.const_apply, Complex.norm_real,
      Real.norm_of_nonneg hR_nonneg] at hbd
    have hlt : M₀ / R < ‖c‖ := by
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
      rw [div_lt_iff₀ hRpos]
      calc M₀ = ‖c‖ * (M₀ / ‖c‖) := by field_simp [ne_of_gt hcpos]
        _ < ‖c‖ * R := mul_lt_mul_of_pos_left hR2 hcpos
    linarith
  intro z
  rw [congrFun hc z, Function.const_apply, hc0]

private theorem not_nilpotent_of_exp_eq_one {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {N : A} (hN : N ≠ 0) (hexp : NormedSpace.exp N = 1) :
    ¬ IsNilpotent N := by
  rintro ⟨k, hk⟩
  have hsum : NormedSpace.exp N = ∑ j ∈ Finset.range k, (Nat.factorial j : ℂ)⁻¹ • N ^ j := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_eq_sum fun j hj => ?_
    have hkj : k ≤ j := by
      simp only [Finset.mem_range, not_lt] at hj
      exact hj
    have : N ^ j = 0 := pow_eq_zero_of_le hkj hk
    rw [this, smul_zero]
  have hk2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k
    · simp at hk
      exact hN (by
        have h1 : (1 : A) = 0 := by simpa using hk
        exact (one_mul N).symm.trans (by rw [h1, zero_mul]))
    · simp at hk
      exact hN hk
  rw [hexp] at hsum
  have htail : ∑ j ∈ Finset.range (k - 1), (Nat.factorial (j + 1) : ℂ)⁻¹ • N ^ (j + 1) = 0 := by
    have hsplit : ∑ j ∈ Finset.range k, (Nat.factorial j : ℂ)⁻¹ • N ^ j =
        1 + ∑ j ∈ Finset.range (k - 1), (Nat.factorial (j + 1) : ℂ)⁻¹ • N ^ (j + 1) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [hk_eq, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit] at hsum
    exact add_left_cancel (a := (1 : A)) (by simpa using hsum.symm)
  let Q : A := ∑ j ∈ Finset.range (k - 2), (Nat.factorial (j + 2) : ℂ)⁻¹ • N ^ (j + 1)
  have hfac : N * (1 + Q) = 0 := by
    have hk_eq : k - 1 = (k - 2) + 1 := by omega
    rw [hk_eq, Finset.sum_range_succ'] at htail
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul] at htail
    have hQ : N * Q = ∑ j ∈ Finset.range (k - 2),
        (Nat.factorial (j + 2) : ℂ)⁻¹ • N ^ (j + 2) := by
      simp only [Q, Finset.mul_sum, mul_smul_comm, ← pow_succ']
    rw [mul_add, mul_one, hQ, add_comm]
    exact htail
  have hQ_nilp : IsNilpotent Q := by
    have hcomm : Commute N Q := by
      apply Commute.sum_right
      intro j _
      exact (Commute.refl N).pow_right (j + 1) |>.smul_right _
    have hQ_eq : Q = N * (∑ j ∈ Finset.range (k - 2),
        (Nat.factorial (j + 2) : ℂ)⁻¹ • N ^ j) := by
      simp only [Q, Finset.mul_sum, mul_smul_comm, ← pow_succ']
    refine ⟨k, ?_⟩
    rw [hQ_eq]
    have hc : Commute N (∑ j ∈ Finset.range (k - 2),
        (Nat.factorial (j + 2) : ℂ)⁻¹ • N ^ j) := by
      apply Commute.sum_right
      intro j _
      exact (Commute.refl N).pow_right j |>.smul_right _
    rw [hc.mul_pow, hk, zero_mul]
  have hunit : IsUnit (1 + Q) := hQ_nilp.isUnit_one_add
  exact hN (hunit.mul_right_cancel (by simpa using hfac))

private theorem exists_nonzero_eigenvalue_of_not_nilpotent
    {M : E →L[ℂ] E} (hnn : ¬ IsNilpotent M) :
    ∃ (μ : ℂ) (v : E), μ ≠ 0 ∧ v ≠ 0 ∧ M v = μ • v := by
  let f : Module.End ℂ E := M.toLinearMap
  have hchar_ne : f.charpoly ≠ Polynomial.X ^ (Module.finrank ℂ E) := by
    intro heq
    apply hnn
    refine ⟨Module.finrank ℂ E, ?_⟩
    have hch := LinearMap.aeval_self_charpoly f
    rw [heq, map_pow, Polynomial.aeval_X] at hch
    have hpow : ∀ k : ℕ, ∀ x : E, (M ^ k) x = (f ^ k) x := fun k x => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change M ((M ^ k) x) = f ((f ^ k) x)
        rw [ih]
        rfl
    exact ContinuousLinearMap.ext fun x => (hpow _ x).trans (by
      simpa [f] using congrArg (fun g : Module.End ℂ E => g x) hch)
  have hdeg : f.charpoly.natDegree = Module.finrank ℂ E := LinearMap.charpoly_natDegree f
  have hmonic : f.charpoly.Monic := LinearMap.charpoly_monic f
  have hsplit : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
  obtain ⟨μ, hμ_root, hμ_ne⟩ : ∃ μ : ℂ, f.charpoly.IsRoot μ ∧ μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hchar_ne
    have hprod := hsplit.eq_prod_roots_of_monic hmonic
    have hzeros : ∀ r ∈ f.charpoly.roots, r = 0 := fun r hr =>
      hall r (Polynomial.isRoot_of_mem_roots hr)
    have hcard : f.charpoly.roots.card = Module.finrank ℂ E := by
      rw [← hdeg, Polynomial.splits_iff_card_roots.mp hsplit]
    rw [hprod]
    have hrepl : f.charpoly.roots = Multiset.replicate (Module.finrank ℂ E) 0 := by
      rw [← hcard]
      exact Multiset.eq_replicate_card.mpr hzeros
    rw [hrepl, Multiset.map_replicate, Multiset.prod_replicate]
    simp
  have hev : Module.End.HasEigenvalue f μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr hμ_root
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  exact ⟨μ, v, hμ_ne, hv.2, hv.apply_eq_smul⟩

private theorem no_holomorphic_section_complexLie
    (φ : ℂˣ →* H) (hφ_inj : Function.Injective φ) (hφ_hol : IsHolomorphicHom (E := E) φ) :
    ¬ HasRegularSection φ (fun h => ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ h) := by
  let : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  intro hs
  obtain ⟨h₀, h₁, hh₀, hh₁, hov⟩ := overlap_of_section hs
  rcases hφ_hol with ⟨ψ, hψ_hol, hψ_eq⟩
  have hψ_mul : ∀ {z w : ℂ}, z ≠ 0 → w ≠ 0 → ψ (z * w) = ψ z * ψ w := by
    intro z w hz hw
    have : z * w = ((Units.mk0 z hz * Units.mk0 w hw : ℂˣ) : ℂ) := rfl
    rw [this, hψ_eq, map_mul, ← hψ_eq, ← hψ_eq]
    simp only [Units.val_mk0]
  have hψ_inv : ∀ {z : ℂ}, z ≠ 0 → ψ z⁻¹ = (ψ z)⁻¹ := by
    intro z hz
    have : z⁻¹ = (((Units.mk0 z hz)⁻¹ : ℂˣ) : ℂ) := rfl
    rw [this, hψ_eq, map_inv, ← hψ_eq]
    simp only [Units.val_mk0]
  have hψ_one : ψ 1 = 1 := by
    change ψ ((1 : ℂˣ) : ℂ) = 1
    rw [hψ_eq, map_one]
  let ρ : ℂ → (E →L[ℂ] E) := fun z => Ad (E := E) (ψ z)
  have hρ_mul : ∀ {z w : ℂ}, z ≠ 0 → w ≠ 0 → ρ (z * w) = ρ z * ρ w := by
    intro z w hz hw
    change Ad (E := E) (ψ (z * w)) = (Ad (E := E) (ψ z)).comp (Ad (E := E) (ψ w))
    rw [hψ_mul hz hw, Ad_mul]
  have hρ_one : ρ 1 = 1 := by
    change Ad (E := E) (ψ 1) = ContinuousLinearMap.id ℂ E
    rw [hψ_one, Ad_one]
  have hρ_diff : DifferentiableOn ℂ ρ {z : ℂ | z ≠ 0} := fun z hz =>
    (Ad_comp_differentiableAt (E := E)
      (hψ_hol.contMDiffAt (isOpen_ne.mem_nhds hz))).differentiableWithinAt
  let α : ℂ → (E →L[ℂ] E) := fun t => ρ (Complex.exp t)
  have hα_diff : Differentiable ℂ α := fun t =>
    ((hρ_diff (Complex.exp t) (Complex.exp_ne_zero t)).differentiableAt
      (isOpen_ne.mem_nhds (Complex.exp_ne_zero t))).comp t Complex.differentiableAt_exp
  let M : E →L[ℂ] E := deriv α 0
  have hα_exp : ∀ t : ℂ, α t = NormedSpace.exp (t • M) := by
    have hα_add : ∀ t s : ℂ, α (t + s) = α t * α s := fun t s => by
      simp only [α, Complex.exp_add]
      exact hρ_mul (Complex.exp_ne_zero t) (Complex.exp_ne_zero s)
    have hα_deriv : ∀ t : ℂ, HasDerivAt α (α t * M) t := fun t => by
      have h0 : HasDerivAt α M 0 := (hα_diff 0).hasDerivAt
      have hsub : HasDerivAt (fun u : ℂ => (-t) + u) 1 t := (hasDerivAt_id t).const_add (-t)
      have h0' : HasDerivAt α M ((-t) + t) := by simpa [neg_add_cancel] using h0
      have hshift : HasDerivAt (fun u : ℂ => α (u - t)) M t := by
        simpa [one_smul, Function.comp_def, sub_eq_add_neg, add_comm] using h0'.scomp t hsub
      have hmul : HasDerivAt (fun u : ℂ => α t * α (u - t)) (α t * M) t := by
        have hc := (hasDerivAt_const t (α t)).clm_comp hshift
        simp only [ContinuousLinearMap.zero_comp, zero_add] at hc
        exact hc
      refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      have := hα_add t (u - t)
      simpa [add_sub_cancel] using this
    let β : ℂ → (E →L[ℂ] E) := fun t => α t * NormedSpace.exp ((-t) • M)
    have hβ_deriv : ∀ t : ℂ, HasDerivAt β 0 t := fun t => by
      have h1 := hα_deriv t
      have hneg : HasDerivAt (fun u : ℂ => -u) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun u : ℂ => NormedSpace.exp ((-u) • M))
          (-(M * NormedSpace.exp ((-t) • M))) t := by
        simpa [neg_one_smul, Function.comp_def] using
          (hasDerivAt_exp_smul_const' M (-t)).scomp t hneg
      have hprod := h1.clm_comp h2
      have hzero : (α t * M).comp (NormedSpace.exp ((-t) • M)) +
          (α t).comp (-(M * NormedSpace.exp ((-t) • M))) = 0 := by
        change (α t * M) * NormedSpace.exp ((-t) • M) +
          α t * -(M * NormedSpace.exp ((-t) • M)) = 0
        rw [mul_neg, mul_assoc, add_neg_cancel]
      rw [hzero] at hprod
      exact hprod
    have hβ_const : ∀ t : ℂ, β t = β 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hβ_deriv s).differentiableAt)
        (fun s => (hβ_deriv s).deriv) t 0
    intro t
    have h0 : β 0 = 1 := by simp [β, α, hρ_one, NormedSpace.exp_zero]
    have ht : α t * NormedSpace.exp ((-t) • M) = 1 := (hβ_const t).trans h0
    calc α t
        = α t * (NormedSpace.exp ((-t) • M) * NormedSpace.exp (t • M)) := by
          rw [← NormedSpace.exp_add_of_commute
            (((Commute.refl M).smul_left (-t)).smul_right t)]
          simp [NormedSpace.exp_zero]
      _ = (α t * NormedSpace.exp ((-t) • M)) * NormedSpace.exp (t • M) :=
          (mul_assoc _ _ _).symm
      _ = NormedSpace.exp (t • M) := by rw [ht, one_mul]
  have hexp_2pi : NormedSpace.exp (((2 * Real.pi : ℝ) * Complex.I) • M) = 1 := by
    rw [← hα_exp]
    simp [α, Complex.exp_two_pi_mul_I, hρ_one]
  by_cases hM : M = 0
  · -- Case 2: `Ad (ψ z) = 1` for all `z ≠ 0`
    have hAd_ψ : ∀ (z : ℂ) (hz : z ≠ 0), Ad (E := E) (ψ z) = 1 := by
      intro z hz
      let t : ℂ := Complex.log z
      have ht : Complex.exp t = z := Complex.exp_log hz
      change ρ z = 1
      rw [← ht]
      change α t = 1
      rw [hα_exp t, hM, smul_zero, NormedSpace.exp_zero]
    let dψ1 : E := mfdC (E := E) ψ 1 1
    have hdψ1_ne : dψ1 ≠ 0 := by
      intro hd0
      have hψ_exp_cmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ∞ (fun t : ℂ => ψ (Complex.exp t)) :=
        hψ_hol.comp_contMDiff Complex.contDiff_exp.contMDiff fun t => Complex.exp_ne_zero t
      have hmf0 : ∀ t : ℂ, mfdC (E := E) (fun s : ℂ => ψ (Complex.exp s)) t = 0 := by
        intro t
        have hrel : (fun s : ℂ => ψ (Complex.exp s)) =
            (fun x : H => ψ (Complex.exp t) * x) ∘ (fun s : ℂ => ψ (Complex.exp (s - t))) := by
          ext s
          rw [Function.comp_apply, ← hψ_mul (Complex.exp_ne_zero t) (Complex.exp_ne_zero (s - t)),
            ← Complex.exp_add, add_sub_cancel]
        have hleft_md : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E)
            (fun x : H => ψ (Complex.exp t) * x) (ψ (Complex.exp (t - t))) :=
          (contMDiff_const.mul (contMDiff_id (I := 𝓘(ℂ, E)) (n := ∞))).mdifferentiable (by simp) _
        have hsub_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
            (fun s : ℂ => ψ (Complex.exp (s - t))) t :=
          (hψ_exp_cmd.comp (contDiff_id.sub contDiff_const).contMDiff).mdifferentiable (by simp) t
        have hcomp_t := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
          (g := fun x : H => ψ (Complex.exp t) * x) (f := fun s : ℂ => ψ (Complex.exp (s - t)))
          t hleft_md hsub_md
        have hexp0 : mfdC (E := E) (fun s : ℂ => ψ (Complex.exp (s - t))) t = 0 := by
          have hc1 := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, E))
            (g := ψ) (f := fun s : ℂ => Complex.exp (s - t)) t (by
              have h1ne : (1 : ℂ) ≠ 0 := one_ne_zero
              simpa [sub_self, Complex.exp_zero] using
                (hψ_hol.contMDiffAt (isOpen_ne.mem_nhds h1ne)).mdifferentiableAt (by simp))
            (((Complex.contDiff_exp (n := ∞)).comp
              (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiable (by simp) t)
          have h10 : mfdC (E := E) ψ 1 = 0 := by
            apply ContinuousLinearMap.ext
            intro c
            have := map_smul (mfdC (E := E) ψ 1) c (1 : ℂ)
            simp [dψ1, hd0] at this
            simpa using this
          have hc1' := hc1
          apply ContinuousLinearMap.ext
          intro c
          have hsub0 : Complex.exp (t - t) = 1 := by simp
          have happ := congrArg (fun f : ℂ →L[ℂ] E => f c) hc1'
          rw [hsub0] at happ
          exact happ.trans (by
            have h0v : (mfdC (E := E) ψ 1)
                ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun s => Complex.exp (s - t)) t : ℂ →L[ℂ] ℂ) c) =
                0 := by
              rw [h10]; rfl
            exact h0v)
        rw [mfdC, hrel, hcomp_t]
        apply ContinuousLinearMap.ext
        intro c
        have hc0 : (mfdC (E := E) (fun s : ℂ => ψ (Complex.exp (s - t))) t) c = 0 := by
          rw [hexp0]; rfl
        exact (congrArg (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : H => ψ (Complex.exp t) * x)
          (ψ (Complex.exp (t - t)))) hc0).trans (map_zero _)
      have hloc_const : IsLocallyConstant (fun t : ℂ => ψ (Complex.exp t)) := by
        rw [IsLocallyConstant.iff_exists_open]
        intro t₀
        let e : OpenPartialHomeomorph H E := chartAt E (ψ (Complex.exp t₀))
        let U : Set ℂ := (fun t : ℂ => ψ (Complex.exp t)) ⁻¹' e.source
        have hU_open : IsOpen U := e.open_source.preimage hψ_exp_cmd.continuous
        have ht0_mem : t₀ ∈ U := mem_chart_source E _
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open t₀ ht0_mem
        refine ⟨Metric.ball t₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, ?_⟩
        intro t ht
        have hg_diff : ∀ s ∈ Metric.ball t₀ r,
            fderiv ℂ (e ∘ fun u : ℂ => ψ (Complex.exp u)) s = 0 := by
          intro s hs
          have hsmem : ψ (Complex.exp s) ∈ e.source := hr_sub hs
          have hmd := hψ_exp_cmd.mdifferentiable (by simp) s
          have he_md : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (ψ (Complex.exp s)) :=
            (contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) (x := ψ (Complex.exp t₀))
              (x' := ψ (Complex.exp s)) (n := ∞) hsmem).mdifferentiableAt (by simp)
          have hcomp := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
            s he_md hmd
          rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) (fun u : ℂ => ψ (Complex.exp u)) s = 0
            from hmf0 s, ContinuousLinearMap.comp_zero] at hcomp
          rw [mfderiv_eq_fderiv] at hcomp
          exact hcomp
        have he_eq : e (ψ (Complex.exp t)) = e (ψ (Complex.exp t₀)) := by
          have hc := (convex_ball t₀ r).is_const_of_fderivWithin_eq_zero
            (fun s hs => by
              have hsmem : ψ (Complex.exp s) ∈ e.source := hr_sub hs
              have hmd := hψ_exp_cmd.mdifferentiable (by simp) s
              have he_md := (contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) (x := ψ (Complex.exp t₀))
                (x' := ψ (Complex.exp s)) (n := ∞) hsmem).mdifferentiableAt (by simp)
              have := (he_md.comp s hmd).differentiableAt
              exact this.differentiableWithinAt)
            (fun s hs => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hs]
              exact hg_diff s hs)
            (Metric.mem_ball_self hr_pos) ht
          simpa [e, extChartAt_coe] using hc.symm
        exact e.injOn (hr_sub ht) ht0_mem he_eq
      have h1eq : ψ (Complex.exp 1) = ψ (Complex.exp 0) :=
        hloc_const.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ 0)
      rw [Complex.exp_zero, hψ_one] at h1eq
      have hphi : φ (Units.mk0 (Complex.exp 1) (Complex.exp_ne_zero 1)) = φ 1 := by
        rw [← hψ_eq, ← hψ_eq]
        simpa [hψ_one] using h1eq
      have hu := hφ_inj hphi
      have he1 : Complex.exp 1 = 1 := congrArg Units.val hu
      have hre : Real.exp 1 = 1 := by
        rw [← Complex.exp_ofReal_re, show ((1 : ℝ) : ℂ) = 1 by norm_cast]
        exact congrArg Complex.re he1
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    obtain ⟨ℓ, _, hℓ_dψ1⟩ := exists_dual_vector ℂ dψ1 (norm_ne_zero_iff.mpr hdψ1_ne)
    let ℓ' : E →L[ℂ] ℂ := (‖dψ1‖ : ℂ)⁻¹ • ℓ
    have hℓ'_one : ℓ' dψ1 = 1 := by
      simp only [ℓ', smul_apply, hℓ_dψ1, smul_eq_mul]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdψ1_ne))
    let ω₀ : ℂ → E := fun w => mfdC (E := E) (fun u : ℂ => h₀ w * (h₀ u)⁻¹) w 1
    let ω₁ : ℂ → E := fun z => mfdC (E := E) (fun u : ℂ => h₁ z * (h₁ u)⁻¹) z 1
    let a : ℂ → ℂ := fun w => ℓ' (ω₀ w)
    let b : ℂ → ℂ := fun z => ℓ' (ω₁ z)
    have ha_diff : Differentiable ℂ a :=
      ℓ'.differentiable.comp (leftLogDeriv_differentiable (E := E) hh₀)
    have hb_diff : Differentiable ℂ b :=
      ℓ'.differentiable.comp (leftLogDeriv_differentiable (E := E) hh₁)
    have hkey : ∀ z : ℂ, z ≠ 0 → b z + (z⁻¹) ^ 2 * a z⁻¹ = z⁻¹ := by
      intro z hz
      have hfac : ∀ᶠ u in 𝓝 z,
          h₀ z⁻¹ * (h₀ u⁻¹)⁻¹ =
          (ψ z * (h₁ z * (h₁ u)⁻¹) * (ψ z)⁻¹) * ψ (z * u⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with u hu
        have h0z : h₀ z⁻¹ = ψ z * h₁ z := by rw [hov z hz, ← hψ_eq]; simp only [Units.val_mk0]
        have h0u : h₀ u⁻¹ = ψ u * h₁ u := by rw [hov u hu, ← hψ_eq]; simp only [Units.val_mk0]
        rw [h0z, h0u, hψ_mul hz (inv_ne_zero hu), hψ_inv hu]
        group
      have hlhs_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
          (fun v : ℂ => h₀ z⁻¹ * (h₀ v)⁻¹) z⁻¹ :=
        (contMDiff_const.mul hh₀.inv).mdifferentiable (by simp) z⁻¹
      have hinv_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂ => u⁻¹) z :=
        (differentiableAt_inv hz).mdifferentiableAt
      have hlhs_eq : mfdC (E := E) (fun u : ℂ => h₀ z⁻¹ * (h₀ u⁻¹)⁻¹) z 1 =
          -((z⁻¹) ^ 2) • ω₀ z⁻¹ := by
        have hc := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, E))
          (g := fun v : ℂ => h₀ z⁻¹ * (h₀ v)⁻¹) (f := fun u : ℂ => u⁻¹) z hlhs_md hinv_md
        have hdi : mfdCC (fun u : ℂ => u⁻¹) z 1 = -(z⁻¹) ^ 2 := by
          rw [mfdCC, mfderiv_eq_fderiv, show fderiv ℂ (fun u : ℂ => u⁻¹) z 1 =
            deriv (fun u : ℂ => u⁻¹) z from rfl, deriv_inv]
          ring
        calc mfdC (E := E) (fun u : ℂ => h₀ z⁻¹ * (h₀ u⁻¹)⁻¹) z 1
            = mfdC (E := E) (fun v : ℂ => h₀ z⁻¹ * (h₀ v)⁻¹) z⁻¹
                (mfdCC (fun u : ℂ => u⁻¹) z 1) :=
              congrArg (fun f : ℂ →L[ℂ] E => f 1) hc
          _ = -((z⁻¹) ^ 2) • ω₀ z⁻¹ := by
              rw [hdi]
              have hsm := map_smul
                (mfdC (E := E) (fun v : ℂ => h₀ z⁻¹ * (h₀ v)⁻¹) z⁻¹) (-(z⁻¹) ^ 2) (1 : ℂ)
              rw [smul_eq_mul, mul_one] at hsm
              exact hsm
      let αu : ℂ → H := fun u => ψ z * (h₁ z * (h₁ u)⁻¹) * (ψ z)⁻¹
      let βu : ℂ → H := fun u => ψ (z * u⁻¹)
      have hα_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) αu z :=
        ((conjAct_contMDiff (E := E) (ψ z)).comp (contMDiff_const.mul hh₁.inv)).mdifferentiable
          (by simp) z
      have hβ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) βu z := by
        have hm1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂ => z * u⁻¹) z :=
          ((differentiableAt_const z).mul (differentiableAt_inv hz)).mdifferentiableAt
        have hm2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ψ (z * z⁻¹) := by
          rw [mul_inv_cancel₀ hz]
          have h1ne : (1 : ℂ) ≠ 0 := one_ne_zero
          exact (hψ_hol.contMDiffAt (isOpen_ne.mem_nhds h1ne)).mdifferentiableAt (by simp)
        exact hm2.comp z hm1
      have hα1 : αu z = 1 := by simp [αu]
      have hβ1 : βu z = 1 := by simp [βu, mul_inv_cancel₀ hz, hψ_one]
      have hrhs_α : mfdC (E := E) αu z 1 = ω₁ z := by
        have hc := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E))
          (g := fun y : H => ψ z * y * (ψ z)⁻¹) (f := fun u : ℂ => h₁ z * (h₁ u)⁻¹) z
          (conjAct_mdifferentiableAt (E := E) (ψ z) (h₁ z * (h₁ z)⁻¹))
          ((contMDiff_const.mul hh₁.inv).mdifferentiable (by simp) z)
        have h1z : h₁ z * (h₁ z)⁻¹ = 1 := mul_inv_cancel _
        have hc1 := congrArg (fun f : ℂ →L[ℂ] E => f 1) hc
        rw [h1z] at hc1
        calc mfdC (E := E) αu z 1
            = Ad (E := E) (ψ z) (ω₁ z) := hc1
          _ = ω₁ z := by rw [hAd_ψ z hz]; rfl
      have hrhs_β : mfdC (E := E) βu z 1 = (-z⁻¹) • dψ1 := by
        have hm1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂ => z * u⁻¹) z :=
          ((differentiableAt_const z).mul (differentiableAt_inv hz)).mdifferentiableAt
        have hm2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ψ (z * z⁻¹) := by
          rw [mul_inv_cancel₀ hz]
          have h1ne : (1 : ℂ) ≠ 0 := one_ne_zero
          exact (hψ_hol.contMDiffAt (isOpen_ne.mem_nhds h1ne)).mdifferentiableAt (by simp)
        have hc := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, E))
          (g := ψ) (f := fun u : ℂ => z * u⁻¹) z hm2 hm1
        have hd : mfdCC (fun u : ℂ => z * u⁻¹) z 1 = -z⁻¹ := by
          rw [mfdCC, mfderiv_eq_fderiv, show fderiv ℂ (fun u : ℂ => z * u⁻¹) z 1 =
            deriv (fun u : ℂ => z * u⁻¹) z from rfl, deriv_const_mul z (differentiableAt_inv hz),
            deriv_inv]
          field_simp [hz]
        have hc1 := congrArg (fun f : ℂ →L[ℂ] E => f 1) hc
        rw [mul_inv_cancel₀ hz] at hc1
        calc mfdC (E := E) βu z 1
            = mfdC (E := E) ψ 1 (mfdCC (fun u : ℂ => z * u⁻¹) z 1) := hc1
          _ = (-z⁻¹) • dψ1 := by
              rw [hd]
              simpa [dψ1] using map_smul (mfdC (E := E) ψ 1) (-z⁻¹) (1 : ℂ)
      have hmeq : mfdC (E := E) (fun u : ℂ => h₀ z⁻¹ * (h₀ u⁻¹)⁻¹) z 1 =
          mfdC (E := E) (fun u : ℂ => αu u * βu u) z 1 :=
        congrArg (fun f : ℂ →L[ℂ] E => f 1) (Filter.EventuallyEq.mfderiv_eq hfac)
      rw [hlhs_eq, mfderiv_mul_at_one (E := E) hα_md hβ_md hα1 hβ1, hrhs_α, hrhs_β] at hmeq
      have hℓ_eq := congrArg ℓ' hmeq
      simp only [map_smul, map_add, smul_eq_mul, hℓ'_one, mul_one] at hℓ_eq
      change -((z⁻¹) ^ 2) * a z⁻¹ = b z + -z⁻¹ at hℓ_eq
      linear_combination -hℓ_eq
    have hi_b : (∮ z in C(0, 1), b z) = 0 :=
      hb_diff.diffContOnCl.circleIntegral_eq_zero zero_le_one
    have hi_a : (∮ z in C(0, 1), (z⁻¹) ^ 2 * a z⁻¹) = 0 :=
      circleIntegral_inv_sq_comp_inv ha_diff
    have hi_inv : (∮ z in C(0, 1), z⁻¹) = (2 * Real.pi * Complex.I : ℂ) := by
      have := circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := (0 : ℂ)) (R := 1)
        (Metric.mem_ball_self zero_lt_one)
      simpa using this
    have hi_sum : (∮ z in C(0, 1), b z + (z⁻¹) ^ 2 * a z⁻¹) =
        (∮ z in C(0, 1), b z) + (∮ z in C(0, 1), (z⁻¹) ^ 2 * a z⁻¹) :=
      circleIntegral.integral_add
        ((hb_diff.continuous.continuousOn).circleIntegrable zero_le_one)
        ((((continuousOn_inv₀.mono (fun z hz h0 => by
            rw [Set.mem_singleton_iff] at h0; simp [h0] at hz)).pow 2).mul
          (ha_diff.continuous.comp_continuousOn (continuousOn_inv₀.mono (fun z hz h0 => by
            rw [Set.mem_singleton_iff] at h0; simp [h0] at hz)))).circleIntegrable zero_le_one)
    have hi_eq : (∮ z in C(0, 1), b z + (z⁻¹) ^ 2 * a z⁻¹) = (∮ z in C(0, 1), z⁻¹) :=
      circleIntegral.integral_congr zero_le_one fun z hz => hkey z (by
        intro h0; simp [h0] at hz)
    rw [hi_sum, hi_b, hi_a, add_zero, hi_inv] at hi_eq
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    exact hpi_ne hi_eq.symm
  · -- Case 1: `M ≠ 0`
    have hN_ne : ((2 * Real.pi : ℝ) * Complex.I) • M ≠ 0 := by
      refine smul_ne_zero ?_ hM
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    have hM_nn : ¬ IsNilpotent M := by
      intro hnil
      exact not_nilpotent_of_exp_eq_one hN_ne hexp_2pi (hnil.smul _)
    obtain ⟨μ, v, hμ_ne, hv_ne, hMv⟩ := exists_nonzero_eigenvalue_of_not_nilpotent hM_nn
    have hexp_ev : ∀ t : ℂ, NormedSpace.exp (t • M) v = Complex.exp (t * μ) • v := by
      intro t
      have hpow : ∀ j : ℕ, ((t • M) ^ j) v = (t * μ) ^ j • v := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ']
          change (t • M) (((t • M) ^ j) v) = (t * μ) ^ (j + 1) • v
          rw [ih, map_smul, smul_apply, hMv, smul_smul, pow_succ', smul_smul]
          congr 1; ring
      have htsum : NormedSpace.exp (t • M) =
          ∑' j : ℕ, (Nat.factorial j : ℂ)⁻¹ • (t • M) ^ j :=
        congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (t • M)
      have happ : NormedSpace.exp (t • M) v =
          ∑' j : ℕ, ((Nat.factorial j : ℂ)⁻¹ • (t • M) ^ j) v := by
        rw [htsum]
        exact (((NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • M)).hasSum.map
          (ContinuousLinearMap.apply ℂ E v)
          (ContinuousLinearMap.apply ℂ E v).continuous).tsum_eq).symm
      rw [happ]
      simp_rw [smul_apply, hpow, smul_smul]
      have hs_c : Summable (fun j : ℕ => (Nat.factorial j : ℂ)⁻¹ * (t * μ) ^ j) := by
        simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) (t * μ)
      rw [hs_c.tsum_smul_const v]
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simp [smul_eq_mul]
    have hμ_int : ∃ n : ℤ, μ = (n : ℂ) := by
      have h1 := hexp_ev ((2 * Real.pi : ℝ) * Complex.I)
      rw [hexp_2pi, one_apply_eq_self] at h1
      have heq1 : Complex.exp (((2 * Real.pi : ℝ) * Complex.I) * μ) = 1 :=
        smul_left_injective ℂ hv_ne (by simpa using h1.symm)
      rw [Complex.exp_eq_one_iff] at heq1
      rcases heq1 with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hpi : ((2 * Real.pi : ℝ) * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
      exact mul_left_cancel₀ hpi (by rw [hn]; push_cast; ring)
    rcases hμ_int with ⟨n, rfl⟩
    have hn_ne : n ≠ 0 := fun h => hμ_ne (by simp [h])
    have hρ_v : ∀ (z : ℂ), z ≠ 0 → ρ z v = z ^ n • v := by
      intro z hz
      let t : ℂ := Complex.log z
      have ht : Complex.exp t = z := Complex.exp_log hz
      rw [← ht]
      change α t v = (Complex.exp t) ^ n • v
      rw [hα_exp t, hexp_ev t, mul_comm, Complex.exp_int_mul]
    rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
    · -- Subcase 1a: `n < 0`
      let k : ℕ := (-n).toNat
      have hk_pos : 0 < k := by omega
      have hkn : -(k : ℤ) = n := by omega
      let u₀ : ℂ → E := fun w => Ad (E := E) (h₀ w)⁻¹ v
      let u₁ : ℂ → E := fun z => Ad (E := E) (h₁ z)⁻¹ v
      have hu₀ : Differentiable ℂ u₀ :=
        (Ad_comp_contMDiff (E := E) hh₀.inv).clm_apply (differentiable_const v)
      have hu₁ : Differentiable ℂ u₁ :=
        (Ad_comp_contMDiff (E := E) hh₁.inv).clm_apply (differentiable_const v)
      have hrel : ∀ z : ℂ, z ≠ 0 → u₁ z = z ^ (-(k : ℤ)) • u₀ z⁻¹ := by
        intro z hz
        have hinv_ov : (h₁ z)⁻¹ = (h₀ z⁻¹)⁻¹ * ψ z := by
          have := hov z hz
          rw [← hψ_eq] at this
          simp only [Units.val_mk0] at this
          rw [this, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        change Ad (E := E) (h₁ z)⁻¹ v = z ^ (-(k : ℤ)) • Ad (E := E) (h₀ z⁻¹)⁻¹ v
        rw [hinv_ov, Ad_mul, ContinuousLinearMap.comp_apply]
        change Ad (E := E) (h₀ z⁻¹)⁻¹ (ρ z v) = z ^ (-(k : ℤ)) • Ad (E := E) (h₀ z⁻¹)⁻¹ v
        rw [hρ_v z hz, hkn, map_smul]
      have hz0 : u₁ 0 = 0 := eq_zero_of_entire_neg_pow hk_pos hu₀ hu₁ hrel 0
      apply hv_ne
      calc v = (Ad (E := E) (h₁ 0) * Ad (E := E) (h₁ 0)⁻¹) v := by rw [Ad_mul_inv]; rfl
        _ = Ad (E := E) (h₁ 0) (u₁ 0) := rfl
        _ = 0 := by rw [hz0, map_zero]
    · -- Subcase 1b: `n > 0`
      let k : ℕ := n.toNat
      have hk_pos : 0 < k := by omega
      have hkn : (k : ℤ) = n := by omega
      have hnot_surj : LinearMap.range (M.toLinearMap - (n : ℂ) • LinearMap.id) ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℂ (LinearMap.ker (M.toLinearMap - (n : ℂ) • LinearMap.id)) +
            Module.finrank ℂ (LinearMap.range (M.toLinearMap - (n : ℂ) • LinearMap.id)) =
            Module.finrank ℂ E := by
          rw [add_comm]
          exact LinearMap.finrank_range_add_finrank_ker
            (M.toLinearMap - (n : ℂ) • LinearMap.id)
        rw [htop, finrank_top] at hfin
        have hker0 :
            Module.finrank ℂ (LinearMap.ker (M.toLinearMap - (n : ℂ) • LinearMap.id)) = 0 := by
          omega
        have hvker : v ∈ LinearMap.ker (M.toLinearMap - (n : ℂ) • LinearMap.id) := by
          simp [LinearMap.mem_ker, hMv]
        have hbot : LinearMap.ker (M.toLinearMap - (n : ℂ) • LinearMap.id) = ⊥ :=
          Submodule.finrank_eq_zero.mp hker0
        rw [hbot] at hvker
        exact hv_ne hvker
      obtain ⟨q, hq_ne⟩ :
          ∃ q : E, q ∉ LinearMap.range (M.toLinearMap - (n : ℂ) • LinearMap.id) := by
        by_contra hall
        push Not at hall
        exact hnot_surj (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨ℓ, hℓ_q, hℓ_vanish⟩ :=
        Submodule.exists_dual_map_eq_bot_of_notMem hq_ne inferInstance
      -- Build a continuous linear functional `ℓ₀ : E →L[ℂ] ℂ` with `ℓ₀ ∘ M = n • ℓ₀` and `ℓ₀ q ≠ 0`
      let ℓ₀ : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ℓ
      have hℓ₀_M : ∀ x : E, ℓ₀ (M x) = (n : ℂ) * ℓ₀ x := by
        intro x
        have hmem : M x - (n : ℂ) • x ∈ LinearMap.range (M.toLinearMap - (n : ℂ) • LinearMap.id) :=
          ⟨x, rfl⟩
        have hz : ℓ (M x - (n : ℂ) • x) = 0 :=
          ((Submodule.eq_bot_iff _).mp hℓ_vanish) _ (Submodule.mem_map_of_mem hmem)
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz
        exact hz
      have hℓ₀_ρ : ∀ (z : ℂ), z ≠ 0 → ∀ x : E, ℓ₀ (ρ z x) = z ^ n * ℓ₀ x := by
        intro z hz x
        let t : ℂ := Complex.log z
        have ht : Complex.exp t = z := Complex.exp_log hz
        rw [← ht]
        change ℓ₀ (α t x) = (Complex.exp t) ^ n * ℓ₀ x
        rw [hα_exp t]
        have hpow : ∀ j : ℕ, ℓ₀ (((t • M) ^ j) x) = (t * (n : ℂ)) ^ j * ℓ₀ x := fun j => by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ']
            change ℓ₀ ((t • M) (((t • M) ^ j) x)) = (t * (n : ℂ)) ^ (j + 1) * ℓ₀ x
            rw [smul_apply, map_smul, hℓ₀_M, smul_eq_mul, ih, pow_succ]
            ring
        have htsum : NormedSpace.exp (t • M) =
            ∑' j : ℕ, (Nat.factorial j : ℂ)⁻¹ • (t • M) ^ j :=
          congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (t • M)
        have happ : NormedSpace.exp (t • M) x =
            ∑' j : ℕ, ((Nat.factorial j : ℂ)⁻¹ • (t • M) ^ j) x := by
          rw [htsum]
          exact (((NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • M)).hasSum.map
            (ContinuousLinearMap.apply ℂ E x)
            (ContinuousLinearMap.apply ℂ E x).continuous).tsum_eq).symm
        rw [happ]
        have hs : Summable (fun j : ℕ => ((Nat.factorial j : ℂ)⁻¹ • (t • M) ^ j) x) :=
          (NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • M)).map
            (ContinuousLinearMap.apply ℂ E x) (ContinuousLinearMap.apply ℂ E x).continuous
        rw [ℓ₀.map_tsum hs]
        simp_rw [smul_apply, map_smul, hpow, smul_eq_mul, ← mul_assoc]
        rw [tsum_mul_right, show (∑' j : ℕ, (Nat.factorial j : ℂ)⁻¹ * (t * (n : ℂ)) ^ j) =
            Complex.exp (t * (n : ℂ)) by
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
          simp [smul_eq_mul]]
        rw [mul_comm t (n : ℂ), Complex.exp_int_mul]
      let u₀ : ℂ → (E →L[ℂ] ℂ) := fun w => ℓ₀.comp (Ad (E := E) (h₀ w))
      let u₁ : ℂ → (E →L[ℂ] ℂ) := fun z => ℓ₀.comp (Ad (E := E) (h₁ z))
      have hu₀ : Differentiable ℂ u₀ :=
        (ContinuousLinearMap.compL ℂ E E ℂ ℓ₀).differentiable.comp (Ad_comp_contMDiff (E := E) hh₀)
      have hu₁ : Differentiable ℂ u₁ :=
        (ContinuousLinearMap.compL ℂ E E ℂ ℓ₀).differentiable.comp (Ad_comp_contMDiff (E := E) hh₁)
      have hrel : ∀ z : ℂ, z ≠ 0 → u₁ z = z ^ (-(k : ℤ)) • u₀ z⁻¹ := by
        intro z hz
        ext x
        have h0z : h₀ z⁻¹ = ψ z * h₁ z := by rw [hov z hz, ← hψ_eq]; simp only [Units.val_mk0]
        have heq_x : u₀ z⁻¹ x = z ^ n * u₁ z x := by
          change ℓ₀ (Ad (E := E) (h₀ z⁻¹) x) = z ^ n * ℓ₀ (Ad (E := E) (h₁ z) x)
          rw [h0z, Ad_mul, ContinuousLinearMap.comp_apply]
          exact hℓ₀_ρ z hz (Ad (E := E) (h₁ z) x)
        have hzn : z ^ n ≠ 0 := zpow_ne_zero n hz
        simp only [smul_apply, smul_eq_mul]
        rw [heq_x, ← hkn, zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero k hz]
      have hz0 : u₁ 0 = 0 := eq_zero_of_entire_neg_pow hk_pos hu₀ hu₁ hrel 0
      apply hℓ_q
      change ℓ₀ q = 0
      calc ℓ₀ q = ℓ₀ ((Ad (E := E) (h₁ 0) * Ad (E := E) (h₁ 0)⁻¹) q) := by
              rw [Ad_mul_inv]; rfl
        _ = u₁ 0 (Ad (E := E) (h₁ 0)⁻¹ q) := rfl
        _ = 0 := by rw [hz0]; rfl

end ComplexLie

end OMA.S_mo_407382_Proof

theorem OMA.solution : type_of% @OMA.S_mo_407382.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ φ hφ_inj hφ_hol =>
      OMA.S_mo_407382_Proof.no_holomorphic_section_complexLie φ hφ_inj hφ_hol,
   OMA.S_mo_407382_Proof.diagHom_injective,
   OMA.S_mo_407382_Proof.hasSmoothSection_diagHom⟩
