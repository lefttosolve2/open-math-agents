import OMAStatements.S_mo_62852

open OMA.S_mo_62852
open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_62852

universe u

noncomputable section

abbrev T₀ : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
abbrev W : Type u := ULift.{u} T₀

instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

instance instSecondCountableW : SecondCountableTopology W.{u} :=
  (Homeomorph.ulift.{u, 0} : W.{u} ≃ₜ T₀).isOpenEmbedding.secondCountableTopology

def coordToProd : Coord 2 ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl
  continuous_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

def π (v : Coord 2) : W :=
  ULift.up ((v 0 : AddCircle (1 : ℝ)), (v 1 : AddCircle (1 : ℝ)))

lemma π_continuous : Continuous π := by
  have h : π = Homeomorph.ulift.symm ∘ Prod.map (↑) (↑) ∘ coordToProd := by
    ext v <;> rfl
  rw [h]
  exact Homeomorph.ulift.symm.continuous.comp
    (((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)).comp
      coordToProd.continuous)

lemma π_isOpenMap : IsOpenMap π := by
  have h : π = Homeomorph.ulift.symm ∘ Prod.map (↑) (↑) ∘ coordToProd := by
    ext v <;> rfl
  rw [h]
  exact Homeomorph.ulift.symm.isOpenMap.comp
    ((((AddCircle.isLocalHomeomorph_coe 1).isOpenMap).prodMap
      ((AddCircle.isLocalHomeomorph_coe 1).isOpenMap)).comp coordToProd.isOpenMap)

lemma π_surjective : Function.Surjective π := by
  rintro ⟨⟨a, b⟩⟩
  obtain ⟨a', ha'⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b', hb'⟩ := QuotientAddGroup.mk_surjective b
  refine ⟨WithLp.toLp 2 ![a', b'], ?_⟩
  simp [π, ha', hb']

lemma π_eq_iff (v w : Coord 2) :
    π v = π w ↔ ∃ k₀ k₁ : ℤ, v 0 - w 0 = k₀ ∧ v 1 - w 1 = k₁ := by
  simp only [π, ULift.up.injEq, Prod.ext_iff, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    exact ⟨k₀, k₁, hk₀.symm, hk₁.symm⟩
  · rintro ⟨k₀, k₁, h₀, h₁⟩
    exact ⟨⟨k₀, h₀.symm⟩, ⟨k₁, h₁.symm⟩⟩

lemma π_add_of_π_eq {a b y : Coord 2} (h : π b = π a) : π (y + (b - a)) = π y := by
  rw [π_eq_iff] at h ⊢
  rcases h with ⟨k₀, k₁, h₀, h₁⟩
  refine ⟨k₀, k₁, ?_, ?_⟩
  · change y 0 + (b 0 - a 0) - y 0 = k₀
    linarith
  · change y 1 + (b 1 - a 1) - y 1 = k₁
    linarith

lemma π_injOn_ball (x : Coord 2) : Set.InjOn π (Metric.ball x (1 / 4 : ℝ)) := by
  intro a ha b hb hab
  ext i
  have ha' : |a i - x i| < 1 / 4 := by
    calc |a i - x i| = ‖(a - x) i‖ := rfl
      _ ≤ ‖a - x‖ := PiLp.norm_apply_le _ _
      _ < 1 / 4 := ha
  have hb' : |b i - x i| < 1 / 4 := by
    calc |b i - x i| = ‖(b - x) i‖ := rfl
      _ ≤ ‖b - x‖ := PiLp.norm_apply_le _ _
      _ < 1 / 4 := hb
  have hai : a i ∈ Set.Ico (x i - 1 / 2) (x i - 1 / 2 + 1) := by
    rw [abs_lt] at ha'
    constructor <;> linarith
  have hbi : b i ∈ Set.Ico (x i - 1 / 2) (x i - 1 / 2 + 1) := by
    rw [abs_lt] at hb'
    constructor <;> linarith
  have hcoe : (a i : AddCircle (1 : ℝ)) = (b i : AddCircle (1 : ℝ)) := by
    fin_cases i
    · exact congrArg (fun z => (ULift.down z).1) hab
    · exact congrArg (fun z => (ULift.down z).2) hab
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hai hbi).mp hcoe

def torusChartInv (x : Coord 2) : OpenPartialHomeomorph (Coord 2) W :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((π_injOn_ball x).toPartialEquiv π (Metric.ball x (1 / 4 : ℝ)))
    π_continuous.continuousOn π_isOpenMap Metric.isOpen_ball

def torusChart (x : Coord 2) : OpenPartialHomeomorph W (Coord 2) :=
  (torusChartInv x).symm

@[simp]
lemma torusChart_target (x : Coord 2) :
    (torusChart x).target = Metric.ball x (1 / 4 : ℝ) :=
  rfl

@[simp]
lemma torusChart_source (x : Coord 2) :
    (torusChart x).source = π '' Metric.ball x (1 / 4 : ℝ) :=
  rfl

@[simp]
lemma torusChart_symm (x : Coord 2) : ((torusChart x).symm : Coord 2 → W) = π :=
  rfl

def rep (p : W) : Coord 2 := Classical.choose (π_surjective p)

lemma π_rep (p : W) : π (rep p) = p := Classical.choose_spec (π_surjective p)

instance instChartedSpaceW : ChartedSpace (Coord 2) W where
  atlas := Set.range torusChart
  chartAt p := torusChart (rep p)
  mem_chart_source p := ⟨rep p, Metric.mem_ball_self (by norm_num), π_rep p⟩
  chart_mem_atlas p := ⟨rep p, rfl⟩

lemma torusChart_comp_symm_eventuallyEq (x₁ x₂ : Coord 2) {a : Coord 2}
    (ha : a ∈ ((torusChart.{u} x₁).symm ≫ₕ torusChart.{u} x₂).source) :
    ((torusChart.{u} x₂) ∘ (torusChart.{u} x₁).symm) =ᶠ[𝓝 a]
      (fun y => y + ((torusChart.{u} x₂) (π.{u} a) - a)) := by
  have ha1 : a ∈ Metric.ball x₁ (1 / 4 : ℝ) := ha.1
  have ha2 : π.{u} a ∈ (torusChart.{u} x₂).source := ha.2
  set b := (torusChart.{u} x₂) (π.{u} a)
  have hb : b ∈ Metric.ball x₂ (1 / 4 : ℝ) := (torusChart.{u} x₂).map_source ha2
  have hπb : π.{u} b = π.{u} a := (torusChart.{u} x₂).left_inv ha2
  have hopen1 : Metric.ball x₁ (1 / 4 : ℝ) ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha1
  have hopen2 : (fun y : Coord 2 => y + (b - a)) ⁻¹' Metric.ball x₂ (1 / 4 : ℝ) ∈ 𝓝 a := by
    apply (Continuous.continuousAt (continuous_id.add continuous_const)).preimage_mem_nhds
    simpa using Metric.isOpen_ball.mem_nhds hb
  filter_upwards [hopen1, hopen2] with y hy1 hy2
  change (torusChart.{u} x₂) (π.{u} y) = y + (b - a)
  have hπy : π.{u} (y + (b - a)) = π.{u} y := π_add_of_π_eq.{u} hπb
  rw [← hπy]
  exact (torusChart.{u} x₂).right_inv hy2

instance instIsManifoldW : IsManifold (𝓘(ℝ, Coord 2)) ∞ W.{u} := by
  refine isManifold_of_contDiffOn (𝓘(ℝ, Coord 2)) ∞ W.{u} ?_
  rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  intro a ha
  have h1 : a ∈ ((torusChart.{u} x₁).symm ≫ₕ torusChart.{u} x₂).source := ha.1
  have hev := torusChart_comp_symm_eventuallyEq.{u} x₁ x₂ h1
  have hcd : ContDiffAt ℝ ∞ (fun y : Coord 2 => y + ((torusChart.{u} x₂) (π.{u} a) - a)) a :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

lemma mfderiv_torusChart_symm (x : Coord 2) {a : Coord 2}
    (ha : a ∈ Metric.ball x (1 / 4 : ℝ)) :
    mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) (torusChart.{u} x).symm a =
      ContinuousLinearMap.id ℝ (Coord 2) := by
  have hsrc : a ∈ ((torusChart.{u} x).symm ≫ₕ chartAt (Coord 2) (π.{u} a)).source :=
    ⟨ha, mem_chart_source (Coord 2) (π.{u} a)⟩
  have hev := torusChart_comp_symm_eventuallyEq.{u} x (rep.{u} (π.{u} a)) hsrc
  have hf : HasFDerivAt (chartAt (Coord 2) (π.{u} a) ∘ (torusChart.{u} x).symm)
      (ContinuousLinearMap.id ℝ (Coord 2)) a :=
    ((hasFDerivAt_id a).add_const _).congr_of_eventuallyEq hev
  have hmf_g : HasMFDerivAt (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2))
      (chartAt (Coord 2) (π.{u} a) ∘ (torusChart.{u} x).symm) a
      (ContinuousLinearMap.id ℝ (Coord 2)) :=
    hf.hasMFDerivAt
  have hmf : HasMFDerivAt (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) (torusChart.{u} x).symm a
      (ContinuousLinearMap.id ℝ (Coord 2)) := by
    refine ⟨π_continuous.{u}.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, chartAt_self_eq, torusChart_symm, mfld_simps]
    have h2 := hmf_g.2
    simp only [writtenInExtChartAt, chartAt_self_eq, torusChart_symm, mfld_simps] at h2
    exact h2
  exact hmf.mfderiv

lemma mfderiv_chartAt_symm (p : W) {a : Coord 2} (ha : a ∈ (chartAt (Coord 2) p).target) :
    mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) (chartAt (Coord 2) p).symm a =
      ContinuousLinearMap.id ℝ (Coord 2) :=
  mfderiv_torusChart_symm (rep p) ha

lemma contMDiff_π : ContMDiff (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) ∞ π.{u} := by
  rw [contMDiff_iff]
  refine ⟨π_continuous.{u}, fun x y a ha => ?_⟩
  have hx : a ∈ Metric.ball a (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
  have ha2 : π.{u} a ∈ (chartAt (Coord 2) y).source := by
    simpa [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, mfld_simps] using ha.2
  have hsrc2 : a ∈ ((torusChart.{u} a).symm ≫ₕ chartAt (Coord 2) y).source :=
    ⟨hx, ha2⟩
  have hev2 := torusChart_comp_symm_eventuallyEq.{u} a (rep.{u} y) hsrc2
  have hcd : ContDiffAt ℝ ∞ (fun z : Coord 2 => z + (chartAt (Coord 2) y (π.{u} a) - a)) a :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact (hcd.congr_of_eventuallyEq hev2).contDiffWithinAt

lemma mfderiv_π (a : Coord 2) :
    mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) π a = ContinuousLinearMap.id ℝ (Coord 2) :=
  mfderiv_torusChart_symm a (Metric.mem_ball_self (by norm_num))

lemma contMDiff_comp_π {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Coord 2} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, Coord 2)) ∞ (π ∘ g) :=
  contMDiff_π.comp hg.contMDiff

lemma mfderiv_comp_π {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Coord 2} (hg : ContDiff ℝ ∞ g) (a : E) :
    mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, Coord 2)) (π ∘ g) a = fderiv ℝ g a := by
  have h1 : MDifferentiableAt (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) π (g a) :=
    contMDiff_π.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, Coord 2)) g a :=
    hg.contMDiff.mdifferentiableAt (by simp)
  ext v
  have hv := congrArg (fun L => L v) (mfderiv_comp a h1 h2)
  rw [mfderiv_π] at hv
  change (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, Coord 2)) (π ∘ g) a) v =
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, Coord 2)) g a) v at hv
  rw [hv, mfderiv_eq_fderiv]
  rfl

lemma contMDiff_of_comp_π {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : W → F} (hφ : ContDiff ℝ ∞ (φ ∘ π)) :
    ContMDiff (𝓘(ℝ, Coord 2)) (𝓘(ℝ, F)) ∞ φ := by
  rw [contMDiff_iff]
  refine ⟨?_, fun x y a ha => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    have hcp : (chartAt (Coord 2) p) p = rep p := by
      nth_rw 2 [← π_rep p]
      exact (torusChart (rep p)).right_inv (Metric.mem_ball_self (by norm_num))
    have hcont : ContinuousAt (φ ∘ π) ((chartAt (Coord 2) p) p) := by
      rw [hcp]
      exact hφ.continuous.continuousAt
    have hev : φ =ᶠ[𝓝 p] (φ ∘ π) ∘ (chartAt (Coord 2) p) := by
      filter_upwards [(chartAt (Coord 2) p).open_source.mem_nhds (mem_chart_source (Coord 2) p)]
        with q hq
      change φ q = φ ((chartAt (Coord 2) p).symm (chartAt (Coord 2) p q))
      rw [(chartAt (Coord 2) p).left_inv hq]
    refine ContinuousAt.congr ?_ hev.symm
    exact hcont.comp ((chartAt (Coord 2) p).continuousAt (mem_chart_source (Coord 2) p))
  · exact hφ.contDiffAt.contDiffWithinAt

lemma mfderiv_of_comp_π {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : W → F} (hφ : ContDiff ℝ ∞ (φ ∘ π)) (a : Coord 2) :
    mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, F)) φ (π a) = fderiv ℝ (φ ∘ π) a := by
  have h1 : MDifferentiableAt (𝓘(ℝ, Coord 2)) (𝓘(ℝ, F)) φ (π a) :=
    (contMDiff_of_comp_π hφ).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, Coord 2)) (𝓘(ℝ, Coord 2)) π a :=
    contMDiff_π.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp a h1 h2
  rw [mfderiv_π] at hcomp
  ext v
  have hv := congrArg (fun L => L v) hcomp
  change (mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, F)) (φ ∘ π) a) v =
    (mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, F)) φ (π a)) v at hv
  rw [← hv, mfderiv_eq_fderiv]
  rfl

/-! ### Symplectic form and compatible complex structure -/

def ω₀Alt : Coord 2 [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := v 0 0 * v 1 1 - v 0 1 * v 1 0
  map_update_add' := by intro _ v i a b; fin_cases i <;> simp <;> ring
  map_update_smul' := by intro _ v i c a; fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro v i j hijv hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · dsimp at hijv; rw [hijv]; ring
    · dsimp at hijv; rw [hijv]; ring

def ω₀ : Coord 2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ω₀Alt.mkContinuous 2 fun v => by
    have h00 : |v 0 0| ≤ ‖v 0‖ := PiLp.norm_apply_le (v 0) 0
    have h01 : |v 0 1| ≤ ‖v 0‖ := PiLp.norm_apply_le (v 0) 1
    have h10 : |v 1 0| ≤ ‖v 1‖ := PiLp.norm_apply_le (v 1) 0
    have h11 : |v 1 1| ≤ ‖v 1‖ := PiLp.norm_apply_le (v 1) 1
    simp only [ω₀Alt, AlternatingMap.coe_mk, Real.norm_eq_abs, Fin.prod_univ_two]
    calc |v 0 0 * v 1 1 - v 0 1 * v 1 0|
        ≤ |v 0 0 * v 1 1| + |v 0 1 * v 1 0| := abs_sub _ _
      _ = |v 0 0| * |v 1 1| + |v 0 1| * |v 1 0| := by simp only [abs_mul]
      _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 0‖ * ‖v 1‖ := add_le_add (mul_le_mul h00 h11 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h01 h10 (abs_nonneg _) (norm_nonneg _))
      _ = 2 * (‖v 0‖ * ‖v 1‖) := by ring

@[simp]
lemma ω₀_apply (v : Fin 2 → Coord 2) :
    ω₀ v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := rfl

def symp : Form W 2 := fun _ => ω₀

lemma symp_isSymplectic : IsSymplectic symp := by
  refine ⟨fun p => ?_, fun p v hv => ?_⟩
  · have hEq : EqOn (chartForm symp p) (fun _ => ω₀) (chartAt (Coord 2) p).target := by
      intro a ha
      simp only [chartForm, symp]
      rw [mfderiv_chartAt_symm p ha]
      ext u
      simp
    refine ⟨contDiffOn_const.congr hEq, fun a ha => ?_⟩
    have hev : chartForm symp p =ᶠ[𝓝 a] (fun _ => ω₀) :=
      Filter.eventuallyEq_of_mem ((chartAt (Coord 2) p).open_target.mem_nhds ha) hEq
    rw [hev.extDeriv_eq]
    ext u
    simp [extDeriv, fderiv_const, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · ext i
    fin_cases i
    · change v 0 = 0
      have h := hv (WithLp.toLp 2 ![0, 1])
      simp [symp] at h
      linarith
    · change v 1 = 0
      have h := hv (WithLp.toLp 2 ![1, 0])
      simp [symp] at h
      linarith

def J₀ : Coord 2 →L[ℝ] Coord 2 where
  toLinearMap :=
    { toFun := fun v => WithLp.toLp 2 ![-v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  cont :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by
        fin_cases i
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
        · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)

@[simp]
lemma J₀_apply_zero (v : Coord 2) : J₀ v 0 = -v 1 := rfl

@[simp]
lemma J₀_apply_one (v : Coord 2) : J₀ v 1 = v 0 := rfl

def J : W → Coord 2 →L[ℝ] Coord 2 := fun _ => J₀
def Js : ComplexFamily W 2 := fun _ _ => J₀

lemma trivializationAt_eq_id {x b : W} (hb : b ∈ (chartAt (Coord 2) x).source)
    (v : Coord 2) :
    trivializationAt (Coord 2) (TangentSpace 𝓘(ℝ, Coord 2)) x ⟨b, v⟩ = (b, v) := by
  rw [TangentBundle.trivializationAt_apply]
  refine Prod.ext rfl ?_
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.range_id, fderivWithin_univ]
  have hsrc : (chartAt (Coord 2) b) b ∈
      ((chartAt (Coord 2) b).symm ≫ₕ chartAt (Coord 2) x).source := by
    refine ⟨mem_chart_target (Coord 2) b, ?_⟩
    change (chartAt (Coord 2) b).symm ((chartAt (Coord 2) b) b) ∈ (chartAt (Coord 2) x).source
    rwa [(chartAt (Coord 2) b).left_inv (mem_chart_source (Coord 2) b)]
  have hev : (chartAt (Coord 2) x ∘ (chartAt (Coord 2) b).symm) =ᶠ[𝓝 ((chartAt (Coord 2) b) b)]
      (fun y => y + (chartAt (Coord 2) x (π ((chartAt (Coord 2) b) b)) - (chartAt (Coord 2) b) b)) :=
    torusChart_comp_symm_eventuallyEq (rep b) (rep x) hsrc
  have hf : HasFDerivAt (chartAt (Coord 2) x ∘ (chartAt (Coord 2) b).symm)
      (ContinuousLinearMap.id ℝ (Coord 2)) ((chartAt (Coord 2) b) b) :=
    ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev
  change (fderiv ℝ (⇑(chartAt (Coord 2) x) ∘ ⇑(chartAt (Coord 2) b).symm)
      ((chartAt (Coord 2) b) b)) v = v
  rw [hf.fderiv]
  rfl

lemma isCompatible_Js : IsCompatible symp Js := by
  refine ⟨?_, fun s p => ?_⟩
  · intro q
    let b₀ := q.2.proj
    have hproj : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))))
        (𝓘(ℝ, Coord 2)) ∞ (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W => a.2.proj) q :=
      (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, Coord 2))).comp q contMDiffAt_snd
    have hid : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))))
        ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))) ∞
        (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W => a.2) q :=
      contMDiffAt_snd
    have hid_fib : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))))
        (𝓘(ℝ, Coord 2)) ∞
        (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W =>
          (trivializationAt (Coord 2) (TangentSpace 𝓘(ℝ, Coord 2)) b₀ a.2).2) q :=
      (Bundle.contMDiffAt_totalSpace.mp hid).2
    have hbase : (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W => a.2.proj) ⁻¹'
        (chartAt (Coord 2) b₀).source ∈ 𝓝 q :=
      hproj.continuousAt.preimage_mem_nhds
        ((chartAt (Coord 2) b₀).open_source.mem_nhds (mem_chart_source (Coord 2) b₀))
    have hfib2 : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))))
        (𝓘(ℝ, Coord 2)) ∞
        (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W => a.2.2) q := by
      refine hid_fib.congr_of_eventuallyEq ?_
      filter_upwards [hbase] with a ha
      let v : Coord 2 := a.2.2
      exact (congrArg Prod.snd (trivializationAt_eq_id ha v)).symm
    have hJ : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, Coord 2))))
        (𝓘(ℝ, Coord 2)) ∞
        (fun a : ℝ × TangentBundle (𝓘(ℝ, Coord 2)) W => J₀ a.2.2) q :=
      (J₀.contDiff (n := ∞)).contMDiff.contMDiffAt.comp q hfib2
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hproj, ?_⟩
    refine hJ.congr_of_eventuallyEq ?_
    filter_upwards [hbase] with a ha
    exact congrArg Prod.snd (trivializationAt_eq_id ha (J₀ a.2.2))
  · refine ⟨fun v => ?_, fun v w => ?_, fun v hv => ?_⟩
    · ext i; fin_cases i <;> simp [Js]
    · simp [symp, Js]; ring
    · simp only [symp, Js, ω₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        J₀_apply_zero, J₀_apply_one]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push_neg at h
        apply hv
        ext i; fin_cases i <;> [exact h.1; exact h.2]
      rcases hne with h0 | h1
      · linarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)]
      · linarith [mul_self_pos.mpr h1, mul_self_nonneg (v 0)]

/-! ### Symplectic asphericity of W -/

lemma lift_map_of_contMDiff (f : ℝ × ℝ → W)
    (hf : ContMDiff (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) ∞ f) :
    ∃ g : ℝ × ℝ → Coord 2, π ∘ g = f ∧ ContDiff ℝ ∞ g ∧
      ∀ a, mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) f a = fderiv ℝ g a := by
  have hf_cont : Continuous f := hf.continuous
  let f₁ : C(ℝ × ℝ, AddCircle (1 : ℝ)) :=
    ⟨fun a => (ULift.down (f a)).1, continuous_fst.comp (continuous_uliftDown.comp hf_cont)⟩
  let f₂ : C(ℝ × ℝ, AddCircle (1 : ℝ)) :=
    ⟨fun a => (ULift.down (f a)).2, continuous_snd.comp (continuous_uliftDown.comp hf_cont)⟩
  obtain ⟨e₁, he₁⟩ := QuotientAddGroup.mk_surjective (f₁ (0, 0))
  obtain ⟨e₂, he₂⟩ := QuotientAddGroup.mk_surjective (f₂ (0, 0))
  obtain ⟨g₁, hg₁, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f₁ (0, 0) e₁ he₁
  obtain ⟨g₂, hg₂, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f₂ (0, 0) e₂ he₂
  let g : ℝ × ℝ → Coord 2 := fun a => WithLp.toLp 2 ![g₁ a, g₂ a]
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact g₁.continuous; exact g₂.continuous])
  have hπg : π ∘ g = f := by
    ext a
    · exact congrFun hg₁.2 a
    · exact congrFun hg₂.2 a
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro a
    let c := chartAt (Coord 2) (f a)
    have hcf : ContDiffAt ℝ ∞ (c ∘ f) a := by
      have hmd := hf a
      rw [contMDiffAt_iff] at hmd
      simpa [writtenInExtChartAt, contDiffWithinAt_univ, chartAt_self_eq, mfld_simps] using hmd.2
    have h1 : f ⁻¹' c.source ∈ 𝓝 a :=
      hf_cont.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source (Coord 2) (f a)))
    have h2 : g ⁻¹' Metric.ball (g a) (1 / 8 : ℝ) ∈ 𝓝 a :=
      hg_cont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have h3 : (c ∘ f) ⁻¹' Metric.ball (c (f a)) (1 / 8 : ℝ) ∈ 𝓝 a :=
      hcf.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hEq : g =ᶠ[𝓝 a] (fun y => c (f y) + (g a - c (f a))) := by
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      have hπy : π (c (f y) + (g a - c (f a))) = π (g y) := by
        have hπ0 : π (g a) = π (c (f a)) := by
          change (π ∘ g) a = π (c (f a))
          rw [hπg]
          exact (c.left_inv (mem_chart_source (Coord 2) (f a))).symm
        have hc_symm : (c.symm : Coord 2 → W) = π := rfl
        rw [π_add_of_π_eq hπ0, ← hc_symm, c.left_inv hy1]
        exact (congrFun hπg y).symm
      have hmem1 : c (f y) + (g a - c (f a)) ∈ Metric.ball (g a) (1 / 4 : ℝ) := by
        have hnorm : ‖c (f y) + (g a - c (f a)) - g a‖ = ‖c (f y) - c (f a)‖ := by
          congr 1; abel
        rw [Metric.mem_ball, dist_eq_norm, hnorm]
        exact lt_trans hy3 (by norm_num)
      have hmem2 : g y ∈ Metric.ball (g a) (1 / 4 : ℝ) := by
        change dist (g y) (g a) < 1 / 8 at hy2
        rw [Metric.mem_ball]
        exact lt_trans hy2 (by norm_num)
      exact π_injOn_ball (g a) hmem2 hmem1 hπy.symm
    exact (hcf.add contDiffAt_const).congr_of_eventuallyEq hEq
  refine ⟨g, hπg, hg_cd, fun a => ?_⟩
  rw [← hπg]
  exact mfderiv_comp_π hg_cd a

lemma integral_fderiv_fst_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (M : ℝ) (hM : 0 < M) (hsupp : ∀ x y, M ≤ max |x| |y| → F (x, y) = 0) :
    ∫ a : ℝ × ℝ, fderiv ℝ F a (1, 0) = 0 := by
  let g : ℝ × ℝ → ℝ := fun a => fderiv ℝ F a (1, 0)
  have hg_cont : Continuous g :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
      (hF.fderiv_right (m := ∞) le_rfl)).continuous
  have hg_supp : ∀ a : ℝ × ℝ, M < ‖a‖ → g a = 0 := by
    intro a ha
    have hev : F =ᶠ[𝓝 a] 0 := by
      have hopen : {y : ℝ × ℝ | M < ‖y‖} ∈ 𝓝 a :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds ha
      filter_upwards [hopen] with y hy
      exact hsupp y.1 y.2 (le_of_lt hy)
    have hf0 : fderiv ℝ F a = 0 := by
      rw [hev.fderiv_eq]
      simp
    simp [g, hf0]
  have hg_int : Integrable g :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) M)
        (fun a ha => by
          by_contra h
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
          exact ha (hg_supp a h)))
  change ∫ a : ℝ × ℝ, g a = 0
  rw [Measure.volume_eq_prod] at hg_int ⊢
  rw [integral_prod_symm _ hg_int]
  rw [show (fun y => ∫ x : ℝ, g (x, y)) = fun _ => 0 from funext fun y => ?_]
  · simp
  have h1d : ∀ x : ℝ, HasDerivAt (fun t => F (t, y)) (g (x, y)) x := by
    intro x
    have hf1 : HasFDerivAt (fun t : ℝ => (t, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hf2 : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
      (hF.differentiable (by simp) (x, y)).hasFDerivAt
    exact (hf2.comp x hf1).hasDerivAt
  have hvan : ∀ x : ℝ, x ∉ Set.Ioc (-M - 1) (M + 1) → g (x, y) = 0 := by
    intro x hx
    apply hg_supp (x, y)
    have hgt : M < |x| := by
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      rcases le_or_gt x (-M - 1) with hle | hlt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have := hx hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact lt_of_lt_of_le hgt (le_max_left _ _)
  have hset : ∫ x : ℝ, g (x, y) = ∫ x in Set.Ioc (-M - 1) (M + 1), g (x, y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hvan).symm
  rw [hset, ← intervalIntegral.integral_of_le (by linarith)]
  have hint : IntervalIntegrable (fun x => g (x, y)) volume (-M - 1) (M + 1) :=
    (hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1d x) hint]
  rw [hsupp (M + 1) y (le_trans (le_trans (by linarith) (le_abs_self _)) (le_max_left _ _))]
  rw [hsupp (-M - 1) y (le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) (le_max_left _ _))]
  ring

lemma integral_fderiv_snd_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (M : ℝ) (hM : 0 < M) (hsupp : ∀ x y, M ≤ max |x| |y| → F (x, y) = 0) :
    ∫ a : ℝ × ℝ, fderiv ℝ F a (0, 1) = 0 := by
  let g : ℝ × ℝ → ℝ := fun a => fderiv ℝ F a (0, 1)
  have hg_cont : Continuous g :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
      (hF.fderiv_right (m := ∞) le_rfl)).continuous
  have hg_supp : ∀ a : ℝ × ℝ, M < ‖a‖ → g a = 0 := by
    intro a ha
    have hev : F =ᶠ[𝓝 a] 0 := by
      have hopen : {y : ℝ × ℝ | M < ‖y‖} ∈ 𝓝 a :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds ha
      filter_upwards [hopen] with y hy
      exact hsupp y.1 y.2 (le_of_lt hy)
    have hf0 : fderiv ℝ F a = 0 := by
      rw [hev.fderiv_eq]
      simp
    simp [g, hf0]
  have hg_int : Integrable g :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) M)
        (fun a ha => by
          by_contra h
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
          exact ha (hg_supp a h)))
  change ∫ a : ℝ × ℝ, g a = 0
  rw [Measure.volume_eq_prod] at hg_int ⊢
  rw [integral_prod _ hg_int]
  rw [show (fun x => ∫ y : ℝ, g (x, y)) = fun _ => 0 from funext fun x => ?_]
  · simp
  have h1d : ∀ y : ℝ, HasDerivAt (fun t => F (x, t)) (g (x, y)) y := by
    intro y
    have hf1 : HasFDerivAt (fun t : ℝ => (x, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have hf2 : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
      (hF.differentiable (by simp) (x, y)).hasFDerivAt
    exact (hf2.comp y hf1).hasDerivAt
  have hvan : ∀ y : ℝ, y ∉ Set.Ioc (-M - 1) (M + 1) → g (x, y) = 0 := by
    intro y hy
    apply hg_supp (x, y)
    have hgt : M < |y| := by
      simp only [Set.mem_Ioc, not_and, not_le] at hy
      rcases le_or_gt y (-M - 1) with hle | hlt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have := hy hlt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact lt_of_lt_of_le hgt (le_max_right _ _)
  have hset : ∫ y : ℝ, g (x, y) = ∫ y in Set.Ioc (-M - 1) (M + 1), g (x, y) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hvan).symm
  rw [hset, ← intervalIntegral.integral_of_le (by linarith)]
  have hint : IntervalIntegrable (fun y => g (x, y)) volume (-M - 1) (M + 1) :=
    (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h1d y) hint]
  rw [hsupp x (M + 1) (le_trans (le_trans (by linarith) (le_abs_self _)) (le_max_right _ _))]
  rw [hsupp x (-M - 1) (le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) (le_max_right _ _))]
  ring

lemma symp_isSymplecticallyAspherical : IsSymplecticallyAspherical symp := by
  intro f hf ⟨R, p₀, hR⟩
  obtain ⟨g, hπg, hg_cd, hD⟩ := lift_map_of_contMDiff f hf
  set M : ℝ := max R 1 + 2
  have hM_pos : 0 < M := by positivity
  have h_fderiv_zero : ∀ a : ℝ × ℝ, M - 1 < max |a.1| |a.2| → fderiv ℝ g a = 0 := by
    intro a ha
    have hnorm : R < ‖a‖ := by
      have : max |a.1| |a.2| = ‖a‖ := rfl
      have hR1 : R ≤ max R 1 := le_max_left R 1
      linarith
    have hev : f =ᶠ[𝓝 a] (fun _ => p₀) := by
      have hopen : {y : ℝ × ℝ | R < ‖y‖} ∈ 𝓝 a :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hnorm
      filter_upwards [hopen] with y hy
      exact hR y hy.le
    have hm : mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) f a = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    rw [← hD a]
    exact hm
  have h_const_half : ∀ (S : Set (ℝ × ℝ)), IsOpen S → Convex ℝ S →
      (∀ a ∈ S, M - 1 < max |a.1| |a.2|) →
      ∀ a ∈ S, ∀ b ∈ S, g a = g b := by
    intro S hS_open hS hSM a ha b hb
    exact hS.is_const_of_fderivWithin_eq_zero (hg_cd.differentiable (by simp)).differentiableOn
      (fun z hz => by
        rw [fderivWithin_of_isOpen hS_open hz]
        exact h_fderiv_zero z (hSM z hz)) ha hb
  let S₁ : Set (ℝ × ℝ) := {a | M - 1 < a.1}
  let S₂ : Set (ℝ × ℝ) := {a | a.1 < -(M - 1)}
  let S₃ : Set (ℝ × ℝ) := {a | M - 1 < a.2}
  let S₄ : Set (ℝ × ℝ) := {a | a.2 < -(M - 1)}
  have hO₁ : IsOpen S₁ := isOpen_lt continuous_const continuous_fst
  have hO₂ : IsOpen S₂ := isOpen_lt continuous_fst continuous_const
  have hO₃ : IsOpen S₃ := isOpen_lt continuous_const continuous_snd
  have hO₄ : IsOpen S₄ := isOpen_lt continuous_snd continuous_const
  have hS₁ : Convex ℝ S₁ := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear (M - 1)
  have hS₂ : Convex ℝ S₂ := convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear (-(M - 1))
  have hS₃ : Convex ℝ S₃ := convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear (M - 1)
  have hS₄ : Convex ℝ S₄ := convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (-(M - 1))
  let g₀ : Coord 2 := g (M, M)
  have hg_const : ∀ a : ℝ × ℝ, M ≤ max |a.1| |a.2| → g a = g₀ := by
    have h1 : ∀ a ∈ S₁, g a = g (M, M) := fun a ha =>
      h_const_half S₁ hO₁ hS₁
        (fun z hz => lt_of_lt_of_le (lt_of_lt_of_le hz (le_abs_self _)) (le_max_left _ _))
        a ha (M, M) (show M - 1 < (M, M).1 by linarith)
    have h3 : ∀ a ∈ S₃, g a = g (M, M) := fun a ha =>
      h_const_half S₃ hO₃ hS₃
        (fun z hz => lt_of_lt_of_le (lt_of_lt_of_le hz (le_abs_self _)) (le_max_right _ _))
        a ha (M, M) (show M - 1 < (M, M).2 by linarith)
    have h2 : ∀ a ∈ S₂, g a = g (-M, M) := fun a ha =>
      h_const_half S₂ hO₂ hS₂ (fun z hz => by
        change z.1 < -(M - 1) at hz
        have hM1 : 0 < M - 1 := by
          have : (1 : ℝ) ≤ max R 1 := le_max_right R 1
          linarith
        have : M - 1 < |z.1| := by rw [abs_of_nonpos (by linarith)]; linarith
        exact lt_of_lt_of_le this (le_max_left _ _)) a ha (-M, M) (show (-M, M).1 < -(M - 1) by linarith)
    have h4 : ∀ a ∈ S₄, g a = g (-M, -M) := fun a ha =>
      h_const_half S₄ hO₄ hS₄ (fun z hz => by
        change z.2 < -(M - 1) at hz
        have hM1 : 0 < M - 1 := by
          have : (1 : ℝ) ≤ max R 1 := le_max_right R 1
          linarith
        have : M - 1 < |z.2| := by rw [abs_of_nonpos (by linarith)]; linarith
        exact lt_of_lt_of_le this (le_max_right _ _)) a ha (-M, -M) (show (-M, -M).2 < -(M - 1) by linarith)
    have heq2 : g (-M, M) = g₀ := h3 (-M, M) (show M - 1 < (-M, M).2 by linarith)
    have heq4 : g (-M, -M) = g₀ :=
      (h4 (-M, -M) (show (-M, -M).2 < -(M - 1) by linarith)).trans
        ((h2 (-M, -M) (show (-M, -M).1 < -(M - 1) by linarith)).trans heq2)
    intro a ha
    rcases le_max_iff.mp ha with h | hy
    · rcases le_total 0 a.1 with hx | hx
      · exact h1 a (by show M - 1 < a.1; rw [abs_of_nonneg hx] at h; linarith)
      · exact (h2 a (by show a.1 < -(M - 1); rw [abs_of_nonpos hx] at h; linarith)).trans heq2
    · rcases le_total 0 a.2 with hy0 | hy0
      · exact h3 a (by show M - 1 < a.2; rw [abs_of_nonneg hy0] at hy; linarith)
      · exact (h4 a (by show a.2 < -(M - 1); rw [abs_of_nonpos hy0] at hy; linarith)).trans heq4
  let u : ℝ × ℝ → ℝ := fun a => (g a) 0 - g₀ 0
  let v : ℝ × ℝ → ℝ := fun a => (g a) 1 - g₀ 1
  have hu_cd : ContDiff ℝ ∞ u :=
    ((EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).contDiff.comp hg_cd).sub contDiff_const
  have hv_cd : ContDiff ℝ ∞ v :=
    ((EuclideanSpace.proj (1 : Fin 2) : Coord 2 →L[ℝ] ℝ).contDiff.comp hg_cd).sub contDiff_const
  let F₁ : ℝ × ℝ → ℝ := fun a => u a * fderiv ℝ v a (0, 1)
  let F₂ : ℝ × ℝ → ℝ := fun a => u a * fderiv ℝ v a (1, 0)
  have hF₁_cd : ContDiff ℝ ∞ F₁ :=
    hu_cd.mul ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
      (hv_cd.fderiv_right le_rfl))
  have hF₂_cd : ContDiff ℝ ∞ F₂ :=
    hu_cd.mul ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
      (hv_cd.fderiv_right le_rfl))
  have hF₁_supp : ∀ x y, M ≤ max |x| |y| → F₁ (x, y) = 0 := fun x y hxy => by
    simp [F₁, u, hg_const (x, y) hxy]
  have hF₂_supp : ∀ x y, M ≤ max |x| |y| → F₂ (x, y) = 0 := fun x y hxy => by
    simp [F₂, u, hg_const (x, y) hxy]
  have h_int1 := integral_fderiv_fst_zero hF₁_cd M hM_pos hF₁_supp
  have h_int2 := integral_fderiv_snd_zero hF₂_cd M hM_pos hF₂_supp
  have h_eq_integrand : ∀ a : ℝ × ℝ,
      symp (f a) ![mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) f a (1, 0),
        mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) f a (0, 1)] =
      fderiv ℝ F₁ a (1, 0) - fderiv ℝ F₂ a (0, 1) := by
    intro a
    rw [hD a]
    have hu_eq : ∀ w : ℝ × ℝ, fderiv ℝ u a w = (fderiv ℝ g a w) 0 := by
      intro w
      have hcomp : HasFDerivAt u ((EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).comp
          (fderiv ℝ g a)) a :=
        (EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).hasFDerivAt.comp a
          ((hg_cd.differentiable (by simp) a).hasFDerivAt.sub_const g₀)
      rw [hcomp.fderiv]
      rfl
    have hv_eq : ∀ w : ℝ × ℝ, fderiv ℝ v a w = (fderiv ℝ g a w) 1 := by
      intro w
      have hcomp : HasFDerivAt v ((EuclideanSpace.proj (1 : Fin 2) : Coord 2 →L[ℝ] ℝ).comp
          (fderiv ℝ g a)) a :=
        (EuclideanSpace.proj (1 : Fin 2) : Coord 2 →L[ℝ] ℝ).hasFDerivAt.comp a
          ((hg_cd.differentiable (by simp) a).hasFDerivAt.sub_const g₀)
      rw [hcomp.fderiv]
      rfl
    have hDv_diff : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) a) a :=
      ((hv_cd.fderiv_right (m := ∞) le_rfl).differentiable (by simp) a).hasFDerivAt
    have hDF₁ := (hu_cd.differentiable (by simp) a).hasFDerivAt.mul
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp a hDv_diff)
    have hDF₂ := (hu_cd.differentiable (by simp) a).hasFDerivAt.mul
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp a hDv_diff)
    have hF₁_eq : (u * ⇑(ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) ∘ fderiv ℝ v) = F₁ := rfl
    have hF₂_eq : (u * ⇑(ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) ∘ fderiv ℝ v) = F₂ := rfl
    rw [hF₁_eq] at hDF₁
    rw [hF₂_eq] at hDF₂
    have hsymm : fderiv ℝ (fderiv ℝ v) a (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ v) a (0, 1) (1, 0) :=
      second_derivative_symmetric
        (fun x => (hv_cd.differentiable (by simp) x).hasFDerivAt)
        hDv_diff (1, 0) (0, 1)
    rw [hDF₁.fderiv, hDF₂.fderiv]
    simp [symp, ω₀_apply, hu_eq, hv_eq, hsymm]
    congr 1
    exact mul_comm _ _
  simp_rw [h_eq_integrand]
  have hint1 : Integrable (fun a => fderiv ℝ F₁ a (1, 0)) := by
    have hg_cont : Continuous (fun a => fderiv ℝ F₁ a (1, 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
        (hF₁_cd.fderiv_right (m := ∞) le_rfl)).continuous
    refine hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) M)
        fun a ha => ?_)
    by_contra h
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
    have hev : F₁ =ᶠ[𝓝 a] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact hF₁_supp y.1 y.2 (le_of_lt hy)
    exact ha (by simp [hev.fderiv_eq])
  have hint2 : Integrable (fun a => fderiv ℝ F₂ a (0, 1)) := by
    have hg_cont : Continuous (fun a => fderiv ℝ F₂ a (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
        (hF₂_cd.fderiv_right (m := ∞) le_rfl)).continuous
    refine hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) M)
        fun a ha => ?_)
    by_contra h
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
    have hev : F₂ =ᶠ[𝓝 a] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      exact hF₂_supp y.1 y.2 (le_of_lt hy)
    exact ha (by simp [hev.fderiv_eq])
  rw [integral_sub hint1 hint2, h_int1, h_int2, sub_zero]

/-! ### Continuation solution data -/

def e₀ : Coord 2 := WithLp.toLp 2 ![1, 0]

@[simp]
lemma e₀_zero : e₀ 0 = 1 := rfl

@[simp]
lemma e₀_one : e₀ 1 = 0 := rfl

def q (s : ℝ) : ℝ := (1 / 8 : ℝ) * Real.smoothTransition (1 - s ^ 2)

lemma q_contDiff : ContDiff ℝ ∞ q :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))

lemma q_nonneg (s : ℝ) : 0 ≤ q s :=
  mul_nonneg (by norm_num) (Real.smoothTransition.nonneg (1 - s ^ 2))

lemma q_le (s : ℝ) : q s ≤ 1 / 8 := by
  simpa [q] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (1 - s ^ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 8)

lemma q_zero_of_one_le {s : ℝ} (hs : 1 ≤ |s|) : q s = 0 := by
  have hle : 1 - s ^ 2 ≤ 0 := by
    have : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
    linarith
  simp [q, Real.smoothTransition.zero_of_nonpos hle]

lemma q_at_zero : q 0 = 1 / 8 := by
  simp [q, Real.smoothTransition.one_of_one_le]

def h₀ (a : AddCircle (1 : ℝ)) : ℝ :=
  Quotient.liftOn' a (fun y : ℝ => Real.sin (2 * Real.pi * y) / (2 * Real.pi))
    (fun y₁ y₂ h => by
      rw [QuotientAddGroup.leftRel_apply] at h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      rw [zsmul_eq_mul, mul_one] at hk
      have hy₂ : y₂ = y₁ + (k : ℝ) := by linarith
      rw [hy₂, mul_add, mul_comm (2 * Real.pi) (k : ℝ)]
      rw [Real.sin_add_int_mul_two_pi])

def h (p : W) : ℝ := h₀ (ULift.down p).1

lemma h_comp_π (v : Coord 2) : (h ∘ π) v = Real.sin (2 * Real.pi * v 0) / (2 * Real.pi) :=
  rfl

lemma h_comp_π_contDiff : ContDiff ℝ ∞ (h ∘ π) := by
  have hEq : (h ∘ π) = fun v : Coord 2 => Real.sin (2 * Real.pi * v 0) / (2 * Real.pi) :=
    funext h_comp_π
  rw [hEq]
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).contDiff)).div_const _

lemma fderiv_h_comp_π (a w : Coord 2) :
    fderiv ℝ (h ∘ π) a w = Real.cos (2 * Real.pi * a 0) * w 0 := by
  have hEq : (h ∘ π) = fun v : Coord 2 => Real.sin (2 * Real.pi * v 0) / (2 * Real.pi) :=
    funext h_comp_π
  rw [hEq]
  have hp := (EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).hasFDerivAt (x := a)
  have hdiv := ((hp.const_mul (2 * Real.pi)).sin.mul_const (2 * Real.pi)⁻¹)
  have hfun : (fun v : Coord 2 => Real.sin (2 * Real.pi * v 0) / (2 * Real.pi)) =
      fun y => Real.sin (2 * Real.pi * (EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ) y) *
        (2 * Real.pi)⁻¹ := by
    ext v
    change Real.sin (2 * Real.pi * v 0) / (2 * Real.pi) =
      Real.sin (2 * Real.pi * v 0) * (2 * Real.pi)⁻¹
    rw [div_eq_mul_inv]
  rw [hfun, hdiv.fderiv]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [smul_eq_mul, PiLp.proj_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  field_simp [hpi]

lemma cos_q_pos (s : ℝ) : 0 < Real.cos (2 * Real.pi * q s) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have hq := q_nonneg s
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · have hq := q_le s
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith

def c (s : ℝ) : ℝ := -deriv q s / Real.cos (2 * Real.pi * q s)

lemma c_contDiff : ContDiff ℝ ∞ c := by
  have hdq : ContDiff ℝ ∞ (deriv q) := by
    have : deriv q = fun s => fderiv ℝ q s 1 := by ext s; rfl
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (q_contDiff.fderiv_right le_rfl)
  exact hdq.neg.div (Real.contDiff_cos.comp (contDiff_const.mul q_contDiff))
    (fun s => (cos_q_pos s).ne')

lemma c_zero_of_two_le {s : ℝ} (hs : 2 ≤ |s|) : c s = 0 := by
  have hev : q =ᶠ[𝓝 s] 0 := by
    have hlt : (1 : ℝ) < |s| := by linarith
    have hopen : {t : ℝ | (1 : ℝ) < |t|} ∈ 𝓝 s :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hlt
    filter_upwards [hopen] with t ht
    exact q_zero_of_one_le ht.le
  have hd : deriv q s = 0 := by
    rw [hev.deriv_eq]
    simp
  simp [c, hd]

def H (_ : W) (_ : ℝ) : ℝ := 0
def Hs (s : ℝ) (p : W) (_ : ℝ) : ℝ := c s * h p
def x (_ : ℝ) : W := π 0
def z (_ : ℝ) : W := π ((1 / 8 : ℝ) • e₀)
def w₀ (b : ℝ × ℝ) : W := π (q b.1 • e₀)
def w (_ : ℕ) : ℝ × ℝ → W := w₀
def a_seq (_ : ℕ) : ℝ := 0

lemma Hs_contMDiff :
    ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
      (fun b : ℝ × (W × ℝ) => Hs b.1 b.2.1 b.2.2) := by
  have hc : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
      (fun b : ℝ × (W × ℝ) => c b.1) :=
    c_contDiff.contMDiff.comp contMDiff_fst
  have hh : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, Coord 2)).prod (𝓘(ℝ, ℝ)))) (𝓘(ℝ, ℝ)) ∞
      (fun b : ℝ × (W × ℝ) => h b.2.1) :=
    (contMDiff_of_comp_π h_comp_π_contDiff).comp (contMDiff_fst.comp contMDiff_snd)
  exact hc.mul hh

lemma const_orbit (p : W) : IsHamiltonianOrbit symp H (fun _ => p) := by
  refine ⟨fun _ => rfl, contMDiff_const, fun t v => ?_⟩
  have h1 : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Coord 2)) (fun _ => p) t) 1 = (0 : Coord 2) := by
    rw [mfderiv_const]; rfl
  have h2 : (mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, ℝ)) (fun q => H q t) p) v = (0 : ℝ) := by
    simp only [H]
    rw [mfderiv_const]; rfl
  rw [h1, h2]
  change (symp p) ![0, v] = -(0 : ℝ)
  simp [symp, ω₀_apply]

lemma z_ne_x : z ≠ x := by
  intro hzx
  have h0 : z 0 = x 0 := congrFun hzx 0
  have hcoe : ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa [z, x, π] using congrArg (fun p => (ULift.down p).1) h0
  have h18 : (1 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h18 h00).mp hcoe
  norm_num at heq

lemma smoothLoopLimit_of_eventuallyEq {A : Type*} (l : Filter A) (f : A → ℝ → W) (p : W)
    (hf : ∀ᶠ a in l, ∀ r : ℝ, f a r = p) :
    SmoothLoopLimit (d := 2) l f (fun _ => p) := by
  intro t
  refine ⟨1, one_pos, ?_, ?_, ?_⟩
  · intro r _
    exact mem_chart_source (Coord 2) p
  · filter_upwards [hf] with a ha r _
    rw [ha r]
    exact mem_chart_source (Coord 2) p
  · intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hf] with a ha r _
    have hfun : (fun s => chartAt (Coord 2) p (f a s)) = (fun _ => chartAt (Coord 2) p p) := by
      ext s
      rw [ha s]
    rw [hfun]
    simpa using hε

lemma w₀_isContinuation : IsContinuationSolution symp Hs Js x w₀ := by
  let g : ℝ × ℝ → Coord 2 := fun b => q b.1 • e₀
  have hg_cd : ContDiff ℝ ∞ g :=
    (q_contDiff.comp contDiff_fst).smul contDiff_const
  refine ⟨contMDiff_comp_π hg_cd, fun _ _ => rfl, fun s t v => ?_, ?_, ?_⟩
  · dsimp only
    have hD : mfderiv (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Coord 2)) w₀ (s, t) = fderiv ℝ g (s, t) :=
      mfderiv_comp_π hg_cd (s, t)
    have hq1 :=
      (q_contDiff.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, t)
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hdg : HasFDerivAt g
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv q s) ∘L
          ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀) (s, t) :=
      hq1.smul_const e₀
    have hD10 : fderiv ℝ g (s, t) (1, 0) = deriv q s • e₀ := by
      rw [hdg.fderiv]
      simp
    have hD01 : fderiv ℝ g (s, t) (0, 1) = 0 := by
      rw [hdg.fderiv]
      simp
    have heq_Hs : ((fun q' => Hs s q' t) ∘ π) =
        fun a : Coord 2 => c s * (Real.sin (2 * Real.pi * a 0) / (2 * Real.pi)) := rfl
    have hcd : ContDiff ℝ ∞ ((fun q' => Hs s q' t) ∘ π) := by
      rw [heq_Hs]
      exact contDiff_const.mul
        ((Real.contDiff_sin.comp
          (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Coord 2 →L[ℝ] ℝ).contDiff)).div_const _)
    have hdH : mfderiv (𝓘(ℝ, Coord 2)) (𝓘(ℝ, ℝ)) (fun q' => Hs s q' t) (w₀ (s, t)) =
        fderiv ℝ ((fun q' => Hs s q' t) ∘ π) (g (s, t)) :=
      mfderiv_of_comp_π hcd (g (s, t))
    have hdHv : fderiv ℝ ((fun q' => Hs s q' t) ∘ π) (g (s, t)) v =
        c s * (Real.cos (2 * Real.pi * q s) * v 0) := by
      rw [heq_Hs]
      have h1 : HasFDerivAt (h.{0} ∘ π.{0}) (fderiv ℝ (h.{0} ∘ π.{0}) (g (s, t))) (g (s, t)) :=
        (h_comp_π_contDiff.{0}.differentiable (by simp) (g (s, t))).hasFDerivAt
      have h2 : (fun a : Coord 2 => c s * (Real.sin (2 * Real.pi * a 0) / (2 * Real.pi))) =
          fun a => c s * (h.{0} ∘ π.{0}) a := rfl
      rw [h2, (h1.const_mul (c s)).fderiv]
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, fderiv_h_comp_π.{0}]
      have hg0 : (g (s, t)) 0 = q s := by simp [g]
      rw [hg0]
    rw [hD, hD10, hD01, map_zero, add_zero, hdH, hdHv]
    simp only [symp, Js, ω₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul, e₀_zero, e₀_one, mul_one, mul_zero, J₀_apply_zero,
      J₀_apply_one]
    have hcos_ne : Real.cos (2 * Real.pi * q s) ≠ 0 := (cos_q_pos s).ne'
    simp only [c]
    field_simp [hcos_ne]
    ring
  · refine smoothLoopLimit_of_eventuallyEq atBot (fun s t => w₀ (s, t)) (π 0) ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs r
    have hs1 : 1 ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
    simp [w₀, q_zero_of_one_le hs1]
  · refine smoothLoopLimit_of_eventuallyEq atTop (fun s t => w₀ (s, t)) (π 0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs r
    have hs1 : 1 ≤ |s| := by rw [abs_of_nonneg (by linarith)]; linarith
    simp [w₀, q_zero_of_one_le hs1]

end

end OMA.P_mo_62852

theorem OMA.solution : type_of% @OMA.S_mo_62852.main := by
  refine ⟨2, OMA.P_mo_62852.W, inferInstance, OMA.P_mo_62852.instChartedSpaceW,
    OMA.P_mo_62852.instIsManifoldW, inferInstance, inferInstance,
    OMA.P_mo_62852.instSecondCountableW,
    OMA.P_mo_62852.symp, OMA.P_mo_62852.H, OMA.P_mo_62852.J,
    OMA.P_mo_62852.Hs, OMA.P_mo_62852.Js,
    OMA.P_mo_62852.x, OMA.P_mo_62852.z, OMA.P_mo_62852.w, OMA.P_mo_62852.a_seq, ?_⟩
  refine ⟨OMA.P_mo_62852.symp_isSymplectic, OMA.P_mo_62852.symp_isSymplecticallyAspherical,
    OMA.P_mo_62852.isCompatible_Js, OMA.P_mo_62852.Hs_contMDiff,
    fun s p _ => rfl, ⟨2, fun s hs => ⟨?_, rfl⟩⟩,
    OMA.P_mo_62852.const_orbit _, OMA.P_mo_62852.const_orbit _,
    OMA.P_mo_62852.z_ne_x, fun _ => OMA.P_mo_62852.w₀_isContinuation,
    ⟨0, fun _ => by simp [OMA.P_mo_62852.a_seq]⟩, ?_⟩
  · ext p t
    simp [OMA.P_mo_62852.Hs, OMA.P_mo_62852.H, OMA.P_mo_62852.c_zero_of_two_le hs]
  · refine OMA.P_mo_62852.smoothLoopLimit_of_eventuallyEq atTop
      (fun n t => OMA.P_mo_62852.w n (OMA.P_mo_62852.a_seq n, t))
      (OMA.P_mo_62852.π ((1 / 8 : ℝ) • OMA.P_mo_62852.e₀)) ?_
    refine Filter.Eventually.of_forall fun n r => ?_
    simp [OMA.P_mo_62852.w, OMA.P_mo_62852.w₀, OMA.P_mo_62852.a_seq, OMA.P_mo_62852.q_at_zero]
