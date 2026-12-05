import OMAStatements.S_mo_419004
open Diffeology
open OMA.S_mo_419004
namespace OMAAux_S_mo_419004

theorem main_aux :
    ∃ D₁ D₂ : DiffeologicalSpace Bool,
      D₁.dTopology = ⊤ ∧ D₂.dTopology = ⊤ ∧
      (∀ f : Bool → ℝ, @DSmooth Bool ℝ D₁ _ f ↔ f false = f true) ∧
      (∀ f : Bool → ℝ, @DSmooth Bool ℝ D₂ _ f ↔ f false = f true) ∧
      ¬ @DSmooth Bool Bool D₁ D₂ id  := by
  classical
  let X := EuclideanSpace ℝ (Fin 1)
  let z : X := 0
  let step : Bool → X → Bool := fun b x => if x = z then b else !b
  have stepm : ∀ b, Measurable (step b) := fun b =>
    Measurable.ite (measurableSet_singleton z) measurable_const measurable_const
  have line : ∀ ε : ℝ, 0 < ε → ∃ y : X, y ≠ z ∧ dist y z < ε := by
    intro ε ε0
    refine ⟨EuclideanSpace.single 0 (ε / 2), ?_, ?_⟩
    · intro h
      have := congrArg (fun y : X => y 0) h
      simp [z] at this
      linarith
    · have e : ‖(EuclideanSpace.single (0 : Fin 1) (ε / 2) : X)‖ = ε / 2 := by
        have h := PiLp.norm_toLp_single (p := 2) (β := fun _ : Fin 1 => ℝ) 0 (ε / 2)
        rw [Real.norm_eq_abs, abs_of_pos (half_pos ε0)] at h
        exact h
      show dist _ (0 : X) < ε
      rw [dist_zero_right, e]
      linarith
  have nopen : ∀ b, ¬ IsOpen (step b ⁻¹' {b}) := by
    intro b h
    have mem : z ∈ step b ⁻¹' {b} := by simp [step]
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.mp h z mem
    obtain ⟨y, y0, yd⟩ := line ε ε0
    have := hε (Metric.mem_ball.mpr yd)
    simp [step, y0] at this
  have ncont : ∀ f : Bool → ℝ, f false ≠ f true → ¬ Continuous (f ∘ step true) := by
    intro f hf h
    have : step true ⁻¹' {true} = (f ∘ step true) ⁻¹' {f false}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Function.comp_apply]
      cases step true x
      · simp
      · simp [Ne.symm hf]
    exact nopen true (this ▸ isOpen_compl_singleton.preimage h)
  have indiscrete : ∀ T : TopologicalSpace Bool, (∀ b, T.IsOpen {b} → IsOpen (step b ⁻¹' {b})) → T = ⊤ := by
    intro T hT
    refine TopologicalSpace.ext_iff.mpr fun u => ?_
    rw [TopologicalSpace.isOpen_top_iff]
    constructor
    · intro hu
      by_contra h
      rw [not_or] at h
      obtain ⟨b, hb⟩ : ∃ b, u = {b} := by
        obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr h.1
        refine ⟨b, Set.eq_singleton_iff_unique_mem.mpr ⟨hb, fun c hc => ?_⟩⟩
        by_contra hcb
        refine h.2 (Set.eq_univ_of_forall fun d => ?_)
        have : d = b ∨ d = c := by
          cases b <;> cases c <;> cases d <;> simp at hcb ⊢
        rcases this with rfl | rfl
        · exact hb
        · exact hc
      rw [hb] at hu
      exact nopen b (hT b hu)
    · rintro (rfl | rfl)
      · exact @isOpen_empty _ T
      · exact @isOpen_univ _ T
  let D1 : DiffeologicalSpace Bool :=
    { plots := fun _ => Set.univ
      constant_plots := fun _ => Set.mem_univ _
      plot_reparam := fun _ _ => Set.mem_univ _
      locality := fun _ => Set.mem_univ _ }
  have loc : ∀ {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Bool}, (∀ x : EuclideanSpace ℝ (Fin n), ∃ u : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen u ∧ x ∈ u ∧ ∀ {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}, (∀ x, f x ∈ u) →
        ContDiff ℝ (⊤ : ℕ∞) f → Measurable (p ∘ f)) → Measurable p := by
    intro n p h
    have : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r : ℝ, 0 < r ∧ MeasurableSet (p ⁻¹' {true} ∩ Metric.ball x r) := by
      intro x
      obtain ⟨u, uo, xu, hu⟩ := h x
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp uo x xu
      refine ⟨r, r0, ?_⟩
      let B := OpenPartialHomeomorph.univBall x r
      have src : B.source = Set.univ := OpenPartialHomeomorph.univBall_source x r
      have tgt : B.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x r0
      have into : ∀ y, B y ∈ u := fun y => hr (by
        rw [← tgt]
        exact B.map_source (by rw [src]; trivial))
      have meas : Measurable (p ∘ B) := hu into OpenPartialHomeomorph.contDiff_univBall
      have cont : ContinuousOn B.symm (Metric.ball x r) := by
        rw [← tgt]
        exact B.continuousOn_symm
      have res : Measurable ((Metric.ball x r).restrict B.symm) :=
        (continuousOn_iff_continuous_restrict.mp cont).measurable
      have comp : Measurable ((p ∘ B) ∘ (Metric.ball x r).restrict B.symm) := meas.comp res
      have e : p ⁻¹' {true} ∩ Metric.ball x r =
          Subtype.val '' (((p ∘ B) ∘ (Metric.ball x r).restrict B.symm) ⁻¹' {true}) := by
        have inv : ∀ y ∈ Metric.ball x r, B (B.symm y) = y := fun y hy => B.right_inv (by rw [tgt]; exact hy)
        ext y
        constructor
        · rintro ⟨hp, hy⟩
          refine ⟨⟨y, hy⟩, ?_, rfl⟩
          show p (B (B.symm y)) = true
          rw [inv y hy]
          exact hp
        · rintro ⟨⟨w, hw⟩, hp, rfl⟩
          have hp' : p (B (B.symm w)) = true := hp
          rw [inv w hw] at hp'
          exact ⟨hp', hw⟩
      rw [e]
      exact measurableSet_ball.subtype_image (comp (measurableSet_singleton true))
    choose r r0 hr using this
    obtain ⟨T, Tc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => Metric.ball x (r x))
      (fun _ => Metric.isOpen_ball)
    have cover : p ⁻¹' {true} = ⋃ x ∈ T, p ⁻¹' {true} ∩ Metric.ball x (r x) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro hy
        have : y ∈ ⋃ x, Metric.ball x (r x) := Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (r0 y)⟩
        rw [← hT] at this
        simp only [Set.mem_iUnion, exists_prop] at this
        obtain ⟨x, xT, hx⟩ := this
        exact ⟨x, xT, hy, hx⟩
      · rintro ⟨_, _, hy, _⟩
        exact hy
    have tm : MeasurableSet (p ⁻¹' {true}) := by
      rw [cover]
      exact MeasurableSet.biUnion Tc fun x _ => hr x
    refine measurable_to_countable' fun b => ?_
    cases b
    · have : p ⁻¹' {false} = (p ⁻¹' {true})ᶜ := by
        ext y
        simp
      rw [this]
      exact tm.compl
    · exact tm
  let D2 : DiffeologicalSpace Bool :=
    { plots := fun _ => {p | Measurable p}
      constant_plots := fun _ => measurable_const
      plot_reparam := fun hp hf => Measurable.comp hp hf.continuous.measurable
      locality := fun h => loc h }
  have top1 : D1.dTopology = ⊤ := by
    refine indiscrete _ fun b hb => ?_
    exact @Iff.mp _ _ (@DiffeologicalSpace.isOpen_iff_preimages_plots Bool D1 {b}) hb 1 (step b) (Set.mem_univ (step b))
  have top2 : D2.dTopology = ⊤ := by
    refine indiscrete _ fun b hb => ?_
    exact @Iff.mp _ _ (@DiffeologicalSpace.isOpen_iff_preimages_plots Bool D2 {b}) hb 1 (step b) (stepm b)
  have smooth : ∀ D : DiffeologicalSpace Bool, @Diffeology.IsPlot Bool D 1 (step true) →
      ∀ f : Bool → ℝ, (@Diffeology.DSmooth Bool ℝ D _ f ↔ f false = f true) := by
    intro D hD f
    constructor
    · intro h
      by_contra hf
      have := h 1 (step true) hD
      rw [Diffeology.isPlot_iff_contDiff] at this
      exact ncont f hf this.continuous
    · intro h n p _
      have : f ∘ p = fun _ => f true := by
        funext x
        show f (p x) = f true
        cases p x
        · exact h
        · rfl
      rw [this, Diffeology.isPlot_iff_contDiff]
      exact contDiff_const
  refine ⟨D1, D2, top1, top2, smooth D1 (Set.mem_univ _), smooth D2 (stepm true), fun h => ?_⟩
  have bad : ∃ S : Set X, ¬ MeasurableSet S := by
    by_contra hS
    have all : ∀ S : Set X, MeasurableSet S := fun S => by
      by_contra c
      exact hS ⟨S, c⟩
    have : Cardinal.mk (Set X) ≤ Cardinal.continuum := by
      have hb := TopologicalSpace.isBasis_countableBasis X
      have gen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom (TopologicalSpace.countableBasis X) := by
        rw [BorelSpace.measurable_eq (α := X)]
        exact hb.borel_eq_generateFrom
      have le := MeasurableSpace.cardinal_measurableSet_le_continuum (s := TopologicalSpace.countableBasis X)
        ((Cardinal.le_aleph0_iff_set_countable.mpr (TopologicalSpace.countable_countableBasis X)).trans
          Cardinal.aleph0_le_continuum)
      have e : {t : Set X | @MeasurableSet X (MeasurableSpace.generateFrom (TopologicalSpace.countableBasis X)) t} = Set.univ := by
        refine Set.eq_univ_of_forall fun t => ?_
        show @MeasurableSet X (MeasurableSpace.generateFrom (TopologicalSpace.countableBasis X)) t
        rw [← gen]
        exact all t
      rw [e, Cardinal.mk_univ] at le
      exact le
    have X_card : Cardinal.mk X = Cardinal.continuum := by
      have : X ≃ ℝ := (EuclideanSpace.equiv (Fin 1) ℝ).toEquiv.trans (Equiv.funUnique (Fin 1) ℝ)
      rw [Cardinal.mk_congr this, Cardinal.mk_real]
    rw [Cardinal.mk_set, X_card] at this
    exact absurd this (not_le.mpr (Cardinal.cantor _))
  obtain ⟨S, hS⟩ := bad
  let p : X → Bool := fun x => decide (x ∈ S)
  have : Measurable p := h 1 p (Set.mem_univ _)
  have e : p ⁻¹' {true} = S := by
    ext x
    simp [p]
  exact hS (e ▸ this (measurableSet_singleton true))
end OMAAux_S_mo_419004

theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by exact @OMAAux_S_mo_419004.main_aux
