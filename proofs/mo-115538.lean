import OMAStatements.S_mo_115538
import Mathlib

/-! The first two claims are `condExp_ae_eq_integral_condExpKernel`. For almost every `ω` the
bound `M` is integrable for `condExpKernel P m ω`, so differentiation under the integral sign
applies. For the last claim, `∫ D (u ω, y) dκ ω` is `m`-measurable and its set integrals over
`m`-measurable sets agree with those of `D (u ω, ω)`, through the identity
`P.trim ⊗ condExpKernel = map diag P`. -/

namespace OMA.X115538

open MeasureTheory ProbabilityTheory

section
variable {Ω E : Type} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem p1 (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (H : ℝ × Ω → E) (M : Ω → ℝ) (hH : Measurable H) (hM : Integrable M P)
    (hb : ∀ t ω, ‖H (t, ω)‖ ≤ M ω) (t : ℝ) :
    (fun ω => ∫ y, H (t, y) ∂condExpKernel P m ω) =ᵐ[P] P[fun ω => H (t, ω) | m] := by
  have hf : Integrable (fun ω => H (t, ω)) P :=
    Integrable.mono' hM (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun ω => hb t ω))
  exact (condExp_ae_eq_integral_condExpKernel hm hf).symm

theorem p3 (P : Measure Ω) [IsProbabilityMeasure P]
    (H D : ℝ × Ω → E) (M : Ω → ℝ) (hH : Measurable H) (hD : Measurable D) (hM : Integrable M P)
    (hd : ∀ t ω, HasDerivAt (fun s => H (s, ω)) (D (t, ω)) t)
    (hb : ∀ t ω, ‖H (t, ω)‖ ≤ M ω ∧ ‖D (t, ω)‖ ≤ M ω) :
    ∀ᵐ ω ∂P, ∀ t, HasDerivAt (fun t => ∫ y, H (t, y) ∂condExpKernel P m ω)
      (∫ y, D (t, y) ∂condExpKernel P m ω) t := by
  filter_upwards [hM.condExpKernel_ae (m := m)] with ω hω t
  have hHm : ∀ x, AEStronglyMeasurable (fun y => H (x, y)) (condExpKernel P m ω) := fun x =>
    (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (fun y => D (t, y)) (condExpKernel P m ω) :=
    (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := condExpKernel P m ω)
    (F := fun t y => H (t, y)) (F' := fun t y => D (t, y)) (x₀ := t) (bound := M) Filter.univ_mem
    (Filter.Eventually.of_forall hHm)
    (hω.mono' (hHm t) (ae_of_all _ (fun y => (hb t y).1))) hDm
    (ae_of_all _ (fun y x _ => (hb x y).2)) hω (ae_of_all _ (fun y x _ => hd x y))
  exact this.2

theorem p4 (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (D : ℝ × Ω → E) (M : Ω → ℝ) (hD : Measurable D) (hM : Integrable M P)
    (hb : ∀ t ω, ‖D (t, ω)‖ ≤ M ω) (u : Ω → ℝ) (hu : Measurable[m] u) :
    (fun ω => ∫ y, D (u ω, y) ∂condExpKernel P m ω) =ᵐ[P] P[fun ω => D (u ω, ω) | m] := by
  have hΦ : Measurable[m.prod mΩ] (fun p : Ω × Ω => D (u p.1, p.2)) :=
    hD.comp (Measurable.prodMk (hu.comp measurable_fst) measurable_snd)
  have hu' : Measurable u := hu.mono hm le_rfl
  have hf_meas : Measurable (fun ω => D (u ω, ω)) := hD.comp (hu'.prodMk measurable_id)
  have hf : Integrable (fun ω => D (u ω, ω)) P :=
    Integrable.mono' hM hf_meas.aestronglyMeasurable (ae_of_all _ (fun ω => hb _ _))
  have hg_sm : StronglyMeasurable[m] (fun ω => ∫ y, D (u ω, y) ∂condExpKernel P m ω) :=
    StronglyMeasurable.integral_kernel_prod_right (f := fun ω y => D (u ω, y))
      hΦ.stronglyMeasurable
  have hgb : ∀ᵐ ω ∂P, ‖∫ y, D (u ω, y) ∂condExpKernel P m ω‖ ≤
      ∫ y, M y ∂condExpKernel P m ω := by
    filter_upwards [hM.condExpKernel_ae (m := m)] with ω hω
    exact norm_integral_le_of_norm_le hω (ae_of_all _ (fun y => hb _ _))
  have hg_int : Integrable (fun ω => ∫ y, D (u ω, y) ∂condExpKernel P m ω) P :=
    Integrable.mono' (hM.integral_condExpKernel (m := m)) (hg_sm.mono hm).aestronglyMeasurable hgb
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun s _ _ => hg_int.integrableOn)
    (fun s hs _ => ?_) hg_sm.aestronglyMeasurable
  have hs' : MeasurableSet s := hm s hs
  have hdiag : Measurable[mΩ, m.prod mΩ] (Function.diag : Ω → Ω × Ω) :=
    Measurable.prodMk (measurable_id'' hm) measurable_id
  have hfs : MeasurableSet[m.prod mΩ] (Prod.fst ⁻¹' s : Set (Ω × Ω)) := measurable_fst hs
  have hφ : StronglyMeasurable[m.prod mΩ]
      ((Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2))) :=
    hΦ.stronglyMeasurable.indicator hfs
  have hφint : Integrable ((Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2)))
      (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag P) := by
    letI : MeasurableSpace (Ω × Ω) := m.prod mΩ
    rw [integrable_map_measure hφ.aestronglyMeasurable hdiag.aemeasurable]
    exact (hf.indicator hs').congr (ae_of_all _ (fun x => by
      by_cases hx : x ∈ s <;> simp [hx, Function.comp, Function.diag, Set.indicator]))
  have hφint' := hφint
  rw [← compProd_trim_condExpKernel hm] at hφint'
  calc ∫ x in s, (∫ y, D (u x, y) ∂condExpKernel P m x) ∂P
      = ∫ x, s.indicator (fun x => ∫ y, D (u x, y) ∂condExpKernel P m x) x ∂P :=
        (integral_indicator hs').symm
    _ = ∫ x, s.indicator (fun x => ∫ y, D (u x, y) ∂condExpKernel P m x) x ∂(P.trim hm) :=
        integral_trim hm (hg_sm.indicator hs)
    _ = ∫ x, ∫ y, (Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2)) (x, y)
          ∂condExpKernel P m x ∂(P.trim hm) := by
        congr 1; funext x
        by_cases hx : x ∈ s <;> simp [hx, Set.indicator]
    _ = ∫ p, (Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2)) p
          ∂((P.trim hm) ⊗ₘ condExpKernel P m) := (Measure.integral_compProd hφint').symm
    _ = ∫ p, (Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2)) p
          ∂(@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag P) := by
        rw [compProd_trim_condExpKernel hm]
    _ = ∫ x, (Prod.fst ⁻¹' s).indicator (fun p : Ω × Ω => D (u p.1, p.2)) (Function.diag x) ∂P :=
        by letI : MeasurableSpace (Ω × Ω) := m.prod mΩ
           exact integral_map hdiag.aemeasurable hφ.aestronglyMeasurable
    _ = ∫ x, s.indicator (fun x => D (u x, x)) x ∂P := rfl
    _ = ∫ x in s, D (u x, x) ∂P := integral_indicator hs'

end

end OMA.X115538

open OMA.X115538 in
theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m
  intro hm H D M hH hD hM hd hb F G
  exact ⟨fun t => p1 (mΩ := mΩ) m P hm H M hH hM (fun t ω => (hb t ω).1) t,
    fun t => p1 (mΩ := mΩ) m P hm D M hD hM (fun t ω => (hb t ω).2) t,
    p3 (mΩ := mΩ) m P H D M hH hD hM hd hb,
    fun u hu => p4 (mΩ := mΩ) m P hm D M hD hM (fun t ω => (hb t ω).2) u hu⟩
