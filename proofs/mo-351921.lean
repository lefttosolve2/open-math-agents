import OMAStatements.S_mo_351921

open MeasureTheory ProbabilityTheory OMA.S_mo_351921

namespace OMA.P_mo_351921

theorem measurable_restrict {A : Type*} (U : Set A) : Measurable (restrictField U) :=
  measurable_pi_lambda _ fun s => measurable_pi_apply s.val

theorem measurable_kernel {B : Type*} [Fintype B] {S : B → Type*}
    {K : (b : B) → ((S b → ℝ) × (S b → ℝ)) → ℝ}
    (hK : ∀ b, Measurable (K b)) : Measurable (globalKernel K) := by
  unfold globalKernel
  exact Finset.measurable_prod Finset.univ fun b _ => (hK b).comp
    (measurable_fst.eval.prodMk measurable_snd.eval)

theorem integration {Ω B : Type*} [MeasurableSpace Ω] [Fintype B] {S : B → Type*}
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ ψ : Ω → Field S}
    (hz : Measurable ζ) (hp : Measurable ψ) (hi : IndepFun ζ ψ P)
    (hb : iIndepFun (fun b ω => ζ ω b) P)
    {K : (b : B) → ((S b → ℝ) × (S b → ℝ)) → ℝ}
    (hK : ∀ b, Measurable (K b)) :
    Measurable (fun y => ∫ z, globalKernel K (z, y) ∂P.map ζ) ∧
    (∀ b, Measurable (fun y => ∫ z, K b (z, y) ∂P.map (fun ω => ζ ω b))) ∧
    (∀ b (y : Field S), (∫ z, K b (z b, y b) ∂P.map ζ) =
      ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (∀ y, (∫ z, globalKernel K (z, y) ∂P.map ζ) =
      ∏ b, ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (Integrable (fun ω => globalKernel K (ζ ω, ψ ω)) P →
      ∀ᵐ y ∂P.map ψ, Integrable (fun z => globalKernel K (z, y)) (P.map ζ)) := by
  have hzB (b : B) : Measurable (fun ω => ζ ω b) := hz.eval
  letI : IsProbabilityMeasure (P.map ζ) := Measure.isProbabilityMeasure_map hz.aemeasurable
  letI : IsProbabilityMeasure (P.map ψ) := Measure.isProbabilityMeasure_map hp.aemeasurable
  letI (b : B) : IsProbabilityMeasure (P.map (fun ω => ζ ω b)) :=
    Measure.isProbabilityMeasure_map (hzB b).aemeasurable
  have hG := measurable_kernel hK
  refine ⟨hG.stronglyMeasurable.integral_prod_left'.measurable, fun b =>
    (hK b).stronglyMeasurable.integral_prod_left'.measurable, ?_, ?_, ?_⟩
  · intro b y
    have he : Measurable (fun z : S b → ℝ => K b (z, y b)) :=
      (hK b).comp measurable_prodMk_right
    have hm : (P.map ζ).map (fun z => z b) = P.map (fun ω => ζ ω b) :=
      Measure.map_map (measurable_pi_apply b) hz
    rw [← hm, integral_map_of_stronglyMeasurable (measurable_pi_apply b) he.stronglyMeasurable]
  · intro y
    have he : P.map ζ = Measure.pi (fun b => P.map (fun ω => ζ ω b)) :=
      hb.map_fun_eq_pi_map fun b => (hzB b).aemeasurable
    rw [he]
    exact integral_fintype_prod_eq_prod (fun b z => K b (z, y b))
  · intro h
    have hm : Integrable (globalKernel K) (P.map (fun ω => (ζ ω, ψ ω))) :=
      (integrable_map_measure hG.aestronglyMeasurable (hz.prodMk hp).aemeasurable).2 h
    rw [hi.map_prod_eq_prod_map_map hz.aemeasurable hp.aemeasurable] at hm
    exact hm.prod_left_ae

end OMA.P_mo_351921

open OMA.P_mo_351921

theorem OMA.solution : type_of% @OMA.S_mo_351921.main := by
  intro Ω B _ _ S J _ _ T P _ ζ ψ F hz hp hi hg hc
  have hb : iIndepFun (fun b ω => ζ ω b) P :=
    hg.iIndepFun_of_covariance_eq_zero (fun b s => (hz.eval.eval).aemeasurable) hc
  constructor
  · intro h
    choose f hf hF using fun b i => (h b i).exists_eq_measurable_comp
    have hBlock (b : B) : Measurable (blockProduct T f b) := by
      unfold blockProduct
      exact Finset.measurable_prod Finset.univ fun i _ => (hf b i).comp (measurable_restrict (T b i))
    have hField : Measurable (fieldProduct (blockProduct T f)) := by
      unfold fieldProduct
      exact Finset.measurable_prod Finset.univ fun b _ => (hBlock b).comp (measurable_pi_apply b)
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) := blockProduct T f b (p.1 + p.2)
    have hK (b : B) : Measurable (K b) :=
      (hBlock b).comp (measurable_fst.add measurable_snd)
    have hre (ω : Ω) : fieldProduct (blockProduct T f) (ζ ω + ψ ω) = ∏ b, ∏ i, F b i ω := by
      simp [fieldProduct, blockProduct, hF, Function.comp_def]
    obtain ⟨hGlobal, hLocal, hMarginal, hProd, hSlice⟩ := integration hz hp hi hb hK
    refine ⟨f, fun b i => ⟨hf b i, congrFun (hF b i)⟩, hField, hre,
      hGlobal, hLocal, hMarginal, hProd, ?_⟩
    intro hInt
    exact hSlice (by simpa only [show (fun ω => globalKernel K (ζ ω, ψ ω)) =
      (fun ω => ∏ b, ∏ i, F b i ω) from funext hre])
  · intro h
    choose f hf hF using fun b i => (h b i).exists_eq_measurable_comp
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) :=
      ∏ i, f b i (restrictField (T b i) p.1, restrictField (T b i) p.2)
    have hK (b : B) : Measurable (K b) := by
      exact Finset.measurable_prod Finset.univ fun i _ => (hf b i).comp
        (((measurable_restrict (T b i)).comp measurable_fst).prodMk
          ((measurable_restrict (T b i)).comp measurable_snd))
    have hre (b : B) (ω : Ω) : K b (ζ ω b, ψ ω b) = ∏ i, F b i ω := by
      simp [K, hF, Function.comp_def]
    have hEval (ω : Ω) : globalKernel K (ζ ω, ψ ω) = ∏ b, ∏ i, F b i ω := by
      simp only [globalKernel, hre]
    obtain ⟨hGlobal, hLocal, hMarginal, hProd, hSlice⟩ := integration hz hp hi hb hK
    refine ⟨K, fun b => ⟨hK b, hre b⟩, measurable_kernel hK, hEval,
      hGlobal, hLocal, hMarginal, hProd, ?_⟩
    intro hInt
    exact hSlice (by simpa only [funext hEval])
