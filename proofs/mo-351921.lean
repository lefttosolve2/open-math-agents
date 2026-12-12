import OMAStatements.S_mo_351921

open MeasureTheory ProbabilityTheory OMA.S_mo_351921

private theorem measurable_restrictField {A : Type*} (U : Set A) :
    Measurable (restrictField U) :=
  measurable_pi_lambda _ fun s => measurable_pi_apply (s : A)

/-- A product of local kernels integrates against the product law of the fluctuation blocks. -/
private theorem integrate_kernels
    {Ω B : Type*} [MeasurableSpace Ω] [Fintype B] {S : B → Type*}
    [∀ b, Fintype (S b)] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ ψ : Ω → Field S} (hζ : Measurable ζ) (hψ : Measurable ψ) (hind : IndepFun ζ ψ P)
    (hπ : P.map ζ = Measure.pi (fun b => P.map (fun ω => ζ ω b)))
    (K : (b : B) → ((S b → ℝ) × (S b → ℝ)) → ℝ) (hK : ∀ b, Measurable (K b)) :
    Measurable (globalKernel K) ∧
    Measurable (fun y => ∫ z, globalKernel K (z, y) ∂P.map ζ) ∧
    (∀ b, Measurable (fun y => ∫ z, K b (z, y) ∂P.map (fun ω => ζ ω b))) ∧
    (∀ b (y : Field S), (∫ z, K b (z b, y b) ∂P.map ζ) =
      ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (∀ y, (∫ z, globalKernel K (z, y) ∂P.map ζ) =
      ∏ b, ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (Integrable (fun ω => globalKernel K (ζ ω, ψ ω)) P →
      ∀ᵐ y ∂P.map ψ, Integrable (fun z => globalKernel K (z, y)) (P.map ζ)) := by
  classical
  have hg : Measurable (globalKernel K) := by
    apply Finset.measurable_prod Finset.univ
    intro b _
    exact (hK b).comp (measurable_fst.eval.prodMk measurable_snd.eval)
  refine ⟨hg, hg.stronglyMeasurable.integral_prod_left'.measurable,
    fun b => (hK b).stronglyMeasurable.integral_prod_left'.measurable, ?_, ?_, ?_⟩
  · intro b y
    have hEval : Measurable (fun z : Field S => z b) := measurable_pi_apply b
    have hmap : (P.map ζ).map (fun z : Field S => z b) = P.map (fun ω => ζ ω b) :=
      Measure.map_map hEval hζ
    have hslice : Measurable (fun z => K b (z, y b)) :=
      (hK b).comp (measurable_id.prodMk measurable_const)
    rw [← hmap, integral_map_of_stronglyMeasurable hEval hslice.stronglyMeasurable]
  · intro y
    rw [hπ]
    exact integral_fintype_prod_eq_prod (fun b z => K b (z, y b))
  · intro hInt
    have hJoint := hind.map_prod_eq_prod_map_map hζ.aemeasurable hψ.aemeasurable
    have hProd : Integrable (globalKernel K) ((P.map ζ).prod (P.map ψ)) := by
      rw [← hJoint]
      exact (integrable_map_measure hg.aestronglyMeasurable
        (hζ.prodMk hψ).aemeasurable).2 hInt
    exact hProd.prod_left_ae

theorem OMA.solution : type_of% @OMA.S_mo_351921.main := by
  classical
  intro Ω B mΩ instB S J instS instJ T P hP ζ ψ F hζ hψ hind hGaussian hcov
  have hζb (b : B) : Measurable (fun ω => ζ ω b) := hζ.eval
  have hindBlocks : iIndepFun (fun b ω => ζ ω b) P :=
    hGaussian.iIndepFun_of_covariance_eq_zero
      (fun b s => (hζb b).eval.aemeasurable) hcov
  have hπ : P.map ζ = Measure.pi (fun b => P.map (fun ω => ζ ω b)) :=
    iIndepFun.map_fun_eq_pi_map (fun b => (hζb b).aemeasurable) hindBlocks
  constructor
  · intro hlocal
    have hFactor (b : B) (i : J b) :
        ∃ f : (T b i → ℝ) → ℝ, Measurable f ∧
          ∀ ω, F b i ω = f (restrictField (T b i) ((ζ ω + ψ ω) b)) := by
      obtain ⟨f, hf, he⟩ := (hlocal b i).exists_eq_measurable_comp
      exact ⟨f, hf, congrFun he⟩
    choose f hf using hFactor
    have hg (b : B) : Measurable (blockProduct T f b) := by
      apply Finset.measurable_prod Finset.univ
      intro i _
      exact (hf b i).1.comp (measurable_restrictField (T b i))
    have hglobal : Measurable (fieldProduct (blockProduct T f)) := by
      apply Finset.measurable_prod Finset.univ
      intro b _
      exact (hg b).comp (measurable_pi_apply b)
    have hEq (ω : Ω) :
        fieldProduct (blockProduct T f) (ζ ω + ψ ω) = ∏ b, ∏ i, F b i ω :=
      Finset.prod_congr rfl fun b _ =>
        Finset.prod_congr rfl fun i _ => ((hf b i).2 ω).symm
    -- Evaluating the global kernel at (z, y) now evaluates the same field product at z + y.
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) := blockProduct T f b (p.1 + p.2)
    have hK (b : B) : Measurable (K b) := (hg b).comp (measurable_fst.add measurable_snd)
    obtain ⟨_, hMeas, hLocalMeas, hBlock, hProd, hInt⟩ :=
      integrate_kernels hζ hψ hind hπ K hK
    refine ⟨f, hf, hglobal, hEq, hMeas, hLocalMeas, hBlock, hProd, fun h => hInt ?_⟩
    exact h.congr (Filter.Eventually.of_forall fun ω => (hEq ω).symm)
  · intro hlocal
    have hFactor (b : B) (i : J b) :
        ∃ k : ((T b i → ℝ) × (T b i → ℝ)) → ℝ, Measurable k ∧
          ∀ ω, F b i ω = k (restrictField (T b i) (ζ ω b), restrictField (T b i) (ψ ω b)) := by
      obtain ⟨k, hk, he⟩ := (hlocal b i).exists_eq_measurable_comp
      exact ⟨k, hk, congrFun he⟩
    choose k hk using hFactor
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) :=
      ∏ i, k b i (restrictField (T b i) p.1, restrictField (T b i) p.2)
    have hK (b : B) : Measurable (K b) := by
      apply Finset.measurable_prod Finset.univ
      intro i _
      have hr := measurable_restrictField (T b i)
      exact (hk b i).1.comp ((hr.comp measurable_fst).prodMk (hr.comp measurable_snd))
    have hBlockEq (b : B) (ω : Ω) : K b (ζ ω b, ψ ω b) = ∏ i, F b i ω :=
      Finset.prod_congr rfl fun i _ => ((hk b i).2 ω).symm
    have hEq (ω : Ω) : globalKernel K (ζ ω, ψ ω) = ∏ b, ∏ i, F b i ω :=
      Finset.prod_congr rfl fun b _ => hBlockEq b ω
    obtain ⟨hg, hMeas, hLocalMeas, hBlock, hProd, hInt⟩ :=
      integrate_kernels hζ hψ hind hπ K hK
    refine ⟨K, fun b => ⟨hK b, hBlockEq b⟩, hg, hEq, hMeas, hLocalMeas, hBlock, hProd,
      fun h => hInt ?_⟩
    exact h.congr (Filter.Eventually.of_forall fun ω => (hEq ω).symm)
