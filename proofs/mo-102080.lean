import OMAStatements.S_mo_102080

namespace OMA.P_mo_102080

open OMA.S_mo_102080
open MeasureTheory
open scoped ENNReal

theorem solution :
    ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : Set H) (_ : Convex ℝ B) (_ : IsCompact B)
      [MulAction G B] [ContinuousSMul G B]
      (_ : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (z : H) = a • (x : H) + b • (y : H) →
        ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H)),
      ∃ e : B → Lp H 2 (Measure.haar : Measure G),
        Continuous e ∧ Function.Injective e ∧
        (∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          (z : H) = a • (x : H) + b • (y : H) →
          e z = a • e x + b • e y) ∧
        (∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y)) := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B _ _ _ _ hAff
  let μ : Measure G := Measure.haar
  have hfin : IsFiniteMeasure μ := inferInstance
  let f : B → G → H := fun x g => ((g⁻¹ • x : B) : H)
  have hf_joint : Continuous (fun p : B × G => f p.1 p.2) :=
    continuous_subtype_val.comp (continuous_inv.comp continuous_snd |>.smul continuous_fst)
  have hf_cont : ∀ x : B, Continuous (f x) := fun x =>
    hf_joint.comp (continuous_const.prodMk continuous_id)
  have hf_memLp : ∀ x : B, MemLp (f x) 2 μ := fun x => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf_cont x).continuousOn
    exact MemLp.of_bound (hf_cont x).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun g => hC g (Set.mem_univ g))
  let e : B → Lp H 2 μ := fun x => (hf_memLp x).toLp (f x)
  have he_cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (μ Set.univ).toReal ^ (1 / 2 : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := ε / C
    have hδ_pos : 0 < δ := div_pos hε hC_pos
    let W : Set (B × G) := {p | ‖f p.1 p.2 - f x p.2‖ < δ}
    have hW_open : IsOpen W :=
      isOpen_lt ((hf_joint.sub ((hf_cont x).comp continuous_snd)).norm) continuous_const
    have hW_sub : ({x} : Set B) ×ˢ (Set.univ : Set G) ⊆ W := by
      rintro ⟨y, g⟩ ⟨hy, -⟩
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      simp [W, hδ_pos]
    obtain ⟨U, V, hU, -, hxU, hV_univ, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hW_sub
    filter_upwards [hU.mem_nhds (hxU rfl)] with y hyU
    have hbound : ∀ g : G, ‖f y g - f x g‖ ≤ δ := fun g =>
      (show ‖f y g - f x g‖ < δ from hUV (Set.mk_mem_prod hyU (hV_univ (Set.mem_univ g)))).le
    rw [dist_eq_norm]
    have hsub : e y - e x = ((hf_memLp y).sub (hf_memLp x)).toLp (fun g => f y g - f x g) := by
      dsimp only [e]
      exact (MemLp.toLp_sub (hf_memLp y) (hf_memLp x)).symm
    rw [hsub, Lp.norm_toLp]
    have h_eLp := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (C := δ)
      (Filter.Eventually.of_forall hbound)
    have h_toReal : (eLpNorm (fun g => f y g - f x g) 2 μ).toReal ≤
        δ * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
      have hfin_rhs : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal δ ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
          ENNReal.ofReal_ne_top
      have h1 := ENNReal.toReal_mono hfin_rhs h_eLp
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le,
        ← ENNReal.toReal_rpow, mul_comm] at h1
      simpa [one_div] using h1
    have hlt : δ * (μ Set.univ).toReal ^ (1 / 2 : ℝ) < ε := by
      dsimp only [δ, C]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hC_pos]
      nlinarith
    exact lt_of_le_of_lt h_toReal hlt
  have he_inj : Function.Injective e := by
    intro x y hxy
    have hae : f x =ᵐ[μ] f y :=
      (MemLp.coeFn_toLp (hf_memLp x)).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp H 2 μ => (z : G → H)) hxy)).trans
          (MemLp.coeFn_toLp (hf_memLp y)))
    have heq : f x = f y := (hf_cont x).ae_eq_iff_eq μ (hf_cont y) |>.mp hae
    have h1 := congrFun heq (1 : G)
    simp only [f, inv_one, one_smul] at h1
    exact Subtype.ext h1
  have he_aff : ∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (z : H) = a • (x : H) + b • (y : H) → e z = a • e x + b • e y := by
    intro x y z a b ha hb hab hz
    have hpt : f z = fun g => a • f x g + b • f y g := by
      funext g
      exact hAff g⁻¹ x y z a b ha hb hab hz
    dsimp only [e]
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans
      ((Filter.EventuallyEq.of_eq hpt).trans (MemLp.coeFn_toLp _).symm))
  have he_iso : ∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y) := by
    intro g x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsub1 : e (g • x) - e (g • y) =
        ((hf_memLp (g • x)).sub (hf_memLp (g • y))).toLp (fun h => f (g • x) h - f (g • y) h) :=
      (MemLp.toLp_sub (hf_memLp (g • x)) (hf_memLp (g • y))).symm
    have hsub2 : e x - e y =
        ((hf_memLp x).sub (hf_memLp y)).toLp (fun h => f x h - f y h) :=
      (MemLp.toLp_sub (hf_memLp x) (hf_memLp y)).symm
    rw [hsub1, hsub2, Lp.norm_toLp, Lp.norm_toLp]
    congr 1
    have hcomp : (fun h : G => f (g • x) h - f (g • y) h) =
        (fun h : G => f x h - f y h) ∘ (fun h : G => g⁻¹ * h) := by
      funext h
      simp only [Function.comp_apply, f, mul_inv_rev, inv_inv, mul_smul]
    rw [hcomp]
    have hmp : MeasurePreserving (fun h : G => g⁻¹ * h) μ μ :=
      measurePreserving_mul_left μ g⁻¹
    exact eLpNorm_comp_measurePreserving
      ((hf_cont x).sub (hf_cont y)).aestronglyMeasurable hmp
  exact ⟨e, he_cont, he_inj, he_aff, he_iso⟩

end OMA.P_mo_102080

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := OMA.P_mo_102080.solution
