import OMAStatements.S_mo_251563
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open scoped ContDiff
open Complex MeasureTheory OMA.S_mo_251563

private theorem v3_2 (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 2 = c := rfl
private theorem v4_2 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl
private theorem v4_3 (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl
private theorem v5_2 (a b c d e : ℂ) : (![a, b, c, d, e] : Fin 5 → ℂ) 2 = c := rfl
private theorem v5_3 (a b c d e : ℂ) : (![a, b, c, d, e] : Fin 5 → ℂ) 3 = d := rfl
private theorem v5_4 (a b c d e : ℂ) : (![a, b, c, d, e] : Fin 5 → ℂ) 4 = e := rfl

/-! ## Section 1: The additive unipotent algebraic group `G_a <= GL_2(C)` -/

private def gaMat (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, t], ![0, 1]]

private theorem gaMat_zero : gaMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaMat]

private theorem gaMat_add (s t : ℂ) : gaMat (s + t) = gaMat s * gaMat t := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [gaMat, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private def gaGL (t : ℂ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := gaMat t
  inv := gaMat (-t)
  val_inv := by rw [← gaMat_add, add_neg_cancel, gaMat_zero]
  inv_val := by rw [← gaMat_add, neg_add_cancel, gaMat_zero]

private def dfGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ) where
  carrier := Set.range gaGL
  one_mem' := ⟨0, Units.ext gaMat_zero⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, Units.ext (gaMat_add s t)⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, Units.ext ?_⟩
    rfl

private def dfParam (g : dfGroup) : ℂ := g.1.val 0 1

private theorem gaGL_dfParam (g : dfGroup) : gaGL (dfParam g) = g.1 := by
  rcases g.2 with ⟨t, ht⟩
  have hparam : dfParam g = t := by
    change g.1.val 0 1 = t
    rw [← ht]
    simp [gaGL, gaMat]
  rw [hparam, ht]

private theorem dfParam_one : dfParam 1 = 0 := by
  simp [dfParam]

private theorem dfParam_mul (g h : dfGroup) : dfParam (g * h) = dfParam g + dfParam h := by
  have hg := gaGL_dfParam g
  have hh := gaGL_dfParam h
  change (g.1 * h.1).val 0 1 = dfParam g + dfParam h
  rw [← hg, ← hh]
  change (gaMat (dfParam g) * gaMat (dfParam h)) 0 1 = dfParam g + dfParam h
  rw [← gaMat_add]
  simp [gaMat]

private theorem dfGroup_isUnipotent : IsUnipotentAlgebraicGroup dfGroup := by
  refine ⟨?_, ?_⟩
  · refine ⟨{MvPolynomial.X (0, 0) - 1, MvPolynomial.X (1, 0), MvPolynomial.X (1, 1) - 1}, ?_⟩
    intro M
    constructor
    · rintro ⟨g, rfl⟩
      rcases g.2 with ⟨t, ht⟩
      intro P hP
      rcases hP with rfl | rfl | rfl <;> simp [← ht, gaGL, gaMat]
    · intro h
      have h00 : M 0 0 = 1 := sub_eq_zero.mp (by
        have h' := h (MvPolynomial.X (0, 0) - 1) (by simp)
        rw [map_sub, map_one, MvPolynomial.eval_X] at h'
        exact h')
      have h10 : M 1 0 = 0 := by
        simpa using h (MvPolynomial.X (1, 0)) (by simp)
      have h11 : M 1 1 = 1 := sub_eq_zero.mp (by
        have h' := h (MvPolynomial.X (1, 1) - 1) (by simp)
        rw [map_sub, map_one, MvPolynomial.eval_X] at h'
        exact h')
      refine ⟨⟨gaGL (M 0 1), ⟨M 0 1, rfl⟩⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gaGL, gaMat, h00, h10, h11]
  · intro g
    rcases g.2 with ⟨t, ht⟩
    refine ⟨2, ?_⟩
    rw [← ht, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gaGL, gaMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 2: Proper free polynomial `G_a`-action on `C^5` -/

private noncomputable def dfAct (t : ℂ) (p : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![p 0,
    p 1,
    p 2 + t * p 0,
    p 3 + t * p 1,
    p 4 + t * (1 + p 0 * p 3 ^ 2) + t ^ 2 * p 0 * p 1 * p 3 +
      (1 / 3 : ℂ) * t ^ 3 * p 0 * p 1 ^ 2]

private theorem dfAct_zero (p : Fin 5 → ℂ) : dfAct 0 p = p := by
  ext i
  fin_cases i <;> simp [dfAct]

private theorem dfAct_add (s t : ℂ) (p : Fin 5 → ℂ) :
    dfAct (s + t) p = dfAct s (dfAct t p) := by
  ext i
  fin_cases i <;> simp [dfAct] <;> ring

private noncomputable def dfTau (p q : Fin 5 → ℂ) : ℂ :=
  (q 4 - p 4) - (1 / 3 : ℂ) * (q 2 - p 2) * (p 3 ^ 2 + p 3 * q 3 + q 3 ^ 2)

private theorem dfTau_dfAct (t : ℂ) (p : Fin 5 → ℂ) :
    dfTau p (dfAct t p) = t := by
  simp only [dfTau, dfAct, v5_2, v5_3, v5_4]
  ring

private theorem dfAct_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ∞ω} {s : Set E} {ft : E → ℂ} {fp : E → (Fin 5 → ℂ)}
    (ht : ContDiffOn ℂ n ft s) (hp : ContDiffOn ℂ n fp s) :
    ContDiffOn ℂ n (fun x => dfAct (ft x) (fp x)) s := by
  rw [contDiffOn_pi]
  intro i
  have hpi : ∀ j : Fin 5, ContDiffOn ℂ n (fun x => fp x j) s :=
    fun j => (contDiff_apply ℂ ℂ j).comp_contDiffOn hp
  fin_cases i
  · simpa [dfAct] using hpi 0
  · simpa [dfAct] using hpi 1
  · simpa [dfAct] using (hpi 2).add (ht.mul (hpi 0))
  · simpa [dfAct] using (hpi 3).add (ht.mul (hpi 1))
  · simp only [dfAct]
    exact (((hpi 4).add (ht.mul (contDiffOn_const.add ((hpi 0).mul ((hpi 3).pow 2))))).add
      ((((ht.pow 2).mul (hpi 0)).mul (hpi 1)).mul (hpi 3))).add
      (((contDiffOn_const.mul (ht.pow 3)).mul (hpi 0)).mul ((hpi 1).pow 2))

private theorem dfAct_const_contDiff (t : ℂ) : ContDiff ℂ ω (dfAct t) := by
  rw [← contDiffOn_univ]
  exact dfAct_contDiff contDiffOn_const contDiffOn_id

private theorem dfAct_continuous : Continuous (fun tp : ℂ × (Fin 5 → ℂ) => dfAct tp.1 tp.2) := by
  have h : ContDiffOn ℂ ω (fun tp : ℂ × (Fin 5 → ℂ) => dfAct tp.1 tp.2) Set.univ :=
    dfAct_contDiff contDiff_fst.contDiffOn contDiff_snd.contDiffOn
  exact (contDiffOn_univ.mp h).continuous

private noncomputable abbrev dfMulAction : MulAction dfGroup (Fin 5 → ℂ) where
  smul g p := dfAct (dfParam g) p
  one_smul p := by
    change dfAct (dfParam 1) p = p
    rw [dfParam_one, dfAct_zero]
  mul_smul g h p := by
    change dfAct (dfParam (g * h)) p = dfAct (dfParam g) (dfAct (dfParam h) p)
    rw [dfParam_mul, dfAct_add]

private theorem dfAction_isPolynomial :
    @IsPolynomialAction 2 dfGroup 5 dfMulAction := by
  let tP : MvPolynomial ((Fin 2 × Fin 2) ⊕ Fin 5) ℂ := MvPolynomial.X (Sum.inl (0, 1))
  let xP : Fin 5 → MvPolynomial ((Fin 2 × Fin 2) ⊕ Fin 5) ℂ :=
    fun j => MvPolynomial.X (Sum.inr j)
  intro i
  fin_cases i
  · exact ⟨xP 0, fun g p => by
      change (dfAct (dfParam g) p) 0 = _; simp [xP, dfAct]⟩
  · exact ⟨xP 1, fun g p => by
      change (dfAct (dfParam g) p) 1 = _; simp [xP, dfAct]⟩
  · exact ⟨xP 2 + tP * xP 0, fun g p => by
      change (dfAct (dfParam g) p) 2 = _; simp [xP, tP, dfParam, dfAct, v5_2]⟩
  · exact ⟨xP 3 + tP * xP 1, fun g p => by
      change (dfAct (dfParam g) p) 3 = _; simp [xP, tP, dfParam, dfAct, v5_3]⟩
  · refine ⟨xP 4 + tP * (1 + xP 0 * xP 3 ^ 2) + tP ^ 2 * xP 0 * xP 1 * xP 3 +
      MvPolynomial.C (1 / 3 : ℂ) * tP ^ 3 * xP 0 * xP 1 ^ 2, ?_⟩
    intro g p
    change (dfAct (dfParam g) p) 4 = _
    simp [xP, tP, dfParam, dfAct, v5_4]

/-! ## Section 3: Complex-analytic geometric quotient structure on `C^5 / G_a` -/

private noncomputable abbrev dfOrbitRel : Setoid (Fin 5 → ℂ) :=
  @MulAction.orbitRel dfGroup (Fin 5 → ℂ) _ dfMulAction

private abbrev dfQuot : Type :=
  @MulAction.orbitRel.Quotient dfGroup (Fin 5 → ℂ) _ dfMulAction

private noncomputable def dfPi (p : Fin 5 → ℂ) : dfQuot :=
  Quotient.mk dfOrbitRel p

private theorem dfOrbitRel_iff (p q : Fin 5 → ℂ) :
    dfOrbitRel.r p q ↔ ∃ t : ℂ, dfAct t q = p := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨dfParam g, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨⟨gaGL t, ⟨t, rfl⟩⟩, ?_⟩
    have ht : dfParam ⟨gaGL t, ⟨t, rfl⟩⟩ = t := by simp [dfParam, gaGL, gaMat]
    change dfAct (dfParam ⟨gaGL t, ⟨t, rfl⟩⟩) q = dfAct t q
    rw [ht]

private theorem dfPi_eq_iff (p q : Fin 5 → ℂ) :
    dfPi p = dfPi q ↔ ∃ t : ℂ, dfAct t p = q := by
  change Quotient.mk dfOrbitRel p = Quotient.mk dfOrbitRel q ↔ _
  rw [Quotient.eq, dfOrbitRel_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [← dfAct_add, neg_add_cancel, dfAct_zero]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by rw [← dfAct_add, neg_add_cancel, dfAct_zero]⟩

private theorem dfPi_dfAct (t : ℂ) (p : Fin 5 → ℂ) : dfPi (dfAct t p) = dfPi p :=
  (dfPi_eq_iff _ _).mpr ⟨-t, by rw [← dfAct_add, neg_add_cancel, dfAct_zero]⟩

private theorem dfPi_continuous : Continuous dfPi :=
  continuous_quot_mk

private theorem dfPi_surjective : Function.Surjective dfPi :=
  Quotient.mk_surjective

private theorem dfPi_isOpenMap : IsOpenMap dfPi := by
  intro U hU
  rw [isOpen_coinduced]
  have hpre : dfPi ⁻¹' (dfPi '' U) = ⋃ t : ℂ, dfAct t ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, hqp⟩
      rcases (dfPi_eq_iff p q).mp hqp.symm with ⟨t, rfl⟩
      exact ⟨t, hq⟩
    · rintro ⟨t, ht⟩
      exact ⟨dfAct t p, ht, dfPi_dfAct t p⟩
  change IsOpen (dfPi ⁻¹' (dfPi '' U))
  rw [hpre]
  exact isOpen_iUnion fun t => hU.preimage (dfAct_const_contDiff t).continuous

private theorem dfQuot_t2 : T2Space dfQuot := by
  rw [t2_iff_isClosed_diagonal]
  have hqm : Topology.IsQuotientMap (Prod.map dfPi dfPi) :=
    (dfPi_isOpenMap.prodMap dfPi_isOpenMap).isQuotientMap
      (dfPi_continuous.prodMap dfPi_continuous) (dfPi_surjective.prodMap dfPi_surjective)
  rw [← hqm.isClosed_preimage]
  have hpre : Prod.map dfPi dfPi ⁻¹' Set.diagonal dfQuot =
      {pq : (Fin 5 → ℂ) × (Fin 5 → ℂ) | dfAct (dfTau pq.1 pq.2) pq.1 = pq.2} := by
    ext ⟨p, q⟩
    change dfPi p = dfPi q ↔ dfAct (dfTau p q) p = q
    rw [dfPi_eq_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rw [dfTau_dfAct]
    · intro h
      exact ⟨dfTau p q, h⟩
  rw [hpre]
  have htau : Continuous (fun pq : (Fin 5 → ℂ) × (Fin 5 → ℂ) => dfTau pq.1 pq.2) := by
    unfold dfTau
    fun_prop
  exact isClosed_eq
    (dfAct_continuous.comp (htau.prodMk continuous_fst))
    continuous_snd

private theorem dfQuot_secondCountable : SecondCountableTopology dfQuot := by
  let B := TopologicalSpace.countableBasis (Fin 5 → ℂ)
  have hB : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis (Fin 5 → ℂ)
  have hcnt : (Set.image (fun U : Set (Fin 5 → ℂ) => dfPi '' U) B).Countable :=
    (TopologicalSpace.countable_countableBasis (Fin 5 → ℂ)).image _
  have hbasis : TopologicalSpace.IsTopologicalBasis
      (Set.image (fun U : Set (Fin 5 → ℂ) => dfPi '' U) B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact dfPi_isOpenMap U (hB.isOpen hU)
    · intro q V hq hV
      rcases dfPi_surjective q with ⟨p, rfl⟩
      obtain ⟨U, hUB, hpU, hUV⟩ := hB.exists_subset_of_mem_open hq (hV.preimage dfPi_continuous)
      exact ⟨dfPi '' U, ⟨U, hUB, rfl⟩, ⟨p, hpU, rfl⟩, Set.image_subset_iff.mpr hUV⟩
  exact ⟨⟨_, hcnt, hbasis.eq_generateFrom⟩⟩

private structure AnalyticSlice where
  V : Set (Fin 4 → ℂ)
  W : Set (Fin 5 → ℂ)
  sigma : (Fin 4 → ℂ) → (Fin 5 → ℂ)
  phi : (Fin 5 → ℂ) → (Fin 4 → ℂ)
  isOpen_V : IsOpen V
  isOpen_W : IsOpen W
  inv_W : ∀ (t : ℂ) {p : Fin 5 → ℂ}, p ∈ W → dfAct t p ∈ W
  sigma_mem : ∀ {z : Fin 4 → ℂ}, z ∈ V → sigma z ∈ W
  phi_mem : ∀ {p : Fin 5 → ℂ}, p ∈ W → phi p ∈ V
  sigma_an : ContDiffOn ℂ ω sigma V
  phi_an : ContDiffOn ℂ ω phi W
  phi_inv : ∀ (t : ℂ) {p : Fin 5 → ℂ}, p ∈ W → phi (dfAct t p) = phi p
  left_inv : ∀ {z : Fin 4 → ℂ}, z ∈ V → phi (sigma z) = z
  right_inv : ∀ {p : Fin 5 → ℂ}, p ∈ W → dfPi (sigma (phi p)) = dfPi p

private theorem AnalyticSlice.preimage_image_W (S : AnalyticSlice) :
    dfPi ⁻¹' (dfPi '' S.W) = S.W := by
  ext p
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rcases (dfPi_eq_iff q p).mp hqp with ⟨t, rfl⟩
    exact S.inv_W t hq
  · intro hp
    exact ⟨p, hp, rfl⟩

private noncomputable def AnalyticSlice.toFunQ (S : AnalyticSlice) (q : dfQuot) :
    Fin 4 → ℂ :=
  @dite _ (q ∈ dfPi '' S.W) (Classical.propDecidable _)
    (fun hq => S.phi (Classical.choose hq)) (fun _ => 0)

private theorem AnalyticSlice.toFunQ_pi (S : AnalyticSlice) {p : Fin 5 → ℂ} (hp : p ∈ S.W) :
    S.toFunQ (dfPi p) = S.phi p := by
  have hmem : dfPi p ∈ dfPi '' S.W := ⟨p, hp, rfl⟩
  simp only [AnalyticSlice.toFunQ, dif_pos hmem]
  have hspec := Classical.choose_spec hmem
  rcases (dfPi_eq_iff p (Classical.choose hmem)).mp hspec.2.symm with ⟨t, ht⟩
  rw [← ht, S.phi_inv t hp]

private noncomputable def AnalyticSlice.toChart (S : AnalyticSlice) :
    OpenPartialHomeomorph dfQuot (Fin 4 → ℂ) where
  toFun := S.toFunQ
  invFun z := dfPi (S.sigma z)
  source := dfPi '' S.W
  target := S.V
  map_source' := by
    rintro _ ⟨p, hp, rfl⟩
    rw [S.toFunQ_pi hp]
    exact S.phi_mem hp
  map_target' := by
    intro z hz
    exact ⟨S.sigma z, S.sigma_mem hz, rfl⟩
  left_inv' := by
    rintro _ ⟨p, hp, rfl⟩
    rw [S.toFunQ_pi hp]
    exact S.right_inv hp
  right_inv' := by
    intro z hz
    rw [S.toFunQ_pi (S.sigma_mem hz)]
    exact S.left_inv hz
  open_source := dfPi_isOpenMap S.W S.isOpen_W
  open_target := S.isOpen_V
  continuousOn_toFun := by
    have hopen : IsOpen (dfPi '' S.W) := dfPi_isOpenMap S.W S.isOpen_W
    have hqm : Topology.IsQuotientMap dfPi :=
      dfPi_isOpenMap.isQuotientMap dfPi_continuous dfPi_surjective
    rw [continuousOn_open_iff hopen]
    intro U hU
    rw [← hqm.isOpen_preimage]
    have heq : dfPi ⁻¹' (dfPi '' S.W ∩ S.toFunQ ⁻¹' U) = S.W ∩ S.phi ⁻¹' U := by
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨hp, hU'⟩
        have hpW : p ∈ S.W := by
          rw [← S.preimage_image_W]
          exact hp
        rw [S.toFunQ_pi hpW] at hU'
        exact ⟨hpW, hU'⟩
      · rintro ⟨hpW, hU'⟩
        refine ⟨⟨p, hpW, rfl⟩, ?_⟩
        rwa [S.toFunQ_pi hpW]
    rw [heq]
    exact (continuousOn_open_iff S.isOpen_W).mp S.phi_an.continuousOn U hU
  continuousOn_invFun := dfPi_continuous.comp_continuousOn S.sigma_an.continuousOn

private theorem AnalyticSlice.trans_analytic (S₁ S₂ : AnalyticSlice) :
    ContDiffOn ℂ ω (S₁.toChart.symm.trans S₂.toChart)
      (S₁.toChart.symm.trans S₂.toChart).source := by
  have hsub : Set.MapsTo S₁.sigma (S₁.toChart.symm.trans S₂.toChart).source S₂.W := by
    intro z hz
    have hmem : dfPi (S₁.sigma z) ∈ dfPi '' S₂.W := hz.2
    rw [← S₂.preimage_image_W]
    exact hmem
  have hcomp : ContDiffOn ℂ ω (S₂.phi ∘ S₁.sigma)
      (S₁.toChart.symm.trans S₂.toChart).source :=
    S₂.phi_an.comp (S₁.sigma_an.mono fun z hz => hz.1) hsub
  refine hcomp.congr fun z hz => ?_
  change S₂.toFunQ (dfPi (S₁.sigma z)) = S₂.phi (S₁.sigma z)
  exact S₂.toFunQ_pi (hsub hz)

/-- Slice A covering all orbits with `p 0 != 0`, normalized by `p 2 = 0`. -/
private noncomputable def sliceA : AnalyticSlice where
  V := {z | z 0 ≠ 0}
  W := {p | p 0 ≠ 0}
  sigma z := ![z 0, z 1, 0, z 2, z 3]
  phi p :=
    let q := dfAct (-(p 2) / p 0) p
    ![q 0, q 1, q 3, q 4]
  isOpen_V := isOpen_ne.preimage (continuous_apply 0)
  isOpen_W := isOpen_ne.preimage (continuous_apply 0)
  inv_W _ {_} hp := hp
  sigma_mem hz := hz
  phi_mem hp := hp
  sigma_an := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℂ ℂ 0).contDiffOn
    · exact (contDiff_apply ℂ ℂ 1).contDiffOn
    · exact contDiffOn_const
    · exact (contDiff_apply ℂ ℂ 2).contDiffOn
    · exact (contDiff_apply ℂ ℂ 3).contDiffOn
  phi_an := by
    have hq : ContDiffOn ℂ ω (fun p : Fin 5 → ℂ => dfAct (-(p 2) / p 0) p)
        {p | p 0 ≠ 0} :=
      dfAct_contDiff
        (((contDiff_apply ℂ ℂ 2).neg.contDiffOn).div
          (contDiff_apply ℂ ℂ 0).contDiffOn (fun _ hp => hp))
        contDiffOn_id
    rw [contDiffOn_pi]
    intro i
    have hc : ∀ j : Fin 5,
        ContDiffOn ℂ ω (fun p : Fin 5 → ℂ => (dfAct (-(p 2) / p 0) p) j) {p | p 0 ≠ 0} :=
      fun j => (contDiff_apply ℂ ℂ j).comp_contDiffOn hq
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 3
    · exact hc 4
  phi_inv t {p} hp := by
    have h0 : p 0 ≠ 0 := hp
    have heq : dfAct (-((dfAct t p) 2) / (dfAct t p) 0) (dfAct t p) =
        dfAct (-(p 2) / p 0) p := by
      rw [← dfAct_add]
      congr 1
      simp only [dfAct, Matrix.cons_val_zero, v5_2]
      field_simp
      ring
    simp only [heq]
  left_inv {z} hz := by
    have h0 : z 0 ≠ 0 := hz
    ext i
    fin_cases i <;> simp [dfAct]
  right_inv {p} hp := by
    have h0 : p 0 ≠ 0 := hp
    have hsig : (![(dfAct (-(p 2) / p 0) p) 0, (dfAct (-(p 2) / p 0) p) 1, 0,
        (dfAct (-(p 2) / p 0) p) 3, (dfAct (-(p 2) / p 0) p) 4] : Fin 5 → ℂ) =
        dfAct (-(p 2) / p 0) p := by
      ext i
      fin_cases i <;> simp [dfAct]
      field_simp
      ring
    change dfPi ![(dfAct (-(p 2) / p 0) p) 0, (dfAct (-(p 2) / p 0) p) 1, 0,
      (dfAct (-(p 2) / p 0) p) 3, (dfAct (-(p 2) / p 0) p) 4] = dfPi p
    rw [hsig]
    exact dfPi_dfAct _ p

/-- Slice B covering all orbits with `p 1 != 0`, normalized by `p 3 = 0`. -/
private noncomputable def sliceB : AnalyticSlice where
  V := {z | z 1 ≠ 0}
  W := {p | p 1 ≠ 0}
  sigma z := ![z 0, z 1, z 2, 0, z 3]
  phi p :=
    let q := dfAct (-(p 3) / p 1) p
    ![q 0, q 1, q 2, q 4]
  isOpen_V := isOpen_ne.preimage (continuous_apply 1)
  isOpen_W := isOpen_ne.preimage (continuous_apply 1)
  inv_W _ {_} hp := hp
  sigma_mem hz := hz
  phi_mem hp := hp
  sigma_an := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℂ ℂ 0).contDiffOn
    · exact (contDiff_apply ℂ ℂ 1).contDiffOn
    · exact (contDiff_apply ℂ ℂ 2).contDiffOn
    · exact contDiffOn_const
    · exact (contDiff_apply ℂ ℂ 3).contDiffOn
  phi_an := by
    have hq : ContDiffOn ℂ ω (fun p : Fin 5 → ℂ => dfAct (-(p 3) / p 1) p)
        {p | p 1 ≠ 0} :=
      dfAct_contDiff
        (((contDiff_apply ℂ ℂ 3).neg.contDiffOn).div
          (contDiff_apply ℂ ℂ 1).contDiffOn (fun _ hp => hp))
        contDiffOn_id
    rw [contDiffOn_pi]
    intro i
    have hc : ∀ j : Fin 5,
        ContDiffOn ℂ ω (fun p : Fin 5 → ℂ => (dfAct (-(p 3) / p 1) p) j) {p | p 1 ≠ 0} :=
      fun j => (contDiff_apply ℂ ℂ j).comp_contDiffOn hq
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · exact hc 4
  phi_inv t {p} hp := by
    have h1 : p 1 ≠ 0 := hp
    have heq : dfAct (-((dfAct t p) 3) / (dfAct t p) 1) (dfAct t p) =
        dfAct (-(p 3) / p 1) p := by
      rw [← dfAct_add]
      congr 1
      have h1' : (dfAct t p) 1 = p 1 := rfl
      have h3' : (dfAct t p) 3 = p 3 + t * p 1 := rfl
      rw [h1', h3']
      field_simp
      ring
    simp only [heq]
  left_inv {z} hz := by
    have h1 : z 1 ≠ 0 := hz
    ext i
    fin_cases i <;> simp [dfAct]
  right_inv {p} hp := by
    have h1 : p 1 ≠ 0 := hp
    have hsig : (![(dfAct (-(p 3) / p 1) p) 0, (dfAct (-(p 3) / p 1) p) 1,
        (dfAct (-(p 3) / p 1) p) 2, 0, (dfAct (-(p 3) / p 1) p) 4] : Fin 5 → ℂ) =
        dfAct (-(p 3) / p 1) p := by
      ext i
      fin_cases i <;> simp [dfAct]
      field_simp
      ring
    change dfPi ![(dfAct (-(p 3) / p 1) p) 0, (dfAct (-(p 3) / p 1) p) 1,
      (dfAct (-(p 3) / p 1) p) 2, 0, (dfAct (-(p 3) / p 1) p) 4] = dfPi p
    rw [hsig]
    exact dfPi_dfAct _ p

/-! ### Slice family C covering all orbits with `p 0 = p 1 = 0` via `p 4 = 0` -/

private noncomputable def cRad (v₀ : ℂ) : ℝ :=
  1 / (16 * (‖v₀‖ + 1) ^ 2)

private theorem cRad_pos (v₀ : ℂ) : 0 < cRad v₀ := by
  unfold cRad
  positivity

private theorem cRad_le (v₀ : ℂ) : cRad v₀ ≤ 1 / 16 := by
  unfold cRad
  have h1 : (1 : ℝ) ≤ (‖v₀‖ + 1) ^ 2 := by
    nlinarith [norm_nonneg v₀]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private def cBox (u₀ v₀ : ℂ) : Set (Fin 4 → ℂ) :=
  {z | ‖z 0‖ < cRad v₀ ∧ ‖z 1‖ < cRad v₀ ∧ ‖z 2 - u₀‖ < cRad v₀ ∧ ‖z 3 - v₀‖ < cRad v₀}

private theorem isOpen_cBox (u₀ v₀ : ℂ) : IsOpen (cBox u₀ v₀) := by
  exact (isOpen_lt ((continuous_apply 0).norm) continuous_const).inter
    ((isOpen_lt ((continuous_apply 1).norm) continuous_const).inter
      ((isOpen_lt (((continuous_apply 2).sub continuous_const).norm) continuous_const).inter
        (isOpen_lt (((continuous_apply 3).sub continuous_const).norm) continuous_const)))

private def cSigma (z : Fin 4 → ℂ) : Fin 5 → ℂ :=
  ![z 0, z 1, z 2, z 3, 0]

private noncomputable def cFlow (q : Fin 5 → ℂ) : Fin 5 → ℂ :=
  dfAct (q 4) ![q 0, q 1, q 2, q 3, 0]

private def cCyl (u₀ v₀ : ℂ) : Set (Fin 5 → ℂ) :=
  {q | (fun i : Fin 4 => q i.castSucc) ∈ cBox u₀ v₀}

private theorem isOpen_cCyl (u₀ v₀ : ℂ) : IsOpen (cCyl u₀ v₀) :=
  (isOpen_cBox u₀ v₀).preimage (continuous_pi fun i => continuous_apply i.castSucc)

private theorem cFlow_contDiff : ContDiff ℂ ω cFlow := by
  rw [← contDiffOn_univ]
  have hbase : ContDiffOn ℂ ω (fun q : Fin 5 → ℂ => (![q 0, q 1, q 2, q 3, 0] : Fin 5 → ℂ))
      Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℂ ℂ 0).contDiffOn
    · exact (contDiff_apply ℂ ℂ 1).contDiffOn
    · exact (contDiff_apply ℂ ℂ 2).contDiffOn
    · exact (contDiff_apply ℂ ℂ 3).contDiffOn
    · exact contDiffOn_const
  exact dfAct_contDiff (contDiff_apply ℂ ℂ 4).contDiffOn hbase

private theorem cBox_slice_unique {u₀ v₀ : ℂ} {z z' : Fin 4 → ℂ} {t : ℂ}
    (hz : z ∈ cBox u₀ v₀) (hz' : z' ∈ cBox u₀ v₀)
    (heq : dfAct t (cSigma z) = cSigma z') : t = 0 ∧ z = z' := by
  let M : ℝ := ‖v₀‖ + 1
  have hM1 : 1 ≤ M := by simp [M]
  have hMpos : 0 < M := by positivity
  have heps : cRad v₀ * M ^ 2 = 1 / 16 := by
    have hne : (‖v₀‖ + 1) ^ 2 ≠ 0 := by positivity
    simp only [cRad, M, one_div, mul_inv_rev]
    field_simp
  have heps16 : cRad v₀ ≤ 1 / 16 := cRad_le v₀
  have hv : ‖z 3‖ < M := by
    have h1 : ‖z 3‖ ≤ ‖z 3 - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (z 3 - v₀) v₀
    linarith [hz.2.2.2]
  have hv' : ‖z' 3‖ < M := by
    have h1 : ‖z' 3‖ ≤ ‖z' 3 - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (z' 3 - v₀) v₀
    linarith [hz'.2.2.2]
  have hu : ‖z' 2 - z 2‖ ≤ 2 * cRad v₀ := by
    calc ‖z' 2 - z 2‖ = ‖(z' 2 - u₀) - (z 2 - u₀)‖ := by ring_nf
      _ ≤ ‖z' 2 - u₀‖ + ‖z 2 - u₀‖ := norm_sub_le _ _
      _ ≤ 2 * cRad v₀ := by linarith [hz.2.2.1, hz'.2.2.1]
  have ht_eq : t = -((1 / 3 : ℂ) * (z' 2 - z 2) *
      (z 3 ^ 2 + z 3 * z' 3 + z' 3 ^ 2)) := by
    have h := dfTau_dfAct t (cSigma z)
    rw [heq] at h
    rw [← h]
    simp [dfTau, cSigma]
  have hsum_v : ‖z 3 ^ 2 + z 3 * z' 3 + z' 3 ^ 2‖ ≤ 3 * M ^ 2 := by
    calc ‖z 3 ^ 2 + z 3 * z' 3 + z' 3 ^ 2‖
        ≤ ‖z 3 ^ 2 + z 3 * z' 3‖ + ‖z' 3 ^ 2‖ := norm_add_le _ _
      _ ≤ ‖z 3 ^ 2‖ + ‖z 3 * z' 3‖ + ‖z' 3 ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖z 3‖ ^ 2 + ‖z 3‖ * ‖z' 3‖ + ‖z' 3‖ ^ 2 := by
          simp only [norm_pow, norm_mul]
      _ ≤ M ^ 2 + M * M + M ^ 2 := by
          nlinarith [norm_nonneg (z 3), norm_nonneg (z' 3)]
      _ = 3 * M ^ 2 := by ring
  have ht_le : ‖t‖ ≤ 1 / 8 := by
    rw [ht_eq, norm_neg, norm_mul, norm_mul]
    have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [h13]
    have hmul1 : ‖z' 2 - z 2‖ * ‖z 3 ^ 2 + z 3 * z' 3 + z' 3 ^ 2‖ ≤
        (2 * cRad v₀) * (3 * M ^ 2) :=
      mul_le_mul hu hsum_v (norm_nonneg _) (mul_nonneg (by norm_num) (cRad_pos v₀).le)
    calc (1 / 3 : ℝ) * ‖z' 2 - z 2‖ * ‖z 3 ^ 2 + z 3 * z' 3 + z' 3 ^ 2‖
        ≤ (1 / 3) * (2 * cRad v₀) * (3 * M ^ 2) := by linarith
      _ = 2 * (cRad v₀ * M ^ 2) := by ring
      _ = 1 / 8 := by rw [heps]; norm_num
  have h4 : (dfAct t (cSigma z)) 4 = 0 := by rw [heq]; simp [cSigma]
  have hfac : t * (1 + z 0 * (z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2)) = 0 := by
    have h4' : t * (1 + z 0 * z 3 ^ 2) + t ^ 2 * z 0 * z 1 * z 3 +
        (1 / 3 : ℂ) * t ^ 3 * z 0 * z 1 ^ 2 = 0 := by
      simpa [dfAct, cSigma] using h4
    linear_combination h4'
  have hrem_lt : ‖z 0 * (z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2)‖ < 1 := by
    rw [norm_mul]
    have hbr : ‖z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖ ≤ 2 * M ^ 2 := by
      have hy : ‖z 1‖ ≤ 1 := by linarith [hz.2.1]
      have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
      have ha : ‖z 3 ^ 2‖ ≤ M ^ 2 := by
        rw [norm_pow]; nlinarith [norm_nonneg (z 3)]
      have hb : ‖t * z 1 * z 3‖ ≤ (1 / 8) * M ^ 2 := by
        rw [norm_mul, norm_mul]
        have hty : ‖t‖ * ‖z 1‖ ≤ 1 / 8 := by
          nlinarith [norm_nonneg t, norm_nonneg (z 1)]
        have hvM : ‖z 3‖ ≤ M ^ 2 := by nlinarith
        nlinarith [norm_nonneg t, norm_nonneg (z 1), norm_nonneg (z 3)]
      have hc : ‖(1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖ ≤ (1 / 8) * M ^ 2 := by
        rw [norm_mul, norm_mul, h13, norm_pow, norm_pow]
        have ht2 : ‖t‖ ^ 2 ≤ 1 / 64 := by nlinarith [norm_nonneg t]
        have hy2 : ‖z 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z 1)]
        have hM2 : 1 ≤ M ^ 2 := by nlinarith
        nlinarith
      calc ‖z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖
          ≤ ‖z 3 ^ 2 + t * z 1 * z 3‖ + ‖(1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖ := norm_add_le _ _
        _ ≤ ‖z 3 ^ 2‖ + ‖t * z 1 * z 3‖ + ‖(1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 2 * M ^ 2 := by nlinarith
    calc ‖z 0‖ * ‖z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2‖
        ≤ cRad v₀ * (2 * M ^ 2) :=
          mul_le_mul (le_of_lt hz.1) hbr (norm_nonneg _) (cRad_pos v₀).le
      _ = 2 * (cRad v₀ * M ^ 2) := by ring
      _ = 1 / 8 := by rw [heps]; norm_num
      _ < 1 := by norm_num
  have hne : 1 + z 0 * (z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2) ≠ 0 := by
    intro h0
    have h1 : z 0 * (z 3 ^ 2 + t * z 1 * z 3 + (1 / 3 : ℂ) * t ^ 2 * z 1 ^ 2) = -1 := by
      linear_combination h0
    rw [h1, norm_neg, norm_one] at hrem_lt
    exact lt_irrefl 1 hrem_lt
  have ht0 : t = 0 := (mul_eq_zero.mp hfac).resolve_right hne
  refine ⟨ht0, ?_⟩
  rw [ht0, dfAct_zero] at heq
  ext i
  have hi := congr_fun heq i.castSucc
  fin_cases i <;> simpa [cSigma] using hi

private theorem cFlow_injOn (u₀ v₀ : ℂ) : Set.InjOn cFlow (cCyl u₀ v₀) := by
  intro q hq q' hq' heq
  have hshift : dfAct (q 4 - q' 4) (cSigma (fun i : Fin 4 => q i.castSucc)) =
      cSigma (fun i : Fin 4 => q' i.castSucc) := by
    rw [sub_eq_add_neg, add_comm, dfAct_add]
    have hq_eq : dfAct (q 4) (cSigma (fun i : Fin 4 => q i.castSucc)) = cFlow q := rfl
    have hq'_eq : cSigma (fun i : Fin 4 => q' i.castSucc) = dfAct (-(q' 4)) (cFlow q') := by
      unfold cFlow
      rw [← dfAct_add, neg_add_cancel, dfAct_zero]
      ext i; fin_cases i <;> rfl
    rw [hq_eq, heq, hq'_eq]
  rcases cBox_slice_unique hq hq' hshift with ⟨ht, hz⟩
  ext i
  fin_cases i
  · exact congr_fun hz 0
  · exact congr_fun hz 1
  · exact congr_fun hz 2
  · exact congr_fun hz 3
  · exact sub_eq_zero.mp ht

private theorem cBox_denom_ne {u₀ v₀ : ℂ} {z : Fin 4 → ℂ} (hz : z ∈ cBox u₀ v₀) :
    1 + z 0 * z 3 ^ 2 ≠ 0 := by
  let M : ℝ := ‖v₀‖ + 1
  have heps : cRad v₀ * M ^ 2 = 1 / 16 := by
    have hne : (‖v₀‖ + 1) ^ 2 ≠ 0 := by positivity
    simp only [cRad, M, one_div, mul_inv_rev]
    field_simp
  have hv : ‖z 3‖ < M := by
    have h1 : ‖z 3‖ ≤ ‖z 3 - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (z 3 - v₀) v₀
    linarith [hz.2.2.2, cRad_le v₀]
  have hlt : ‖z 0 * z 3 ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have h1 : ‖z 3‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (z 3)]
    have h2 : ‖z 0‖ * ‖z 3‖ ^ 2 ≤ cRad v₀ * M ^ 2 :=
      mul_le_mul (le_of_lt hz.1) h1 (by positivity) (cRad_pos v₀).le
    linarith
  intro h0
  have hm : z 0 * z 3 ^ 2 = -1 := by linear_combination h0
  rw [hm, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private noncomputable def cBaseDeriv (q : Fin 5 → ℂ) : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
  let pr : Fin 5 → (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => pr 0
    | 1 => pr 1
    | 2 => pr 2 + q 0 • pr 4
    | 3 => pr 3 + q 1 • pr 4
    | 4 => (1 + q 0 * q 3 ^ 2) • pr 4

private noncomputable def cBaseEquiv {u₀ v₀ : ℂ} (q : Fin 5 → ℂ) (hq : q ∈ cCyl u₀ v₀) :
    (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) :=
  let c : ℂ := 1 + q 0 * q 3 ^ 2
  let pr : Fin 5 → (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
  let invL : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      match i with
      | 0 => pr 0
      | 1 => pr 1
      | 2 => pr 2 - (q 0 * c⁻¹) • pr 4
      | 3 => pr 3 - (q 1 * c⁻¹) • pr 4
      | 4 => c⁻¹ • pr 4
  ContinuousLinearEquiv.equivOfInverse (cBaseDeriv q) invL
    (fun d => by
      have hc : c ≠ 0 := cBox_denom_ne (z := fun i : Fin 4 => q i.castSucc) hq
      ext i
      fin_cases i
      · rfl
      · rfl
      · change (d 2 + q 0 * d 4) - q 0 * c⁻¹ * (c * d 4) = d 2; field_simp; ring
      · change (d 3 + q 1 * d 4) - q 1 * c⁻¹ * (c * d 4) = d 3; field_simp; ring
      · change c⁻¹ * (c * d 4) = d 4; field_simp)
    (fun e => by
      have hc : c ≠ 0 := cBox_denom_ne (z := fun i : Fin 4 => q i.castSucc) hq
      ext i
      fin_cases i
      · rfl
      · rfl
      · change (e 2 - q 0 * c⁻¹ * e 4) + q 0 * (c⁻¹ * e 4) = e 2; field_simp; ring
      · change (e 3 - q 1 * c⁻¹ * e 4) + q 1 * (c⁻¹ * e 4) = e 3; field_simp; ring
      · change c * (c⁻¹ * e 4) = e 4; field_simp)

private theorem cFlow_hasFDerivAt_zero (q : Fin 5 → ℂ) :
    HasFDerivAt cFlow (cBaseDeriv q) ![q 0, q 1, q 2, q 3, 0] := by
  let q0 : Fin 5 → ℂ := ![q 0, q 1, q 2, q 3, 0]
  let pr : Fin 5 → (Fin 5 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
  have hp : ∀ j : Fin 5, HasFDerivAt (fun x : Fin 5 → ℂ => x j) (pr j) q0 :=
    fun j => (pr j).hasFDerivAt
  exact hasFDerivAt_pi.mpr fun i => by
    fin_cases i
    · exact hp 0
    · exact hp 1
    · refine ((hp 2).add ((hp 4).mul (hp 0))).congr_fderiv ?_
      ext v; simp [q0, pr]
    · refine ((hp 3).add ((hp 4).mul (hp 1))).congr_fderiv ?_
      ext v; simp [q0, pr]
    · have hA := (hp 4).mul ((hasFDerivAt_const (1 : ℂ) q0).add ((hp 0).mul ((hp 3).pow 2)))
      have hB := ((((hp 4).pow 2).mul (hp 0)).mul (hp 1)).mul (hp 3)
      have hC := ((((hp 4).pow 3).const_mul (1 / 3 : ℂ)).mul (hp 0)).mul ((hp 1).pow 2)
      have hsum : HasFDerivAt (fun x : Fin 5 → ℂ => cFlow x 4) _ q0 :=
        (((hasFDerivAt_const (0 : ℂ) q0).add hA).add hB).add hC
      refine hsum.congr_fderiv ?_
      ext v
      have hq00 : q0 0 = q 0 := rfl
      have hq03 : q0 3 = q 3 := rfl
      have hq04 : q0 4 = 0 := rfl
      simp only [add_apply, smul_apply, zero_apply, Pi.add_apply, Pi.mul_apply,
        ContinuousLinearMap.proj_apply, pr, smul_eq_mul, hq00, hq03, hq04]
      ring

private noncomputable def cActEquiv (t : ℂ) (x : Fin 5 → ℂ) :
    (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) :=
  let L1 : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := fderiv ℂ (dfAct t) x
  let L2 : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := fderiv ℂ (dfAct (-t)) (dfAct t x)
  have h1 : HasFDerivAt (dfAct t) L1 x :=
    ((dfAct_const_contDiff t).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (dfAct (-t)) L2 (dfAct t x) :=
    ((dfAct_const_contDiff (-t)).differentiable (by simp) (dfAct t x)).hasFDerivAt
  have hL21 : L2.comp L1 = ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
    have hc : HasFDerivAt (dfAct (-t) ∘ dfAct t) (L2.comp L1) x := h2.comp x h1
    have hid : dfAct (-t) ∘ dfAct t = id := by
      ext y j; simp [Function.comp_apply, ← dfAct_add, dfAct_zero]
    rw [hid] at hc
    exact hc.unique (hasFDerivAt_id x)
  have hL12 : L1.comp L2 = ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
    have h1' : HasFDerivAt (dfAct t) L1 (dfAct (-t) (dfAct t x)) := by
      simpa [← dfAct_add, dfAct_zero] using h1
    have hc : HasFDerivAt (dfAct t ∘ dfAct (-t)) (L1.comp L2) (dfAct t x) :=
      h1'.comp (dfAct t x) h2
    have hid : dfAct t ∘ dfAct (-t) = id := by
      ext y j; simp [Function.comp_apply, ← dfAct_add, dfAct_zero]
    rw [hid] at hc
    exact hc.unique (hasFDerivAt_id (dfAct t x))
  ContinuousLinearEquiv.equivOfInverse L1 L2
    (fun d => congr_fun (congr_arg DFunLike.coe hL21) d)
    (fun e => congr_fun (congr_arg DFunLike.coe hL12) e)

private noncomputable def cFlowDerivEquiv {u₀ v₀ : ℂ} (q : Fin 5 → ℂ) (hq : q ∈ cCyl u₀ v₀) :
    (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) :=
  (cBaseEquiv q hq).trans (cActEquiv (q 4) ![q 0, q 1, q 2, q 3, 0])

private theorem cFlow_hasFDerivAt {u₀ v₀ : ℂ} (q : Fin 5 → ℂ) (hq : q ∈ cCyl u₀ v₀) :
    HasFDerivAt cFlow (cFlowDerivEquiv q hq : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) q := by
  let shift : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun x => x - ![0, 0, 0, 0, q 4]
  have hshift_eq : cFlow = (dfAct (q 4)) ∘ cFlow ∘ shift := by
    funext x
    have hx : cFlow (shift x) = dfAct (x 4 - q 4) ![x 0, x 1, x 2, x 3, 0] := by
      change dfAct (x 4 - q 4) ![x 0 - 0, x 1 - 0, x 2 - 0, x 3 - 0, 0] = _
      simp only [sub_zero]
    change cFlow x = dfAct (q 4) (cFlow (shift x))
    rw [hx, ← dfAct_add, add_sub_cancel]
    rfl
  have hshift_deriv : HasFDerivAt shift (ContinuousLinearMap.id ℂ (Fin 5 → ℂ)) q :=
    (hasFDerivAt_id q).sub_const _
  have hsq : shift q = ![q 0, q 1, q 2, q 3, 0] := by
    ext i; fin_cases i
    · exact sub_zero _
    · exact sub_zero _
    · exact sub_zero _
    · exact sub_zero _
    · exact sub_self _
  have h1 : HasFDerivAt cFlow (cBaseDeriv q) (shift q) := by
    rw [hsq]; exact cFlow_hasFDerivAt_zero q
  have hcs : cFlow (shift q) = ![q 0, q 1, q 2, q 3, 0] := by
    rw [hsq]; simp [cFlow, dfAct]
  have h2 : HasFDerivAt (dfAct (q 4))
      (fderiv ℂ (dfAct (q 4)) ![q 0, q 1, q 2, q 3, 0]) (cFlow (shift q)) := by
    rw [hcs]
    exact ((dfAct_const_contDiff (q 4)).differentiable (by simp) _).hasFDerivAt
  have hcomp := h2.comp q (h1.comp q hshift_deriv)
  rw [← hshift_eq, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

private theorem isOpen_cImage (u₀ v₀ : ℂ) : IsOpen (cFlow '' cCyl u₀ v₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  have hca : ContDiffAt ℂ ω cFlow q := cFlow_contDiff.contDiffAt
  have hfd := cFlow_hasFDerivAt q hq
  let e := hca.toOpenPartialHomeomorph cFlow hfd (by simp)
  have hq_src : q ∈ e.source := hca.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' cCyl u₀ v₀) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target (isOpen_cCyl u₀ v₀)
  have hmem : cFlow q ∈ e.target ∩ e.symm ⁻¹' cCyl u₀ v₀ := by
    refine ⟨e.map_source hq_src, ?_⟩
    change e.symm (e q) ∈ cCyl u₀ v₀
    rw [e.left_inv hq_src]
    exact hq
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
  rintro y ⟨hyt, hys⟩
  exact ⟨e.symm y, hys, e.right_inv hyt⟩

private noncomputable def cInv (u₀ v₀ : ℂ) (p : Fin 5 → ℂ) : Fin 5 → ℂ :=
  @dite _ (p ∈ cFlow '' cCyl u₀ v₀) (Classical.propDecidable _)
    (fun hp => Classical.choose hp) (fun _ => 0)

private theorem cInv_cFlow {u₀ v₀ : ℂ} {q : Fin 5 → ℂ} (hq : q ∈ cCyl u₀ v₀) :
    cInv u₀ v₀ (cFlow q) = q := by
  have hp : cFlow q ∈ cFlow '' cCyl u₀ v₀ := ⟨q, hq, rfl⟩
  simp only [cInv, dif_pos hp]
  have hspec := Classical.choose_spec hp
  exact cFlow_injOn u₀ v₀ hspec.1 hq hspec.2

private theorem cInv_contDiffOn (u₀ v₀ : ℂ) :
    ContDiffOn ℂ ω (cInv u₀ v₀) (cFlow '' cCyl u₀ v₀) := by
  intro p hp
  rcases hp with ⟨q, hq, rfl⟩
  have hca : ContDiffAt ℂ ω cFlow q := cFlow_contDiff.contDiffAt
  have hfd := cFlow_hasFDerivAt q hq
  have hne : (ω : ℕ∞ω) ≠ 0 := by simp
  have hloc : ContDiffAt ℂ ω (hca.localInverse hfd hne) (cFlow q) :=
    hca.to_localInverse hfd hne
  have hev : cInv u₀ v₀ =ᶠ[nhds (cFlow q)] hca.localInverse hfd hne := by
    let e := hca.toOpenPartialHomeomorph cFlow hfd hne
    have hq_src : q ∈ e.source := hca.mem_toOpenPartialHomeomorph_source hfd hne
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' cCyl u₀ v₀) :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target (isOpen_cCyl u₀ v₀)
    have hq_mem : cFlow q ∈ e.target ∩ e.symm ⁻¹' cCyl u₀ v₀ := by
      refine ⟨e.map_source hq_src, ?_⟩
      change e.symm (e q) ∈ cCyl u₀ v₀
      rw [e.left_inv hq_src]; exact hq
    filter_upwards [hopen.mem_nhds hq_mem] with y ⟨hyt, hys⟩
    have hy_eq : y = cFlow (e.symm y) := (e.right_inv hyt).symm
    conv_lhs => rw [hy_eq]
    rw [cInv_cFlow hys]
    rfl
  exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt

private noncomputable def sliceC (u₀ v₀ : ℂ) : AnalyticSlice where
  V := cBox u₀ v₀
  W := cFlow '' cCyl u₀ v₀
  sigma := cSigma
  phi p := fun i : Fin 4 => cInv u₀ v₀ p i.castSucc
  isOpen_V := isOpen_cBox u₀ v₀
  isOpen_W := isOpen_cImage u₀ v₀
  inv_W t := by
    rintro _ ⟨q, hq, rfl⟩
    let q' : Fin 5 → ℂ := ![q 0, q 1, q 2, q 3, t + q 4]
    have hq' : q' ∈ cCyl u₀ v₀ := by
      have heq : (fun i : Fin 4 => q' i.castSucc) = (fun i : Fin 4 => q i.castSucc) := by
        ext i; fin_cases i <;> rfl
      change (fun i : Fin 4 => q' i.castSucc) ∈ cBox u₀ v₀
      rw [heq]; exact hq
    refine ⟨q', hq', ?_⟩
    simp only [cFlow, q', Matrix.cons_val_zero, Matrix.cons_val_one, v5_2, v5_3, v5_4, dfAct_add]
  sigma_mem {z} hz := by
    let q : Fin 5 → ℂ := cSigma z
    have hq : q ∈ cCyl u₀ v₀ := by
      have heq : (fun i : Fin 4 => q i.castSucc) = z := by ext i; fin_cases i <;> rfl
      change (fun i : Fin 4 => q i.castSucc) ∈ cBox u₀ v₀
      rw [heq]; exact hz
    refine ⟨q, hq, ?_⟩
    simp only [cFlow, q, cSigma, v5_4, dfAct_zero]
    ext i; fin_cases i <;> rfl
  phi_mem := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [cInv_cFlow hq]
    exact hq
  sigma_an := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℂ ℂ 0).contDiffOn
    · exact (contDiff_apply ℂ ℂ 1).contDiffOn
    · exact (contDiff_apply ℂ ℂ 2).contDiffOn
    · exact (contDiff_apply ℂ ℂ 3).contDiffOn
    · exact contDiffOn_const
  phi_an := by
    rw [contDiffOn_pi]
    intro i
    exact (contDiff_apply ℂ ℂ i.castSucc).comp_contDiffOn (cInv_contDiffOn u₀ v₀)
  phi_inv t := by
    rintro _ ⟨q, hq, rfl⟩
    let q' : Fin 5 → ℂ := ![q 0, q 1, q 2, q 3, t + q 4]
    have hq' : q' ∈ cCyl u₀ v₀ := by
      have heq : (fun i : Fin 4 => q' i.castSucc) = (fun i : Fin 4 => q i.castSucc) := by
        ext i; fin_cases i <;> rfl
      change (fun i : Fin 4 => q' i.castSucc) ∈ cBox u₀ v₀
      rw [heq]; exact hq
    have hfl : dfAct t (cFlow q) = cFlow q' := by
      simp only [cFlow, q', Matrix.cons_val_zero, Matrix.cons_val_one, v5_2, v5_3, v5_4, dfAct_add]
    rw [hfl, cInv_cFlow hq', cInv_cFlow hq]
    ext i; fin_cases i <;> rfl
  left_inv {z} hz := by
    have hq : cSigma z ∈ cCyl u₀ v₀ := by
      have heq : (fun i : Fin 4 => (cSigma z) i.castSucc) = z := by ext i; fin_cases i <;> rfl
      change (fun i : Fin 4 => (cSigma z) i.castSucc) ∈ cBox u₀ v₀
      rw [heq]; exact hz
    have hfl : cSigma z = cFlow (cSigma z) := by
      simp only [cFlow, cSigma, v5_4, dfAct_zero]
      ext i; fin_cases i <;> rfl
    conv_lhs => rw [hfl]
    rw [cInv_cFlow hq]
    ext i; fin_cases i <;> rfl
  right_inv := by
    rintro _ ⟨q, hq, rfl⟩
    rw [cInv_cFlow hq]
    have heq : cFlow q = dfAct (q 4) (cSigma fun i : Fin 4 => q i.castSucc) := by
      rfl
    rw [heq, dfPi_dfAct]

private noncomputable def pickSlice (x : dfQuot) : AnalyticSlice :=
  let p := Classical.choose (dfPi_surjective x)
  if p 0 ≠ 0 then sliceA
  else if p 1 ≠ 0 then sliceB
  else sliceC (p 2) (p 3)

private theorem mem_pickSlice (x : dfQuot) : x ∈ (pickSlice x).toChart.source := by
  let p := Classical.choose (dfPi_surjective x)
  have hp : dfPi p = x := Classical.choose_spec (dfPi_surjective x)
  by_cases h0 : p 0 ≠ 0
  · have hs : pickSlice x = sliceA := by simp [pickSlice, p, h0]
    rw [hs]
    exact ⟨p, h0, hp⟩
  · by_cases h1 : p 1 ≠ 0
    · have hs : pickSlice x = sliceB := by simp [pickSlice, p, h0, h1]
      rw [hs]
      exact ⟨p, h1, hp⟩
    · have hs : pickSlice x = sliceC (p 2) (p 3) := by simp [pickSlice, p, h0, h1]
      rw [hs]
      rw [Classical.not_not] at h0 h1
      let q : Fin 5 → ℂ := ![0, 0, p 2, p 3, p 4]
      have hq : q ∈ cCyl (p 2) (p 3) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [q, cRad_pos (p 3)]
      have hfl : cFlow q = p := by
        ext i
        fin_cases i <;> simp [cFlow, dfAct, q, h0, h1]
      exact ⟨p, ⟨q, hq, hfl⟩, hp⟩

private noncomputable abbrev dfChartedSpace : ChartedSpace (Fin 4 → ℂ) dfQuot where
  atlas := Set.range fun x : dfQuot => (pickSlice x).toChart
  chartAt x := (pickSlice x).toChart
  mem_chart_source x := mem_pickSlice x
  chart_mem_atlas x := ⟨x, rfl⟩

private theorem df_isManifold :
    @IsManifold ℂ _ (Fin 4 → ℂ) _ _ (Fin 4 → ℂ) _
      (modelWithCornersSelf ℂ (Fin 4 → ℂ)) ω dfQuot _ dfChartedSpace := by
  let _ : ChartedSpace (Fin 4 → ℂ) dfQuot := dfChartedSpace
  have hgp : HasGroupoid dfQuot
      (contDiffGroupoid ω (modelWithCornersSelf ℂ (Fin 4 → ℂ))) := by
    refine hasGroupoid_of_pregroupoid
      (contDiffPregroupoid ω (modelWithCornersSelf ℂ (Fin 4 → ℂ))) ?_
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    have htr := (pickSlice x₁).trans_analytic (pickSlice x₂)
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id,
      Set.inter_univ] using htr
  exact { toHasGroupoid := hgp }

private theorem df_isAnalyticalGeometricQuotient :
    @IsAnalyticalGeometricQuotient 2 dfGroup 5 4 dfMulAction dfChartedSpace := by
  let _ : MulAction dfGroup (Fin 5 → ℂ) := dfMulAction
  let _ : ChartedSpace (Fin 4 → ℂ) dfQuot := dfChartedSpace
  let _ : IsManifold (modelWithCornersSelf ℂ (Fin 4 → ℂ)) ω dfQuot := df_isManifold
  let Id := modelWithCornersSelf ℂ (Fin 4 → ℂ)
  let In := modelWithCornersSelf ℂ (Fin 5 → ℂ)
  let I1 := modelWithCornersSelf ℂ ℂ
  have hpi_an : ContMDiff In Id ω dfPi := by
    rw [← contMDiffOn_univ, contMDiffOn_iff]
    refine ⟨dfPi_continuous.continuousOn, ?_⟩
    intro x y
    let S := pickSlice y
    have hchart : chartAt (Fin 4 → ℂ) y = S.toChart := rfl
    have hsub : ∀ p : Fin 5 → ℂ, dfPi p ∈ S.toChart.source → p ∈ S.W := by
      intro p hp
      rw [← S.preimage_image_W]
      exact hp
    refine (S.phi_an.mono ?_).congr ?_
    · intro p hp
      have hp' : dfPi p ∈ S.toChart.source := by
        have h2 := hp.2
        simp only [In, Id, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, Set.mem_preimage, id_eq, Set.mem_inter_iff, Set.mem_univ,
          true_and, extChartAt_source, hchart] at h2
        exact h2
      exact hsub p hp'
    · intro p hp
      have hp' : dfPi p ∈ S.toChart.source := by
        have h2 := hp.2
        simp only [In, Id, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, Set.mem_preimage, id_eq, Set.mem_inter_iff, Set.mem_univ,
          true_and, extChartAt_source, hchart] at h2
        exact h2
      change ((extChartAt Id y) (dfPi p)) = S.phi p
      rw [extChartAt_coe, hchart]
      exact S.toFunQ_pi (hsub p hp')
  refine ⟨dfQuot_t2, dfQuot_secondCountable, df_isManifold, dfPi_isOpenMap, hpi_an, ?_⟩
  intro U hU f
  constructor
  · intro hf
    exact hf.comp hpi_an.contMDiffOn fun _ hp => hp
  · intro hf
    have hf_cd : ContDiffOn ℂ ω (f ∘ dfPi) (dfPi ⁻¹' U) :=
      contMDiffOn_iff_contDiffOn.mp hf
    have hcont : ContinuousOn f U := by
      rw [continuousOn_open_iff hU]
      intro O hO
      have hqm : Topology.IsQuotientMap dfPi :=
        dfPi_isOpenMap.isQuotientMap dfPi_continuous dfPi_surjective
      rw [← hqm.isOpen_preimage]
      have hpre : dfPi ⁻¹' (U ∩ f ⁻¹' O) = dfPi ⁻¹' U ∩ (f ∘ dfPi) ⁻¹' O := rfl
      rw [hpre]
      exact (continuousOn_open_iff (hU.preimage dfPi_continuous)).mp hf_cd.continuousOn O hO
    rw [contMDiffOn_iff]
    refine ⟨hcont, ?_⟩
    intro x _
    let S := pickSlice x
    have hcomp : ContDiffOn ℂ ω ((f ∘ dfPi) ∘ S.sigma)
        (S.V ∩ (fun z => dfPi (S.sigma z)) ⁻¹' U) :=
      hf_cd.comp (S.sigma_an.mono Set.inter_subset_left) (fun z hz => hz.2)
    have hchart : chartAt (Fin 4 → ℂ) x = S.toChart := rfl
    refine (hcomp.mono ?_).congr ?_
    · intro z hz
      exact ⟨hz.1.2, hz.2.1⟩
    · intro z _
      rfl

/-! ## Section 4: Global analytic and polynomial invariants fail to separate orbits -/

private theorem annulus_circleIntegral_eq {a b r₁ r₂ : ℝ} {g : ℂ → ℂ}
    (ha : 0 < a) (hr₁ : r₁ ∈ Set.Ioo a b) (hr₂ : r₂ ∈ Set.Ioo a b)
    (hg : DifferentiableOn ℂ g {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    (∮ z in C(0, r₁), g z) = ∮ z in C(0, r₂), g z := by
  let U : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hg_c1 : ContDiffOn ℂ 1 g U := (hg.contDiffOn hU).of_le le_top
  have hgd_cont : ContinuousOn (deriv g) U := hg_c1.continuousOn_deriv_of_isOpen hU le_rfl
  have hmem : ∀ r ∈ Set.Ioo a b, ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U := by
    intro r hr θ
    have hrpos : 0 < r := lt_trans ha hr.1
    have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
      rw [norm_mul, Complex.norm_of_nonneg hrpos.le, norm_exp_ofReal_mul_I, mul_one]
    exact ⟨by rw [hn]; exact hr.1, by rw [hn]; exact hr.2⟩
  let Φ : ℝ → ℂ := fun r =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r : ℂ) * exp (θ * I) * I * g ((r : ℂ) * exp (θ * I))
  have hΦ_eq : ∀ r ∈ Set.Ioo a b, (∮ z in C(0, r), g z) = Φ r := by
    intro r _
    simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, Φ, smul_eq_mul]
  have hΦ_deriv : ∀ r₀ ∈ Set.Ioo a b, HasDerivAt Φ 0 r₀ := by
    intro r₀ hr₀
    obtain ⟨δ, hδpos, hδa, hδb⟩ : ∃ δ > 0, a < r₀ - δ ∧ r₀ + δ < b := by
      have hm : 0 < min (r₀ - a) (b - r₀) := lt_min (sub_pos.mpr hr₀.1) (sub_pos.mpr hr₀.2)
      have h1 : min (r₀ - a) (b - r₀) ≤ r₀ - a := min_le_left _ _
      have h2 : min (r₀ - a) (b - r₀) ≤ b - r₀ := min_le_right _ _
      exact ⟨min (r₀ - a) (b - r₀) / 2, by linarith, by linarith, by linarith⟩
    let K : Set (ℝ × ℝ) := Metric.closedBall r₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := (isCompact_closedBall r₀ δ).prod isCompact_Icc
    have hK_mem : ∀ p ∈ K, (p.1 : ℂ) * exp (p.2 * I) ∈ U := by
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
      exact hmem r ⟨by linarith, by linarith⟩ θ
    let F : ℝ → ℝ → ℂ := fun r θ =>
      (r : ℂ) * exp (θ * I) * I * g ((r : ℂ) * exp (θ * I))
    let F' : ℝ → ℝ → ℂ := fun r θ =>
      exp (θ * I) * I * g ((r : ℂ) * exp (θ * I)) +
        (r : ℂ) * exp (θ * I) * I * (exp (θ * I) * deriv g ((r : ℂ) * exp (θ * I)))
    have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
      have hz_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) := by fun_prop
      have hgK : ContinuousOn (fun p : ℝ × ℝ => g ((p.1 : ℂ) * exp (p.2 * I))) K :=
        hg.continuousOn.comp hz_cont.continuousOn hK_mem
      have hgdK : ContinuousOn (fun p : ℝ × ℝ => deriv g ((p.1 : ℂ) * exp (p.2 * I))) K :=
        hgd_cont.comp hz_cont.continuousOn hK_mem
      have he : ContinuousOn (fun p : ℝ × ℝ => exp (p.2 * I)) K := by fun_prop
      have hr : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ)) K := by fun_prop
      exact ((he.mul continuousOn_const).mul hgK).add
        (((hr.mul he).mul continuousOn_const).mul (he.mul hgdK))
    have hK_ne : K.Nonempty :=
      ⟨(r₀, 0), Metric.mem_closedBall_self hδpos.le, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩
    obtain ⟨B, hmax⟩ : ∃ B : ℝ, ∀ q ∈ K, ‖F' q.1 q.2‖ ≤ B := by
      obtain ⟨pmax, _, hm⟩ := hK_comp.exists_isMaxOn hK_ne hF'_cont.norm
      exact ⟨‖F' pmax.1 pmax.2‖, fun q hq => hm hq⟩
    have hF_diff : ∀ r ∈ Metric.closedBall r₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun s => F s θ) (F' r θ) r := by
      intro r hr θ
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
      have hzU : (r : ℂ) * exp (θ * I) ∈ U := hmem r ⟨by linarith, by linarith⟩ θ
      have hgd : HasDerivAt g (deriv g ((r : ℂ) * exp (θ * I))) ((r : ℂ) * exp (θ * I)) :=
        (hg.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * exp (θ * I)) (exp (θ * I)) r := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const (exp (θ * I))
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * exp (θ * I) * I) (exp (θ * I) * I) r :=
        hlin.mul_const I
      have h2 : HasDerivAt (fun s : ℝ => g ((s : ℂ) * exp (θ * I)))
          (deriv g ((r : ℂ) * exp (θ * I)) * exp (θ * I)) r :=
        hgd.comp r hlin
      exact (h1.mul h2).congr_deriv (by simp only [F']; ring)
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hstep : HasDerivAt (fun r => ∫ θ, F r θ ∂μ) (∫ θ, F' r₀ θ ∂μ) r₀ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (F := F)
        (F' := fun r θ => F' r θ) (bound := fun _ => B) (s := Metric.closedBall r₀ δ)
        (Metric.closedBall_mem_nhds r₀ hδpos)
        (by
          filter_upwards [Metric.closedBall_mem_nhds r₀ hδpos] with r hr
          have hc : Continuous (F r) := by
            have hz : Continuous (fun θ : ℝ => (r : ℂ) * exp (θ * I)) := by fun_prop
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
            have hgθ : Continuous (fun θ : ℝ => g ((r : ℂ) * exp (θ * I))) :=
              hg.continuousOn.comp_continuous hz (fun θ => hmem r ⟨by linarith, by linarith⟩ θ)
            exact (by fun_prop : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) * I).mul hgθ
          exact hc.aestronglyMeasurable)
        (by
          have hc : Continuous (F r₀) := by
            have hz : Continuous (fun θ : ℝ => (r₀ : ℂ) * exp (θ * I)) := by fun_prop
            have hgθ : Continuous (fun θ : ℝ => g ((r₀ : ℂ) * exp (θ * I))) :=
              hg.continuousOn.comp_continuous hz (fun θ => hmem r₀ hr₀ θ)
            exact (by fun_prop : Continuous fun θ : ℝ => (r₀ : ℂ) * exp (θ * I) * I).mul hgθ
          exact (hc.intervalIntegrable 0 (2 * Real.pi)).1)
        (by
          have hc : Continuous (F' r₀) := by
            have hz : Continuous (fun θ : ℝ => (r₀ : ℂ) * exp (θ * I)) := by fun_prop
            have hgθ : Continuous (fun θ : ℝ => g ((r₀ : ℂ) * exp (θ * I))) :=
              hg.continuousOn.comp_continuous hz (fun θ => hmem r₀ hr₀ θ)
            have hgdθ : Continuous (fun θ : ℝ => deriv g ((r₀ : ℂ) * exp (θ * I))) :=
              hgd_cont.comp_continuous hz (fun θ => hmem r₀ hr₀ θ)
            have he : Continuous (fun θ : ℝ => exp ((θ : ℂ) * I)) := by fun_prop
            exact ((he.mul continuous_const).mul hgθ).add
              (((continuous_const.mul he).mul continuous_const).mul (he.mul hgdθ))
          exact hc.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ r hr =>
          hmax (r, θ) ⟨hr, Set.Ioc_subset_Icc_self hθ⟩)
        (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi) (c := B)).1
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ r hr =>
          hF_diff r hr θ))).2
    have hΦ_mu : Φ = fun r => ∫ θ, F r θ ∂μ :=
      funext fun _ => intervalIntegral.integral_of_le Real.two_pi_pos.le
    rw [hΦ_mu]
    have hprim : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => exp (t * I) * g ((r₀ : ℂ) * exp (t * I)))
        (F' r₀ θ) θ := by
      intro θ
      have hexp : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (θ * I) * I) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
        simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp θ h1
      have harg : HasDerivAt (fun t : ℝ => (r₀ : ℂ) * exp (t * I))
          ((r₀ : ℂ) * (exp (θ * I) * I)) θ := hexp.const_mul (r₀ : ℂ)
      have hgd : HasDerivAt g (deriv g ((r₀ : ℂ) * exp (θ * I))) ((r₀ : ℂ) * exp (θ * I)) :=
        (hg.differentiableAt (hU.mem_nhds (hmem r₀ hr₀ θ))).hasDerivAt
      exact (hexp.mul (hgd.comp θ harg)).congr_deriv
        (by simp only [F', Function.comp_apply, mul_comm]; ring)
    have hF'_int : IntervalIntegrable (F' r₀) volume 0 (2 * Real.pi) := by
      have hz : Continuous (fun θ : ℝ => (r₀ : ℂ) * exp (θ * I)) := by fun_prop
      have hgθ : Continuous (fun θ : ℝ => g ((r₀ : ℂ) * exp (θ * I))) :=
        hg.continuousOn.comp_continuous hz (fun θ => hmem r₀ hr₀ θ)
      have hgdθ : Continuous (fun θ : ℝ => deriv g ((r₀ : ℂ) * exp (θ * I))) :=
        hgd_cont.comp_continuous hz (fun θ => hmem r₀ hr₀ θ)
      have he : Continuous (fun θ : ℝ => exp ((θ : ℂ) * I)) := by fun_prop
      exact (((he.mul continuous_const).mul hgθ).add
        (((continuous_const.mul he).mul continuous_const).mul
          (he.mul hgdθ))).intervalIntegrable 0 (2 * Real.pi)
    have hftc : (∫ θ in (0 : ℝ)..(2 * Real.pi), F' r₀ θ) =
        exp (((2 * Real.pi : ℝ) : ℂ) * I) * g ((r₀ : ℂ) * exp (((2 * Real.pi : ℝ) : ℂ) * I)) -
          exp (((0 : ℝ) : ℂ) * I) * g ((r₀ : ℂ) * exp (((0 : ℝ) : ℂ) * I)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hprim θ) hF'_int
    have hzero : (∫ θ, F' r₀ θ ∂μ) = 0 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, hftc]
      simp
    rwa [hzero] at hstep
  rw [hΦ_eq r₁ hr₁, hΦ_eq r₂ hr₂]
  have hconv : Convex ℝ (Set.Ioo a b) := convex_Ioo a b
  exact hconv.is_const_of_fderivWithin_eq_zero
    (fun r hr => (hΦ_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ioo a b r hr) (hΦ_deriv r hr).differentiableAt]
      exact (hΦ_deriv r hr).hasFDerivAt.fderiv.trans (by ext; simp))
    hr₁ hr₂

/-! ### Smooth entire helper predicate and cubic Cauchy division -/

private def IsSmoothEntire {k : ℕ} (f : (Fin k → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ Continuous (fderiv ℂ f)

private noncomputable def dfQ (x S T : ℂ) : ℂ :=
  x ^ 2 * T + x * S + (1 / 3 : ℂ) * S ^ 3

private theorem dfQ_lower_bound {x T ζ : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hT : ‖T‖ ≤ M) (hζ : ‖ζ‖ = 4 * M) :
    M ^ 3 ≤ ‖dfQ x ζ T‖ := by
  have h1 : 3 * ‖dfQ x ζ T‖ = ‖ζ ^ 3 + (3 * x * ζ + 3 * x ^ 2 * T)‖ := by
    have heq : (3 : ℂ) * dfQ x ζ T = ζ ^ 3 + (3 * x * ζ + 3 * x ^ 2 * T) := by
      unfold dfQ; ring
    have hn := congr_arg norm heq
    rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num] at hn
    exact hn
  have hmain : ‖ζ ^ 3‖ = 64 * M ^ 3 := by
    rw [norm_pow, hζ]; ring
  have hpert : ‖3 * x * ζ + 3 * x ^ 2 * T‖ ≤ 15 * M ^ 3 := by
    have ha : ‖3 * x * ζ‖ ≤ 12 * M ^ 3 := by
      rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, hζ]
      have : ‖x‖ * M ≤ M ^ 2 := by nlinarith [norm_nonneg x]
      nlinarith [norm_nonneg x]
    have hb : ‖3 * x ^ 2 * T‖ ≤ 3 * M ^ 3 := by
      rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, norm_pow]
      have hx2 : ‖x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg x]
      have : ‖x‖ ^ 2 * ‖T‖ ≤ M ^ 2 * M :=
        mul_le_mul hx2 hT (norm_nonneg T) (by positivity)
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hsub : ‖ζ ^ 3‖ - ‖3 * x * ζ + 3 * x ^ 2 * T‖ ≤
      ‖ζ ^ 3 + (3 * x * ζ + 3 * x ^ 2 * T)‖ := by
    have htri := norm_add_le (ζ ^ 3 + (3 * x * ζ + 3 * x ^ 2 * T)) (-(3 * x * ζ + 3 * x ^ 2 * T))
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  linarith

private theorem dfQ_root_lt {x T ζ : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hx : ‖x‖ < M) (hT : ‖T‖ < M) (hroot : dfQ x ζ T = 0) :
    ‖ζ‖ < 4 * M := by
  by_contra hge
  rw [not_lt] at hge
  have hpos : 0 < ‖ζ‖ := by linarith
  have hM' : 1 ≤ ‖ζ‖ / 4 := by linarith
  have hlb := dfQ_lower_bound hM'
    (by linarith : ‖x‖ ≤ ‖ζ‖ / 4) (by linarith : ‖T‖ ≤ ‖ζ‖ / 4) (by ring)
  rw [hroot, norm_zero] at hlb
  have : 0 < (‖ζ‖ / 4) ^ 3 := by positivity
  linarith

private theorem monic_cubic_factor (p q : ℂ) :
    ∃ r₁ r₂ r₃ : ℂ, ∀ z : ℂ, z ^ 3 + p * z + q = (z - r₁) * (z - r₂) * (z - r₃) := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q
  have hPdeg : P.degree ≠ 0 := by
    intro hd
    let c : ℂ := P.coeff 0
    have hc : P = Polynomial.C c := Polynomial.eq_C_of_degree_eq_zero hd
    have e0 : P.eval 0 = c := by rw [hc]; simp
    have e1 : P.eval 1 = c := by rw [hc]; simp
    have em1 : P.eval (-1) = c := by rw [hc]; simp
    have e2 : P.eval 2 = c := by rw [hc]; simp
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at e0 e1 em1 e2
    have h6 : (6 : ℂ) = 0 := by linear_combination e2 - 3 * e1 - em1 + 3 * e0
    norm_num at h6
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P hPdeg
  have hr₁_eq : r₁ ^ 3 + p * r₁ + q = 0 := by
    simpa [P, Polynomial.IsRoot] using hr₁
  let Q : Polynomial ℂ :=
    Polynomial.X ^ 2 + Polynomial.C r₁ * Polynomial.X + Polynomial.C (r₁ ^ 2 + p)
  have hQdeg : Q.degree ≠ 0 := by
    intro hd
    let c : ℂ := Q.coeff 0
    have hc : Q = Polynomial.C c := Polynomial.eq_C_of_degree_eq_zero hd
    have e0 : Q.eval 0 = c := by rw [hc]; simp
    have e1 : Q.eval 1 = c := by rw [hc]; simp
    have em1 : Q.eval (-1) = c := by rw [hc]; simp
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at e0 e1 em1
    have h2 : (2 : ℂ) = 0 := by linear_combination e1 + em1 - 2 * e0
    norm_num at h2
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_root Q hQdeg
  have hr₂_eq : r₂ ^ 2 + r₁ * r₂ + (r₁ ^ 2 + p) = 0 := by
    simpa [Q, Polynomial.IsRoot] using hr₂
  refine ⟨r₁, r₂, -(r₁ + r₂), ?_⟩
  intro z
  have hq : q = -(r₁ ^ 3 + p * r₁) := by linear_combination hr₁_eq
  have hp : p = -(r₂ ^ 2 + r₁ * r₂ + r₁ ^ 2) := by linear_combination hr₂_eq
  rw [hq, hp]
  ring

private theorem cubic_roots_distinct {x T r₁ r₂ r₃ : ℂ}
    (hx : x ≠ 0) (hdisc : 4 + 9 * x * T ^ 2 ≠ 0)
    (hfac : ∀ z : ℂ, z ^ 3 + 3 * x * z + 3 * x ^ 2 * T = (z - r₁) * (z - r₂) * (z - r₃)) :
    r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  have no_double : ∀ a b : ℂ,
      (∀ z : ℂ, z ^ 3 + 3 * x * z + 3 * x ^ 2 * T = (z - a) ^ 2 * (z - b)) → False := by
    intro a b hf
    have h0 := hf 0
    have h1 := hf 1
    have hm1 := hf (-1)
    have hsum : 2 * a + b = 0 := by linear_combination (h1 + hm1 - 2 * h0) / 2
    have hb : b = -2 * a := by linear_combination hsum
    have hlin : 3 * x = a ^ 2 + 2 * a * b := by linear_combination (h1 - hm1) / 2
    rw [hb] at hlin
    have hxa : x = -(a ^ 2) := by linear_combination hlin / 3
    rw [hb] at h0
    have hconst : 3 * x ^ 2 * T = 2 * a ^ 3 := by linear_combination h0
    have hrel : x ^ 3 * (4 + 9 * x * T ^ 2) = 0 := by
      calc x ^ 3 * (4 + 9 * x * T ^ 2)
          = 4 * x ^ 3 + (3 * x ^ 2 * T) ^ 2 := by ring
        _ = 4 * (-(a ^ 2)) ^ 3 + (2 * a ^ 3) ^ 2 := by rw [hconst, hxa]
        _ = 0 := by ring
    exact hdisc ((mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hx))
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact no_double r₁ r₃ fun z => by rw [hfac z]; ring
  · rintro rfl
    exact no_double r₁ r₂ fun z => by rw [hfac z]; ring
  · rintro rfl
    exact no_double r₂ r₁ fun z => by rw [hfac z]; ring

private theorem partial_frac_four {z a₀ a₁ a₂ a₃ : ℂ}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hz0 : z ≠ a₀) (hz1 : z ≠ a₁) (hz2 : z ≠ a₂) (hz3 : z ≠ a₃) :
    ((z - a₀) * (z - a₁) * (z - a₂) * (z - a₃))⁻¹ =
      ((a₀ - a₁) * (a₀ - a₂) * (a₀ - a₃))⁻¹ * (z - a₀)⁻¹ +
      ((a₁ - a₀) * (a₁ - a₂) * (a₁ - a₃))⁻¹ * (z - a₁)⁻¹ +
      ((a₂ - a₀) * (a₂ - a₁) * (a₂ - a₃))⁻¹ * (z - a₂)⁻¹ +
      ((a₃ - a₀) * (a₃ - a₁) * (a₃ - a₂))⁻¹ * (z - a₃)⁻¹ := by
  have s01 : a₀ - a₁ ≠ 0 := sub_ne_zero.mpr h01
  have s02 : a₀ - a₂ ≠ 0 := sub_ne_zero.mpr h02
  have s03 : a₀ - a₃ ≠ 0 := sub_ne_zero.mpr h03
  have s10 : a₁ - a₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have s12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h12
  have s13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr h13
  have s20 : a₂ - a₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have s21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have s23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h23
  have s30 : a₃ - a₀ ≠ 0 := sub_ne_zero.mpr h03.symm
  have s31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have s32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have sz0 : z - a₀ ≠ 0 := sub_ne_zero.mpr hz0
  have sz1 : z - a₁ ≠ 0 := sub_ne_zero.mpr hz1
  have sz2 : z - a₂ ≠ 0 := sub_ne_zero.mpr hz2
  have sz3 : z - a₃ ≠ 0 := sub_ne_zero.mpr hz3
  field_simp
  ring

private noncomputable def cubicQuotAt (h : (Fin 3 → ℂ) → ℂ) (R : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    ∮ ζ in C(0, R), h ![z 0, ζ, z 2] / (dfQ (z 0) ζ (z 2) * (ζ - z 1))

private theorem cubicQuotAt_eq_of_lt (h : (Fin 3 → ℂ) → ℂ) (hh : Differentiable ℂ h)
    {M₁ M₂ : ℝ} {z : Fin 3 → ℂ} (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂) (hz : ‖z‖ < M₁) :
    cubicQuotAt h (4 * M₁) z = cubicQuotAt h (4 * M₂) z := by
  by_cases heq : M₁ = M₂
  · rw [heq]
  have hlt : M₁ < M₂ := lt_of_le_of_ne hle heq
  let δ₁ : ℝ := min ((M₁ - ‖z‖) / 2) (1 / 4)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by norm_num)
  let a : ℝ := 4 * M₁ - δ₁
  let b : ℝ := 4 * M₂ + 1
  have ha : 0 < a := by
    have : δ₁ ≤ 1 / 4 := min_le_right _ _
    linarith
  have hr₁ : 4 * M₁ ∈ Set.Ioo a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hr₂ : 4 * M₂ ∈ Set.Ioo a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  unfold cubicQuotAt
  congr 1
  refine annulus_circleIntegral_eq ha hr₁ hr₂ ?_
  intro ζ hζ
  have h0 : ‖z 0‖ < M₁ := (norm_le_pi_norm z 0).trans_lt hz
  have h1 : ‖z 1‖ < M₁ := (norm_le_pi_norm z 1).trans_lt hz
  have h2 : ‖z 2‖ < M₁ := (norm_le_pi_norm z 2).trans_lt hz
  have hζ_gt : 4 * M₁ - δ₁ < ‖ζ‖ := hζ.1
  have hQne : dfQ (z 0) ζ (z 2) ≠ 0 := by
    intro hQ
    have h15 : 3 * ‖z 0‖ * ‖ζ‖ + 3 * ‖z 0‖ ^ 2 * ‖z 2‖ ≤ 3 * M₁ * ‖ζ‖ + 3 * M₁ ^ 3 := by
      have ha1 : 3 * ‖z 0‖ * ‖ζ‖ ≤ 3 * M₁ * ‖ζ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ζ)
      have hb1 : ‖z 0‖ ^ 2 ≤ M₁ ^ 2 := by nlinarith [norm_nonneg (z 0)]
      have hb2 : ‖z 0‖ ^ 2 * ‖z 2‖ ≤ M₁ ^ 2 * M₁ :=
        mul_le_mul hb1 h2.le (norm_nonneg (z 2)) (by positivity)
      linarith
    have heq3 : ζ ^ 3 = -(3 * z 0 * ζ + 3 * z 0 ^ 2 * z 2) := by
      have : (3 : ℂ) * dfQ (z 0) ζ (z 2) = 0 := by rw [hQ, mul_zero]
      unfold dfQ at this
      linear_combination this
    have hn3 : ‖ζ‖ ^ 3 ≤ 3 * M₁ * ‖ζ‖ + 3 * M₁ ^ 3 := by
      calc ‖ζ‖ ^ 3 = ‖ζ ^ 3‖ := (norm_pow ζ 3).symm
        _ = ‖3 * z 0 * ζ + 3 * z 0 ^ 2 * z 2‖ := by rw [heq3, norm_neg]
        _ ≤ ‖3 * z 0 * ζ‖ + ‖3 * z 0 ^ 2 * z 2‖ := norm_add_le _ _
        _ = 3 * ‖z 0‖ * ‖ζ‖ + 3 * ‖z 0‖ ^ 2 * ‖z 2‖ := by
            simp only [norm_mul, norm_pow]; norm_num
        _ ≤ 3 * M₁ * ‖ζ‖ + 3 * M₁ ^ 3 := h15
    have hζ_lb : 3 * M₁ ≤ ‖ζ‖ := by
      have : δ₁ ≤ 1 / 4 := min_le_right _ _
      linarith
    have : 27 * M₁ ^ 3 ≤ ‖ζ‖ ^ 3 := by
      calc 27 * M₁ ^ 3 = (3 * M₁) ^ 3 := by ring
        _ ≤ ‖ζ‖ ^ 3 := by gcongr
    have hmul : 3 * M₁ * (‖ζ‖ - 3 * M₁) ≤ ‖ζ‖ ^ 3 - (3 * M₁) ^ 3 := by
      have : 0 ≤ ‖ζ‖ - 3 * M₁ := by linarith
      have : 3 * M₁ ≤ ‖ζ‖ ^ 2 + 3 * M₁ * ‖ζ‖ + 9 * M₁ ^ 2 := by nlinarith
      nlinarith
    nlinarith [pow_pos (show 0 < M₁ by linarith) 3]
  have hSne : ζ - z 1 ≠ 0 := by
    intro hs
    have heq' : ζ = z 1 := sub_eq_zero.mp hs
    rw [heq'] at hζ_gt
    have : δ₁ ≤ 1 / 4 := min_le_right _ _
    linarith
  have hh_diff : DifferentiableAt ℂ (fun w : ℂ => h ![z 0, w, z 2]) ζ := by
    have hmap : DifferentiableAt ℂ (fun w : ℂ => (![z 0, w, z 2] : Fin 3 → ℂ)) ζ := by
      rw [differentiableAt_pi]
      intro i; fin_cases i <;> simp
    exact (hh _).comp ζ hmap
  have hden_diff : DifferentiableAt ℂ (fun w : ℂ => dfQ (z 0) w (z 2) * (w - z 1)) ζ := by
    unfold dfQ; fun_prop
  exact (hh_diff.div hden_diff (mul_ne_zero hQne hSne)).differentiableWithinAt

private theorem parametric_smooth_entire {k : ℕ} (G : (Fin k → ℂ) → ℝ → ℂ)
    (G' : (Fin k → ℂ) → ℝ → ((Fin k → ℂ) →L[ℂ] ℂ))
    {z₀ : Fin k → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hG_cont : ContinuousOn (fun p : (Fin k → ℂ) × ℝ => G p.1 p.2)
      (Metric.closedBall z₀ ε ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hG'_cont : ContinuousOn (fun p : (Fin k → ℂ) × ℝ => G' p.1 p.2)
      (Metric.closedBall z₀ ε ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hG_diff : ∀ z ∈ Metric.ball z₀ ε, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasFDerivAt (fun w => G w θ) (G' z θ) z) :
    (∀ z ∈ Metric.ball z₀ ε,
      HasFDerivAt (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), G w θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ) z) ∧
    ContinuousOn (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ) (Metric.ball z₀ ε) := by
  let K := Metric.closedBall z₀ ε ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := (isCompact_closedBall z₀ ε).prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(z₀, 0), Metric.mem_closedBall_self hε.le, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩
  obtain ⟨B, hmax⟩ : ∃ B : ℝ, ∀ q ∈ K, ‖G' q.1 q.2‖ ≤ B := by
    obtain ⟨pm, _, hm⟩ := hK.exists_isMaxOn hKne hG'_cont.norm
    exact ⟨‖G' pm.1 pm.2‖, fun q hq => hm hq⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have h1 : ∀ z ∈ Metric.ball z₀ ε,
      HasFDerivAt (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), G w θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ) z := by
    intro z hz
    have hfn1 : (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), G w θ) = fun w => ∫ θ, G w θ ∂μ :=
      funext fun _ => intervalIntegral.integral_of_le Real.two_pi_pos.le
    rw [hfn1, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hball : Metric.ball z₀ ε ∈ nhds z := Metric.isOpen_ball.mem_nhds hz
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (bound := fun _ => B) hball
      (by
        filter_upwards [hball] with w hw
        have hc : ContinuousOn (G w) (Set.Icc 0 (2 * Real.pi)) :=
          hG_cont.comp (Continuous.prodMk_right w).continuousOn
            (fun θ hθ => ⟨Metric.ball_subset_closedBall hw, hθ⟩)
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        have hc : ContinuousOn (G z) (Set.Icc 0 (2 * Real.pi)) :=
          hG_cont.comp (Continuous.prodMk_right z).continuousOn
            (fun θ hθ => ⟨Metric.ball_subset_closedBall hz, hθ⟩)
        exact (hc.intervalIntegrable_of_Icc Real.two_pi_pos.le).1)
      (by
        have hc : ContinuousOn (G' z) (Set.Icc 0 (2 * Real.pi)) :=
          hG'_cont.comp (Continuous.prodMk_right z).continuousOn
            (fun θ hθ => ⟨Metric.ball_subset_closedBall hz, hθ⟩)
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ w hw =>
        hmax (w, θ) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self hθ⟩))
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi) (c := B)).1
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ w hw =>
        hG_diff w hw θ (Set.Ioc_subset_Icc_self hθ)))
  refine ⟨h1, ?_⟩
  have hfn : (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ) = fun z => ∫ θ, G' z θ ∂μ :=
    funext fun _ => intervalIntegral.integral_of_le Real.two_pi_pos.le
  rw [hfn]
  exact MeasureTheory.continuousOn_of_dominated (bound := fun _ => B)
    (fun z hz => by
      have hc : ContinuousOn (G' z) (Set.Icc 0 (2 * Real.pi)) :=
        hG'_cont.comp (Continuous.prodMk_right z).continuousOn
          (fun θ hθ => ⟨Metric.ball_subset_closedBall hz, hθ⟩)
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun z hz => ae_restrict_of_forall_mem measurableSet_Ioc
      (fun θ hθ =>
        hmax (z, θ) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩))
    (intervalIntegrable_const (μ := volume) (a := 0) (b := 2 * Real.pi) (c := B)).1
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun θ hθ =>
      hG'_cont.comp (Continuous.prodMk_left θ).continuousOn
        (fun z hz => ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩)))

private theorem cubic_div_entire (h : (Fin 3 → ℂ) → ℂ) (hh : IsSmoothEntire h)
    (hvan : ∀ x v : ℂ, h ![x, x * v, -v - (1 / 3 : ℂ) * x * v ^ 3] = 0) :
    ∃ g : (Fin 3 → ℂ) → ℂ, IsSmoothEntire g ∧
      ∀ z : Fin 3 → ℂ, h z = dfQ (z 0) (z 1) (z 2) * g z := by
  let g : (Fin 3 → ℂ) → ℂ := fun z => cubicQuotAt h (4 * (‖z‖ + 2)) z
  have hg_local : ∀ (z : Fin 3 → ℂ) (M : ℝ), ‖z‖ + 2 ≤ M → g z = cubicQuotAt h (4 * M) z := by
    intro z M hM
    exact cubicQuotAt_eq_of_lt h hh.1 (by linarith [norm_nonneg z]) hM
      (by linarith [norm_nonneg z])
  have hg_smooth : IsSmoothEntire g := by
    have hloc : ∀ z₀ : Fin 3 → ℂ,
        DifferentiableAt ℂ g z₀ ∧ ContinuousAt (fderiv ℂ g) z₀ := by
      intro z₀
      let M : ℝ := ‖z₀‖ + 4
      have hM : 1 ≤ M := by linarith [norm_nonneg z₀]
      let R : ℝ := 4 * M
      let ζf : ℝ → ℂ := fun θ => (R : ℂ) * exp (θ * I)
      let emb : (Fin 3 → ℂ) → ℝ → (Fin 3 → ℂ) := fun z θ => ![z 0, ζf θ, z 2]
      let embL : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
        ContinuousLinearMap.pi fun i =>
          match i with
          | 0 => ContinuousLinearMap.proj 0
          | 1 => 0
          | 2 => ContinuousLinearMap.proj 2
      have hemb_diff : ∀ z θ, HasFDerivAt (fun w => emb w θ) embL z := by
        intro z θ
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).hasFDerivAt
        · exact hasFDerivAt_const _ _
        · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt
      let den : (Fin 3 → ℂ) → ℝ → ℂ := fun z θ =>
        dfQ (z 0) (ζf θ) (z 2) * (ζf θ - z 1)
      let pr : Fin 3 → (Fin 3 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ)
      let den' : (Fin 3 → ℂ) → ℝ → ((Fin 3 → ℂ) →L[ℂ] ℂ) := fun z θ =>
        (ζf θ - z 1) • (((2 * z 0 * z 2 + ζf θ) • pr 0) + (z 0 ^ 2) • pr 2) -
          (dfQ (z 0) (ζf θ) (z 2)) • pr 1
      have hden_ne : ∀ z ∈ Metric.closedBall z₀ 1, ∀ θ : ℝ, den z θ ≠ 0 := by
        intro z hz θ
        have hzn : ‖z‖ ≤ M := by
          have : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
          rw [Metric.mem_closedBall, dist_eq_norm] at hz
          linarith
        have hζn : ‖ζf θ‖ = 4 * M := by
          simp only [ζf, norm_mul, norm_exp_ofReal_mul_I, mul_one, R]
          exact Complex.norm_of_nonneg (by positivity)
        have hQlb := dfQ_lower_bound hM ((norm_le_pi_norm z 0).trans hzn)
          ((norm_le_pi_norm z 2).trans hzn) hζn
        have hQne : dfQ (z 0) (ζf θ) (z 2) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hQlb; linarith [pow_pos (show 0 < M by linarith) 3]
        have hSne : ζf θ - z 1 ≠ 0 := by
          intro h0
          have : ‖ζf θ‖ = ‖z 1‖ := by rw [sub_eq_zero.mp h0]
          linarith [(norm_le_pi_norm z 1).trans hzn]
        exact mul_ne_zero hQne hSne
      have hden_diff : ∀ z θ, HasFDerivAt (fun w => den w θ) (den' z θ) z := by
        intro z θ
        have hQ : HasFDerivAt (fun w : Fin 3 → ℂ => dfQ (w 0) (ζf θ) (w 2))
            (((2 * z 0 * z 2 + ζf θ) • pr 0) + (z 0 ^ 2) • pr 2) z := by
          have hp0 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0) (pr 0) z := (pr 0).hasFDerivAt
          have hp2 : HasFDerivAt (fun w : Fin 3 → ℂ => w 2) (pr 2) z := (pr 2).hasFDerivAt
          have h1 := (hp0.pow 2).mul hp2
          have h2 := hp0.mul_const (ζf θ)
          have h3 := (h1.add h2).add_const ((1 / 3 : ℂ) * ζf θ ^ 3)
          refine h3.congr_fderiv ?_
          ext v; simp [pr]; ring
        have hS : HasFDerivAt (fun w : Fin 3 → ℂ => ζf θ - w 1) (-pr 1) z := by
          have hp1 : HasFDerivAt (fun w : Fin 3 → ℂ => w 1) (pr 1) z := (pr 1).hasFDerivAt
          exact ((hasFDerivAt_const (ζf θ) z).sub hp1).congr_fderiv (by ext v; simp)
        refine (hQ.mul hS).congr_fderiv ?_
        ext v; simp [den', pr]; ring
      let cfac : ℝ → ℂ := fun θ => (2 * Real.pi * I)⁻¹ * (ζf θ * I)
      let G : (Fin 3 → ℂ) → ℝ → ℂ := fun z θ =>
        cfac θ * (h (emb z θ) * (den z θ)⁻¹)
      let G' : (Fin 3 → ℂ) → ℝ → ((Fin 3 → ℂ) →L[ℂ] ℂ) := fun z θ =>
        cfac θ • ((den z θ)⁻¹ • ((fderiv ℂ h (emb z θ)).comp embL) -
          (h (emb z θ) * ((den z θ) ^ 2)⁻¹) • den' z θ)
      let K := Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
      have hemb_cont : Continuous (fun p : (Fin 3 → ℂ) × ℝ => emb p.1 p.2) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun p : (Fin 3 → ℂ) × ℝ => p.1 0
          exact (continuous_apply 0).comp continuous_fst
        · change Continuous fun p : (Fin 3 → ℂ) × ℝ => (R : ℂ) * exp ((p.2 : ℂ) * I)
          fun_prop
        · change Continuous fun p : (Fin 3 → ℂ) × ℝ => p.1 2
          exact (continuous_apply 2).comp continuous_fst
      have hden_cont : Continuous (fun p : (Fin 3 → ℂ) × ℝ => den p.1 p.2) := by
        simp only [den, dfQ, ζf]; fun_prop
      have hden_inv_cont : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => (den p.1 p.2)⁻¹) K :=
        hden_cont.continuousOn.inv₀ fun p hp => hden_ne p.1 hp.1 p.2
      have hG_cont : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => G p.1 p.2) K := by
        have hc1 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => cfac p.2) K := by
          simp only [cfac, ζf]; fun_prop
        have hc2 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => h (emb p.1 p.2)) K :=
          (hh.1.continuous.comp hemb_cont).continuousOn
        exact hc1.mul (hc2.mul hden_inv_cont)
      have hG'_cont : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => G' p.1 p.2) K := by
        have hc1 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => cfac p.2) K := by
          simp only [cfac, ζf]; fun_prop
        have hc2 : ContinuousOn
            (fun p : (Fin 3 → ℂ) × ℝ => (fderiv ℂ h (emb p.1 p.2)).comp embL) K :=
          (((ContinuousLinearMap.compL ℂ (Fin 3 → ℂ) (Fin 3 → ℂ) ℂ).flip embL).continuous.comp
            (hh.2.comp hemb_cont)).continuousOn
        have hc3 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => h (emb p.1 p.2)) K :=
          (hh.1.continuous.comp hemb_cont).continuousOn
        have hc4 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => den' p.1 p.2) K := by
          have ha : Continuous (fun p : (Fin 3 → ℂ) × ℝ => ζf p.2 - p.1 1) := by
            simp only [ζf]; fun_prop
          have hb : Continuous (fun p : (Fin 3 → ℂ) × ℝ => 2 * p.1 0 * p.1 2 + ζf p.2) := by
            simp only [ζf]; fun_prop
          have hc : Continuous (fun p : (Fin 3 → ℂ) × ℝ => p.1 0 ^ 2) := by fun_prop
          have hd : Continuous (fun p : (Fin 3 → ℂ) × ℝ => dfQ (p.1 0) (ζf p.2) (p.1 2)) := by
            simp only [dfQ, ζf]; fun_prop
          exact ((ha.smul ((hb.smul continuous_const).add (hc.smul continuous_const))).sub
            (hd.smul continuous_const)).continuousOn
        have hden2 : ContinuousOn (fun p : (Fin 3 → ℂ) × ℝ => (den p.1 p.2 ^ 2)⁻¹) K :=
          (hden_inv_cont.pow 2).congr fun p _ => (inv_pow _ 2).symm
        exact hc1.smul ((hden_inv_cont.smul hc2).sub ((hc3.mul hden2).smul hc4))
      have hG_diff : ∀ z ∈ Metric.ball z₀ 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          HasFDerivAt (fun w => G w θ) (G' z θ) z := by
        intro z hz θ _
        have hne : den z θ ≠ 0 := hden_ne z (Metric.ball_subset_closedBall hz) θ
        have hh1 : HasFDerivAt (fun w => h (emb w θ)) ((fderiv ℂ h (emb z θ)).comp embL) z :=
          (hh.1 (emb z θ)).hasFDerivAt.comp z (hemb_diff z θ)
        have hinv : HasFDerivAt (fun w => (den w θ)⁻¹) (-((den z θ) ^ 2)⁻¹ • den' z θ) z := by
          refine ((hasFDerivAt_inv hne).comp z (hden_diff z θ)).congr_fderiv ?_
          ext v; simp; ring
        refine ((hh1.mul hinv).const_mul (cfac θ)).congr_fderiv ?_
        ext v
        simp only [G', smul_apply, sub_apply, add_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]
        ring
      obtain ⟨hfd, hcont⟩ := parametric_smooth_entire G G' zero_lt_one hG_cont hG'_cont hG_diff
      have hgeq : ∀ z ∈ Metric.ball z₀ 1,
          g z = ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ := by
        intro z hz
        have hzn : ‖z‖ + 2 ≤ M := by
          have : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
          rw [Metric.mem_ball, dist_eq_norm] at hz
          linarith
        rw [hg_local z M hzn]
        simp only [cubicQuotAt, circleIntegral, circleMap, zero_add, deriv_circleMap,
          ← intervalIntegral.integral_const_mul, G, cfac, ζf, emb, den, R, smul_eq_mul,
          div_eq_mul_inv]
        refine intervalIntegral.integral_congr fun θ _ => by ring
      have hev_g : g =ᶠ[nhds z₀] fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G z θ :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) hgeq
      have hfd0 : HasFDerivAt g (∫ θ in (0 : ℝ)..(2 * Real.pi), G' z₀ θ) z₀ :=
        (hfd z₀ (Metric.mem_ball_self zero_lt_one)).congr_of_eventuallyEq hev_g
      have hev_fd : fderiv ℂ g =ᶠ[nhds z₀]
          fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ := by
        filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
        have hevz : g =ᶠ[nhds z] fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), G w θ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hgeq
        exact ((hfd z hz).congr_of_eventuallyEq hevz).fderiv
      refine ⟨hfd0.differentiableAt, ?_⟩
      exact (hcont.continuousAt (Metric.ball_mem_nhds z₀ zero_lt_one)).congr hev_fd.symm
    exact ⟨fun z => (hloc z).1, continuous_iff_continuousAt.mpr fun z => (hloc z).2⟩
  refine ⟨g, hg_smooth, ?_⟩
  have hgen : ∀ z : Fin 3 → ℂ,
      z 0 ≠ 0 → 4 + 9 * z 0 * z 2 ^ 2 ≠ 0 → dfQ (z 0) (z 1) (z 2) ≠ 0 →
      h z = dfQ (z 0) (z 1) (z 2) * g z := by
    intro z hx hdisc hQne
    let M : ℝ := ‖z‖ + 2
    have hM : 1 ≤ M := by linarith [norm_nonneg z]
    have hzM : ‖z‖ < M := by linarith
    obtain ⟨r₁, r₂, r₃, hfac⟩ := monic_cubic_factor (3 * z 0) (3 * z 0 ^ 2 * z 2)
    obtain ⟨h12, h13, h23⟩ := cubic_roots_distinct hx hdisc hfac
    have hQfac : ∀ ζ : ℂ, 3 * dfQ (z 0) ζ (z 2) = (ζ - r₁) * (ζ - r₂) * (ζ - r₃) := by
      intro ζ
      rw [← hfac ζ]
      unfold dfQ; ring
    have hr_Q : dfQ (z 0) r₁ (z 2) = 0 ∧ dfQ (z 0) r₂ (z 2) = 0 ∧ dfQ (z 0) r₃ (z 2) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · exact (mul_eq_zero.mp (by rw [hQfac r₁]; ring)).resolve_left (by norm_num)
      · exact (mul_eq_zero.mp (by rw [hQfac r₂]; ring)).resolve_left (by norm_num)
      · exact (mul_eq_zero.mp (by rw [hQfac r₃]; ring)).resolve_left (by norm_num)
    have hr_van : ∀ r : ℂ, dfQ (z 0) r (z 2) = 0 → h ![z 0, r, z 2] = 0 := by
      intro r hr
      have hv := hvan (z 0) (r / z 0)
      have h1' : z 0 * (r / z 0) = r := mul_div_cancel₀ r hx
      have h2' : -(r / z 0) - (1 / 3 : ℂ) * z 0 * (r / z 0) ^ 3 = z 2 := by
        have hx2 : z 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx
        unfold dfQ at hr
        field_simp
        linear_combination -3 * hr
      rwa [h1', h2'] at hv
    have hs_ne : z 1 ≠ r₁ ∧ z 1 ≠ r₂ ∧ z 1 ≠ r₃ :=
      ⟨fun e => hQne (e ▸ hr_Q.1), fun e => hQne (e ▸ hr_Q.2.1), fun e => hQne (e ▸ hr_Q.2.2)⟩
    have h0M : ‖z 0‖ < M := (norm_le_pi_norm z 0).trans_lt hzM
    have h1M : ‖z 1‖ < 4 * M := by linarith [(norm_le_pi_norm z 1).trans_lt hzM]
    have h2M : ‖z 2‖ < M := (norm_le_pi_norm z 2).trans_lt hzM
    have hr1M : ‖r₁‖ < 4 * M := dfQ_root_lt hM h0M h2M hr_Q.1
    have hr2M : ‖r₂‖ < 4 * M := dfQ_root_lt hM h0M h2M hr_Q.2.1
    have hr3M : ‖r₃‖ < 4 * M := dfQ_root_lt hM h0M h2M hr_Q.2.2
    let φ : ℂ → ℂ := fun ζ => 3 * h ![z 0, ζ, z 2]
    have hφ_diff : Differentiable ℂ φ := by
      intro ζ
      have hm : DifferentiableAt ℂ (fun w : ℂ => (![z 0, w, z 2] : Fin 3 → ℂ)) ζ := by
        rw [differentiableAt_pi]; intro i; fin_cases i <;> simp
      exact ((hh.1 _).comp ζ hm).const_mul 3
    have hcauchy : ∀ a : ℂ, ‖a‖ < 4 * M →
        (∮ ζ in C(0, 4 * M), (ζ - a)⁻¹ * φ ζ) = (2 * Real.pi * I) * φ a := by
      intro a ha
      simpa [smul_eq_mul] using
        hφ_diff.differentiableOn.circleIntegral_sub_inv_smul (by simpa using ha)
    let c₀ : ℂ := ((z 1 - r₁) * (z 1 - r₂) * (z 1 - r₃))⁻¹
    let c₁ : ℂ := ((r₁ - z 1) * (r₁ - r₂) * (r₁ - r₃))⁻¹
    let c₂ : ℂ := ((r₂ - z 1) * (r₂ - r₁) * (r₂ - r₃))⁻¹
    let c₃ : ℂ := ((r₃ - z 1) * (r₃ - r₁) * (r₃ - r₂))⁻¹
    have hint_congr : (∮ ζ in C(0, 4 * M),
        h ![z 0, ζ, z 2] / (dfQ (z 0) ζ (z 2) * (ζ - z 1))) =
        ∮ ζ in C(0, 4 * M),
          (c₀ * ((ζ - z 1)⁻¹ * φ ζ) + c₁ * ((ζ - r₁)⁻¹ * φ ζ) +
            c₂ * ((ζ - r₂)⁻¹ * φ ζ) + c₃ * ((ζ - r₃)⁻¹ * φ ζ)) := by
      refine circleIntegral.integral_congr (by positivity) fun ζ hζ => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      have hza : ζ ≠ z 1 := fun e => by rw [e] at hζ; linarith
      have hz1 : ζ ≠ r₁ := fun e => by rw [e] at hζ; linarith
      have hz2 : ζ ≠ r₂ := fun e => by rw [e] at hζ; linarith
      have hz3 : ζ ≠ r₃ := fun e => by rw [e] at hζ; linarith
      have hpf := partial_frac_four hs_ne.1 hs_ne.2.1 hs_ne.2.2 h12 h13 h23 hza hz1 hz2 hz3
      have hrewrite : h ![z 0, ζ, z 2] / (dfQ (z 0) ζ (z 2) * (ζ - z 1)) =
          φ ζ * ((ζ - z 1) * (ζ - r₁) * (ζ - r₂) * (ζ - r₃))⁻¹ := by
        have h3 : 3 * (dfQ (z 0) ζ (z 2) * (ζ - z 1)) =
            (ζ - z 1) * (ζ - r₁) * (ζ - r₂) * (ζ - r₃) := by
          calc 3 * (dfQ (z 0) ζ (z 2) * (ζ - z 1))
              = (3 * dfQ (z 0) ζ (z 2)) * (ζ - z 1) := by ring
            _ = (ζ - z 1) * (ζ - r₁) * (ζ - r₂) * (ζ - r₃) := by rw [hQfac ζ]; ring
        calc h ![z 0, ζ, z 2] / (dfQ (z 0) ζ (z 2) * (ζ - z 1))
            = (3 * h ![z 0, ζ, z 2]) / (3 * (dfQ (z 0) ζ (z 2) * (ζ - z 1))) := by
                rw [mul_div_mul_left _ _ (by norm_num : (3 : ℂ) ≠ 0)]
          _ = φ ζ * ((ζ - z 1) * (ζ - r₁) * (ζ - r₂) * (ζ - r₃))⁻¹ := by
                rw [h3, div_eq_mul_inv]
      rw [hrewrite, hpf]
      simp only [c₀, c₁, c₂, c₃]
      ring
    have hci : ∀ (c a : ℂ), ‖a‖ < 4 * M →
        CircleIntegrable (fun ζ => c * ((ζ - a)⁻¹ * φ ζ)) 0 (4 * M) := by
      intro c a ha
      refine ContinuousOn.circleIntegrable (by positivity) ?_
      intro ζ hζ
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      have hne : ζ - a ≠ 0 := sub_ne_zero.mpr fun e => by rw [e] at hζ; linarith
      have hsp : ζ ∈ Metric.sphere (0 : ℂ) (4 * M) := by
        rw [Metric.mem_sphere, dist_zero_right]; exact hζ
      exact (continuousOn_const.mul
        (((continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => by
          have hw' : ‖w‖ = 4 * M := by simpa [Metric.mem_sphere, dist_zero_right] using hw
          intro e
          have he : w = a := sub_eq_zero.mp e
          rw [he] at hw'; linarith)).mul
          hφ_diff.continuous.continuousOn)) ζ hsp
    have hi0 := hci c₀ (z 1) h1M
    have hi1 := hci c₁ r₁ hr1M
    have hi2 := hci c₂ r₂ hr2M
    have hi3 := hci c₃ r₃ hr3M
    have heval : (∮ ζ in C(0, 4 * M),
        h ![z 0, ζ, z 2] / (dfQ (z 0) ζ (z 2) * (ζ - z 1))) =
        (2 * Real.pi * I) * (c₀ * φ (z 1)) := by
      have hadd123 : (∮ ζ in C(0, 4 * M),
          c₀ * ((ζ - z 1)⁻¹ * φ ζ) + c₁ * ((ζ - r₁)⁻¹ * φ ζ) +
            c₂ * ((ζ - r₂)⁻¹ * φ ζ) + c₃ * ((ζ - r₃)⁻¹ * φ ζ)) =
          (∮ ζ in C(0, 4 * M), c₀ * ((ζ - z 1)⁻¹ * φ ζ)) +
          (∮ ζ in C(0, 4 * M), c₁ * ((ζ - r₁)⁻¹ * φ ζ)) +
          (∮ ζ in C(0, 4 * M), c₂ * ((ζ - r₂)⁻¹ * φ ζ)) +
          (∮ ζ in C(0, 4 * M), c₃ * ((ζ - r₃)⁻¹ * φ ζ)) := by
        have e3 := circleIntegral.integral_add ((hi0.add hi1).add hi2) hi3
        have e2 := circleIntegral.integral_add (hi0.add hi1) hi2
        have e1 := circleIntegral.integral_add hi0 hi1
        exact e3.trans (congrArg (· + _) (e2.trans (congrArg (· + _) e1)))
      rw [hint_congr, hadd123,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        hcauchy (z 1) h1M, hcauchy r₁ hr1M, hcauchy r₂ hr2M, hcauchy r₃ hr3M]
      have hv1 : φ r₁ = 0 := by simp [φ, hr_van r₁ hr_Q.1]
      have hv2 : φ r₂ = 0 := by simp [φ, hr_van r₂ hr_Q.2.1]
      have hv3 : φ r₃ = 0 := by simp [φ, hr_van r₃ hr_Q.2.2]
      rw [hv1, hv2, hv3]
      ring
    have hgz : g z = c₀ * φ (z 1) := by
      change (2 * Real.pi * I)⁻¹ * _ = _
      rw [heval, inv_mul_cancel_left₀
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          I_ne_zero)]
    rw [hgz]
    have hc0 : c₀ = (3 * dfQ (z 0) (z 1) (z 2))⁻¹ := by
      simp only [c₀, hQfac (z 1)]
    have hz_eta : (![z 0, z 1, z 2] : Fin 3 → ℂ) = z := by
      ext i; fin_cases i <;> rfl
    rw [hc0]
    simp only [φ, hz_eta]
    field_simp [hQne]
  -- Conclude for all `z : Fin 3 -> C` by density of the generic locus and continuity.
  intro z
  have hpoly_avoid : ∀ (P : Polynomial ℂ), P ≠ 0 → ∀ (w : ℂ) (ε : ℝ), 0 < ε →
      ∃ w' : ℂ, ‖w' - w‖ < ε ∧ P.eval w' ≠ 0 := by
    intro P hP w ε hε
    by_contra hall
    simp only [not_exists, not_and, Classical.not_not] at hall
    have hinf : (Set.Infinite (P.roots.toFinset : Set ℂ)) := by
      let seq : ℕ → ℂ := fun k => w + ((ε / (k + 2 : ℝ) : ℝ) : ℂ)
      have hinj : Function.Injective seq := by
        intro a b hab
        simp only [seq, add_right_inj, Complex.ofReal_inj] at hab
        have hpos_a : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hpos_b : (0 : ℝ) < (b : ℝ) + 2 := by positivity
        have heq : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff hpos_a.ne' hpos_b.ne').mp hab
          nlinarith
        exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
      refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot]
      refine hall (seq k) ?_
      simp only [seq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < ε / ((k : ℝ) + 2) := by positivity
      rw [abs_of_pos hpos]
      exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hinf (Finset.finite_toSet _)
  have happrox : ∀ n : ℕ, ∃ w : Fin 3 → ℂ,
      ‖w - z‖ < 1 / ((n : ℝ) + 1) ∧ h w = dfQ (w 0) (w 1) (w 2) * g w := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨x', hx', hx0⟩ := hpoly_avoid Polynomial.X Polynomial.X_ne_zero (z 0) ε hε
    let P_T : Polynomial ℂ := Polynomial.C (9 * x') * Polynomial.X ^ 2 + Polynomial.C 4
    have hPT : P_T ≠ 0 := by
      intro h0
      have := congr_arg (Polynomial.eval 0) h0
      norm_num [P_T] at this
    obtain ⟨T', hT', hT0⟩ := hpoly_avoid P_T hPT (z 2) ε hε
    let P_S : Polynomial ℂ :=
      Polynomial.C (1 / 3 : ℂ) * Polynomial.X ^ 3 + Polynomial.C x' * Polynomial.X +
        Polynomial.C (x' ^ 2 * T')
    have hPS : P_S ≠ 0 := by
      intro h0
      have h1 : P_S.eval 1 = 0 := by rw [h0]; simp
      have h2 : P_S.eval (-1) = 0 := by rw [h0]; simp
      have h3 : P_S.eval 2 = 0 := by rw [h0]; simp
      have h0e : P_S.eval 0 = 0 := by rw [h0]; simp
      simp only [P_S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at h1 h2 h3 h0e
      have hc : (2 : ℂ) = 0 := by linear_combination h3 - 3 * h1 - h2 + 3 * h0e
      norm_num at hc
    obtain ⟨S', hS', hS0⟩ := hpoly_avoid P_S hPS (z 1) ε hε
    refine ⟨![x', S', T'], ?_, ?_⟩
    · rw [pi_norm_lt_iff hε]
      intro i
      fin_cases i
      · simpa using hx'
      · simpa using hS'
      · simpa using hT'
    · refine hgen ![x', S', T'] (by simpa using hx0) ?_ ?_
      · have : P_T.eval T' = 9 * x' * T' ^ 2 + 4 := by simp [P_T]
        intro hc
        simp only [Matrix.cons_val_zero, v3_2] at hc
        exact hT0 (by rw [this]; linear_combination hc)
      · have : P_S.eval S' = dfQ x' S' T' := by simp [P_S, dfQ]; ring
        intro hc
        exact hS0 (by rw [this]; exact hc)
  choose seq hdist heq using happrox
  have htend : Filter.Tendsto seq Filter.atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hdist n).trans (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hlhs : Filter.Tendsto (fun n => h (seq n)) Filter.atTop (nhds (h z)) :=
    hh.1.continuous.continuousAt.tendsto.comp htend
  have hQcont : Continuous (fun w : Fin 3 → ℂ => dfQ (w 0) (w 1) (w 2)) := by
    unfold dfQ; fun_prop
  have hrhs : Filter.Tendsto (fun n => dfQ (seq n 0) (seq n 1) (seq n 2) * g (seq n))
      Filter.atTop (nhds (dfQ (z 0) (z 1) (z 2) * g z)) :=
    (hQcont.mul hg_smooth.1.continuous).continuousAt.tendsto.comp htend
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n => (heq n).symm)

/-! ### `C^*`-scaling Fourier modes and elimination of `u`-dependence on `{x = y = 0}` -/

private noncomputable def dfScale (lam : ℂ) (p : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![p 0, lam * p 1, lam⁻¹ * p 2, p 3, lam⁻¹ * p 4]

private theorem dfScale_mul (a b : ℂ) (p : Fin 5 → ℂ) :
    dfScale a (dfScale b p) = dfScale (a * b) p := by
  ext i
  fin_cases i <;> simp [dfScale] <;> ring

private theorem dfScale_dfAct {lam : ℂ} (hlam : lam ≠ 0) (t : ℂ) (p : Fin 5 → ℂ) :
    dfScale lam (dfAct t p) = dfAct (lam⁻¹ * t) (dfScale lam p) := by
  ext i
  fin_cases i <;> (simp [dfScale, dfAct]; try (field_simp [hlam]; try ring))

private noncomputable def dfI3 (p : Fin 5 → ℂ) : ℂ :=
  p 0 * p 3 - p 1 * p 2

private noncomputable def dfI4 (p : Fin 5 → ℂ) : ℂ :=
  p 0 ^ 2 * p 4 - p 0 * p 2 - p 0 ^ 2 * p 2 * p 3 ^ 2 +
    p 0 * p 1 * p 2 ^ 2 * p 3 - (1 / 3 : ℂ) * p 1 ^ 2 * p 2 ^ 3

private noncomputable def dfI5 (p : Fin 5 → ℂ) : ℂ :=
  p 1 * p 4 - p 3 - (1 / 3 : ℂ) * p 0 * p 3 ^ 3

private theorem dfQ_syzygy (p : Fin 5 → ℂ) :
    dfQ (p 0) (dfI3 p) (dfI5 p) = p 1 * dfI4 p := by
  unfold dfQ dfI3 dfI4 dfI5
  ring

private noncomputable def fourierMode (F : (Fin 5 → ℂ) → ℂ) (r : ℕ) (p : Fin 5 → ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ lam in C(0, 1), F (dfScale lam p) * lam ^ (r - 1)

private theorem fourierMode_smooth {F : (Fin 5 → ℂ) → ℂ} (hF : ContDiff ℂ ω F) (r : ℕ) :
    IsSmoothEntire (fourierMode F r) := by
  have hFd : Differentiable ℂ F := hF.differentiable (by simp)
  have hFc : Continuous (fderiv ℂ F) := hF.continuous_fderiv (by simp)
  let scL : ℝ → (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := fun θ =>
    ContinuousLinearMap.pi fun i =>
      match i with
      | 0 => ContinuousLinearMap.proj 0
      | 1 => (exp (θ * I)) • ContinuousLinearMap.proj 1
      | 2 => ((exp (θ * I))⁻¹) • ContinuousLinearMap.proj 2
      | 3 => ContinuousLinearMap.proj 3
      | 4 => ((exp (θ * I))⁻¹) • ContinuousLinearMap.proj 4
  have hscL_apply : ∀ θ p, scL θ p = dfScale (exp (θ * I)) p := by
    intro θ p; ext i; fin_cases i <;> rfl
  let cfac : ℝ → ℂ := fun θ =>
    (2 * Real.pi * I)⁻¹ * (exp (θ * I) * I * (exp (θ * I)) ^ (r - 1))
  let G : (Fin 5 → ℂ) → ℝ → ℂ := fun p θ => cfac θ * F (scL θ p)
  let G' : (Fin 5 → ℂ) → ℝ → ((Fin 5 → ℂ) →L[ℂ] ℂ) := fun p θ =>
    cfac θ • ((fderiv ℂ F (scL θ p)).comp (scL θ))
  have hsc_cont : Continuous (fun q : (Fin 5 → ℂ) × ℝ => scL q.2 q.1) := by
    simp only [hscL_apply]
    refine continuous_pi fun i => ?_
    have hexp_c : Continuous (fun q : (Fin 5 → ℂ) × ℝ => exp ((q.2 : ℂ) * I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hinv_c : Continuous (fun q : (Fin 5 → ℂ) × ℝ => (exp ((q.2 : ℂ) * I))⁻¹) :=
      hexp_c.inv₀ fun _ => exp_ne_zero _
    fin_cases i
    · change Continuous fun q : (Fin 5 → ℂ) × ℝ => q.1 0
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun q : (Fin 5 → ℂ) × ℝ => exp ((q.2 : ℂ) * I) * q.1 1
      exact hexp_c.mul ((continuous_apply 1).comp continuous_fst)
    · change Continuous fun q : (Fin 5 → ℂ) × ℝ => (exp ((q.2 : ℂ) * I))⁻¹ * q.1 2
      exact hinv_c.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun q : (Fin 5 → ℂ) × ℝ => q.1 3
      exact (continuous_apply 3).comp continuous_fst
    · change Continuous fun q : (Fin 5 → ℂ) × ℝ => (exp ((q.2 : ℂ) * I))⁻¹ * q.1 4
      exact hinv_c.mul ((continuous_apply 4).comp continuous_fst)
  have hscL_cont : Continuous scL := by
    let mkRow : Fin 5 → ((Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) := fun j =>
      ContinuousLinearMap.pi fun i => if i = j then ContinuousLinearMap.proj (R := ℂ) j else 0
    have hdecomp : scL = fun θ : ℝ =>
        mkRow 0 + exp ((θ : ℂ) * I) • mkRow 1 + (exp ((θ : ℂ) * I))⁻¹ • mkRow 2 +
          mkRow 3 + (exp ((θ : ℂ) * I))⁻¹ • mkRow 4 := by
      ext θ v i
      fin_cases i <;> simp [scL, mkRow]
    rw [hdecomp]
    have he : Continuous (fun θ : ℝ => exp ((θ : ℂ) * I)) := by fun_prop
    have hi : Continuous (fun θ : ℝ => (exp ((θ : ℂ) * I))⁻¹) := he.inv₀ fun _ => exp_ne_zero _
    exact (((continuous_const.add (he.smul continuous_const)).add
      (hi.smul continuous_const)).add continuous_const).add (hi.smul continuous_const)
  have hG_cont : Continuous (fun q : (Fin 5 → ℂ) × ℝ => G q.1 q.2) :=
    (by simp only [cfac]; fun_prop : Continuous fun q : (Fin 5 → ℂ) × ℝ => cfac q.2).mul
      (hFd.continuous.comp hsc_cont)
  have hG'_cont : Continuous (fun q : (Fin 5 → ℂ) × ℝ => G' q.1 q.2) := by
    have hcomp : Continuous (fun q : (Fin 5 → ℂ) × ℝ =>
        (fderiv ℂ F (scL q.2 q.1)).comp (scL q.2)) :=
      isBoundedBilinearMap_comp.continuous.comp
        ((hFc.comp hsc_cont).prodMk (hscL_cont.comp continuous_snd))
    exact (by simp only [cfac]; fun_prop : Continuous fun q : (Fin 5 → ℂ) × ℝ => cfac q.2).smul
      hcomp
  have hG_diff : ∀ p : Fin 5 → ℂ, ∀ θ : ℝ, HasFDerivAt (fun w => G w θ) (G' p θ) p := by
    intro p θ
    refine (((hFd (scL θ p)).hasFDerivAt.comp p
      (scL θ).hasFDerivAt).const_mul (cfac θ)).congr_fderiv ?_
    ext v; simp [G']
  have hfm_eq : ∀ p, fourierMode F r p = ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ := by
    intro p
    simp only [fourierMode, circleIntegral, circleMap, zero_add, deriv_circleMap,
      ← intervalIntegral.integral_const_mul, G, cfac, hscL_apply, Complex.ofReal_one, one_mul,
      smul_eq_mul]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  have hloc : ∀ p₀ : Fin 5 → ℂ,
      DifferentiableAt ℂ (fourierMode F r) p₀ ∧
        ContinuousAt (fderiv ℂ (fourierMode F r)) p₀ := by
    intro p₀
    obtain ⟨hfd, hcont⟩ := parametric_smooth_entire G G' zero_lt_one
      hG_cont.continuousOn hG'_cont.continuousOn (fun z _ θ _ => hG_diff z θ)
    have hfeq : fourierMode F r = fun p => ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ :=
      funext hfm_eq
    rw [hfeq]
    have hfd_eq : ∀ z ∈ Metric.ball p₀ 1,
        fderiv ℂ (fun p => ∫ θ in (0 : ℝ)..(2 * Real.pi), G p θ) z =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), G' z θ :=
      fun z hz => (hfd z hz).fderiv
    refine ⟨(hfd p₀ (Metric.mem_ball_self zero_lt_one)).differentiableAt, ?_⟩
    exact (hcont.continuousAt (Metric.ball_mem_nhds p₀ zero_lt_one)).congr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one)
        fun z hz => (hfd_eq z hz).symm)
  exact ⟨fun p => (hloc p).1, continuous_iff_continuousAt.mpr fun p => (hloc p).2⟩

private theorem fourierMode_inv {F : (Fin 5 → ℂ) → ℂ}
    (hinv : ∀ (t : ℂ) (p : Fin 5 → ℂ), F (dfAct t p) = F p)
    (r : ℕ) (t : ℂ) (p : Fin 5 → ℂ) :
    fourierMode F r (dfAct t p) = fourierMode F r p := by
  unfold fourierMode
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun lam hlam => ?_
  rw [Metric.mem_sphere, dist_zero_right] at hlam
  have hne : lam ≠ 0 := fun e => by rw [e, norm_zero] at hlam; norm_num at hlam
  rw [dfScale_dfAct hne, hinv]

private theorem fourierMode_scale {F : (Fin 5 → ℂ) → ℂ} (hF : ContDiff ℂ ω F)
    {r : ℕ} (hr : 1 ≤ r) {mu : ℂ} (hmu : mu ≠ 0) (p : Fin 5 → ℂ) :
    fourierMode F r (dfScale mu p) = mu⁻¹ ^ r * fourierMode F r p := by
  have hFd : Differentiable ℂ F := hF.differentiable (by simp)
  have hmupos : 0 < ‖mu‖ := norm_pos_iff.mpr hmu
  -- Write mu = |mu| * exp(alpha * I) with alpha = arg(mu).
  have hchg : (∮ lam in C(0, 1), F (dfScale (lam * mu) p) * lam ^ (r - 1)) =
      mu⁻¹ ^ r * ∮ ζ in C(0, ‖mu‖), F (dfScale ζ p) * ζ ^ (r - 1) := by
    let α : ℝ := Complex.arg mu
    have hmu_eq : (‖mu‖ : ℂ) * exp (α * I) = mu := Complex.norm_mul_exp_arg_mul_I mu
    have hper : Function.Periodic
        (fun θ : ℝ => (‖mu‖ : ℂ) * exp (θ * I) * I *
          (F (dfScale ((‖mu‖ : ℂ) * exp (θ * I)) p) *
            ((‖mu‖ : ℂ) * exp (θ * I)) ^ (r - 1))) (2 * Real.pi) := by
      intro θ
      have hexp : exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = exp (θ * I) := by
        rw [Complex.ofReal_add, add_mul, exp_add]; simp [exp_two_pi_mul_I]
      simp only [hexp]
    have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I) * I *
          (F (dfScale ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) p) *
            ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) ^ (r - 1))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖mu‖ : ℂ) * exp (θ * I) * I *
          (F (dfScale ((‖mu‖ : ℂ) * exp (θ * I)) p) *
            ((‖mu‖ : ℂ) * exp (θ * I)) ^ (r - 1)) := by
      rw [intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => (‖mu‖ : ℂ) * exp (θ * I) * I *
          (F (dfScale ((‖mu‖ : ℂ) * exp (θ * I)) p) *
            ((‖mu‖ : ℂ) * exp (θ * I)) ^ (r - 1))) α]
      have h1 := hper.intervalIntegral_add_eq α 0
      rw [zero_add, add_comm α (2 * Real.pi)] at h1
      rw [zero_add]
      exact h1
    simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, Complex.ofReal_one,
      one_mul, smul_eq_mul]
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hprod : exp (θ * I) * mu = (‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I) := by
      calc exp (θ * I) * mu
          = exp (θ * I) * ((‖mu‖ : ℂ) * exp (α * I)) := by rw [hmu_eq]
        _ = (‖mu‖ : ℂ) * (exp (θ * I) * exp (α * I)) := by ring
        _ = (‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I) := by
            rw [Complex.ofReal_add, add_mul, exp_add]
    rw [hprod]
    have hpow : mu⁻¹ ^ r * (((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) *
        ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) ^ (r - 1)) =
        exp (θ * I) * (exp (θ * I)) ^ (r - 1) := by
      rw [← pow_succ', ← pow_succ', Nat.sub_add_cancel hr, ← hprod, mul_pow,
        ← mul_assoc, inv_pow, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero r hmu), one_mul]
    calc exp (θ * I) * I * (F (dfScale ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) p) *
            exp (θ * I) ^ (r - 1))
        = (exp (θ * I) * exp (θ * I) ^ (r - 1)) * I *
            F (dfScale ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) p) := by ring
      _ = (mu⁻¹ ^ r * (((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) *
            ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) ^ (r - 1))) * I *
            F (dfScale ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) p) := by rw [hpow]
      _ = mu⁻¹ ^ r * ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I) * I *
            (F (dfScale ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) p) *
              ((‖mu‖ : ℂ) * exp (((θ + α : ℝ) : ℂ) * I)) ^ (r - 1))) := by ring
  let a : ℝ := min 1 ‖mu‖ / 2
  let b : ℝ := max 1 ‖mu‖ + 1
  have ha : 0 < a := half_pos (lt_min zero_lt_one hmupos)
  have h1ab : (1 : ℝ) ∈ Set.Ioo a b :=
    ⟨by simp only [a]; linarith [min_le_left (1 : ℝ) ‖mu‖],
     by simp only [b]; linarith [le_max_left (1 : ℝ) ‖mu‖]⟩
  have hmuab : ‖mu‖ ∈ Set.Ioo a b :=
    ⟨by simp only [a]; linarith [min_le_right (1 : ℝ) ‖mu‖],
     by simp only [b]; linarith [le_max_right (1 : ℝ) ‖mu‖]⟩
  have hann : (∮ ζ in C(0, ‖mu‖), F (dfScale ζ p) * ζ ^ (r - 1)) =
      ∮ ζ in C(0, 1), F (dfScale ζ p) * ζ ^ (r - 1) := by
    refine annulus_circleIntegral_eq ha hmuab h1ab ?_
    intro ζ hζ
    have hne : ζ ≠ 0 := fun e => by have h1 := hζ.1; rw [e, norm_zero] at h1; linarith
    have hsc_d : DifferentiableAt ℂ (fun w : ℂ => dfScale w p) ζ := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_id.mul_const _
      · exact (differentiableAt_id.inv hne).mul_const _
      · exact differentiableAt_const _
      · exact (differentiableAt_id.inv hne).mul_const _
    exact (((hFd _).comp ζ hsc_d).mul (differentiableAt_id.pow (r - 1))).differentiableWithinAt
  simp only [fourierMode, dfScale_mul]
  rw [hchg, hann]
  ring

private def dfP0 : Fin 5 → ℂ := ![0, 0, 0, 0, 0]
private def dfP1 : Fin 5 → ℂ := ![0, 0, 1, 0, 0]

private theorem fourierMode_p1_eq_zero {F : (Fin 5 → ℂ) → ℂ}
    (hF : ContDiff ℂ ω F) (hinv : ∀ (t : ℂ) (p : Fin 5 → ℂ), F (dfAct t p) = F p)
    {r : ℕ} (hr : 1 ≤ r) :
    fourierMode F r dfP1 = 0 := by
  have hfm_sm : IsSmoothEntire (fourierMode F r) := fourierMode_smooth hF r
  let h₀ : (Fin 3 → ℂ) → ℂ := fun z => fourierMode F r ![z 0, 1, -z 1, 0, z 2]
  have hh₀_sm : IsSmoothEntire h₀ := by
    let L : (Fin 3 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
      ContinuousLinearMap.pi fun i =>
        match i with
        | 0 => ContinuousLinearMap.proj 0
        | 1 => 0
        | 2 => -ContinuousLinearMap.proj 1
        | 3 => 0
        | 4 => ContinuousLinearMap.proj 2
    let c : Fin 5 → ℂ := ![0, 1, 0, 0, 0]
    have heq : h₀ = fun z => fourierMode F r (L z + c) := by
      funext z
      refine congrArg (fourierMode F r) (funext fun i => ?_)
      fin_cases i
      · exact (add_zero (z 0)).symm
      · exact (zero_add (1 : ℂ)).symm
      · exact (add_zero (-z 1)).symm
      · exact (add_zero (0 : ℂ)).symm
      · exact (add_zero (z 2)).symm
    rw [heq]
    have hfd : ∀ z, HasFDerivAt (fun w => fourierMode F r (L w + c))
        ((fderiv ℂ (fourierMode F r) (L z + c)).comp L) z := fun z =>
      HasFDerivAt.comp (g := fourierMode F r) z (hfm_sm.1 (L z + c)).hasFDerivAt
        (L.hasFDerivAt.add_const c)
    refine ⟨fun z => (hfd z).differentiableAt, ?_⟩
    have hfdeq : fderiv ℂ (fun w => fourierMode F r (L w + c)) =
        fun z => (fderiv ℂ (fourierMode F r) (L z + c)).comp L := funext fun z => (hfd z).fderiv
    rw [hfdeq]
    exact (((ContinuousLinearMap.compL ℂ (Fin 3 → ℂ) (Fin 5 → ℂ) ℂ).flip L).continuous).comp
      (hfm_sm.2.comp (L.continuous.add continuous_const))
  have hbase : ∀ p : Fin 5 → ℂ,
      p 1 ^ r * fourierMode F r p = h₀ ![p 0, dfI3 p, dfI5 p] := by
    have hne : ∀ p : Fin 5 → ℂ, p 1 ≠ 0 →
        p 1 ^ r * fourierMode F r p = h₀ ![p 0, dfI3 p, dfI5 p] := by
      intro p hp1
      have hact : dfAct (-(p 3) / p 1) p = dfScale (p 1) ![p 0, 1, -dfI3 p, 0, dfI5 p] := by
        ext i
        fin_cases i <;> simp [dfAct, dfScale, dfI3, dfI5] <;> field_simp [hp1] <;> ring
      have h1 := (fourierMode_inv hinv r (-(p 3) / p 1) p).symm
      rw [hact, fourierMode_scale hF hr hp1] at h1
      rw [h1, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero r hp1)]
      rfl
    intro p
    by_cases hp1 : p 1 ≠ 0
    · exact hne p hp1
    · rw [Classical.not_not] at hp1
      let seq : ℕ → (Fin 5 → ℂ) := fun n =>
        ![p 0, 1 / ((n : ℝ) + 1), p 2, p 3, p 4]
      have htend : Filter.Tendsto seq Filter.atTop (nhds p) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact tendsto_const_nhds
        · change Filter.Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) Filter.atTop (nhds (p 1))
          rw [hp1]
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
      have hL : Continuous (fun q : Fin 5 → ℂ => q 1 ^ r * fourierMode F r q) :=
        ((continuous_apply 1).pow r).mul hfm_sm.1.continuous
      have hR : Continuous (fun q : Fin 5 → ℂ => h₀ ![q 0, dfI3 q, dfI5 q]) := by
        refine hh₀_sm.1.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_apply 0
        · change Continuous dfI3; unfold dfI3; fun_prop
        · change Continuous dfI5; unfold dfI5; fun_prop
      exact tendsto_nhds_unique (hL.continuousAt.tendsto.comp htend)
        ((hR.continuousAt.tendsto.comp htend).congr fun n =>
          (hne (seq n) (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))).symm)
  have hind : ∀ k : ℕ, k ≤ r → ∃ gk : (Fin 3 → ℂ) → ℂ, IsSmoothEntire gk ∧
      ∀ p : Fin 5 → ℂ,
        p 1 ^ (r - k) * fourierMode F r p = dfI4 p ^ k * gk ![p 0, dfI3 p, dfI5 p] := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨h₀, hh₀_sm, fun p => by simpa using hbase p⟩
    | succ k ih =>
      intro hkr
      obtain ⟨gk, hgk_sm, hgk_eq⟩ := ih (Nat.le_of_succ_le hkr)
      have hrk : r - k ≠ 0 := Nat.sub_ne_zero_of_lt hkr
      have hgk_van : ∀ x v : ℂ, gk ![x, x * v, -v - (1 / 3 : ℂ) * x * v ^ 3] = 0 := by
        have hne : ∀ x v : ℂ, x ≠ 0 → gk ![x, x * v, -v - (1 / 3 : ℂ) * x * v ^ 3] = 0 := by
          intro x v hx
          have hsp := hgk_eq ![x, 0, 0, v, 1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow hrk, zero_mul] at hsp
          have hi4 : dfI4 ![x, 0, 0, v, 1] = x ^ 2 := by simp [dfI4]
          have hi3 : dfI3 ![x, 0, 0, v, 1] = x * v := by simp [dfI3]
          have hi5 : dfI5 ![x, 0, 0, v, 1] = -v - (1 / 3 : ℂ) * x * v ^ 3 := by
            simp [dfI5]
          rw [hi4, hi3, hi5] at hsp
          exact (mul_eq_zero.mp hsp.symm).resolve_left (pow_ne_zero k (pow_ne_zero 2 hx))
        intro x v
        by_cases hx : x ≠ 0
        · exact hne x v hx
        · rw [Classical.not_not] at hx
          rw [hx]
          let xseq : ℕ → ℂ := fun n => 1 / ((n : ℝ) + 1)
          have hxt : Filter.Tendsto xseq Filter.atTop (nhds 0) := by
            have hreal :
                Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [xseq, Function.comp_def] using
              Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
          have hcont : Continuous (fun w : ℂ => gk ![w, w * v, -v - (1 / 3 : ℂ) * w * v ^ 3]) := by
            refine hgk_sm.1.continuous.comp (continuous_pi fun i => ?_)
            fin_cases i
            · exact continuous_id
            · exact continuous_id.mul continuous_const
            · change Continuous fun w : ℂ => -v - (1 / 3 : ℂ) * w * v ^ 3; fun_prop
          have ht := hcont.continuousAt.tendsto.comp hxt
          have h0 : Filter.Tendsto
              (fun n => gk ![xseq n, xseq n * v, -v - (1 / 3 : ℂ) * xseq n * v ^ 3])
              Filter.atTop (nhds 0) := by
            refine tendsto_const_nhds.congr fun n => ?_
            exact (hne (xseq n) v (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))).symm
          simpa using tendsto_nhds_unique ht h0
      obtain ⟨gnext, hgnext_sm, hgnext_eq⟩ := cubic_div_entire gk hgk_sm hgk_van
      refine ⟨gnext, hgnext_sm, ?_⟩
      have hcancel : ∀ p : Fin 5 → ℂ, p 1 ≠ 0 →
          p 1 ^ (r - (k + 1)) * fourierMode F r p =
            dfI4 p ^ (k + 1) * gnext ![p 0, dfI3 p, dfI5 p] := by
        intro p hp1
        have hsp := hgk_eq p
        rw [hgnext_eq ![p 0, dfI3 p, dfI5 p]] at hsp
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v3_2, dfQ_syzygy p] at hsp
        have hsub : r - k = (r - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ'] at hsp
        refine mul_left_cancel₀ hp1 ?_
        calc p 1 * (p 1 ^ (r - (k + 1)) * fourierMode F r p)
            = dfI4 p ^ k * (p 1 * dfI4 p * gnext ![p 0, dfI3 p, dfI5 p]) := by
                rw [← mul_assoc, hsp]
          _ = p 1 * (dfI4 p ^ (k + 1) * gnext ![p 0, dfI3 p, dfI5 p]) := by
                rw [pow_succ]; ring
      intro p
      by_cases hp1 : p 1 ≠ 0
      · exact hcancel p hp1
      · rw [Classical.not_not] at hp1
        let seq : ℕ → (Fin 5 → ℂ) := fun n => ![p 0, 1 / ((n : ℝ) + 1), p 2, p 3, p 4]
        have htend : Filter.Tendsto seq Filter.atTop (nhds p) := by
          rw [tendsto_pi_nhds]
          intro i
          fin_cases i
          · exact tendsto_const_nhds
          · change Filter.Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) Filter.atTop (nhds (p 1))
            rw [hp1]
            simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
              tendsto_one_div_add_atTop_nhds_zero_nat
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
          · exact tendsto_const_nhds
        have hL : Continuous (fun q : Fin 5 → ℂ => q 1 ^ (r - (k + 1)) * fourierMode F r q) :=
          ((continuous_apply 1).pow _).mul hfm_sm.1.continuous
        have hR : Continuous (fun q : Fin 5 → ℂ =>
            dfI4 q ^ (k + 1) * gnext ![q 0, dfI3 q, dfI5 q]) := by
          have hi4c : Continuous dfI4 := by unfold dfI4; fun_prop
          refine (hi4c.pow _).mul (hgnext_sm.1.continuous.comp (continuous_pi fun i => ?_))
          fin_cases i
          · exact continuous_apply 0
          · change Continuous dfI3; unfold dfI3; fun_prop
          · change Continuous dfI5; unfold dfI5; fun_prop
        exact tendsto_nhds_unique (hL.continuousAt.tendsto.comp htend)
          ((hR.continuousAt.tendsto.comp htend).congr fun n =>
            (hcancel (seq n) (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))).symm)
  obtain ⟨gr, _, hgr_eq⟩ := hind r le_rfl
  have hsp := hgr_eq dfP1
  have hi4_0 : dfI4 dfP1 = 0 := by simp [dfI4, dfP1]
  have hr0 : r ≠ 0 := by omega
  simpa [Nat.sub_self, hi4_0, zero_pow hr0] using hsp

private theorem analytic_inv_eq_on_p0_p1 {F : (Fin 5 → ℂ) → ℂ}
    (hF : ContDiff ℂ ω F) (hinv : ∀ (t : ℂ) (p : Fin 5 → ℂ), F (dfAct t p) = F p) :
    F dfP0 = F dfP1 := by
  let ψ : ℂ → ℂ := fun z => F ![0, 0, z, 0, 0]
  have hψ : Differentiable ℂ ψ := by
    intro z
    have hm : DifferentiableAt ℂ (fun w : ℂ => (![0, 0, w, 0, 0] : Fin 5 → ℂ)) z := by
      rw [differentiableAt_pi]; intro i; fin_cases i <;> simp
    exact ((hF.differentiable (by simp)) _).comp z hm
  have hc1 : (2 * Real.pi * I) * ψ 1 = ∮ ζ in C(0, 2), (ζ - 1)⁻¹ * ψ ζ := by
    simpa [smul_eq_mul] using
      (hψ.differentiableOn.circleIntegral_sub_inv_smul
        (c := 0) (R := 2) (w := 1) (by norm_num)).symm
  have hc0 : (2 * Real.pi * I) * ψ 0 = ∮ ζ in C(0, 2), ζ⁻¹ * ψ ζ := by
    simpa [smul_eq_mul] using
      (hψ.differentiableOn.circleIntegral_sub_inv_smul
        (c := 0) (R := 2) (w := 0) (by norm_num)).symm
  have hcoeff_zero : ∀ r : ℕ, 1 ≤ r →
      (∮ ζ in C(0, 2), (ζ⁻¹) ^ (r + 1) * ψ ζ) = 0 := by
    intro r hr
    have hinv_circle : (∮ ζ in C(0, 2), (ζ⁻¹) ^ (r + 1) * ψ ζ) =
        ∮ lam in C(0, (1 / 2 : ℝ)), F (dfScale lam dfP1) * lam ^ (r - 1) := by
      simp only [circleIntegral, circleMap, zero_add, deriv_circleMap, smul_eq_mul]
      have hper : Function.Periodic
          (fun θ : ℝ => ((1 / 2 : ℝ) : ℂ) * exp (θ * I) * I *
            (F (dfScale (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) dfP1) *
              (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) ^ (r - 1))) (2 * Real.pi) := by
        intro θ
        have hexp : exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = exp (θ * I) := by
          rw [Complex.ofReal_add, add_mul, exp_add]; simp [exp_two_pi_mul_I]
        simp only [hexp]
      have hsh : (∫ θ in (-(2 * Real.pi))..(0 : ℝ),
          ((1 / 2 : ℝ) : ℂ) * exp (θ * I) * I *
            (F (dfScale (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) dfP1) *
              (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) ^ (r - 1))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 2 : ℝ) : ℂ) * exp (θ * I) * I *
            (F (dfScale (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) dfP1) *
              (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) ^ (r - 1)) := by
        simpa [neg_add_cancel, zero_add] using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      rw [← hsh]
      have hneg' := intervalIntegral.integral_comp_neg
        (fun θ : ℝ => ((1 / 2 : ℝ) : ℂ) * exp (θ * I) * I *
          (F (dfScale (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) dfP1) *
            (((1 / 2 : ℝ) : ℂ) * exp (θ * I)) ^ (r - 1))) (a := 0) (b := 2 * Real.pi)
      simp only [neg_zero] at hneg'
      rw [← hneg']
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hlam_inv : (((2 : ℝ) : ℂ) * exp (θ * I))⁻¹ =
          ((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
        rw [mul_inv, Complex.ofReal_neg, neg_mul, ← exp_neg]
        norm_num
      have hsc_eq : dfScale (((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I)) dfP1 =
          ![0, 0, ((2 : ℝ) : ℂ) * exp (θ * I), 0, 0] := by
        rw [← hlam_inv]
        ext i; fin_cases i <;> simp [dfScale, dfP1]
      rw [hsc_eq, hlam_inv]
      have hne : ((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) ≠ 0 :=
        mul_ne_zero (by norm_num) (exp_ne_zero _)
      have hpow : (((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I)) ^ (r + 1) *
          (((2 : ℝ) : ℂ) * exp (θ * I)) =
          ((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) *
            (((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I)) ^ (r - 1) := by
        have h1 : (((1 / 2 : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I)) *
            (((2 : ℝ) : ℂ) * exp (θ * I)) = 1 := by
          rw [← hlam_inv, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (exp_ne_zero _))]
        have h2 : r + 1 = (r - 1) + 1 + 1 := by omega
        rw [h2, pow_succ, mul_assoc, h1, mul_one, pow_succ']
      simp only [ψ]
      linear_combination I * F ![0, 0, ((2 : ℝ) : ℂ) * exp (θ * I), 0, 0] * hpow
    have hann : (∮ lam in C(0, (1 / 2 : ℝ)), F (dfScale lam dfP1) * lam ^ (r - 1)) =
        ∮ lam in C(0, 1), F (dfScale lam dfP1) * lam ^ (r - 1) := by
      refine annulus_circleIntegral_eq (a := 1 / 4) (b := 2) (by norm_num)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
      intro lam hlam
      have hne : lam ≠ 0 := fun e => by have h1 := hlam.1; rw [e, norm_zero] at h1; linarith
      have hm : DifferentiableAt ℂ (fun w : ℂ => dfScale w dfP1) lam := by
        rw [differentiableAt_pi]
        intro i; fin_cases i
        · exact differentiableAt_const _
        · exact (differentiableAt_id.mul_const _).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)
        · exact ((differentiableAt_id.inv hne).mul_const _).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)
        · exact differentiableAt_const _
        · exact ((differentiableAt_id.inv hne).mul_const _).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ => rfl)
      exact ((((hF.differentiable (by simp)) _).comp lam hm).mul
        (differentiableAt_id.pow (r - 1))).differentiableWithinAt
    have hzero := fourierMode_p1_eq_zero hF hinv hr
    unfold fourierMode at hzero
    have hpi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hint0 : (∮ lam in C(0, 1), F (dfScale lam dfP1) * lam ^ (r - 1)) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hpi_ne)
    rw [hinv_circle, hann, hint0]
  have hgeom : ∀ (N : ℕ) (ζ : ℂ), ζ ≠ 0 → ζ - 1 ≠ 0 →
      (ζ - 1)⁻¹ - ζ⁻¹ = (∑ m ∈ Finset.range N, (ζ⁻¹) ^ (m + 2)) +
        (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ := by
    intro N ζ hζ hζ1
    induction N with
    | zero =>
      simp
      field_simp
      ring
    | succ N ih =>
      rw [ih, Finset.sum_range_succ]
      have hstep : (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ =
          (ζ⁻¹) ^ (N + 2) + (ζ⁻¹) ^ (N + 2) * (ζ - 1)⁻¹ := by
        rw [pow_succ (ζ⁻¹) (N + 1)]
        field_simp
        ring
      linear_combination hstep
  have hrem_eq : ∀ N : ℕ,
      (2 * Real.pi * I) * (ψ 1 - ψ 0) =
        ∮ ζ in C(0, 2), (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ * ψ ζ := by
    intro N
    have hne0_sp : ∀ w ∈ Metric.sphere (0 : ℂ) 2, w ≠ 0 := by
      intro w hw e; rw [e] at hw; simp at hw
    have hne1_sp : ∀ w ∈ Metric.sphere (0 : ℂ) 2, w - 1 ≠ 0 := by
      intro w hw e
      have hw1 : w = 1 := sub_eq_zero.mp e
      rw [hw1] at hw; norm_num [Metric.mem_sphere] at hw
    have hinv0_co : ContinuousOn (fun ζ : ℂ => ζ⁻¹) (Metric.sphere 0 2) :=
      continuousOn_id.inv₀ hne0_sp
    have hinv1_co : ContinuousOn (fun ζ : ℂ => (ζ - 1)⁻¹) (Metric.sphere 0 2) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne1_sp
    have hψ_co : ContinuousOn ψ (Metric.sphere 0 2) := hψ.continuous.continuousOn
    have hci1 : CircleIntegrable (fun ζ => (ζ - 1)⁻¹ * ψ ζ) 0 2 :=
      (hinv1_co.mul hψ_co).circleIntegrable (by norm_num)
    have hci0 : CircleIntegrable (fun ζ => ζ⁻¹ * ψ ζ) 0 2 :=
      (hinv0_co.mul hψ_co).circleIntegrable (by norm_num)
    have hterm_ci : ∀ m : ℕ, CircleIntegrable (fun ζ => (ζ⁻¹) ^ (m + 2) * ψ ζ) 0 2 := fun m =>
      ((hinv0_co.pow (m + 2)).mul hψ_co).circleIntegrable (by norm_num)
    have hrem_ci : CircleIntegrable (fun ζ => (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ * ψ ζ) 0 2 :=
      (((hinv0_co.pow (N + 1)).mul hinv1_co).mul hψ_co).circleIntegrable (by norm_num)
    have hsum_zero : ∀ k : ℕ,
        (∮ ζ in C(0, 2), (∑ m ∈ Finset.range k, (ζ⁻¹) ^ (m + 2) * ψ ζ)) = 0 := by
      intro k
      induction k with
      | zero => simp [circleIntegral]
      | succ k ih =>
        have hsum_ci : CircleIntegrable
            (fun ζ => ∑ m ∈ Finset.range k, (ζ⁻¹) ^ (m + 2) * ψ ζ) 0 2 := by
          refine ContinuousOn.circleIntegrable (by norm_num) ?_
          refine continuousOn_finsetSum _ fun m _ => ?_
          exact (hinv0_co.pow (m + 2)).mul hψ_co
        have hcongr : (∮ ζ in C(0, 2), (∑ m ∈ Finset.range (k + 1), (ζ⁻¹) ^ (m + 2) * ψ ζ)) =
            ∮ ζ in C(0, 2), ((∑ m ∈ Finset.range k, (ζ⁻¹) ^ (m + 2) * ψ ζ) +
              (ζ⁻¹) ^ (k + 2) * ψ ζ) :=
          circleIntegral.integral_congr (by norm_num) fun ζ _ => Finset.sum_range_succ _ k
        rw [hcongr, circleIntegral.integral_add hsum_ci (hterm_ci k), ih,
          hcoeff_zero (k + 1) (Nat.succ_pos k), add_zero]
    have hsum_ciN : CircleIntegrable
        (fun ζ => ∑ m ∈ Finset.range N, (ζ⁻¹) ^ (m + 2) * ψ ζ) 0 2 :=
      (continuousOn_finsetSum _ fun m _ =>
        (hinv0_co.pow (m + 2)).mul hψ_co).circleIntegrable (by norm_num)
    rw [mul_sub, hc1, hc0, ← circleIntegral.integral_sub hci1 hci0]
    have hsplit : (∮ ζ in C(0, 2), ((ζ - 1)⁻¹ * ψ ζ - ζ⁻¹ * ψ ζ)) =
        ∮ ζ in C(0, 2), ((∑ m ∈ Finset.range N, (ζ⁻¹) ^ (m + 2) * ψ ζ) +
          (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ * ψ ζ) := by
      refine circleIntegral.integral_congr (by norm_num) fun ζ hζ => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hζ
      have hz0 : ζ ≠ 0 := fun e => by rw [e] at hζ; norm_num at hζ
      have hz1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr fun e => by rw [e] at hζ; norm_num at hζ
      calc (ζ - 1)⁻¹ * ψ ζ - ζ⁻¹ * ψ ζ
          = ((ζ - 1)⁻¹ - ζ⁻¹) * ψ ζ := by ring
        _ = ((∑ m ∈ Finset.range N, (ζ⁻¹) ^ (m + 2)) + (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹) * ψ ζ := by
            rw [hgeom N ζ hz0 hz1]
        _ = (∑ m ∈ Finset.range N, (ζ⁻¹) ^ (m + 2) * ψ ζ) +
            (ζ⁻¹) ^ (N + 1) * (ζ - 1)⁻¹ * ψ ζ := by
            rw [add_mul, Finset.sum_mul]
    rw [hsplit, circleIntegral.integral_add hsum_ciN hrem_ci, hsum_zero N, zero_add]
  obtain ⟨ζm, _, hψmax⟩ := (isCompact_sphere (0 : ℂ) 2).exists_isMaxOn
    ⟨2, by simp⟩ hψ.continuous.norm.continuousOn
  let B : ℝ := ‖ψ ζm‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbound : ∀ N : ℕ,
      ‖(2 * Real.pi * I) * (ψ 1 - ψ 0)‖ ≤ 4 * Real.pi * (B * (1 / 2 : ℝ) ^ (N + 1)) := by
    intro N
    rw [hrem_eq N]
    refine (circleIntegral.norm_integral_le_of_norm_le_const
      (C := B * ((2 : ℝ)⁻¹) ^ (N + 1)) (by norm_num) ?_).trans (le_of_eq (by ring))
    intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    have hζ1 : 1 ≤ ‖ζ - 1‖ := by
      have := norm_sub_norm_le ζ 1
      rw [hζ, norm_one] at this
      linarith
    have hζm : ζ ∈ Metric.sphere (0 : ℂ) 2 := by simpa [Metric.mem_sphere] using hζ
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hζ]
    calc ((2 : ℝ)⁻¹) ^ (N + 1) * ‖(ζ - 1)⁻¹‖ * ‖ψ ζ‖
        ≤ ((2 : ℝ)⁻¹) ^ (N + 1) * 1 * B := by
          gcongr
          · rw [norm_inv]; exact inv_le_one_of_one_le₀ hζ1
          · exact hψmax hζm
      _ = B * ((2 : ℝ)⁻¹) ^ (N + 1) := by ring
  have htend0 : Filter.Tendsto
      (fun N : ℕ => 4 * Real.pi * (B * (1 / 2 : ℝ) ^ (N + 1))) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    simpa using (hp.const_mul B).const_mul (4 * Real.pi)
  have hnorm0 : ‖(2 * Real.pi * I) * (ψ 1 - ψ 0)‖ = 0 :=
    le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hbound)) (norm_nonneg _)
  have hpi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsub0 : ψ 1 - ψ 0 = 0 := (mul_eq_zero.mp (norm_eq_zero.mp hnorm0)).resolve_left hpi_ne
  exact (sub_eq_zero.mp hsub0).symm

private theorem mvPoly_contDiff {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ω (fun z : Fin n → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ ω fun _ : Fin n → ℂ => c)
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp => simpa [map_mul] using hp.mul (contDiff_apply ℂ ℂ i)

private theorem dfOrbits_distinct :
    @MulAction.orbit dfGroup (Fin 5 → ℂ) dfMulAction.toSMul dfP0 ≠
      @MulAction.orbit dfGroup (Fin 5 → ℂ) dfMulAction.toSMul dfP1 := by
  intro heq
  have hmem : dfP1 ∈ @MulAction.orbit dfGroup (Fin 5 → ℂ) dfMulAction.toSMul dfP0 := by
    rw [heq]; exact @MulAction.mem_orbit_self dfGroup (Fin 5 → ℂ) _ dfMulAction dfP1
  rcases hmem with ⟨g, hg⟩
  have h2 : (dfAct (dfParam g) dfP0) 2 = dfP1 2 := congr_fun hg 2
  simp [dfAct, dfP0, dfP1, v5_2] at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251563.main) := by
  intro hmain
  have hdisj := @hmain 2 5 4 dfGroup dfMulAction dfChartedSpace
    dfGroup_isUnipotent dfAction_isPolynomial df_isAnalyticalGeometricQuotient
  have hnot_an : ¬ @AnalyticInvariantsSeparateOrbits 2 dfGroup 5 dfMulAction := by
    intro han
    rcases han dfP0 dfP1 dfOrbits_distinct with ⟨F, hF, hFinv, hFne⟩
    have hinv : ∀ (t : ℂ) (p : Fin 5 → ℂ), F (dfAct t p) = F p := by
      intro t p
      let g : dfGroup := ⟨gaGL t, ⟨t, rfl⟩⟩
      have ht : dfParam g = t := by simp [dfParam, g, gaGL, gaMat]
      have hg : F (dfAct (dfParam g) p) = F p := hFinv g p
      rwa [ht] at hg
    exact hFne (analytic_inv_eq_on_p0_p1 hF hinv)
  rcases hdisj with hpoly | han
  · refine hnot_an ?_
    intro x y hxy
    rcases hpoly x y hxy with ⟨P, hPinv, hPne⟩
    exact ⟨fun z => MvPolynomial.eval z P, mvPoly_contDiff P, hPinv, hPne⟩
  · exact hnot_an han
