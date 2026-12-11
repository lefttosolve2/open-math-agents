import OMAStatements.S_mo_272031
import Mathlib

-- Problem: mo-272031
-- Upstream: https://mathoverflow.net/questions/272031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set MeasureTheory
open scoped ContDiff Manifold Topology


namespace OMA.Aux_mo_272031

open OMA.S_mo_272031
open Topology Filter
open scoped Pointwise

theorem graph_proper : IsProperMap translationGraph := by
  let r : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun p => (p.1.1 - p.2.1, p.2)
  have hc : Continuous translationGraph := by unfold translationGraph; fun_prop
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hl : Function.LeftInverse r translationGraph := by
    rintro ⟨a, x, y⟩
    simp [r, translationGraph]
  exact (hl.isClosedEmbedding hr hc).isProperMap

theorem translation_obstruction :
    ¬ ∃ f : ℝ × ℝ → ℝ, TranslationCutOff f ∧ GaussianFades f := by
  rintro ⟨f, ⟨hf, _, _, hs, hi⟩, hfade⟩
  let ε : ℝ := (4 * Real.exp 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K, hK, hfK⟩ := hfade ε hε
  obtain ⟨c, hc⟩ := (hK.image continuous_snd).bddAbove
  let y := c + 1
  let u := fun x : ℝ => f (x, y)
  have hu : ContDiff ℝ ∞ u := hf.comp (by fun_prop)
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hcont : Continuous u := hu.continuous
  have huc : HasCompactSupport u := by
    apply IsCompact.of_isClosed_subset ((hs {y} isCompact_singleton).image continuous_fst)
      isClosed_closure
    apply closure_minimal _ (((hs {y} isCompact_singleton).image continuous_fst).isClosed)
    intro x hx
    exact ⟨(x, y), ⟨subset_closure hx, by simp⟩, rfl⟩
  obtain ⟨a, ha⟩ := huc.bddBelow
  obtain ⟨b, hb⟩ := huc.bddAbove
  let A := ε * Real.exp 1
  have hA : 0 < A := mul_pos hε (Real.exp_pos _)
  have hder (x : ℝ) : |deriv u x| ≤ A * Real.exp (-|x|) := by
    have hk : (x,y) ∉ K := fun h => (show ¬ y ≤ c by dsimp [y]; norm_num)
      (hc ⟨(x,y), h, rfl⟩)
    have h := (hfK x y hk).le
    have hsq : |Real.exp (x ^ 2) * deriv u x| ≤ GaussianDifferentialNorm f x y := by
      unfold GaussianDifferentialNorm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hsq
    have ht : |deriv u x| ≤ ε * Real.exp (-(x ^ 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      rw [mul_comm]
      exact hsq.trans h
    have hx : |x| ≤ x ^ 2 + 1 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|x| - 1 / 2)]
    calc
      _ ≤ ε * Real.exp (-(x ^ 2)) := ht
      _ ≤ ε * Real.exp (1 - |x|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hε.le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  have hright : MonotoneOn (fun x => u x - A * Real.exp (-x)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Ici] at hx
    have he : HasDerivAt (fun t : ℝ => A * Real.exp (-t)) (A * (-Real.exp (-x))) x := by
      simpa using (((hasDerivAt_id x).neg.exp).const_mul A)
    change 0 ≤ deriv (u - fun t => A * Real.exp (-t)) x
    rw [((hd x).hasDerivAt.sub he).deriv]
    specialize hder x
    rw [abs_of_pos (show 0 < x from hx)] at hder
    linarith [neg_abs_le (deriv u x)]
  have hleft : AntitoneOn (fun x => u x - A * Real.exp x) (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Iic] at hx
    change deriv (u - fun t => A * Real.exp t) x ≤ 0
    rw [((hd x).hasDerivAt.sub ((Real.hasDerivAt_exp x).const_mul A)).deriv]
    specialize hder x
    rw [abs_of_neg (show x < 0 from hx), neg_neg] at hder
    linarith [le_abs_self (deriv u x)]
  have hbound (x : ℝ) : u x ≤ A * Real.exp (-|x|) := by
    rcases le_total 0 x with hx | hx
    · let z := max x b + 1
      have hxz : x ≤ z := by dsimp [z]; linarith [le_max_left x b]
      have hzb : b < z := by dsimp [z]; linarith [le_max_right x b]
      have hz : u z = 0 := by
        by_contra hnz
        exact (not_le_of_gt hzb) (hb (subset_closure hnz))
      have hh := hright hx (hx.trans hxz) hxz
      simp only [hz] at hh
      rw [abs_of_nonneg hx]
      linarith [mul_nonneg hA.le (Real.exp_pos (-z)).le]
    · let z := min x a - 1
      have hzx : z ≤ x := by dsimp [z]; linarith [min_le_left x a]
      have hza : z < a := by dsimp [z]; linarith [min_le_right x a]
      have hz : u z = 0 := by
        by_contra hnz
        exact (not_le_of_gt hza) (ha (subset_closure hnz))
      have hh := hleft (hzx.trans hx) hx hzx
      simp only [hz] at hh
      rw [abs_of_nonpos hx, neg_neg]
      linarith [mul_nonneg hA.le (Real.exp_pos z).le]
  have hint : Integrable u := hu.continuous.integrable_of_hasCompactSupport huc
  have h₁ : ∫ x in Iic (0 : ℝ), u x ≤ A := by
    calc
      _ ≤ ∫ x in Iic (0 : ℝ), A * Real.exp x := by
        apply setIntegral_mono_on hint.integrableOn ((integrableOn_exp_Iic 0).const_mul A)
          measurableSet_Iic
        intro x hx
        simpa [abs_of_nonpos (show x ≤ 0 from hx)] using hbound x
      _ = A := by rw [integral_const_mul, integral_exp_Iic_zero, mul_one]
  have h₂ : ∫ x in Ioi (0 : ℝ), u x ≤ A := by
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), A * Real.exp (-x) := by
        apply setIntegral_mono_on hint.integrableOn ((integrableOn_exp_neg_Ioi 0).const_mul A)
          measurableSet_Ioi
        intro x hx
        simpa [abs_of_pos (show 0 < x from hx)] using hbound x
      _ = A := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hsum := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [compl_Ioi, show (∫ x, u x) = 1 from hi y] at hsum
  have hval : A = 1 / 4 := by
    dsimp [A, ε]
    field_simp [Real.exp_ne_zero]
  linarith

section General

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ProperSMul G M]
  (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ]

noncomputable def orbitIntegral (f : M → ℝ) (x : M) : ℝ :=
  ∫ g : G, f (g⁻¹ • x) ∂μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M] [T2Space M] [ProperSMul G M] in
theorem projection_smul (g : G) (x : M) :
    orbitProjection (G := G) (g • x) = orbitProjection (G := G) x :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

omit [LocallyCompactSpace G] [T2Space G] [T2Space M] [Measure.InnerRegular μ] in
theorem orbit_integrable {f : M → ℝ} {C : Set M} (hC : IsCompact C)
    (hf : Continuous f) (hs : Function.support f ⊆ C) (x : M) :
    Integrable (fun g : G => f (g⁻¹ • x)) μ := by
  apply Continuous.integrable_of_hasCompactSupport (hf.comp (by fun_prop))
  apply HasCompactSupport.of_support_subset_isCompact
    (ProperSMul.isCompact_setOfPred_inter_nonempty hC (isCompact_singleton (x := x)))
  intro g hg
  refine ⟨x, ?_, by simp⟩
  exact ⟨g⁻¹ • x, hs hg, by simp⟩

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [T2Space M]
  [Measure.InnerRegular μ] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem compact_case [CompactSpace G] : SmoothApproximation (M := M) I μ := by
  intro _
  let a := (μ univ).toReal⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hproper : IsProperMap (orbitProjection (G := G) (M := M)) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨continuous_quotient_mk', MulAction.isClosedMap_quotient, ?_⟩
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
      have he : orbitProjection (G := G) ⁻¹' {orbitProjection (G := G) x} =
          range (fun g : G => g • x) := by
        ext y
        change (orbitProjection (G := G) y = orbitProjection (G := G) x) ↔ _
        rw [Quotient.eq', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        rfl
      change IsCompact (orbitProjection (G := G) ⁻¹' {orbitProjection (G := G) x})
      rw [he]
      exact isCompact_range (by fun_prop)
  refine ⟨fun _ => a, contMDiff_const, ⟨fun _ => ha, ⟨a, fun _ => le_rfl⟩, ?_, ?_⟩, ?_⟩
  · intro K hK
    exact (hproper.isCompact_preimage hK).of_isClosed_subset
      (isClosed_closure.inter (hK.isClosed.preimage hproper.continuous)) inter_subset_right
  · intro x
    rw [integral_const, smul_eq_mul]
    change (μ univ).toReal * (μ univ).toReal⁻¹ = 1
    exact mul_inv_cancel₀ (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ univ)).ne'
  · intro ε hε
    exact ⟨fun _ => a, contMDiff_const, Or.inl ⟨a, fun _ => rfl⟩, fun _ => by simpa⟩

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [T2Space M] in
theorem exists_disjoint_translate [NoncompactSpace G] {C D : Set M}
    (hC : IsCompact C) (hD : IsCompact D) :
    ∃ g : G, Disjoint (g • C) D ∧ 1 ≤ (Measure.modularCharacter g : ℝ) := by
  -- Avoid the forbidden translates in both directions so the modular weight can be chosen.
  let T : Set G := {g | (g • C ∩ D).Nonempty}
  have hT : IsCompact T := ProperSMul.isCompact_setOfPred_inter_nonempty hC hD
  have hTc : IsCompact (T ∪ (fun g : G => g⁻¹) '' T) := hT.union (hT.image continuous_inv)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ T ∪ (fun g : G => g⁻¹) '' T := by
    by_contra! h
    exact hTc.ne_univ (eq_univ_of_forall h)
  have h₁ : Disjoint (g • C) D := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hg (Or.inl h)
  have h₂ : Disjoint (g⁻¹ • C) D := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun h => hg (Or.inr ⟨g⁻¹, h, inv_inv g⟩)
  by_cases hh : 1 ≤ (Measure.modularCharacter g : ℝ)
  · exact ⟨g, h₁, hh⟩
  · refine ⟨g⁻¹, h₂, ?_⟩
    have hm : (Measure.modularCharacter g : ℝ) *
        (Measure.modularCharacter g⁻¹ : ℝ) = 1 := by
      exact_mod_cast ((map_mul Measure.modularCharacter g g⁻¹).symm.trans (by simp))
    by_contra! h
    have hnon : 0 ≤ (Measure.modularCharacter g⁻¹ : ℝ) := NNReal.coe_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hh) hnon]

omit [T2Space G] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem spread [NoncompactSpace G] (hact : ∀ g : G,
    ContMDiff I I ∞ (fun x : M => g • x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {C : Set M} (hC : IsCompact C)
    (hCu : Function.support u ⊆ C) {B : ℝ} (hB : 0 ≤ B)
    (hun : ∀ x, 0 ≤ u x) (hub : ∀ x, u x ≤ B)
    (n : ℕ) :
    ∃ (D : Set M) (v : M → ℝ), IsCompact D ∧
      orbitProjection (G := G) '' D ⊆ orbitProjection (G := G) '' C ∧
      Function.support v ⊆ D ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ B) ∧
      ∀ x, orbitIntegral μ v x = (n : ℝ) * orbitIntegral μ u x := by
  induction n with
  | zero =>
    exact ⟨∅, fun _ => 0, isCompact_empty, by simp, by simp, contMDiff_const,
      fun _ => le_rfl, fun _ => hB, fun _ => by simp [orbitIntegral]⟩
  | succ n ih =>
    obtain ⟨D, v, hD, hpD, hvD, hv, hvn, hvb, hvi⟩ := ih
    obtain ⟨g, hg, hg₁⟩ := exists_disjoint_translate (G := G) hC hD
    let k : ℝ := Measure.modularCharacter g
    have hk : 1 ≤ k := hg₁
    have hk₀ : 0 < k := by linarith
    let w : M → ℝ := fun x => k⁻¹ * u (g⁻¹ • x)
    have hw : ContMDiff I 𝓘(ℝ) ∞ w := contMDiff_const.mul (hu.comp (hact _))
    have hwC : Function.support w ⊆ g • C := by
      intro x hx
      refine ⟨g⁻¹ • x, hCu ?_, by simp⟩
      intro hz
      exact hx (show k⁻¹ * u (g⁻¹ • x) = 0 by rw [hz, mul_zero])
    have hwn (x : M) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr hk₀.le) (hun _)
    have hwb (x : M) : w x ≤ B := by
      have hk' : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
      calc
        w x ≤ 1 * u (g⁻¹ • x) := mul_le_mul_of_nonneg_right hk' (hun _)
        _ ≤ B := by simpa using hub (g⁻¹ • x)
    have hwi (x : M) : orbitIntegral μ w x = orbitIntegral μ u x := by
      let F : G → ℝ := fun t => u (t⁻¹ • x)
      have hF : AEStronglyMeasurable F (Measure.map (fun t : G => t * g) μ) :=
        (hu.continuous.comp (by fun_prop)).aestronglyMeasurable
      unfold orbitIntegral
      change (∫ t : G, k⁻¹ * u (g⁻¹ • t⁻¹ • x) ∂μ) = ∫ t : G, F t ∂μ
      rw [integral_const_mul]
      simp_rw [← mul_smul, ← mul_inv_rev, ← show ∀ t, F (t * g) =
        u ((t * g)⁻¹ • x) from fun _ => rfl]
      rw [← integral_map ((continuous_mul_const g).aemeasurable) hF,
        Measure.map_right_mul_eq_modularCharacterFun_smul, integral_smul_nnreal_measure]
      change k⁻¹ * (k * ∫ t : G, F t ∂μ) = _
      rw [← mul_assoc, inv_mul_cancel₀ hk₀.ne', one_mul]
    refine ⟨D ∪ g • C, fun x => v x + w x, hD.union (hC.smul g), ?_, ?_,
      hv.add hw, fun x => add_nonneg (hvn x) (hwn x), ?_, ?_⟩
    · rintro q ⟨x, hx | hx, rfl⟩
      · exact hpD ⟨x, hx, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hy, (projection_smul g y).symm⟩
    · intro x hx
      by_contra h
      rw [mem_union, not_or] at h
      have hvx : v x = 0 := Function.notMem_support.mp (fun h' => h.1 (hvD h'))
      have hwx : w x = 0 := Function.notMem_support.mp (fun h' => h.2 (hwC h'))
      exact hx (by simp [hvx, hwx])
    · intro x
      by_cases hx : x ∈ D
      · have hwx : w x = 0 := Function.notMem_support.mp
          (fun h => Set.disjoint_left.mp hg (hwC h) hx)
        simpa [hwx] using hvb x
      · have hvx : v x = 0 := Function.notMem_support.mp (fun h => hx (hvD h))
        simpa [hvx] using hwb x
    · intro x
      unfold orbitIntegral
      rw [integral_add (orbit_integrable μ hD hv.continuous hvD x)
        (orbit_integrable μ (hC.smul g) hw.continuous hwC x)]
      change orbitIntegral μ v x + orbitIntegral μ w x = _
      rw [hvi, hwi, Nat.cast_succ, add_mul, one_mul]
      rfl

omit [T2Space G] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem small_piece [NoncompactSpace G] (hact : ∀ g : G,
    ContMDiff I I ∞ (fun x : M => g • x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {C : Set M} (hC : IsCompact C)
    (hCu : Function.support u ⊆ C) {B : ℝ} (hB : 0 ≤ B)
    (hun : ∀ x, 0 ≤ u x) (hub : ∀ x, u x ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Set M) (v : M → ℝ), IsCompact D ∧
      orbitProjection (G := G) '' D ⊆ orbitProjection (G := G) '' C ∧
      Function.support v ⊆ D ∧ ContMDiff I 𝓘(ℝ) ∞ v ∧
      (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ δ) ∧
      ∀ x, orbitIntegral μ v x = orbitIntegral μ u x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  have hn' : 0 < (n : ℝ) := (div_nonneg hB hδ.le).trans_lt hn
  obtain ⟨D, v, hD, hpD, hvD, hv, hvn, hvb, hvi⟩ :=
    spread μ I hact hu hC hCu hB hun hub n
  let w : M → ℝ := fun x => (n : ℝ)⁻¹ * v x
  refine ⟨D, w, hD, hpD, ?_, contMDiff_const.mul hv, ?_, ?_, ?_⟩
  · intro x hx
    apply hvD
    intro hz
    exact hx (show (n : ℝ)⁻¹ * v x = 0 by rw [hz, mul_zero])
  · intro x
    exact mul_nonneg (inv_nonneg.mpr hn'.le) (hvn x)
  · intro x
    change (n : ℝ)⁻¹ * v x ≤ δ
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hn']
    exact (hvb x).trans (by simpa [mul_comm] using ((div_lt_iff₀ hδ).mp hn).le)
  · intro x
    unfold orbitIntegral
    change (∫ g : G, (n : ℝ)⁻¹ * v (g⁻¹ • x) ∂μ) = _
    rw [integral_const_mul]
    change (n : ℝ)⁻¹ * orbitIntegral μ v x = orbitIntegral μ u x
    rw [hvi, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]

omit [T2Space G] in
theorem noncompact_case [NoncompactSpace G] [SigmaCompactSpace M] (hact : ∀ g : G,
    ContMDiff I I ∞ (fun x : M => g • x)) : SmoothApproximation (M := M) I μ := by
  classical
  rintro ⟨u, hu, hun, ⟨B, hub⟩, hup, hui⟩
  let π := orbitProjection (G := G) (M := M)
  have hπ : Continuous π := continuous_quotient_mk'
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun n => interior (K n)) (fun _ => isOpen_interior) (by
      intro x _
      obtain ⟨n, hn⟩ := K.exists_mem x
      exact mem_iUnion.mpr ⟨n + 1, K.subset_interior_succ n hn⟩)
  let C := fun n => tsupport (p n) ∩ tsupport u
  have hc : ∀ n, IsCompact (C n) := fun n =>
    (K.isCompact n).of_isClosed_subset (isClosed_closure.inter isClosed_closure)
      (inter_subset_left.trans ((hp n).trans interior_subset))
  let a := fun n x => p n x * u x
  have ha (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (a n) := (p n).contMDiff.mul hu
  have has (n : ℕ) : Function.support (a n) ⊆ C n := by
    intro x hx
    refine ⟨subset_closure ?_, subset_closure ?_⟩
    · intro hz
      exact hx (show p n x * u x = 0 by rw [hz, zero_mul])
    · intro hz
      exact hx (show p n x * u x = 0 by rw [hz, mul_zero])
  let δ : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hw (n : ℕ) := small_piece μ I hact (ha n) (hc n) (has n) hB
    (fun x => mul_nonneg (p.nonneg n x) (hun x))
    (fun x => (by
      calc
        a n x ≤ 1 * u x := mul_le_mul_of_nonneg_right (p.le_one n x) (hun x)
        _ ≤ max B 0 := by simpa using (hub x).trans (le_max_left B 0)))
    (hδ n)
  choose D v hD hvp hvs hv hvn hvb hvi using hw
  change ∀ n, π '' D n ⊆ π '' C n at hvp
  -- The original cut-off has compact support over each compact set of orbits.
  have hfinite {L : Set (MulAction.orbitRel.Quotient G M)} (hL : IsCompact L) :
      {n | (C n ∩ π ⁻¹' L).Nonempty}.Finite := by
    have hlocp : LocallyFinite (fun n => tsupport (p n)) :=
      p.toPartitionOfUnity.locallyFinite_tsupport
    simpa only [C, inter_assoc] using hlocp.finite_nonempty_inter_compact (hup L hL)
  have htransfer {L : Set (MulAction.orbitRel.Quotient G M)} {n : ℕ} {x : M}
      (hx : x ∈ D n) (hxL : π x ∈ L) : (C n ∩ π ⁻¹' L).Nonempty := by
    obtain ⟨y, hy, hey⟩ := hvp n ⟨x, hx, rfl⟩
    exact ⟨y, hy, by simpa only [mem_preimage, hey] using hxL⟩
  have hloc : LocallyFinite D := by
    intro x
    obtain ⟨L, hL, hLx⟩ := exists_compact_mem_nhds x
    refine ⟨L, hLx, (hfinite (hL.image hπ)).subset ?_⟩
    rintro n ⟨y, hyD, hyL⟩
    exact htransfer hyD ⟨y, hyL, rfl⟩
  let f : M → ℝ := fun x => ∑' n, v n x
  have hsum (x : M) : Summable (fun n => v n x) :=
    summable_geometric_two.of_nonneg_of_le (fun n => hvn n x) (fun n => hvb n x)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := by
    intro x
    obtain ⟨L, hL, hLn⟩ := hloc x
    let s := hLn.toFinset
    apply ((contMDiff_finsetSum (t := s) (fun n _ => hv n)) x).congr_of_eventuallyEq
    filter_upwards [hL] with z hz
    apply tsum_eq_sum
    intro i hi
    apply Function.notMem_support.mp
    intro hz'
    exact hi (hLn.mem_toFinset.mpr ⟨z, hvs i hz', hz⟩)
  have hfs : tsupport f ⊆ ⋃ n, D n := by
    apply closure_minimal _ (hloc.isClosed_iUnion (fun n => (hD n).isClosed))
    intro x hx
    by_contra hx'
    apply hx
    have hz (n : ℕ) : v n x = 0 := Function.notMem_support.mp
      (fun h => hx' (mem_iUnion.mpr ⟨n, hvs n h⟩))
    simp [f, hz]
  have hproper (L : Set (MulAction.orbitRel.Quotient G M)) (hL : IsCompact L) :
      IsCompact (tsupport f ∩ π ⁻¹' L) := by
    let S := {n | (C n ∩ π ⁻¹' L).Nonempty}
    have hcomp : IsCompact (⋃ n ∈ S, D n) :=
      (hfinite hL).isCompact_biUnion (fun n _ => hD n)
    apply hcomp.of_isClosed_subset (isClosed_closure.inter (hL.isClosed.preimage hπ))
    rintro x ⟨hx, hxL⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hfs hx)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨htransfer hn hxL, hn⟩⟩
  -- Along a fixed orbit only finitely many pieces contribute to either integral.
  have hintegral (x : M) : orbitIntegral μ f x = 1 := by
    let L : Set (MulAction.orbitRel.Quotient G M) := {π x}
    let S := {n | (C n ∩ π ⁻¹' L).Nonempty}
    have hS : S.Finite := hfinite isCompact_singleton
    let s := hS.toFinset
    have hvEq (z : M) (hz : π z = π x) : f z = ∑ n ∈ s, v n z := by
      apply tsum_eq_sum
      intro n hn
      apply Function.notMem_support.mp
      intro hz'
      exact hn (hS.mem_toFinset.mpr (htransfer (hvs n hz') (mem_singleton_iff.mpr hz)))
    have haEq (z : M) (hz : π z = π x) : u z = ∑ n ∈ s, a n z := by
      by_cases hzero : u z = 0
      · simp [a, hzero]
      have hsub : Function.support (fun n => p n z) ⊆ (s : Set ℕ) := by
        intro n hn
        apply hS.mem_toFinset.mpr
        exact ⟨z, ⟨subset_closure hn, subset_closure hzero⟩, mem_singleton_iff.mpr hz⟩
      have hpone := p.sum_eq_one (x := z) (mem_univ z)
      rw [finsum_eq_sum_of_support_subset _ hsub] at hpone
      change u z = ∑ n ∈ s, p n z * u z
      rw [← Finset.sum_mul, hpone, one_mul]
    have hvInt : orbitIntegral μ f x = ∑ n ∈ s, orbitIntegral μ (v n) x := by
      unfold orbitIntegral
      have he : (fun g : G => f (g⁻¹ • x)) = fun g => ∑ n ∈ s, v n (g⁻¹ • x) :=
        funext fun _ => hvEq _ (projection_smul _ x)
      rw [he]
      exact integral_finsetSum s (fun n _ => orbit_integrable μ (hD n) (hv n).continuous (hvs n) x)
    have haInt : orbitIntegral μ u x = ∑ n ∈ s, orbitIntegral μ (a n) x := by
      unfold orbitIntegral
      have he : (fun g : G => u (g⁻¹ • x)) = fun g => ∑ n ∈ s, a n (g⁻¹ • x) :=
        funext fun _ => haEq _ (projection_smul _ x)
      rw [he]
      exact integral_finsetSum s (fun n _ => orbit_integrable μ (hc n) (ha n).continuous (has n) x)
    rw [hvInt, Finset.sum_congr rfl (fun n _ => hvi n x), ← haInt]
    exact hui x
  refine ⟨f, hf, ⟨fun x => tsum_nonneg (fun n => hvn n x), ⟨2, ?_⟩, hproper, hintegral⟩, ?_⟩
  · intro x
    rw [← tsum_geometric_two]
    exact (hsum x).tsum_le_tsum (fun n => hvb n x) summable_geometric_two
  · intro ε hε
    have hlim : Tendsto (fun n => (1 / 2 : ℝ) ^ n * 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 : ℝ)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    let w : M → ℝ := fun x => ∑ n ∈ Finset.range N, v n x
    refine ⟨w, contMDiff_finsetSum (fun n _ => hv n), Or.inr ?_, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact
        ((Finset.range N).isCompact_biUnion (fun n _ => hD n))
      intro x hx
      by_contra h
      apply hx
      apply Finset.sum_eq_zero
      intro n hn
      exact Function.notMem_support.mp
        (fun hx' => h (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, hvs n hx'⟩⟩))
    · intro x
      have he : f x - w x = ∑' n, v (n + N) x := by
        have h := (hsum x).sum_add_tsum_nat_add N
        change w x + (∑' n, v (n + N) x) = f x at h
        linarith
      rw [he, abs_of_nonneg (tsum_nonneg (fun n => hvn (n + N) x))]
      have hs₁ := (summable_nat_add_iff N).mpr (hsum x)
      have hs₂ := (summable_nat_add_iff N).mpr summable_geometric_two
      calc
        _ ≤ ∑' n, δ (n + N) := hs₁.tsum_le_tsum (fun n => hvb (n + N) x) hs₂
        _ = (1 / 2 : ℝ) ^ N * 2 := by
          simp only [δ, add_comm _ N, pow_add, tsum_mul_left, tsum_geometric_two]
        _ < ε := hN

end General

end OMA.Aux_mo_272031

theorem OMA.solution : type_of% @OMA.S_mo_272031.main := by
  refine ⟨OMA.Aux_mo_272031.graph_proper, OMA.Aux_mo_272031.translation_obstruction, ?_⟩
  intro G M E H gGroup gTop gTopGroup gLoc gT2 gMeas gBorel
    mTop mT2 mSigma eNorm eSpace eFinite hTop I mChart mManifold mAction mProper μ _ _ hact
  by_cases h : CompactSpace G
  · let : CompactSpace G := h
    exact OMA.Aux_mo_272031.compact_case μ I
  · let : NoncompactSpace G := not_compactSpace_iff.mp h
    exact OMA.Aux_mo_272031.noncompact_case μ I hact
