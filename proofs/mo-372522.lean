import OMAStatements.S_mo_372522
import Mathlib

-- Problem: mo-372522
-- Upstream: https://mathoverflow.net/questions/372522
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open MeasureTheory Module Matrix
open scoped Kronecker


noncomputable section

namespace OMA.Aux_mo_372522

open OMA.S_mo_372522

-- A slice of a finite sum of separated products lies in the span of their first factors.
private def separated (G : Type) : Submonoid (G × G → ℂ) where
  carrier := {F | ∃ a b : G → ℂ, F = fun p => a p.1 * b p.2}
  one_mem' := ⟨1, 1, by ext p; simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c, b * d, ?_⟩
    funext p
    change (a p.1 * b p.2) * (c p.1 * d p.2) = (a p.1 * c p.1) * (b p.2 * d p.2)
    ring

private abbrev separation (G : Type) : Subalgebra ℂ (G × G → ℂ) :=
  Algebra.adjoin ℂ (separated G : Set (G × G → ℂ))

private lemma separated_mem {G : Type} (a b : G → ℂ) :
    (fun p : G × G => a p.1 * b p.2) ∈ separation G :=
  Algebra.subset_adjoin ⟨a, b, rfl⟩

private lemma sum_mem {G K : Type} (s : Finset K) (F : K → G × G → ℂ)
    (h : ∀ k ∈ s, F k ∈ separation G) :
    (fun p => ∑ k ∈ s, F k p) ∈ separation G := by
  rw [show (fun p => ∑ k ∈ s, F k p) = (∑ k ∈ s, F k) from
    funext fun p => (Finset.sum_apply p s F).symm]
  exact (separation G).sum_mem h

private lemma prod_mem {G K : Type} (s : Finset K) (F : K → G × G → ℂ)
    (h : ∀ k ∈ s, F k ∈ separation G) :
    (fun p => ∏ k ∈ s, F k p) ∈ separation G := by
  rw [show (fun p => ∏ k ∈ s, F k p) = (∏ k ∈ s, F k) from
    funext fun p => (Finset.prod_apply p s F).symm]
  exact (separation G).prod_mem h

private lemma slice_span {G : Type} {F : G × G → ℂ} (hF : F ∈ separation G) :
    ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧
      (1 : G → ℂ) ∈ V ∧ ∀ h, (fun g => F (g, h)) ∈ V := by
  classical
  have hm : F ∈ Submodule.span ℂ (separated G : Set (G × G → ℂ)) := by
    change F ∈ (separation G).toSubmodule at hF
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hF
  obtain ⟨s, hs, hFs⟩ := Submodule.mem_span_finite_of_mem_span hm
  have factors (k : s) : ∃ a b : G → ℂ, (k : G × G → ℂ) = fun p => a p.1 * b p.2 :=
    hs k.property
  choose a b hab using factors
  let V := Submodule.span ℂ (insert (1 : G → ℂ) (Set.range a))
  have ha (k : s) : a k ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  refine ⟨V, FiniteDimensional.span_of_finite ℂ ((Set.finite_range a).insert _),
    Submodule.subset_span (Set.mem_insert _ _), fun h => ?_⟩
  let L : (G × G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    LinearMap.pi fun g => LinearMap.proj (g, h)
  have hh : Submodule.span ℂ (s : Set (G × G → ℂ)) ≤ V.comap L := by
    refine Submodule.span_le.mpr fun k hk => ?_
    let k' : s := ⟨k, hk⟩
    change (fun g => k (g, h)) ∈ V
    have H (g : G) : k (g, h) = (b k' h • a k') g := by
      change (k' : G × G → ℂ) (g, h) = _
      rw [hab k']
      exact mul_comm _ _
    rw [funext H]
    exact V.smul_mem _ (ha k')
  exact hh hFs

private lemma entry_separated {G : Type} [Group G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) :
    (fun p : G × G => entry X i j (U (p.1 * p.2))) ∈ separation G := by
  have hU (r c : Fin d) : (fun p : G × G => U (p.1 * p.2) r c) ∈ separation G := by
    simp only [map_mul, Matrix.mul_apply]
    apply sum_mem
    intro k _
    exact separated_mem (fun g => U g r k) (fun h => U h k c)
  have hstar (r c : Fin d) :
      (fun p : G × G => star (U (p.1 * p.2) r c)) ∈ separation G := by
    simp only [map_mul, Matrix.mul_apply, star_sum, star_mul]
    apply sum_mem
    intro k _
    simpa only [mul_comm] using
      (separated_mem (fun g => star (U g r k)) (fun h => star (U h k c)))
  simp only [entry, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  apply prod_mem
  intro k _
  apply sum_mem
  intro l _
  apply (separation G).mul_mem
  · apply sum_mem
    intro m _
    apply (separation G).mul_mem
    · exact (separation G).mul_mem (hU _ _) (hstar _ _)
    · exact (separation G).algebraMap_mem (X m l)
  · exact (separation G).mul_mem (hstar _ _) (hU _ _)

private lemma space_finite {G : Type} [Group G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) :
    FiniteDimensional ℂ (space fun g => entry X i j (U g)) := by
  obtain ⟨V, hV, h1, h⟩ := slice_span (entry_separated U X i j)
  let f := fun g => entry X i j (U g)
  have hf : f ∈ V := by simpa only [mul_one] using h (1 : G)
  have hle : space f ≤ V := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact V.sub_mem (h a) hf
    · rintro _ rfl
      exact h1
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma point_span {G : Type} [Group G] (f : G → ℂ)
    [FiniteDimensional ℂ (space f)] : Submodule.span ℂ (Set.range (point f)) = ⊤ := by
  let V := Submodule.span ℂ (Set.range (point f))
  have h : V.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    exact (Submodule.mem_dualCoannihilator v).mp hv (point f g)
      (Submodule.subset_span ⟨g, rfl⟩)
  change V = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V), h, Submodule.dualAnnihilator_bot]

private lemma finite_subfamily {A E : Type} [AddCommGroup E] [Module ℂ E]
    (v : A → E) [FiniteDimensional ℂ (Submodule.span ℂ (Set.range v))] :
    ∃ (I : Type) (_ : Fintype I) (u : I → A),
      Submodule.span ℂ (Set.range (v ∘ u)) = Submodule.span ℂ (Set.range v) := by
  classical
  have hfg := (Submodule.fg_iff_finiteDimensional (Submodule.span ℂ (Set.range v))).mpr inferInstance
  obtain ⟨s, hs, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range v)).mp hfg
  have hp (e : s) : ∃ a, v a = (e : E) := hs e.property
  choose a ha using hp
  refine ⟨s, inferInstance, a, ?_⟩
  rw [hsp]
  congr 1
  ext b
  constructor
  · rintro ⟨c, rfl⟩
    change v (a c) ∈ (s : Set E)
    rw [ha]
    exact c.property
  · intro hb
    exact ⟨⟨b, hb⟩, ha ⟨b, hb⟩⟩

private lemma grid_exists {G : Type} [Group G] (f : G → ℂ)
    [FiniteDimensional ℂ (space f)] :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G), grid f x h := by
  have hle : Submodule.span ℂ (Set.range (diffRow f)) ≤ space f := le_sup_left
  let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (diffRow f))) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (point f))) := by
    rw [point_span]
    infer_instance
  obtain ⟨J, hJ, h, hh⟩ := finite_subfamily (diffRow f)
  obtain ⟨I, hI, x, hx⟩ := finite_subfamily (point f)
  exact ⟨I, J, hI, hJ, x, h, hh, hx.trans (point_span f)⟩

private lemma space_continuous {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {f : G → ℂ} (hf : Continuous f) (v : space f) : Continuous (v : G → ℂ) := by
  let V : Submodule ℂ (G → ℂ) :=
    { carrier := {a | Continuous a}
      zero_mem' := continuous_const
      add_mem' := fun ha hb => Continuous.add ha hb
      smul_mem' := fun c a ha => continuous_const.smul ha }
  have hle : space f ≤ V := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact (hf.comp (continuous_id.mul continuous_const)).sub hf
    · rintro _ rfl
      exact continuous_const
  exact hle v.property

private lemma weights_exist {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {I J : Type} [Fintype I]
    {f : G → ℂ} (hf : Continuous f) (x : I → G) (h : J → G) (hg : grid f x h) :
    ∃ w, weights f x h w := by
  let ν := μ.inv
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.inv_apply]⟩
  have int (v : space f) : Integrable (v : G → ℂ) ν :=
    (space_continuous hf v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Dual ℂ (space f) :=
    { toFun := fun v => ∫ g, (v : G → ℂ) g ∂ν
      map_add' := fun v w => integral_add (int v) (int w)
      map_smul' := fun c v => integral_smul c (v : G → ℂ) }
  have hm : L ∈ Submodule.span ℂ (Set.range (point f ∘ x)) := by
    rw [hg.2]
    trivial
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have eval (v : space f) : (∑ a, w a * (v : G → ℂ) (x a)) = ∫ g, (v : G → ℂ) g ∂ν := by
    have H := congrArg (fun L : Dual ℂ (space f) => L v) hw
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at H
    exact H
  refine ⟨w, ?_, ?_⟩
  · let v : space f := ⟨1, (show Submodule.span ℂ {(1 : G → ℂ)} ≤ space f from le_sup_right)
      (Submodule.mem_span_singleton_self _)⟩
    simpa [v] using eval v
  · intro j
    let v : space f :=
      ⟨diffRow f (h j),
        (show Submodule.span ℂ (Set.range (diffRow f)) ≤ space f from le_sup_left)
          (Submodule.subset_span ⟨h j, rfl⟩)⟩
    change (∑ a, w a * (v : G → ℂ) (x a)) = 0
    rw [eval]
    change (∫ g, (f (g * h j) - f g) ∂ν) = 0
    rw [integral_sub, integral_mul_right_eq_self, sub_self]
    · exact (hf.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma weights_integrate {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {I J : Type} [Fintype I]
    {f : G → ℂ} (hf : Continuous f) (x : I → G) (h : J → G) (hg : grid f x h)
    (w : I → ℂ) (hw : weights f x h w) :
    (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  let L : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • LinearMap.proj (x a)
  have eval (v : G → ℂ) : L v = ∑ a, w a * v (x a) := by
    simp [L, smul_eq_mul]
  have hker : Submodule.span ℂ (Set.range (diffRow f)) ≤ LinearMap.ker L := by
    rw [← hg.1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, eval]
    exact hw.2 j
  have heq (g : G) : (∑ a, w a * f (x a * g)) = ∑ a, w a * f (x a) := by
    have hz : L (diffRow f g) = 0 := hker (Submodule.subset_span ⟨g, rfl⟩)
    simpa only [eval, diffRow, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz
  have int (a : I) : Integrable (fun g => w a * f (x a * g)) μ :=
    (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ g, f g ∂μ) = ∑ a, w a * (∫ g, f g ∂μ) := by
      rw [← Finset.sum_mul, hw.1, one_mul]
    _ = ∑ a, ∫ g, w a * f (x a * g) ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        w a * (∫ g, f g ∂μ) = w a * (∫ g, f (x a * g) ∂μ) := by
          rw [integral_mul_left_eq_self]
        _ = ∫ g, w a * f (x a * g) ∂μ := (integral_smul (w a) (fun g => f (x a * g))).symm
    _ = ∫ g, (∑ a, w a * f (x a * g)) ∂μ := (integral_finsetSum _ fun a _ => int a).symm
    _ = ∑ a, w a * f (x a) := by simp only [heq, integral_const, probReal_univ, one_smul]

theorem quadrature {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (hU : Continuous U)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    let f := fun g => entry X i j (U g)
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
        grid f x h) ∧
      ∀ (I J : Type) [Fintype I] [Fintype J] (x : I → G) (h : J → G),
        grid f x h → (∃ w, weights f x h w) ∧
          ∀ w, weights f x h w → (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  dsimp only
  let f := fun g => entry X i j (U g)
  let : FiniteDimensional ℂ (space f) := space_finite U X i j
  have hf : Continuous f := by
    simp only [f, entry, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    fun_prop
  refine ⟨grid_exists f, ?_⟩
  intro I J _ _ x h hg
  exact ⟨weights_exist μ hf x h hg, weights_integrate μ hf x h hg⟩

end OMA.Aux_mo_372522

theorem OMA.solution : type_of% @OMA.S_mo_372522.main := by
  intro G _ _ _ _ _ _ _ μ _ _ d n U hU X i j
  exact OMA.Aux_mo_372522.quadrature μ U hU X i j
