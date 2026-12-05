import OMAStatements.S_mo_42094

noncomputable section
open Set Function TopologicalSpace
open scoped BigOperators NNReal
namespace OMA.S_mo_42094

def stage {X : Type*} [TopologicalSpace X] (s : Finset (CompactOpen X)) : Submodule ℂ (Test X) :=
  Submodule.span ℂ (charFun '' (s : Set (CompactOpen X)))

theorem finite_stage {X : Type*} [TopologicalSpace X] (s : Finset (CompactOpen X)) :
    FiniteDimensional ℂ (stage s) :=
  FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)

theorem in_stage {X : Type*} [TopologicalSpace X] (f : Test X) :
    ∃ s : Finset (CompactOpen X), f ∈ stage s := by
  classical
  let K := tsupport (f.val : X → ℂ)
  have hK : IsCompact K := f.property
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfin : (f.val '' K).Finite := by
    rw [← Subtype.range_coe (s:=K), ← Set.range_comp]
    exact (f.val.isLocallyConstant.comp_continuous continuous_subtype_val).range_finite
  let V := (hfin.toFinset.erase 0)
  have nz {z : ℂ} (h : z ∈ V) : z ≠ 0 := (Finset.mem_erase.mp h).1
  let U (z : ℂ) (h : z ∈ V) : CompactOpen X :=
    ⟨{x | f.val x = z}, hK.of_isClosed_subset (f.val.isLocallyConstant.isClosed_fiber _) (by
      intro x hx
      exact subset_tsupport _ (by simpa only [Function.mem_support, show f.val x = z from hx] using nz h)),
      f.val.isLocallyConstant.isClopen_fiber _⟩
  let s := V.attach.image (fun z => U z.val z.property)
  refine ⟨s,?_⟩
  have he : ∑ z ∈ V.attach, (z.val : ℂ) • charFun (U z.val z.property) = f := by
    ext x
    change (∑ z ∈ V.attach, z.val • charFun (U z.val z.property) : Test X).val x = f.val x
    let ev : Test X →ₗ[ℂ] ℂ :=
      { toFun := fun v => v.val x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change ev (∑ z ∈ V.attach, z.val • charFun (U z.val z.property)) = f.val x
    rw [map_sum]
    have hh (z : {v // v ∈ V}) :
        ev (z.val • charFun (U z.val z.property)) = if f.val x = z.val then z.val else 0 := by
      change z.val * (if f.val x = z.val then 1 else 0) = _
      split <;> simp_all
    simp_rw [hh]
    by_cases hx : f.val x = 0
    · apply Eq.trans (Finset.sum_eq_zero (fun z hz => if_neg (by rw [hx]; exact (nz z.property).symm)))
      exact hx.symm
    · have hv : f.val x ∈ V := Finset.mem_erase.mpr ⟨hx,hfin.mem_toFinset.mpr
          ⟨x,subset_tsupport _ hx,rfl⟩⟩
      let a : {v // v ∈ V} := ⟨f.val x,hv⟩
      rw [Finset.sum_eq_single a]
      · simp [a]
      · intro z hz hza
        exact if_neg (fun eq => hza (Subtype.ext eq.symm))
      · simp
  rw [←he]
  apply Submodule.sum_mem
  intro z hz
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨_,Finset.mem_image_of_mem _ hz,rfl⟩

theorem stage_level {X : Type*} [MetricSpace X] (s : Finset (CompactOpen X)) :
    ∃ K : Set X, IsCompact K ∧ ∃ r : ℝ, 0 < r ∧ stage s ≤ level K r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,isCompact_empty,1,one_pos,by simp [stage]⟩
  | @insert U s _ ih =>
    obtain ⟨K,hK,r,hr,hs⟩ := ih
    obtain ⟨d,hd,ht⟩ := U.property.1.exists_thickening_subset_open U.property.2.isOpen (Subset.rfl)
    refine ⟨U.val ∪ K,U.property.1.union hK,min d r,lt_min hd hr,?_⟩
    apply Submodule.span_le.mpr
    rintro f ⟨V,hv,rfl⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · constructor
      · intro x hx
        exact LocallyConstant.indicator_of_notMem _ V.property.2 (fun h => hx (Or.inl h))
      · intro x y hxy
        have bound : dist x y < d := lt_of_lt_of_le hxy (min_le_left _ _)
        have eq : x ∈ V.val ↔ y ∈ V.val :=
          ⟨fun hx => ht (Metric.mem_thickening_iff.mpr ⟨x,hx,by simpa only [dist_comm y x] using bound⟩),
            fun hy => ht (Metric.mem_thickening_iff.mpr ⟨y,hy,bound⟩)⟩
        change (if x ∈ V.val then (1:ℂ) else 0) = (if y ∈ V.val then 1 else 0)
        rw [eq]
    · have h := hs (Submodule.subset_span (show charFun V ∈ charFun '' (s : Set (CompactOpen X)) from ⟨V,hv,rfl⟩))
      exact ⟨fun x hx => h.1 x (fun hk => hx (Or.inr hk)),
        fun x y hxy => h.2 x y (lt_of_lt_of_le hxy (min_le_right _ _))⟩

theorem finite_level {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K) (r : ℝ) (hr : 0 < r) :
    FiniteDimensional ℂ (level K r) := by
  classical
  obtain ⟨t,_,ht,cover⟩ := hK.finite_cover_balls hr
  let : Fintype t := ht.fintype
  let ev : level K r →ₗ[ℂ] (t → ℂ) :=
    { toFun := fun f x => f.val.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℂ (t → ℂ) := inferInstance
  refine FiniteDimensional.of_injective ev ?_
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  apply LocallyConstant.ext
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp (cover hx)
    exact (f.property.2 x y hd).trans ((congrFun h ⟨y,hy⟩).trans (g.property.2 x y hd).symm)
  · exact (f.property.1 x hx).trans (g.property.1 x hx).symm

theorem on_finset {I : Type*} (w : I → ℝ≥0) (v : I →₀ ℂ) (s : Finset I)
    (hs : v.support ⊆ s) : weightedSum w v = ∑ i ∈ s, (w i : ℝ) * ‖v i‖ := by
  classical
  unfold weightedSum Finsupp.sum
  apply Finset.sum_subset hs
  intro i hi h
  simp [Finsupp.notMem_support_iff.mp h]

def weightNorm {I : Type*} (w : I → ℝ≥0) : Seminorm ℂ (I →₀ ℂ) := by
  classical
  refine Seminorm.of (weightedSum w) ?_ ?_
  · intro x y
    let s := x.support ∪ y.support
    rw [on_finset w (x+y) s Finsupp.support_add,
      on_finset w x s Finset.subset_union_left, on_finset w y s Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (x i) (y i)) (w i).coe_nonneg
  · intro a x
    rw [on_finset w (a • x) x.support Finsupp.support_smul,
        on_finset w x x.support (Finset.Subset.refl _),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_left_comm]

section
def prices {E V : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (T : V →ₗ[ℂ] E) (p : Seminorm ℂ V) (x : E) : Set ℝ :=
  {r | ∃ v : V, T v = x ∧ p v = r}

def gauge {E V : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (T : V →ₗ[ℂ] E) (p : Seminorm ℂ V) (x : E) : ℝ := sInf (prices T p x)

variable {E V : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable (T : V →ₗ[ℂ] E) (sur : Function.Surjective T) (p : Seminorm ℂ V)

theorem below_price (v : V) : gauge T p (T v) ≤ p v := by
  exact csInf_le ⟨0,by rintro r ⟨u,_,rfl⟩; exact apply_nonneg p u⟩ ⟨v,rfl,rfl⟩

include sur in
theorem le_gauge (x : E) (r : ℝ) (h : ∀ v, T v = x → r ≤ p v) : r ≤ gauge T p x := by
  obtain ⟨v,hv⟩ := sur x
  exact le_csInf ⟨p v,v,hv,rfl⟩ (by rintro _ ⟨u,hu,rfl⟩; exact h u hu)

def quotientPrice (sur : Function.Surjective T) : Seminorm ℂ E := by
  refine Seminorm.ofSMulLE (gauge T p) ?_ ?_ ?_
  · apply le_antisymm
    · simpa using below_price T p 0
    · exact le_gauge T sur p 0 0 fun v _ => apply_nonneg p v
  · intro x y
    apply sub_le_iff_le_add.mp
    apply le_gauge T sur p
    intro u hu
    have hn : gauge T p (x+y) - p u ≤ gauge T p y := by
      apply le_gauge T sur p
      intro v hv
      have h := (below_price T p (u+v)).trans (map_add_le_add p u v)
      rw [map_add,hu,hv] at h
      linarith
    linarith
  · intro c x
    by_cases hc : c = 0
    · subst c
      simpa using below_price T p 0
    · have hn := norm_pos_iff.mpr hc
      have hd : gauge T p (c • x) / ‖c‖ ≤ gauge T p x := by
        apply le_gauge T sur p
        intro v hv
        apply (div_le_iff₀ hn).mpr
        have h := below_price T p (c • v)
        simpa only [map_smul,hv,map_smul_eq_mul,mul_comm] using h
      simpa [mul_comm] using (div_le_iff₀ hn).mp hd
end

theorem expand_onto (X : Type*) [TopologicalSpace X] : Function.Surjective (expand X) := by
  intro f
  obtain ⟨s,hs⟩ := in_stage f
  change f ∈ LinearMap.range (Finsupp.linearCombination ℂ charFun)
  rw [Finsupp.range_linearCombination]
  exact Submodule.span_mono (Set.image_subset_range _ _) hs

def family (X : Type*) [TopologicalSpace X] : SeminormFamily ℂ (Test X) (CompactOpen X → ℝ≥0) :=
  fun w => quotientPrice (expand X) (weightNorm w) (expand_onto X)

theorem cofinal {X : Type*} [TopologicalSpace X] (q : Seminorm ℂ (Test X)) :
    q ≤ family X (fun U => (q (charFun U)).toNNReal) := by
  intro f
  apply le_gauge _ (expand_onto X)
  intro a ha
  rw [←ha]
  let w := fun U : CompactOpen X => (q (charFun U)).toNNReal
  change q (∑ U ∈ a.support, a U • charFun U) ≤ ∑ U ∈ a.support, (w U : ℝ) * ‖a U‖
  calc
    _ ≤ ∑ U ∈ a.support, q (a U • charFun U) :=
      Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro U _
      simp [w, map_smul_eq_mul, Real.toNNReal_of_nonneg (apply_nonneg q _), mul_comm]

theorem continuous_all {X : Type*} [TopologicalSpace X] (q : Seminorm ℂ (Test X)) :
    letI := (family X).moduleFilterBasis.topology
    Continuous q := by
  letI := (family X).moduleFilterBasis.topology
  have hs : WithSeminorms (family X) := ⟨rfl⟩
  let : IsTopologicalAddGroup (Test X) := hs.topologicalAddGroup
  exact Seminorm.continuous_of_le (hs.continuous_seminorm _) (cofinal q)

theorem family_topology (X : Type*) [MetricSpace X] : IsTestTopology (family X) := by
  letI := (family X).moduleFilterBasis.topology
  have hs : WithSeminorms (family X) := ⟨rfl⟩
  let : IsTopologicalAddGroup (Test X) := hs.topologicalAddGroup
  let : ContinuousSMul ℂ (Test X) := hs.continuousSMul
  have inc (K : Set X) (r : ℝ) :
      @Continuous (level K r) (Test X) (moduleTopology ℂ (level K r)) _ (level K r).subtype := by
    letI := moduleTopology ℂ (level K r)
    exact IsModuleTopology.continuous_of_linearMap _
  refine ⟨fun K _ r _ => inc K r, ?_⟩
  intro F _ _ _ _ L
  constructor
  · intro h K _ r _
    letI := moduleTopology ℂ (level K r)
    exact h.comp (inc K r)
  · intro _
    exact WithSeminorms.continuous_of_continuous_comp (PolynormableSpace.withSeminorms ℂ F) L
      (fun i => continuous_all (i.val.comp L))

theorem full : ∀ (p : ℕ) [Fact p.Prime],
    let X := ℚ_[p]
    (∀ f : Test X, ∃ K : Set X, IsCompact K ∧ ∃ r : ℝ, 0 < r ∧ f ∈ level K r) ∧
    (∀ (K : Set X) (_ : IsCompact K) (r : ℝ), 0 < r → FiniteDimensional ℂ (level K r)) ∧
    ∃ P : SeminormFamily ℂ (Test X) (CompactOpen X → ℝ≥0),
      (∀ w f, P w f = sInf {t : ℝ | ∃ a : CompactOpen X →₀ ℂ,
        expand X a = f ∧ weightedSum w a = t}) ∧
      (∀ q : Seminorm ℂ (Test X), q ≤ P (fun U => (q (charFun U)).toNNReal)) ∧
      IsTestTopology P := by
  intro p _
  dsimp only
  refine ⟨?_,fun K hK r hr => finite_level K hK r hr, family ℚ_[p],fun _ _ => rfl,cofinal,family_topology _⟩
  intro f
  obtain ⟨s,hs⟩ := in_stage f
  obtain ⟨K,hK,r,hr,h⟩ := stage_level s
  exact ⟨K,hK,r,hr,h hs⟩

end OMA.S_mo_42094

theorem OMA.solution : type_of% @OMA.S_mo_42094.main := by
  exact OMA.S_mo_42094.full
