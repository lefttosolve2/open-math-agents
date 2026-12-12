import OMAStatements.S_wp_parshin_s_conjecture

-- Credit: @Ethant35
-- A lattice criterion for rational vanishing in positive degree.
-- We prove that the actual face formula yields a finitely supported
-- admissible cycle. The square is zero assuming just the local symmetry
-- in H1. H2 and H3 are then necessary and sufficient for exactness.
-- Nonvanishing would give a separating rational functional which, after
-- a single rescaling, takes integer values on all integral classes.
namespace OMA.R_wp_parshin_s_conjecture_R2

open AlgebraicGeometry CategoryTheory OMA.S_wp_parshin_s_conjecture
open scoped AlgebraicGeometry BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-parshin-s-conjecture.R1.lean#L40-L48 (via LTS Wiki)
private lemma boundaryCoeff_zero {X : Scheme} {m : ℕ} (r : ℤ) (w : Simplex X m) :
    boundaryCoeff r (0 : Cycle X (m + 1)) w = 0 := by
  unfold boundaryCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hzero :
      (fun v : Simplex X (m + 1) =>
        (0 : Cycle X (m + 1)) v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) = fun _ => 0 :=
    funext fun v => zero_mul _
  rw [hzero, finsum_zero, mul_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R1.H2.R1.H1.lean#L1199-L1214 (via LTS Wiki)
lemma rational_common_multiple {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨D, hD, ?_⟩
  intro i
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  rw [hk]
  push_cast
  calc
    ((q i).den : ℚ) * k * q i = k * (q i * (q i).den) := by ring
    _ = k * (q i).num := by rw [Rat.mul_den_eq_num]


lemma projective_compact {K : Type} [Field K] {X : Scheme} {f : X ⟶ FieldSpec K}
    (hf : IsProjectiveOver f) : CompactSpace X := by
  obtain ⟨N,i,hi,_⟩ := hf
  let : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
  let : IsScalarTower K (projectiveGrading K N 0) (MvPolynomial (Fin (N+1)) K) :=
    ⟨fun x y z => smul_mul_assoc x (y : MvPolynomial (Fin (N+1)) K) z⟩
  let : Algebra.FiniteType (projectiveGrading K N 0) (MvPolynomial (Fin (N+1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hP : CompactSpace (Proj (projectiveGrading K N)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero (projectiveGrading K N))
  exact QuasiCompact.compactSpace_of_compactSpace i

lemma finite_cycle {X : Scheme} [CompactSpace X] {n : ℕ} (a : Cycle X n) :
    (Function.support a).Finite := by
  have hX : CompactSpace (Simplex X n) :=
    QuasiCompact.compactSpace_of_compactSpace (Simplex X n ↘ X)
  have hs : LocallyFiniteSupport (a : Simplex X n → ℚ) :=
    Function.locallyFinsupp.locallyFiniteSupport a
  simpa only [Set.univ_inter] using hs.finite_inter_support_of_isCompact isCompact_univ

lemma admissible_scale {X : Scheme} {r : ℤ} {n : ℕ} {a : Cycle X n}
    (ha : SupportedIn r a) (q : ℚ) :
    ∃ b : Cycle X n, SupportedIn r b ∧ ∀ v, b v = q * a v := by
  have hsub : Function.support (fun v => q * a v) ⊆ Function.support a :=
    Function.support_mul_subset_right (fun _ => q) a
  have hloc : LocallyFiniteSupport (fun v => q * a v) := by
    intro v
    obtain ⟨t,ht,hf⟩ := Function.locallyFinsupp.locallyFiniteSupport a v
    exact ⟨t,ht,hf.subset (Set.inter_subset_inter_right _ hsub)⟩
  let b : Cycle X n :=
    ⟨fun v => q * a v,Set.subset_univ _,fun v _ => hloc v⟩
  exact ⟨b, fun v hv => ha v (hsub hv), fun _ => rfl⟩

lemma boundary_scale {X : Scheme} {n : ℕ} (r : ℤ) {a b : Cycle X (n+1)}
    {q : ℚ} (h : ∀ v, b v = q * a v) (w : Simplex X n) :
    boundaryCoeff r b w = q * boundaryCoeff r a w := by
  unfold boundaryCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [h,mul_assoc]
  rw [← mul_finsum]
  ring

lemma admissible_add {X : Scheme} {n : ℕ} {r : ℤ} {a b : Cycle X n}
    (ha : SupportedIn r a) (hb : SupportedIn r b) : SupportedIn r (a+b) := by
  intro v hv
  by_cases h : a v = 0
  · apply hb v
    change a v + b v ≠ 0 at hv
    rwa [h,zero_add] at hv
  · exact ha v h

lemma boundary_add {X : Scheme} [CompactSpace X] {n : ℕ} (r : ℤ)
    (a b : Cycle X (n+1)) (w : Simplex X n) :
    boundaryCoeff r (a+b) w = boundaryCoeff r a w + boundaryCoeff r b w := by
  unfold boundaryCoeff
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let F (v : Simplex X (n+1)) : ℚ := faceMultiplicity r i.succAboveEmb v w
  have hfin (c : Cycle X (n+1)) : Function.HasFiniteSupport (fun v => c v * F v) :=
    (finite_cycle c).subset (Function.support_mul_subset_left c F)
  rw [← mul_add,← finsum_add_distrib (hfin a) (hfin b)]
  congr 1
  apply congrArg finsum
  funext v
  exact add_mul (a v) (b v) (F v)


lemma clear_cycle {X : Scheme} [CompactSpace X] {n : ℕ} (a : Cycle X n) :
    ∃ D : ℕ, 0 < D ∧ ∀ v, ∃ z : ℤ, (D : ℚ) * a v = z := by
  classical
  let T := Function.support a
  let : Fintype T := (finite_cycle a).fintype
  obtain ⟨D,hD,h⟩ := rational_common_multiple (fun v : T => a v.1)
  refine ⟨D,hD,fun v => ?_⟩
  by_cases hv : a v = 0
  · exact ⟨0,by simp [hv]⟩
  · exact h ⟨v,hv⟩

lemma integer_representative {X : Scheme} [CompactSpace X] {r : ℤ} {n : ℕ}
    {a : Cycle X (n+1)} (ha : SupportedIn r a) (hz : ∀ w, boundaryCoeff r a w = 0) :
    ∃ (D : ℕ) (A : Cycle X (n+1)), 0 < D ∧ SupportedIn r A ∧
      (∀ w, boundaryCoeff r A w = 0) ∧ (∀ v, ∃ z : ℤ, A v = z) ∧
      (∀ v, A v = (D:ℚ) * a v) := by
  obtain ⟨D,hD,hint⟩ := clear_cycle a
  obtain ⟨A,hA,he⟩ := admissible_scale ha (D:ℚ)
  refine ⟨D,A,hD,hA,?_,?_,he⟩
  · intro w
    rw [boundary_scale r he,hz,mul_zero]
  · intro v
    rw [he]
    exact hint v

lemma separating_form {X : Scheme} [CompactSpace X] {r : ℤ} {n : ℕ}
    {a : Cycle X (n+1)}
    (h : ¬∃ b : Cycle X (n+2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w) :
    ∃ L : (Simplex X (n+1) → ℚ) →ₗ[ℚ] ℚ, L a ≠ 0 ∧
      ∀ b : Cycle X (n+2), SupportedIn r b → L (boundaryCoeff r b) = 0 := by
  let B : Submodule ℚ (Simplex X (n+1) → ℚ) := {
    carrier := {g | ∃ b : Cycle X (n+2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = g w}
    zero_mem' := ⟨0,fun _ h0 => (h0 rfl).elim,fun w => boundaryCoeff_zero r w⟩
    add_mem' := by
      rintro u v ⟨b,hb,he⟩ ⟨c,hc,hf⟩
      refine ⟨b+c,admissible_add hb hc,fun w => ?_⟩
      rw [boundary_add,he,hf,Pi.add_apply]
    smul_mem' := by
      rintro q u ⟨b,hb,he⟩
      obtain ⟨c,hc,hf⟩ := admissible_scale hb q
      refine ⟨c,hc,fun w => ?_⟩
      rw [boundary_scale r hf,he]
      rfl }
  have hn : (a : Simplex X (n+1) → ℚ) ∉ B := h
  obtain ⟨L,hL,hB⟩ := Submodule.exists_le_ker_of_notMem hn
  exact ⟨L,hL,fun b hb => hB (show boundaryCoeff r b ∈ B from ⟨b,hb,fun _ => rfl⟩)⟩


open TopologicalSpace CategoryTheory.Limits

/-- A nonzero natural length of the local ring can occur only at a generic
point of a component. Infinite lengths are sent to zero by ENat.toNat. -/
lemma generic_of_length (Y : Scheme) (x : Y)
    (h : (Module.length (Y.presheaf.stalk x) (Y.presheaf.stalk x)).toNat ≠ 0) :
    x ∈ genericPoints Y := by
  have hfin : IsFiniteLength (Y.presheaf.stalk x) (Y.presheaf.stalk x) := by
    apply Module.length_ne_top_iff.mp
    intro he
    rw [he] at h
    exact h rfl
  have ha : IsArtinianRing (Y.presheaf.stalk x) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  have hspec : Subsingleton (Spec (Y.presheaf.stalk x)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (Y.presheaf.stalk x)))
  let Z : irreducibleComponents Y := ⟨irreducibleComponent x,
    irreducibleComponent_mem_irreducibleComponents x⟩
  let g := genericPoints.ofComponent Z
  have hsp : g.val ⤳ x :=
    (genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent
  have hg : g.val ∈ Set.range (Y.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hsp
  have hx : x ∈ Set.range (Y.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_refl x
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hx
  have heq : g.val = x := ha.symm.trans ((congrArg _ (Subsingleton.elim a b)).trans hb)
  exact heq ▸ g.property

lemma face_closed {X : Scheme} {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1)) (v : Simplex X n) :
    IsClosedImmersion (pullback.snd (closureIdeal v).subschemeι (simplexFace X e)) := by
  infer_instance

lemma face_noetherian {X : Scheme} [IsLocallyNoetherian X] [CompactSpace X]
    {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1)) (v : Simplex X n) :
    AlgebraicGeometry.IsNoetherian (faceIntersection e v) := by
  have h₁ : IsLocallyNoetherian (Simplex X m) :=
    LocallyOfFiniteType.isLocallyNoetherian (Simplex X m ↘ X)
  have h₂ : CompactSpace (Simplex X m) :=
    QuasiCompact.compactSpace_of_compactSpace (Simplex X m ↘ X)
  let π : faceIntersection e v ⟶ Simplex X m :=
    pullback.snd (closureIdeal v).subschemeι (simplexFace X e)
  have h₃ : IsClosedImmersion π := face_closed e v
  have h₄ : IsLocallyNoetherian (faceIntersection e v) :=
    LocallyOfFiniteType.isLocallyNoetherian π
  have h₅ : CompactSpace (faceIntersection e v) :=
    QuasiCompact.compactSpace_of_compactSpace π
  exact ⟨⟩

lemma finite_face {X : Scheme} [IsLocallyNoetherian X] [CompactSpace X]
    {m n : ℕ} (r : ℤ) (e : Fin (m+1) ↪ Fin (n+1)) (v : Simplex X n) :
    (Function.support (faceMultiplicity r e v)).Finite := by
  have hr := face_noetherian e v
  let π : faceIntersection e v ⟶ Simplex X m :=
    pullback.snd (closureIdeal v).subschemeι (simplexFace X e)
  have hfin : (genericPoints (faceIntersection e v)).Finite :=
    genericPoints.finite finite_irreducibleComponents_of_isNoetherian
  apply (hfin.image π).subset
  intro w hw
  change faceMultiplicity r e v w ≠ 0 at hw
  unfold faceMultiplicity at hw
  dsimp only at hw
  split_ifs at hw with h
  · exact ⟨Classical.choose h.2, generic_of_length _ _ hw,Classical.choose_spec h.2⟩
  · exact (hw rfl).elim


lemma finite_boundary {X : Scheme} [IsLocallyNoetherian X] [CompactSpace X]
    {n : ℕ} (r : ℤ) (a : Cycle X (n+1)) :
    (Function.support (boundaryCoeff r a)).Finite := by
  let B := ⋃ i : Fin (n+2), ⋃ v ∈ Function.support a,
    Function.support (faceMultiplicity r i.succAboveEmb v)
  have hB : B.Finite :=
    Set.finite_iUnion fun i => (finite_cycle a).biUnion fun v _ => finite_face r i.succAboveEmb v
  apply hB.subset
  intro w hw
  by_contra h
  apply hw
  unfold boundaryCoeff
  apply Finset.sum_eq_zero
  intro i _
  have hzero : (fun v => a v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) =
      (fun _ => 0) := by
    funext v
    by_cases hv : a v = 0
    · simp [hv]
    have hm : faceMultiplicity r i.succAboveEmb v w = 0 := by
      by_contra hm
      exact h (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv,hm⟩⟩⟩)
    simp [hm]
  rw [hzero,finsum_zero,mul_zero]

lemma boundary_cycle {X : Scheme} [IsLocallyNoetherian X] [CompactSpace X]
    {n : ℕ} (r : ℤ) (a : Cycle X (n+1)) :
    ∃ c : Cycle X n, ∀ v, c v = boundaryCoeff r a v := by
  let c : Cycle X n := ⟨boundaryCoeff r a,Set.subset_univ _,fun _ _ =>
    ⟨Set.univ,Filter.univ_mem,by rw [Set.univ_inter]; exact finite_boundary r a⟩⟩
  exact ⟨c,fun _ => rfl⟩

lemma face_dimension {X : Scheme} {m n : ℕ} {r : ℤ} {e : Fin (m+1) ↪ Fin (n+1)}
    {v : Simplex X n} {w : Simplex X m} (h : faceMultiplicity r e v w ≠ 0) :
    DimensionIs (closureIdeal w).subscheme (r+m) := by
  unfold faceMultiplicity at h
  dsimp only at h
  split_ifs at h with ht
  · exact ht.1
  · exact (h rfl).elim

lemma boundary_support_dimension {X : Scheme} {n : ℕ} {r : ℤ}
    {a : Cycle X (n+1)} {w : Simplex X n} (h : boundaryCoeff r a w ≠ 0) :
    DimensionIs (closureIdeal w).subscheme (r+n) := by
  by_contra hdim
  apply h
  unfold boundaryCoeff
  apply Finset.sum_eq_zero
  intro i _
  have hz (v : Simplex X (n+1)) : faceMultiplicity r i.succAboveEmb v w = 0 :=
    Classical.byContradiction fun hne => hdim (face_dimension hne)
  simp [hz]


lemma barycentric_sum (X : Scheme) (n : ℕ) : ∑ i, barycentric X n i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [barycentric]

lemma face_coord (X : Scheme) {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1)) (j : Fin n) :
    (simplexFace X e).appTop (barycentric X n j.succ) =
      ∑ i, if e i = j.succ then barycentric X m i else 0 := by
  classical
  have hc : barycentric X n j.succ = AffineSpace.coord X j := by simp [barycentric]
  rw [hc]
  unfold simplexFace
  rw [AffineSpace.homOfVector_appTop_coord]
  by_cases h : ∃ i, e i = j.succ
  · rw [dif_pos h,Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h)]
    · intro i _ hi
      exact if_neg (fun he => hi (e.injective (he.trans (Classical.choose_spec h).symm)))
    · simp
  · rw [dif_neg h]
    exact (Finset.sum_eq_zero fun i _ => if_neg (fun he => h ⟨i,he⟩)).symm

lemma face_barycentric (X : Scheme) {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1))
    (j : Fin (n+1)) :
    (simplexFace X e).appTop (barycentric X n j) =
      ∑ i, if e i = j then barycentric X m i else 0 := by
  refine Fin.cases ?_ (face_coord X e) j
  have h1 : (∑ t, (simplexFace X e).appTop (barycentric X n t)) = 1 := by
    rw [← map_sum,barycentric_sum,map_one]
  have h2 : (∑ t : Fin (n+1), ∑ i, if e i = t then barycentric X m i else 0) = 1 := by
    rw [Finset.sum_comm]
    simp [barycentric_sum]
  rw [Fin.sum_univ_succ] at h1 h2
  simp_rw [face_coord X e] at h1
  exact add_right_cancel (h1.trans h2.symm)

lemma simplexFace_comp (X : Scheme) {l m n : ℕ}
    (e : Fin (l+1) ↪ Fin (m+1)) (f : Fin (m+1) ↪ Fin (n+1)) :
    simplexFace X e ≫ simplexFace X f = simplexFace X (e.trans f) := by
  apply AffineSpace.hom_ext
  · simp [simplexFace]
  · intro j
    have he : AffineSpace.coord X j = barycentric X n j.succ := by simp [barycentric]
    rw [he,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,face_barycentric,
      face_barycentric]
    by_cases h : ∃ i, f i = j.succ
    · obtain ⟨q,hq⟩ := h
      rw [← hq]
      simp [f.injective.eq_iff,face_barycentric,Function.Embedding.trans_apply]
    · have h1 (i) : f i ≠ j.succ := fun hi => h ⟨i,hi⟩
      simp [h1, Function.Embedding.trans_apply]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-parshin-s-conjecture.R1.lean#L72-L79 (via LTS Wiki)
private lemma zero_le_krullDim_of_nonempty {X : Scheme} (hX : Nonempty X) :
    (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x₀⟩ := hX
  let Z₀ : TopologicalSpace.IrreducibleCloseds X :=
    ⟨closure {x₀}, isIrreducible_singleton.closure, isClosed_closure⟩
  let p₀ : LTSeries (TopologicalSpace.IrreducibleCloseds X) := RelSeries.singleton _ Z₀
  exact le_iSup (fun p : LTSeries (TopologicalSpace.IrreducibleCloseds X) =>
    (p.length : WithBot ℕ∞)) p₀

/-- A topological embedding into a finite-dimensional scheme preserves
the integer upper bound in the statement, including the empty case. -/
lemma dim_mono {U V W : Scheme} {d : ℤ} (f : U ⟶ W) (g : V ⟶ W)
    [IsClosedImmersion f] [IsClosedImmersion g]
    (h : Set.range f ⊆ Set.range g) (hd : DimensionAtMost V d) :
    DimensionAtMost U d := by
  classical
  rcases isEmpty_or_nonempty U with hu | hu
  · exact Or.inl hu
  have hmap (x : U) : ∃ y : V, g y = f x := h ⟨x,rfl⟩
  choose l hl using hmap
  have hi : Topology.IsInducing l := by
    apply g.isClosedEmbedding.isInducing.of_comp_iff.mp
    have he : (g : V → W) ∘ l = (f : U → W) := funext hl
    rw [he]
    exact f.isClosedEmbedding.isInducing
  rcases hd with he | ⟨k,hk,hV⟩
  · exact (he.false (l (Classical.choice hu))).elim
  have hb := hi.topologicalKrullDim_le
  rw [hV] at hb
  have h0 := zero_le_krullDim_of_nonempty hu
  have hne : topologicalKrullDim U ≠ ⊥ := ne_of_gt
    (lt_of_lt_of_le (show (⊥ : WithBot ℕ∞) < 0 by exact WithBot.bot_lt_coe _) h0)
  obtain ⟨u,hu'⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hu'] at hb
  have huk : u ≤ (k : ℕ∞) := WithBot.coe_le_coe.mp hb
  obtain ⟨i,hi'⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_lt (lt_of_le_of_lt huk (ENat.natCast_lt_top _)))
  rw [← hi'] at huk
  exact Or.inr ⟨i,le_trans (by exact_mod_cast huk : (i:ℤ) ≤ k) hk,by rw [← hu',← hi']; rfl⟩

lemma range_face {X : Scheme} {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1))
    (v : Simplex X n) :
    Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X e)) =
      (simplexFace X e) ⁻¹' closure {v} := by
  rw [Scheme.Pullback.range_snd,Scheme.IdealSheafData.range_subschemeι]
  simp [closureIdeal]

lemma face_subordinate {X : Scheme} {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1))
    {v : Simplex X n} {w : Simplex X m} {r : ℤ} (hv : IsAdmissible r v)
    (hm : faceMultiplicity r e v w ≠ 0) : IsAdmissible r w := by
  have hw : w ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X e)) := by
    unfold faceMultiplicity at hm
    dsimp only at hm
    split_ifs at hm with h
    · exact h.2
    · exact (hm rfl).elim
  rw [range_face] at hw
  have hcl : closure {w} ⊆ (simplexFace X e) ⁻¹' closure {v} :=
    closure_minimal (Set.singleton_subset_iff.mpr hw)
      (isClosed_closure.preimage (simplexFace X e).continuous)
  refine ⟨face_dimension hm,?_⟩
  intro l j
  have hc1 := face_closed j w
  have hc2 := face_closed (j.trans e) v
  apply dim_mono (pullback.snd (closureIdeal w).subschemeι (simplexFace X j))
    (pullback.snd (closureIdeal v).subschemeι (simplexFace X (j.trans e))) _ (hv.2 l (j.trans e))
  rw [range_face,range_face,← simplexFace_comp]
  intro x hx
  rw [Set.mem_preimage,Scheme.Hom.comp_apply]
  exact hcl hx


lemma boundary_supported {X : Scheme} {r : ℤ} {n : ℕ} {a : Cycle X (n+1)}
    {c : Cycle X n} (ha : SupportedIn r a) (hc : ∀ w, c w = boundaryCoeff r a w) :
    SupportedIn r c := by
  intro w hw
  by_contra h
  apply hw
  rw [hc]
  unfold boundaryCoeff
  apply Finset.sum_eq_zero
  intro i _
  have hz : (fun v => a v * (faceMultiplicity r i.succAboveEmb v w : ℚ)) =
      fun _ => 0 := by
    funext v
    by_cases hv : a v = 0
    · simp [hv]
    have hm : faceMultiplicity r i.succAboveEmb v w = 0 :=
      Classical.byContradiction (fun hn => h (face_subordinate _ (ha v hv) hn))
    simp [hm]
  rw [hz,finsum_zero,mul_zero]

/-- Cancellation of the two orders of deleting two vertices, abstracted
from the geometry. The weak inequality includes consecutive vertices. -/
lemma alternating_square {m : ℕ} (F : Fin (m+1) → Fin m → ℚ)
    (hF : ∀ i j : Fin m, i ≤ j → F j.succ i = F i.castSucc j) :
    (∑ i : Fin m, (-1:ℚ)^i.val * ∑ j : Fin (m+1), (-1:ℚ)^j.val * F j i) = 0 := by
  let U (i j : Fin m) : ℚ := if i ≤ j then (-1:ℚ)^i.val * (-1:ℚ)^j.val * F i.castSucc j else 0
  have hsplit (i : Fin m) :
      (-1:ℚ)^i.val * (∑ j : Fin (m+1), (-1:ℚ)^j.val * F j i) =
        (∑ j, U j i) - ∑ j, U i j := by
    have hsep (j : Fin (m+1)) : (-1:ℚ)^j.val * F j i =
        (if j.val ≤ i.val then (-1:ℚ)^j.val * F j i else 0) +
        (if i.val < j.val then (-1:ℚ)^j.val * F j i else 0) := by
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl (fun j _ => hsep j)]
    rw [Finset.sum_add_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [Fin.val_last,not_le.mpr i.isLt,↓reduceIte,add_zero,
      Fin.val_zero,Nat.not_lt_zero,zero_add,Fin.val_castSucc,Fin.val_succ,Nat.lt_succ_iff]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ i
      · rw [if_pos (show j.val ≤ i.val from hj)]
        unfold U
        rw [if_pos hj]
        ring
      · simp [U,hj,show ¬j.val ≤ i.val from hj]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : i ≤ j
      · rw [if_pos (show i.val ≤ j.val from hj), hF i j hj]
        unfold U
        rw [if_pos hj,pow_succ]
        ring
      · simp [U,hj,show ¬i.val ≤ j.val from hj]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_self]

lemma finite_sum_support {α β : Type*} (S : Finset α) (f : α → β → ℚ)
    (hf : ∀ a ∈ S, Function.HasFiniteSupport (f a)) :
    Function.HasFiniteSupport (fun w => ∑ a ∈ S, f a w) := by
  apply (S.finite_toSet.biUnion (fun a ha => hf a ha)).subset
  intro w hw
  by_contra hn
  apply hw
  apply Finset.sum_eq_zero
  intro a ha
  by_contra h
  exact hn (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,h⟩⟩)

lemma weighted_columns {α β : Type*} {m : ℕ} (S : Finset α)
    (a : α → ℚ) (F : Fin m → α → β → ℚ) (g : β → ℚ)
    (hf : ∀ i v, Function.HasFiniteSupport (F i v)) :
    (∑ᶠ w, (∑ i : Fin m, (-1:ℚ)^i.val * ∑ v ∈ S, a v * F i v w) * g w) =
      ∑ v ∈ S, a v * ∑ i : Fin m, (-1:ℚ)^i.val * ∑ᶠ w, F i v w * g w := by
  let D (w : β) (v : α) (i : Fin m) := a v * ((-1:ℚ)^i.val * (F i v w * g w))
  have hD (v) (i) : Function.HasFiniteSupport (fun w => D w v i) := by
    apply (hf i v).subset
    intro w hw
    show F i v w ≠ 0
    intro h
    apply hw
    simp [D,h]
  have hr (w) : (∑ i : Fin m, (-1:ℚ)^i.val * ∑ v ∈ S, a v * F i v w) * g w =
      ∑ v ∈ S, ∑ i : Fin m, D w v i := by
    rw [Finset.sum_mul,Finset.sum_comm (s:=S)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    unfold D
    ring
  simp_rw [hr]
  rw [finsum_sum_comm S _ (fun v _ =>
    finite_sum_support Finset.univ (fun i w => D w v i) (fun i _ => hD v i))]
  apply Finset.sum_congr rfl
  intro v _
  rw [finsum_sum_comm Finset.univ _ (fun i _ => hD v i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_finsum,mul_finsum]


/-- The geometric input is a local equality of intersection multiplicities
in codimension two, for one admissible irreducible cycle and two vertices. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (v : Simplex X (n+2)),
    IsAdmissible r v → ∀ (z : Simplex X n) (i j : Fin (n+2)), i ≤ j →
      (∑ᶠ w : Simplex X (n+1),
        (faceMultiplicity r j.succ.succAboveEmb v w : ℚ) *
          (faceMultiplicity r i.succAboveEmb w z : ℚ)) =
      ∑ᶠ w : Simplex X (n+1),
        (faceMultiplicity r i.castSucc.succAboveEmb v w : ℚ) *
          (faceMultiplicity r j.succAboveEmb w z : ℚ)

lemma boundary_square (hs : H1) {K : Type} [Field K] [Finite K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hp : IsProjectiveOver f)
    {r : ℤ} {n : ℕ} (a : Cycle X (n+2)) (ha : SupportedIn r a)
    (c : Cycle X (n+1)) (hc : ∀ w, c w = boundaryCoeff r a w) (z : Simplex X n) :
    boundaryCoeff r c z = 0 := by
  classical
  have hX := projective_compact hp
  have hloc : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let S := (finite_cycle a).toFinset
  let F (i : Fin (n+3)) (v : Simplex X (n+2)) (w : Simplex X (n+1)) : ℚ :=
    faceMultiplicity r i.succAboveEmb v w
  let G (i : Fin (n+2)) (w : Simplex X (n+1)) : ℚ :=
    faceMultiplicity r i.succAboveEmb w z
  let D (v : Simplex X (n+2)) (j : Fin (n+3)) (i : Fin (n+2)) : ℚ :=
    ∑ᶠ w, F j v w * G i w
  have hF (i) (v) : Function.HasFiniteSupport (F i v) := by
    apply (finite_face r i.succAboveEmb v).subset
    intro w hw
    change (faceMultiplicity r i.succAboveEmb v w : ℚ) ≠ 0 at hw
    exact fun h => hw (by rw [h,Nat.cast_zero])
  have he (w) : c w = ∑ j : Fin (n+3), (-1:ℚ)^j.val * ∑ v ∈ S, a v * F j v w := by
    rw [hc]
    unfold boundaryCoeff
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro v hv
    exact (finite_cycle a).mem_toFinset.mpr (Function.support_mul_subset_left a _ hv)
  have hrow (i) : (∑ᶠ w, c w * G i w) = ∑ v ∈ S, a v * ∑ j : Fin (n+3), (-1:ℚ)^j.val * D v j i := by
    simp_rw [he]
    exact weighted_columns S a F (G i) hF
  change (∑ i : Fin (n+2), (-1:ℚ)^i.val * ∑ᶠ w, c w * G i w) = 0
  simp_rw [hrow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v hv
  have hv' := ha v ((finite_cycle a).mem_toFinset.mp hv)
  have heq := alternating_square (D v) (hs K X f hsm hp r n v hv' z)
  calc
    _ = a v * ∑ i : Fin (n+2), (-1:ℚ)^i.val * ∑ j : Fin (n+3), (-1:ℚ)^j.val * D v j i := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [heq,mul_zero]

lemma closed_boundary (hs : H1) {K : Type} [Field K] [Finite K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hp : IsProjectiveOver f)
    {r : ℤ} {n : ℕ} (a : Cycle X (n+2)) (ha : SupportedIn r a) :
    ∃ c : Cycle X (n+1), SupportedIn r c ∧ (∀ z, boundaryCoeff r c z = 0) ∧
      (∀ w, c w = boundaryCoeff r a w) := by
  have hX := projective_compact hp
  have hloc : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨c,hc⟩ := boundary_cycle r a
  exact ⟨c,boundary_supported ha hc,boundary_square hs hsm hp a ha c hc,hc⟩


/-- A finite generation assertion about integral classes after ignoring
torsion. Coefficients of the generators are integers. Witnesses for
relations are allowed to be rational. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ),
    ∃ (m : ℕ) (g : Fin m → Cycle X (n+1)),
      (∀ i, SupportedIn r (g i) ∧ (∀ w, boundaryCoeff r (g i) w = 0) ∧
        (∀ v, ∃ z : ℤ, g i v = z)) ∧
      ∀ a : Cycle X (n+1), SupportedIn r a → (∀ w, boundaryCoeff r a w = 0) →
        (∀ v, ∃ z : ℤ, a v = z) →
        ∃ (d : Fin m → ℤ) (b : Cycle X (n+2)), SupportedIn r b ∧
          ∀ v, a v = boundaryCoeff r b v + ∑ i : Fin m, (d i : ℚ) * g i v

/-- Modular filling with no bound on the supports or denominators of the
original rational cycles. For each integral input use arbitrarily large
moduli, allowed to vary with the input. Only coefficient congruences need
to be solved, and the filling itself must have integral coefficients. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n+1)),
    SupportedIn r a → (∀ w, boundaryCoeff r a w = 0) → (∀ v, ∃ z : ℤ, a v = z) →
    ∀ N : ℕ, ∃ (m : ℕ) (b : Cycle X (n+2)), N < m ∧ SupportedIn r b ∧
      (∀ v, ∃ z : ℤ, b v = z) ∧ ∀ v, ∃ z : ℤ, a v - boundaryCoeff r b v = (m:ℚ) * z

/-- A single denominator works for the image of every integral closed
cycle under a given linear form vanishing on rational boundaries. -/
lemma common_value_denominator (hg : H2) {K : Type} [Field K] [Finite K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hp : IsProjectiveOver f)
    {r : ℤ} {n : ℕ} (L : (Simplex X (n+1) → ℚ) →ₗ[ℚ] ℚ)
    (hL : ∀ b : Cycle X (n+2), SupportedIn r b → L (boundaryCoeff r b) = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ a : Cycle X (n+1), SupportedIn r a →
      (∀ w, boundaryCoeff r a w = 0) → (∀ v, ∃ z : ℤ, a v = z) →
      ∃ z : ℤ, (D:ℚ) * L a = z := by
  obtain ⟨m,g,_,hgen⟩ := hg K X f hsm hp r n
  obtain ⟨D,hD,hint⟩ := rational_common_multiple (fun i => L (g i))
  choose t ht using hint
  refine ⟨D,hD,?_⟩
  intro a ha hz hi
  obtain ⟨d,b,hb,he⟩ := hgen a ha hz hi
  have haeq : (a : Simplex X (n+1) → ℚ) = boundaryCoeff r b +
      ∑ i : Fin m, (d i : ℚ) • (g i : Simplex X (n+1) → ℚ) := by
    funext v
    rw [Pi.add_apply,Finset.sum_apply]
    exact he v
  refine ⟨∑ i, d i * t i,?_⟩
  rw [haeq,map_add,hL b hb,zero_add,map_sum,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,Int.cast_mul,mul_left_comm,ht]

/-- Divide the difference between the input and a modular filling.
The geometric input is used exactly here to show that the resulting
integral cycle is closed. -/
lemma quotient_closed (hs : H1) {K : Type} [Field K] [Finite K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hp : IsProjectiveOver f)
    {r : ℤ} {n m : ℕ} (hm : 0 < m)
    {a : Cycle X (n+1)} (ha : SupportedIn r a) (hz : ∀ w, boundaryCoeff r a w = 0)
    {b : Cycle X (n+2)} (hb : SupportedIn r b)
    (hg : ∀ v, ∃ z : ℤ, a v - boundaryCoeff r b v = (m:ℚ)*z) :
    ∃ c : Cycle X (n+1), SupportedIn r c ∧ (∀ w, boundaryCoeff r c w = 0) ∧
      (∀ v, ∃ z : ℤ, c v = z) ∧ (∀ v, a v - boundaryCoeff r b v = (m:ℚ) * c v) := by
  have hX := projective_compact hp
  obtain ⟨d,hd,hdz,he⟩ := closed_boundary hs hsm hp b hb
  obtain ⟨u,hu,huv⟩ := admissible_scale hd (-1)
  obtain ⟨c,hc,hcv⟩ := admissible_scale (admissible_add ha hu) (m:ℚ)⁻¹
  have hmq : (m:ℚ) ≠ 0 := by positivity
  have hrel (v) : a v - boundaryCoeff r b v = (m:ℚ)*c v := by
    rw [hcv,mul_inv_cancel_left₀ hmq]
    change a v - boundaryCoeff r b v = a v + u v
    rw [huv,he,neg_one_mul,sub_eq_add_neg]
  refine ⟨c,hc,?_,?_,hrel⟩
  · intro w
    rw [boundary_scale r hcv,boundary_add,boundary_scale r huv,hz,hdz]
    ring
  · intro v
    obtain ⟨z,hz⟩ := hg v
    exact ⟨z,mul_left_cancel₀ hmq ((hrel v).symm.trans hz)⟩

lemma integral_vanish (hs : H1) (hg : H2) (hmod : H3)
    {K : Type} [Field K] [Finite K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hsm : Smooth f) (hp : IsProjectiveOver f)
    {r : ℤ} {n : ℕ} {a : Cycle X (n+1)}
    (ha : SupportedIn r a) (hz : ∀ w, boundaryCoeff r a w = 0)
    (hi : ∀ v, ∃ z : ℤ, a v = z) :
    ∃ b : Cycle X (n+2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w := by
  have hX := projective_compact hp
  by_contra hn
  obtain ⟨L,hne,hL⟩ := separating_form hn
  obtain ⟨D,hD,hval⟩ := common_value_denominator hg hsm hp L hL
  obtain ⟨z,hz'⟩ := hval a ha hz hi
  have hzn : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz'
    exact (mul_ne_zero (by positivity) hne) hz'
  obtain ⟨m,b,hm,hb,_,hcong⟩ := hmod K X f hsm hp r n a ha hz hi z.natAbs
  obtain ⟨c,hc,hcz,hci,he⟩ := quotient_closed hs hsm hp (by omega) ha hz hb hcong
  obtain ⟨t,ht⟩ := hval c hc hcz hci
  have heq : (a : Simplex X (n+1) → ℚ) - boundaryCoeff r b =
      (m:ℚ) • (c : Simplex X (n+1) → ℚ) := funext he
  have hl := congrArg L heq
  rw [map_sub,hL b hb,sub_zero,map_smul,smul_eq_mul] at hl
  have hmul : (z:ℚ) = (m:ℚ)*t := by rw [← hz',← ht,hl,mul_left_comm]
  have hd : (m:ℤ) ∣ z := ⟨t,by exact_mod_cast hmul⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hzn) (Int.natAbs_dvd_natAbs.mpr hd)
  exact not_le.mpr hm (by simpa using hle)


/-- The two arithmetic inputs do not impose extra finiteness on torsion.
A rational primitive of one integral cycle gives congruence solutions
throughout an explicit progression of moduli. -/
lemma progression_of_primitive {X : Scheme} [CompactSpace X]
    {n : ℕ} {r : ℤ} {a : Cycle X (n+1)} (hi : ∀ v, ∃ z : ℤ, a v = z)
    {b : Cycle X (n+2)} (hb : SupportedIn r b) (he : ∀ w, boundaryCoeff r b w = a w) :
    ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ c : Cycle X (n+2), SupportedIn r c ∧
      (∀ v, ∃ z : ℤ, c v = z) ∧
      ∀ v, ∃ z : ℤ, a v - boundaryCoeff r c v = ((t*D+1:ℕ):ℚ) * z := by
  obtain ⟨D,hD,hint⟩ := clear_cycle b
  refine ⟨D,hD,?_⟩
  intro t
  obtain ⟨c,hc,hcv⟩ := admissible_scale hb (-(t:ℚ)*D)
  refine ⟨c,hc,?_,?_⟩
  · intro v
    obtain ⟨z,hz⟩ := hint v
    refine ⟨-(t:ℤ)*z,?_⟩
    rw [hcv,mul_assoc,hz]
    push_cast
    rfl
  · intro v
    obtain ⟨z,hz⟩ := hi v
    refine ⟨z,?_⟩
    rw [boundary_scale r hcv,he,hz]
    push_cast
    ring

lemma arithmetic_necessary (hex : type_of% @OMA.S_wp_parshin_s_conjecture.main) :
    H2 ∧ H3 := by
  constructor
  · intro K _ _ X f hsm hp r n
    refine ⟨0,fun _ => 0,fun i => Fin.elim0 i,?_⟩
    intro a ha hz _
    obtain ⟨b,hb,he⟩ := hex K X f hsm hp r n a ha hz
    exact ⟨fun _ => 0,b,hb,fun v => by simp [he]⟩
  · intro K _ _ X f hsm hp r n a ha hz hi N
    have hX := projective_compact hp
    obtain ⟨b,hb,he⟩ := hex K X f hsm hp r n a ha hz
    obtain ⟨D,hD,h⟩ := progression_of_primitive hi hb he
    obtain ⟨c,hc,hci,hcong⟩ := h (N+1)
    have hle := Nat.le_mul_of_pos_right (N+1) hD
    exact ⟨(N+1)*D+1,c,by omega,hc,hci,hcong⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_parshin_s_conjecture.main := by
  intro hs hg hmod K _ _ X f hsm hp r n a ha hz
  have hX := projective_compact hp
  obtain ⟨D,A,hD,hA,hAz,hAi,hAv⟩ := integer_representative ha hz
  obtain ⟨b,hb,he⟩ := integral_vanish hs hg hmod hsm hp hA hAz hAi
  obtain ⟨c,hc,hec⟩ := admissible_scale hb (D:ℚ)⁻¹
  refine ⟨c,hc,fun w => ?_⟩
  rw [boundary_scale r hec,he,hAv,inv_mul_cancel_left₀ (by positivity)]


end OMA.R_wp_parshin_s_conjecture_R2
