import OMAStatements.S_mo_312163

/-!
# Proof for MO 312163: Factorization of the Plancherel trace form

For an irreducible admissible smooth unitary representation `π` of a unimodular locally
profinite group `G`, we construct the canonical `G`-equivariant isomorphism
`V ≃ SmoothHomG π`, deduce existence, uniqueness, equivariance, and surjectivity of the
canonical map `Φ : C_c^∞(G) ↠ Hom_G(C_c^∞(G), π)^⋆ ⊗ π` (via Burnside / Jacobson density on
every finite-dimensional `K`-fixed subspace `V^K`), and prove that the trace form
`tr(π(f₁) π(f₂)^⋆)` depends on `f₁, f₂` only through `Φ(f₁), Φ(f₂)` and therefore factors
uniquely through `Φ` as a `G`-invariant positive-semidefinite Hermitian sesquilinear form.
-/

namespace PlancherelProof

open MeasureTheory TensorProduct OMA.S_mo_312163

section CosetDefs

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The left coset `g K = {x | g⁻¹ * x ∈ K}`. -/
def leftCoset (g : G) (K : OpenSubgroup G) : Set G :=
  (fun x => g⁻¹ * x) ⁻¹' (K : Set G)

/-- The right coset `K g = {x | x * g⁻¹ ∈ K}`. -/
def rightCoset (K : OpenSubgroup G) (g : G) : Set G :=
  (fun x => x * g⁻¹) ⁻¹' (K : Set G)

lemma mem_leftCoset {g : G} {K : OpenSubgroup G} {x : G} :
    x ∈ leftCoset g K ↔ g⁻¹ * x ∈ K := Iff.rfl

lemma mem_rightCoset {K : OpenSubgroup G} {g x : G} :
    x ∈ rightCoset K g ↔ x * g⁻¹ ∈ K := Iff.rfl

lemma self_mem_leftCoset (g : G) (K : OpenSubgroup G) : g ∈ leftCoset g K := by
  rw [mem_leftCoset, inv_mul_cancel]; exact K.one_mem

end CosetDefs

section GroupAndCc

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isOpen_leftCoset (g : G) (K : OpenSubgroup G) : IsOpen (leftCoset g K) :=
  K.isOpen.preimage (continuous_const_mul g⁻¹)

lemma isClosed_leftCoset (g : G) (K : OpenSubgroup G) : IsClosed (leftCoset g K) :=
  K.isClosed.preimage (continuous_const_mul g⁻¹)

lemma isCompact_leftCoset (g : G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    IsCompact (leftCoset g K) :=
  (Homeomorph.mulLeft g⁻¹).isCompact_preimage.mpr hK

lemma isOpen_rightCoset (K : OpenSubgroup G) (g : G) : IsOpen (rightCoset K g) :=
  K.isOpen.preimage (continuous_mul_const g⁻¹)

lemma exists_compact_open_right_inv (hG : IsLocallyProfinite G) (f : CcInfty G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ ∀ k ∈ K, rightTrans k f = f := by
  obtain ⟨K₀, hK₀, _⟩ := hG Set.univ Filter.univ_mem
  have hpoint : ∀ x : G, ∃ Kx : OpenSubgroup G, IsCompact (Kx : Set G) ∧
      ∀ k ∈ Kx, f.1 (x * k) = f.1 x := by
    intro x
    have hopen : IsOpen {y : G | f.1 y = f.1 x} := f.2.1.isOpen_fiber (f.1 x)
    have hnhds : (fun g => x * g) ⁻¹' {y : G | f.1 y = f.1 x} ∈ nhds (1 : G) :=
      (hopen.preimage (continuous_const_mul x)).mem_nhds (by simp)
    obtain ⟨Kx, hKx, hsub⟩ := hG _ hnhds
    exact ⟨Kx, hKx, fun k hk => hsub hk⟩
  choose Kx hKx_comp hKx_eq using hpoint
  have hcov : tsupport f.1 ⊆ ⋃ x : G, leftCoset x (Kx x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, self_mem_leftCoset x (Kx x)⟩
  obtain ⟨s, hs⟩ := f.2.2.elim_finite_subcover (fun x : G => leftCoset x (Kx x))
    (fun x => isOpen_leftCoset x (Kx x)) hcov
  let K : OpenSubgroup G := K₀ ⊓ s.inf Kx
  have hK_le₀ : K ≤ K₀ := inf_le_left
  have hK_le : ∀ x ∈ s, K ≤ Kx x := fun x hx => inf_le_right.trans (Finset.inf_le hx)
  have hK_comp : IsCompact (K : Set G) :=
    hK₀.of_isClosed_subset K.isClosed (fun g hg => hK_le₀ hg)
  refine ⟨K, hK_comp, fun k hk => ?_⟩
  apply Subtype.ext; funext y
  change f.1 (y * k) = f.1 y
  by_cases hy : y ∈ ⋃ x ∈ s, leftCoset x (Kx x)
  · rcases Set.mem_iUnion₂.mp hy with ⟨x, hxs, hyx⟩
    rw [mem_leftCoset] at hyx
    have hkx : k ∈ Kx x := hK_le x hxs hk
    have hyk : x⁻¹ * (y * k) ∈ Kx x := by
      rw [← mul_assoc]; exact (Kx x).mul_mem hyx hkx
    have h1 := hKx_eq x (x⁻¹ * (y * k)) hyk
    have h2 := hKx_eq x (x⁻¹ * y) hyx
    rw [mul_inv_cancel_left] at h1 h2
    rw [h1, h2]
  · have hy0 : f.1 y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    have hyk_not : y * k ∉ ⋃ x ∈ s, leftCoset x (Kx x) := by
      intro hyk
      apply hy
      rcases Set.mem_iUnion₂.mp hyk with ⟨x, hxs, hykx⟩
      rw [mem_leftCoset] at hykx
      have hkx : k ∈ Kx x := hK_le x hxs hk
      refine Set.mem_iUnion₂.mpr ⟨x, hxs, ?_⟩
      rw [mem_leftCoset]
      have : x⁻¹ * y = (x⁻¹ * (y * k)) * k⁻¹ := by simp [mul_assoc]
      rw [this]
      exact (Kx x).mul_mem hykx ((Kx x).inv_mem hkx)
    have hyk0 : f.1 (y * k) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyk_not (hs h))
    rw [hy0, hyk0]

lemma exists_compact_open_bi_invariant (hG : IsLocallyProfinite G) (f : CcInfty G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∀ k ∈ K, leftTrans k f = f ∧ rightTrans k f = f := by
  obtain ⟨K₁, hK₁, hR⟩ := exists_compact_open_right_inv hG f
  obtain ⟨K₂, _, hL⟩ := exists_compact_open_right_inv hG (starCc f)
  refine ⟨K₁ ⊓ K₂, hK₁.inter_right K₂.isClosed, fun k hk => ⟨?_, hR k hk.1⟩⟩
  apply Subtype.ext; funext x
  have h := congrArg (fun g : CcInfty G => star (g.1 x⁻¹)) (hL k hk.2)
  simpa [leftTrans, rightTrans, starCc, mul_inv_rev] using h

/-- Indicator function `1_{g K} ∈ C_c^∞(G)` of a left coset of a compact open subgroup `K`. -/
noncomputable def cosetInd (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    CcInfty G := by
  classical
  refine ⟨Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)), ?_, ?_⟩
  · intro s
    by_cases h1 : (1 : ℂ) ∈ s <;> by_cases h0 : (0 : ℂ) ∈ s
    · have : Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) ⁻¹' s = Set.univ := by
        ext x; by_cases hx : x ∈ leftCoset g K
        · simp [hx, h1]
        · simp [hx, h0]
      rw [this]; exact isOpen_univ
    · have : Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) ⁻¹' s = leftCoset g K := by
        ext x; by_cases hx : x ∈ leftCoset g K
        · simp [hx, h1]
        · simp [hx, h0]
      rw [this]; exact isOpen_leftCoset g K
    · have : Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) ⁻¹' s = (leftCoset g K)ᶜ := by
        ext x; by_cases hx : x ∈ leftCoset g K
        · simp [hx, h1]
        · simp [hx, h0]
      rw [this]; exact (isClosed_leftCoset g K).isOpen_compl
    · have : Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) ⁻¹' s = ∅ := by
        ext x; by_cases hx : x ∈ leftCoset g K
        · simp [hx, h1]
        · simp [hx, h0]
      rw [this]; exact isOpen_empty
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_leftCoset g K hK)
      Set.support_indicator_subset

lemma cosetInd_apply (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g x : G) :
    (cosetInd K hK g).1 x = Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) x := rfl

lemma leftTrans_cosetInd (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (h g : G) :
    leftTrans h (cosetInd K hK g) = cosetInd K hK (h * g) := by
  apply Subtype.ext; funext x
  change Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) (h⁻¹ * x) =
    Set.indicator (leftCoset (h * g) K) (fun _ => (1 : ℂ)) x
  have hmem : h⁻¹ * x ∈ leftCoset g K ↔ x ∈ leftCoset (h * g) K := by
    simp only [mem_leftCoset, mul_inv_rev, mul_assoc]
  by_cases hx : x ∈ leftCoset (h * g) K
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

lemma rightTrans_cosetInd_of_mem (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G)
    {k : G} (hk : k ∈ K) : rightTrans k (cosetInd K hK g) = cosetInd K hK g := by
  apply Subtype.ext; funext x
  change Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) (x * k) =
    Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) x
  have hmem : x * k ∈ leftCoset g K ↔ x ∈ leftCoset g K := by
    simp only [mem_leftCoset, ← mul_assoc]
    exact K.mul_mem_cancel_right hk
  by_cases hx : x ∈ leftCoset g K
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

lemma leftTrans_cosetInd_one_of_mem (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {k : G} (hk : k ∈ K) : leftTrans k (cosetInd K hK 1) = cosetInd K hK 1 := by
  rw [leftTrans_cosetInd, mul_one]
  apply Subtype.ext; funext x
  simp only [cosetInd_apply]
  have hmem : x ∈ leftCoset k K ↔ x ∈ leftCoset (1 : G) K := by
    simp only [mem_leftCoset, inv_one, one_mul]
    exact K.mul_mem_cancel_left (K.inv_mem hk)
  by_cases hx : x ∈ leftCoset (1 : G) K
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

omit [IsTopologicalGroup G] in
lemma coset_disjoint_of_ne_mk {K : OpenSubgroup G} {a b : G}
    (hne : (a : G ⧸ K.toSubgroup) ≠ (b : G ⧸ K.toSubgroup)) :
    Disjoint (leftCoset a K) (leftCoset b K) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hne
  rw [QuotientGroup.eq]
  rw [mem_leftCoset] at hxa hxb
  have : a⁻¹ * b = (a⁻¹ * x) * (b⁻¹ * x)⁻¹ := by simp [mul_inv_rev, mul_assoc]
  rw [this]
  exact K.mul_mem hxa (K.inv_mem hxb)

/-- Any right-`K`-invariant `f ∈ C_c^∞(G)` is a finite linear combination of pairwise disjoint
left `K`-coset indicators. -/
lemma eq_finset_sum_cosetInd (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (f : CcInfty G) (hfR : ∀ k ∈ K, rightTrans k f = f) :
    ∃ s : Finset G,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (leftCoset a K) (leftCoset b K)) ∧
      tsupport f.1 ⊆ ⋃ g ∈ s, leftCoset g K ∧
      f = ∑ g ∈ s, f.1 g • cosetInd K hK g := by
  classical
  have hcov : tsupport f.1 ⊆ ⋃ x : G, leftCoset x K :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, self_mem_leftCoset x K⟩
  obtain ⟨t, ht⟩ := f.2.2.elim_finite_subcover (fun x : G => leftCoset x K)
    (fun x => isOpen_leftCoset x K) hcov
  let Q : Finset (G ⧸ K.toSubgroup) := t.image (QuotientGroup.mk : G → G ⧸ K.toSubgroup)
  let s : Finset G := Q.image Quotient.out
  have hmk_inj : Set.InjOn (QuotientGroup.mk : G → G ⧸ K.toSubgroup) (s : Set G) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨qa, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨qb, _, rfl⟩
    have hq : qa = qb := by simpa [Quotient.out_eq] using hab
    rw [hq]
  have hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (leftCoset a K) (leftCoset b K) :=
    fun a ha b hb hne => coset_disjoint_of_ne_mk (fun heq => hne (hmk_inj ha hb heq))
  have hs_cov : tsupport f.1 ⊆ ⋃ g ∈ s, leftCoset g K := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨y, hyt, hyx⟩
    rw [mem_leftCoset] at hyx
    let q : G ⧸ K.toSubgroup := QuotientGroup.mk y
    have hqQ : q ∈ Q := Finset.mem_image_of_mem _ hyt
    have hg : q.out ∈ s := Finset.mem_image_of_mem _ hqQ
    have hrel : (q.out : G ⧸ K.toSubgroup) = (y : G ⧸ K.toSubgroup) := Quotient.out_eq q
    rw [QuotientGroup.eq] at hrel
    refine Set.mem_iUnion₂.mpr ⟨q.out, hg, ?_⟩
    rw [mem_leftCoset]
    have : q.out⁻¹ * x = (q.out⁻¹ * y) * (y⁻¹ * x) := by simp [mul_assoc]
    rw [this]
    exact K.mul_mem hrel hyx
  refine ⟨s, hdisj, hs_cov, ?_⟩
  apply Subtype.ext; funext x
  have hsum : (∑ g ∈ s, f.1 g • cosetInd K hK g).1 x =
      ∑ g ∈ s, f.1 g * (cosetInd K hK g).1 x := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  rw [hsum]
  by_cases hx : ∃ g ∈ s, x ∈ leftCoset g K
  · rcases hx with ⟨g, hgs, hgx⟩
    rw [Finset.sum_eq_single g]
    · have hfk : f.1 x = f.1 g := by
        have h1 := congrArg (fun h : CcInfty G => h.1 g) (hfR (g⁻¹ * x) hgx)
        change f.1 (g * (g⁻¹ * x)) = f.1 g at h1
        rwa [mul_inv_cancel_left] at h1
      rw [hfk, cosetInd_apply, Set.indicator_of_mem hgx, mul_one]
    · intro b hbs hne
      have hnot : x ∉ leftCoset b K := Set.disjoint_left.mp (hdisj g hgs b hbs hne.symm) hgx
      rw [cosetInd_apply, Set.indicator_of_notMem hnot, mul_zero]
    · intro h; exact absurd hgs h
  · push Not at hx
    have h0 : f.1 x = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      rcases Set.mem_iUnion₂.mp (hs_cov h) with ⟨g, hgs, hg⟩
      exact hx g hgs hg)
    rw [h0]; symm
    apply Finset.sum_eq_zero; intro g hgs
    rw [cosetInd_apply, Set.indicator_of_notMem (hx g hgs), mul_zero]

/-- Decompose a compact open subgroup `K` into finitely many pairwise disjoint left cosets
of a smaller compact open subgroup `K' ≤ K`, with representatives inside `K`. -/
lemma exists_finset_left_cosets_in_subgroup {K' K : OpenSubgroup G} (hle : K' ≤ K)
    (hK : IsCompact (K : Set G)) (hK' : IsCompact (K' : Set G)) :
    ∃ t : Finset G, t.Nonempty ∧ (∀ g ∈ t, g ∈ K) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Disjoint (leftCoset a K') (leftCoset b K')) ∧
      cosetInd K hK 1 = ∑ g ∈ t, cosetInd K' hK' g := by
  classical
  have hR : ∀ k ∈ K', rightTrans k (cosetInd K hK 1) = cosetInd K hK 1 :=
    fun k hk => rightTrans_cosetInd_of_mem K hK 1 (hle hk)
  obtain ⟨s, hdisj, _, hsum⟩ := eq_finset_sum_cosetInd K' hK' (cosetInd K hK 1) hR
  let t := s.filter (fun g => g ∈ K)
  have h1 : (cosetInd K hK 1).1 1 = 1 := by
    rw [cosetInd_apply, Set.indicator_of_mem (self_mem_leftCoset 1 K)]
  have hsum_t : cosetInd K hK 1 = ∑ g ∈ t, cosetInd K' hK' g := by
    rw [hsum]
    have hfilt : ∑ g ∈ s, (cosetInd K hK 1).1 g • cosetInd K' hK' g =
        ∑ g ∈ t, (cosetInd K hK 1).1 g • cosetInd K' hK' g := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro g hgs hgt
      have hgnot : g ∉ K := fun hgK => hgt (Finset.mem_filter.mpr ⟨hgs, hgK⟩)
      have h0 : (cosetInd K hK 1).1 g = 0 := by
        rw [cosetInd_apply, Set.indicator_of_notMem]
        intro hmem; rw [mem_leftCoset, inv_one, one_mul] at hmem; exact hgnot hmem
      rw [h0, zero_smul]
    rw [hfilt]
    apply Finset.sum_congr rfl; intro g hgt
    have hgK : g ∈ K := (Finset.mem_filter.mp hgt).2
    have hg1 : (cosetInd K hK 1).1 g = 1 := by
      rw [cosetInd_apply, Set.indicator_of_mem (by rw [mem_leftCoset, inv_one, one_mul]; exact hgK)]
    rw [hg1, one_smul]
  have ht_ne : t.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hsum_t
    have h0 := congrArg (fun f : CcInfty G => f.1 1) hsum_t
    rw [h1] at h0; exact one_ne_zero h0
  exact ⟨t, ht_ne, fun g hg => (Finset.mem_filter.mp hg).2,
    fun a ha b hb hne =>
      hdisj a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) hne,
    hsum_t⟩

end GroupAndCc

section HaarOnly

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulRightInvariant] in
lemma haar_toReal_pos (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    0 < (μ (K : Set G)).toReal :=
  ENNReal.toReal_pos (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩).ne' hK.measure_lt_top.ne

omit [μ.IsMulRightInvariant] in
lemma haar_leftCoset_eq (K : OpenSubgroup G) (g : G) :
    μ (leftCoset g K) = μ (K : Set G) :=
  MeasureTheory.measure_preimage_mul μ g⁻¹ (K : Set G)

omit [μ.IsHaarMeasure] in
lemma haar_rightCoset_eq (K : OpenSubgroup G) (g : G) :
    μ (rightCoset K g) = μ (K : Set G) :=
  MeasureTheory.measure_preimage_mul_right μ g⁻¹ (K : Set G)

omit [μ.IsMulRightInvariant] in
lemma integral_leftCoset_const (K : OpenSubgroup G) (g : G) (c : ℂ) :
    ∫ x, Set.indicator (leftCoset g K) (fun _ => c) x ∂μ =
      ((μ (K : Set G)).toReal : ℂ) * c := by
  rw [integral_indicator_const c (isOpen_leftCoset g K).measurableSet,
    Measure.real, haar_leftCoset_eq μ K g, Complex.real_smul]

omit [μ.IsMulRightInvariant] in
lemma integrable_leftCoset_const (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G)
    (c : ℂ) : Integrable (Set.indicator (leftCoset g K) (fun _ => c)) μ := by
  have hlt : μ (leftCoset g K) < ⊤ := by
    rw [haar_leftCoset_eq]; exact hK.measure_lt_top
  exact (integrableOn_const hlt.ne).integrable_indicator (isOpen_leftCoset g K).measurableSet

/-- The normalized idempotent `e_K = μ(K)⁻¹ 1_K ∈ C_c^∞(G)`. -/
noncomputable def eK (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : CcInfty G :=
  (((μ (K : Set G)).toReal : ℂ)⁻¹) • cosetInd K hK 1

omit [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
lemma eK_left_inv (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    leftTrans k (eK μ K hK) = eK μ K hK := by
  simp [eK, map_smul, leftTrans_cosetInd_one_of_mem K hK hk]

omit [BorelSpace G] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
lemma eK_right_inv (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    rightTrans k (eK μ K hK) = eK μ K hK := by
  simp [eK, map_smul, rightTrans_cosetInd_of_mem K hK 1 hk]

lemma integral_inv_cc (hG : IsLocallyProfinite G) (h : CcInfty G) :
    ∫ x, h.1 x⁻¹ ∂μ = ∫ x, h.1 x ∂μ := by
  obtain ⟨K, hK, hbi⟩ := exists_compact_open_bi_invariant hG h
  obtain ⟨s, _, _, hsum⟩ := eq_finset_sum_cosetInd K hK h (fun k hk => (hbi k hk).2)
  have hfun : h.1 = fun x => ∑ g ∈ s, Set.indicator (leftCoset g K) (fun _ => h.1 g) x := by
    funext x
    have := congrArg (fun f : CcInfty G => f.1 x) hsum
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
    rw [this]
    apply Finset.sum_congr rfl; intro g _
    change h.1 g * Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) x = _
    by_cases hx : x ∈ leftCoset g K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hfun_inv : (fun x => h.1 x⁻¹) =
      fun x => ∑ g ∈ s, Set.indicator (rightCoset K g⁻¹) (fun _ => h.1 g) x := by
    funext x
    have hx := congrFun hfun x⁻¹
    rw [hx]
    apply Finset.sum_congr rfl; intro g _
    have hmem : x⁻¹ ∈ leftCoset g K ↔ x ∈ rightCoset K g⁻¹ := by
      rw [mem_leftCoset, mem_rightCoset, inv_inv]
      constructor
      · intro hx; have := K.inv_mem hx; simpa [mul_inv_rev] using this
      · intro hx; have := K.inv_mem hx; simpa [mul_inv_rev] using this
    by_cases hxr : x ∈ rightCoset K g⁻¹
    · rw [Set.indicator_of_mem (hmem.mpr hxr), Set.indicator_of_mem hxr]
    · rw [Set.indicator_of_notMem (mt hmem.mp hxr), Set.indicator_of_notMem hxr]
  have hintR : ∀ g ∈ s, Integrable (Set.indicator (rightCoset K g⁻¹) (fun _ => h.1 g)) μ := by
    intro g _
    have hlt : μ (rightCoset K g⁻¹) < ⊤ := by
      rw [haar_rightCoset_eq]; exact hK.measure_lt_top
    exact (integrableOn_const hlt.ne).integrable_indicator (isOpen_rightCoset K g⁻¹).measurableSet
  conv_lhs => rw [hfun_inv]
  conv_rhs => rw [hfun]
  rw [integral_finsetSum s hintR,
    integral_finsetSum s (fun g _ => integrable_leftCoset_const μ K hK g (h.1 g))]
  apply Finset.sum_congr rfl; intro g _
  rw [integral_indicator_const _ (isOpen_rightCoset K g⁻¹).measurableSet, Measure.real,
    haar_rightCoset_eq, Complex.real_smul, integral_leftCoset_const μ K]

omit [μ.IsMulRightInvariant] in
lemma integrable_cc (hG : IsLocallyProfinite G) (h : CcInfty G) : Integrable h.1 μ := by
  obtain ⟨K, hK, hbi⟩ := exists_compact_open_bi_invariant hG h
  obtain ⟨s, _, _, hsum⟩ := eq_finset_sum_cosetInd K hK h (fun k hk => (hbi k hk).2)
  have hfun : h.1 = fun x => ∑ g ∈ s, Set.indicator (leftCoset g K) (fun _ => h.1 g) x := by
    funext x
    have := congrArg (fun f : CcInfty G => f.1 x) hsum
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
    rw [this]
    apply Finset.sum_congr rfl; intro g _
    change h.1 g * Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) x = _
    by_cases hx : x ∈ leftCoset g K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [hfun]
  exact integrable_finsetSum s (fun g _ => integrable_leftCoset_const μ K hK g (h.1 g))

omit [μ.IsMulRightInvariant] in
lemma haar_eq_card_mul_of_coset_sum {K' K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hK' : IsCompact (K' : Set G)) (t : Finset G)
    (hsum : cosetInd K hK 1 = ∑ g ∈ t, cosetInd K' hK' g) :
    ((μ (K : Set G)).toReal : ℂ) = (t.card : ℂ) * ((μ (K' : Set G)).toReal : ℂ) := by
  have hfun : ∀ x, (cosetInd K hK 1).1 x = ∑ g ∈ t, (cosetInd K' hK' g).1 x := by
    intro x
    have := congrArg (fun f : CcInfty G => f.1 x) hsum
    rwa [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
  have hint := congrArg (fun F : G → ℂ => ∫ x, F x ∂μ) (funext hfun)
  simp_rw [cosetInd_apply] at hint
  rw [integral_leftCoset_const μ K 1 1, mul_one,
    integral_finsetSum t (fun g _ => integrable_leftCoset_const μ K' hK' g 1)] at hint
  simp_rw [integral_leftCoset_const μ K', mul_one, Finset.sum_const, nsmul_eq_mul] at hint
  exact hint

end HaarOnly

section HaarAndPiOp

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G →* (V ≃ₗᵢ[ℂ] V))

omit [MeasurableSpace G] [BorelSpace G] in
/-- For a smooth vector `v` and `f ∈ C_c^∞(G)`, `g ↦ f(g) ⟨w, π(g) v⟩` lies in `C_c^∞(G)`. -/
lemma inner_mul_mem_cc (hSmooth : IsSmoothRep π) (f : CcInfty G) (v w : V) :
    (fun g => f.1 g * inner ℂ w (π g v)) ∈ CcInfty G := by
  obtain ⟨Kv, _, hv⟩ := hSmooth v
  refine ⟨?_, f.2.2.mul_right⟩
  have hlc : IsLocallyConstant (fun g : G => inner ℂ w (π g v)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(isOpen_leftCoset x Kv).mem_nhds (self_mem_leftCoset x Kv)] with y hy
    rw [mem_leftCoset] at hy
    have hxy : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
    rw [hxy, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hv _ hy]
  exact f.2.1.mul hlc

omit [μ.IsMulRightInvariant] in
lemma exists_piVec_of_coset_decomp (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (f : CcInfty G) (s : Finset G)
    (hsum : f = ∑ g ∈ s, f.1 g • cosetInd K hK g)
    {v : V} (hv : v ∈ fixedSubspace π K) :
    ∀ w : V, inner ℂ w (((μ (K : Set G)).toReal : ℂ) • ∑ g ∈ s, f.1 g • π g v) =
      ∫ x, f.1 x * inner ℂ w (π x v) ∂μ := by
  intro w
  have hfun : (fun x => f.1 x * inner ℂ w (π x v)) =
      fun x => ∑ g ∈ s, Set.indicator (leftCoset g K)
        (fun _ => f.1 g * inner ℂ w (π g v)) x := by
    funext x
    have := congrArg (fun h : CcInfty G => h.1 x) hsum
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
    rw [this, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g _
    change (f.1 g * Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) x) *
      inner ℂ w (π x v) = _
    by_cases hx : x ∈ leftCoset g K
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      have hgx : x = g * (g⁻¹ * x) := (mul_inv_cancel_left g x).symm
      rw [hgx, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hv _ hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, zero_mul]
  rw [hfun, integral_finsetSum s (fun g _ => integrable_leftCoset_const μ K hK g _)]
  simp_rw [integral_leftCoset_const μ K]
  rw [inner_smul_right, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g _
  rw [inner_smul_right]

lemma eq_of_forall_inner_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {u₁ u₂ : W} (h : ∀ w : W, inner ℂ w u₁ = inner ℂ w u₂) : u₁ = u₂ := by
  have h0 : inner ℂ (u₁ - u₂) (u₁ - u₂) = 0 := by
    rw [inner_sub_right, h (u₁ - u₂), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

omit [μ.IsMulRightInvariant] in
lemma piOp_spec (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (f : CcInfty G) :
    ∀ v w : V, inner ℂ w (piOp μ π f v) = ∫ g, f.1 g * inner ℂ w (π g v) ∂μ := by
  have hex : ∃ T : V →ₗ[ℂ] V,
      ∀ v w : V, inner ℂ w (T v) = ∫ g, f.1 g * inner ℂ w (π g v) ∂μ := by
    have hvec : ∀ v : V, ∃ u : V, ∀ w : V, inner ℂ w u = ∫ g, f.1 g * inner ℂ w (π g v) ∂μ := by
      intro v
      obtain ⟨Kf, hKf, hbi⟩ := exists_compact_open_bi_invariant hG f
      obtain ⟨Kv, _, hv⟩ := hSmooth v
      let K := Kf ⊓ Kv
      have hK : IsCompact (K : Set G) := hKf.inter_right Kv.isClosed
      obtain ⟨s, _, _, hsum⟩ := eq_finset_sum_cosetInd K hK f (fun k hk => (hbi k hk.1).2)
      exact ⟨((μ (K : Set G)).toReal : ℂ) • ∑ g ∈ s, f.1 g • π g v,
        exists_piVec_of_coset_decomp μ π K hK f s hsum (fun k hk => hv k hk.2)⟩
    choose u hu using hvec
    refine ⟨{
      toFun := u
      map_add' := fun v₁ v₂ => eq_of_forall_inner_eq fun w => by
        rw [inner_add_right, hu (v₁ + v₂) w, hu v₁ w, hu v₂ w]
        have hi₁ := integrable_cc μ hG ⟨_, inner_mul_mem_cc π hSmooth f v₁ w⟩
        have hi₂ := integrable_cc μ hG ⟨_, inner_mul_mem_cc π hSmooth f v₂ w⟩
        rw [← integral_add hi₁ hi₂]
        congr 1; funext g; rw [map_add, inner_add_right, mul_add]
      map_smul' := fun c v => eq_of_forall_inner_eq fun w => by
        rw [RingHom.id_apply, inner_smul_right, hu (c • v) w, hu v w, ← integral_const_mul]
        congr 1; funext g; rw [map_smul, inner_smul_right]; ring
    }, hu⟩
  exact Classical.epsilon_spec hex

omit [μ.IsMulRightInvariant] in
lemma piOp_eq_of_coset_decomp (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (f : CcInfty G) (s : Finset G)
    (hsum : f = ∑ g ∈ s, f.1 g • cosetInd K hK g) {v : V} (hv : v ∈ fixedSubspace π K) :
    piOp μ π f v = ((μ (K : Set G)).toReal : ℂ) • ∑ g ∈ s, f.1 g • π g v :=
  eq_of_forall_inner_eq fun w =>
    (piOp_spec μ π hG hSmooth f v w).trans
      (exists_piVec_of_coset_decomp μ π K hK f s hsum hv w).symm

omit [μ.IsMulRightInvariant] in
lemma piOp_add (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (f₁ f₂ : CcInfty G) :
    piOp μ π (f₁ + f₂) = piOp μ π f₁ + piOp μ π f₂ := by
  ext v; apply eq_of_forall_inner_eq; intro w
  rw [LinearMap.add_apply, inner_add_right, piOp_spec μ π hG hSmooth, piOp_spec μ π hG hSmooth,
    piOp_spec μ π hG hSmooth]
  have hi₁ := integrable_cc μ hG ⟨_, inner_mul_mem_cc π hSmooth f₁ v w⟩
  have hi₂ := integrable_cc μ hG ⟨_, inner_mul_mem_cc π hSmooth f₂ v w⟩
  rw [← integral_add hi₁ hi₂]
  congr 1; funext g; change (f₁.1 g + f₂.1 g) * _ = _; ring

omit [μ.IsMulRightInvariant] in
lemma piOp_smul (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (c : ℂ) (f : CcInfty G) :
    piOp μ π (c • f) = c • piOp μ π f := by
  ext v; apply eq_of_forall_inner_eq; intro w
  rw [LinearMap.smul_apply, inner_smul_right, piOp_spec μ π hG hSmooth, piOp_spec μ π hG hSmooth,
    ← integral_const_mul]
  congr 1; funext g; change (c * f.1 g) * _ = _; ring

omit [μ.IsMulRightInvariant] in
lemma piOp_zero (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) :
    piOp μ π (0 : CcInfty G) = 0 := by
  ext v; apply eq_of_forall_inner_eq; intro w
  rw [LinearMap.zero_apply, inner_zero_right, piOp_spec μ π hG hSmooth]
  simp

omit [μ.IsMulRightInvariant] in
lemma piOp_finset_sum {ι : Type*} (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (s : Finset ι) (F : ι → CcInfty G) :
    piOp μ π (∑ i ∈ s, F i) = ∑ i ∈ s, piOp μ π (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piOp_zero μ π hG hSmooth]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, piOp_add μ π hG hSmooth, ih]

omit [μ.IsMulRightInvariant] in
lemma piOp_leftTrans (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (h : G)
    (f : CcInfty G) (v : V) :
    piOp μ π (leftTrans h f) v = π h (piOp μ π f v) := by
  apply eq_of_forall_inner_eq; intro w
  have hunit : inner ℂ w (π h (piOp μ π f v)) = inner ℂ (π h⁻¹ w) (piOp μ π f v) := by
    have := (π h).inner_map_map (π h⁻¹ w) (piOp μ π f v)
    simpa [← map_mul] using this
  rw [hunit, piOp_spec μ π hG hSmooth, piOp_spec μ π hG hSmooth]
  change ∫ g, f.1 (h⁻¹ * g) * inner ℂ w (π g v) ∂μ = _
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => f.1 (h⁻¹ * g) * inner ℂ w (π g v)) h]
  congr 1; funext g
  rw [inv_mul_cancel_left]
  congr 1
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have := (π h).inner_map_map (π h⁻¹ w) (π g v)
  simpa [← map_mul] using this

lemma piOp_rightTrans (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (h : G)
    (f : CcInfty G) (v : V) :
    piOp μ π (rightTrans h f) v = piOp μ π f (π h⁻¹ v) := by
  apply eq_of_forall_inner_eq; intro w
  rw [piOp_spec μ π hG hSmooth, piOp_spec μ π hG hSmooth]
  change ∫ g, f.1 (g * h) * inner ℂ w (π g v) ∂μ = _
  rw [← integral_mul_right_eq_self (μ := μ) (fun g => f.1 (g * h) * inner ℂ w (π g v)) h⁻¹]
  congr 1; funext g
  simp [map_mul]

lemma piOp_starCc_adj (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (f : CcInfty G) (v w : V) :
    inner ℂ (piOp μ π (starCc f) w) v = inner ℂ w (piOp μ π f v) := by
  rw [← inner_conj_symm (piOp μ π (starCc f) w) v, piOp_spec μ π hG hSmooth,
    piOp_spec μ π hG hSmooth]
  have hconj : starRingEnd ℂ (∫ g, (starCc f).1 g * inner ℂ v (π g w) ∂μ) =
      ∫ g, starRingEnd ℂ ((starCc f).1 g * inner ℂ v (π g w)) ∂μ :=
    (integral_conj (μ := μ)).symm
  rw [hconj]
  have hsimp : (fun g => starRingEnd ℂ ((starCc f).1 g * inner ℂ v (π g w))) =
      fun g => f.1 g⁻¹ * inner ℂ w (π g⁻¹ v) := by
    funext g
    simp only [starCc, map_mul, starRingEnd_apply, star_star]
    congr 1
    rw [← starRingEnd_apply, inner_conj_symm]
    have := (π g⁻¹).inner_map_map (π g w) v
    simpa [← map_mul] using this.symm
  rw [hsimp]
  exact integral_inv_cc μ hG ⟨_, inner_mul_mem_cc π hSmooth f v w⟩

omit [μ.IsMulRightInvariant] in
lemma piOp_range_le_fixed (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (f : CcInfty G) (hfL : ∀ k ∈ K, leftTrans k f = f) :
    LinearMap.range (piOp μ π f) ≤ fixedSubspace π K := by
  rintro _ ⟨v, rfl⟩ k hk
  rw [← piOp_leftTrans μ π hG hSmooth, hfL k hk]

omit [μ.IsMulRightInvariant] in
lemma piOp_cosetInd_one_of_mem (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : V} (hv : v ∈ fixedSubspace π K) :
    piOp μ π (cosetInd K hK 1) v = ((μ (K : Set G)).toReal : ℂ) • v := by
  have h1 : (cosetInd K hK 1).1 1 = 1 := by
    rw [cosetInd_apply, Set.indicator_of_mem (self_mem_leftCoset 1 K)]
  have hsum : cosetInd K hK 1 = ∑ g ∈ ({1} : Finset G),
      (cosetInd K hK 1).1 g • cosetInd K hK g := by
    simp [h1]
  rw [piOp_eq_of_coset_decomp μ π hG hSmooth K hK _ {1} hsum hv]
  simp [h1]

omit [μ.IsMulRightInvariant] in
lemma piOp_eK_of_mem (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : V} (hv : v ∈ fixedSubspace π K) :
    piOp μ π (eK μ K hK) v = v := by
  rw [eK, piOp_smul μ π hG hSmooth, LinearMap.smul_apply,
    piOp_cosetInd_one_of_mem μ π hG hSmooth K hK hv, smul_smul]
  have hpos : ((μ (K : Set G)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K hK).ne'
  rw [inv_mul_cancel₀ hpos, one_smul]

omit [μ.IsMulRightInvariant] in
lemma piOp_eK_mem_fixed (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    piOp μ π (eK μ K hK) v ∈ fixedSubspace π K :=
  piOp_range_le_fixed μ π hG hSmooth K (eK μ K hK) (fun _ hk => eK_left_inv μ K hK hk) ⟨v, rfl⟩

omit [μ.IsMulRightInvariant] in
/-- For any smooth `v` fixed by `K' ≤ K`, `π(e_K) v` is a finite average `|t|⁻¹ ∑_{g ∈ t} π(g) v`
with `t ⊆ K`. -/
lemma piOp_eK_eq_finite_avg (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    {K' K : OpenSubgroup G} (hle : K' ≤ K) (hK : IsCompact (K : Set G))
    (hK' : IsCompact (K' : Set G)) {v : V} (hv : v ∈ fixedSubspace π K') :
    ∃ t : Finset G, t.Nonempty ∧ (∀ g ∈ t, g ∈ K) ∧
      piOp μ π (eK μ K hK) v = ((t.card : ℂ)⁻¹) • ∑ g ∈ t, π g v := by
  obtain ⟨t, ht_ne, htK, _, hsum⟩ := exists_finset_left_cosets_in_subgroup hle hK hK'
  have hcard : ((μ (K : Set G)).toReal : ℂ) = (t.card : ℂ) * ((μ (K' : Set G)).toReal : ℂ) :=
    haar_eq_card_mul_of_coset_sum μ hK hK' t hsum
  have hpi : piOp μ π (cosetInd K hK 1) v = ((μ (K' : Set G)).toReal : ℂ) • ∑ g ∈ t, π g v := by
    rw [hsum, piOp_finset_sum μ π hG hSmooth, LinearMap.sum_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [← mul_one g, ← leftTrans_cosetInd K' hK' g 1, piOp_leftTrans μ π hG hSmooth,
      piOp_cosetInd_one_of_mem μ π hG hSmooth K' hK' hv, map_smul, mul_one]
  refine ⟨t, ht_ne, htK, ?_⟩
  rw [eK, piOp_smul μ π hG hSmooth, LinearMap.smul_apply, hpi, smul_smul, hcard, mul_inv]
  have hpos : ((μ (K' : Set G)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K' hK').ne'
  rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]

omit [μ.IsMulRightInvariant] in
/-- Hecke convolution: composition of two bi-`K`-invariant operators is bi-`K`-invariant. -/
lemma exists_bi_inv_comp (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (f₁ f₂ : CcInfty G)
    (h₁ : ∀ k ∈ K, leftTrans k f₁ = f₁ ∧ rightTrans k f₁ = f₁)
    (h₂ : ∀ k ∈ K, leftTrans k f₂ = f₂ ∧ rightTrans k f₂ = f₂) :
    ∃ f₃ : CcInfty G, (∀ k ∈ K, leftTrans k f₃ = f₃ ∧ rightTrans k f₃ = f₃) ∧
      piOp μ π f₃ = (piOp μ π f₁).comp (piOp μ π f₂) := by
  obtain ⟨s, _, _, hsum₁⟩ := eq_finset_sum_cosetInd K hK f₁ (fun k hk => (h₁ k hk).2)
  let f₃ : CcInfty G := ((μ (K : Set G)).toReal : ℂ) • ∑ g ∈ s, f₁.1 g • leftTrans g f₂
  have hf₃_int : ∀ x : G, f₃.1 x = ∫ y, f₁.1 y * f₂.1 (y⁻¹ * x) ∂μ := by
    intro x
    have hfun : (fun y => f₁.1 y * f₂.1 (y⁻¹ * x)) =
        fun y => ∑ g ∈ s, Set.indicator (leftCoset g K)
          (fun _ => f₁.1 g * f₂.1 (g⁻¹ * x)) y := by
      funext y
      have := congrArg (fun f : CcInfty G => f.1 y) hsum₁
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
      rw [this, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _
      change (f₁.1 g * Set.indicator (leftCoset g K) (fun _ => (1 : ℂ)) y) *
        f₂.1 (y⁻¹ * x) = _
      by_cases hy : y ∈ leftCoset g K
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
        have hgy : y = g * (g⁻¹ * y) := (mul_inv_cancel_left g y).symm
        have hf₂L : f₂.1 ((g⁻¹ * y)⁻¹ * (g⁻¹ * x)) = f₂.1 (g⁻¹ * x) :=
          congrArg (fun f : CcInfty G => f.1 (g⁻¹ * x)) (h₂ (g⁻¹ * y) hy).1
        rw [hgy, mul_inv_rev, mul_assoc, hf₂L]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]
    rw [hfun, integral_finsetSum s (fun g _ => integrable_leftCoset_const μ K hK g _)]
    simp_rw [integral_leftCoset_const μ K, ← Finset.mul_sum]
    change ((μ (K : Set G)).toReal : ℂ) * (∑ g ∈ s, f₁.1 g • leftTrans g f₂).1 x = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  refine ⟨f₃, fun k hk => ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext; funext x
    change f₃.1 (k⁻¹ * x) = f₃.1 x
    rw [hf₃_int, hf₃_int]
    rw [← integral_mul_left_eq_self (μ := μ)
      (fun y => f₁.1 y * f₂.1 (y⁻¹ * (k⁻¹ * x))) k⁻¹]
    congr 1; funext y
    have hf₁L : f₁.1 (k⁻¹ * y) = f₁.1 y := congrArg (fun f : CcInfty G => f.1 y) (h₁ k hk).1
    rw [hf₁L, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc k k⁻¹ x, mul_inv_cancel, one_mul]
  · simp only [f₃, map_smul, map_sum]
    congr 1; apply Finset.sum_congr rfl; intro g _
    apply Subtype.ext; funext x
    change f₁.1 g * f₂.1 (g⁻¹ * (x * k)) = f₁.1 g * f₂.1 (g⁻¹ * x)
    have hf₂R : f₂.1 ((g⁻¹ * x) * k) = f₂.1 (g⁻¹ * x) :=
      congrArg (fun f : CcInfty G => f.1 (g⁻¹ * x)) (h₂ k hk).2
    rw [← mul_assoc, hf₂R]
  · ext v
    have hw : piOp μ π f₂ v ∈ fixedSubspace π K :=
      piOp_range_le_fixed μ π hG hSmooth K f₂ (fun k hk => (h₂ k hk).1) ⟨v, rfl⟩
    rw [LinearMap.comp_apply, piOp_eq_of_coset_decomp μ π hG hSmooth K hK f₁ s hsum₁ hw]
    simp only [f₃, piOp_smul μ π hG hSmooth, piOp_finset_sum μ π hG hSmooth,
      LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1; apply Finset.sum_congr rfl; intro g _
    rw [piOp_leftTrans μ π hG hSmooth]

omit [μ.IsMulRightInvariant] in
/-- Double-coset operator: for any `g : G`, `P_K ∘ π(g) ∘ P_K` is realized by a bi-`K`-invariant
function in `C_c^∞(G)`. -/
lemma exists_bi_inv_proj_pi (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (g : G) :
    ∃ fg : CcInfty G, (∀ k ∈ K, leftTrans k fg = fg ∧ rightTrans k fg = fg) ∧
      ∀ v ∈ fixedSubspace π K, piOp μ π fg v = piOp μ π (eK μ K hK) (π g v) := by
  let Kg := conjOpenSubgroup g K
  let K' := K ⊓ Kg
  have hK'_comp : IsCompact (K' : Set G) := hK.inter_right Kg.isClosed
  obtain ⟨t, _, _, _, hsum⟩ := exists_finset_left_cosets_in_subgroup inf_le_left hK hK'_comp
  have hcard : ((μ (K : Set G)).toReal : ℂ) = (t.card : ℂ) * ((μ (K' : Set G)).toReal : ℂ) :=
    haar_eq_card_mul_of_coset_sum μ hK hK'_comp t hsum
  let fg : CcInfty G := ((t.card : ℂ)⁻¹) • ∑ k ∈ t, leftTrans (k * g) (eK μ K hK)
  have hfg_int : ∀ x : G, fg.1 x =
      ((μ (K : Set G)).toReal : ℂ)⁻¹ *
        ∫ y, (cosetInd K hK 1).1 y * (eK μ K hK).1 (g⁻¹ * (y⁻¹ * x)) ∂μ := by
    intro x
    have hfun : (fun y => (cosetInd K hK 1).1 y * (eK μ K hK).1 (g⁻¹ * (y⁻¹ * x))) =
        fun y => ∑ k ∈ t, Set.indicator (leftCoset k K')
          (fun _ => (eK μ K hK).1 (g⁻¹ * (k⁻¹ * x))) y := by
      funext y
      have := congrArg (fun f : CcInfty G => f.1 y) hsum
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at this
      rw [this, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      change Set.indicator (leftCoset k K') (fun _ => (1 : ℂ)) y * _ = _
      by_cases hy : y ∈ leftCoset k K'
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
        have hky : y = k * (k⁻¹ * y) := (mul_inv_cancel_left k y).symm
        have hgkg : g⁻¹ * (k⁻¹ * y) * g ∈ K :=
          (congrArg (· ∈ K) (congrArg (g⁻¹ * (k⁻¹ * y) * ·) (inv_inv g))).mp hy.2
        have hleft := congrArg (fun f : CcInfty G => f.1 (g⁻¹ * (k⁻¹ * x)))
          (eK_left_inv μ K hK hgkg)
        have heq : g⁻¹ * (y⁻¹ * x) = (g⁻¹ * (k⁻¹ * y) * g)⁻¹ * (g⁻¹ * (k⁻¹ * x)) := by
          rw [hky]; simp [mul_inv_rev, mul_assoc]
        rw [heq]; exact hleft
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [hfun, integral_finsetSum t (fun k _ => integrable_leftCoset_const μ K' hK'_comp k _)]
    simp_rw [integral_leftCoset_const μ K', ← Finset.mul_sum, ← mul_assoc, hcard, mul_inv]
    have hpos : ((μ (K' : Set G)).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K' hK'_comp).ne'
    have hcancel : (t.card : ℂ)⁻¹ * ((μ (K' : Set G)).toReal : ℂ)⁻¹ *
        ((μ (K' : Set G)).toReal : ℂ) = (t.card : ℂ)⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]
    rw [hcancel]
    change ((t.card : ℂ)⁻¹) * (∑ k ∈ t, leftTrans (k * g) (eK μ K hK)).1 x = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    congr 1; apply Finset.sum_congr rfl; intro k _
    change (eK μ K hK).1 ((k * g)⁻¹ * x) = _
    rw [mul_inv_rev, mul_assoc]
  refine ⟨fg, fun k hk => ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext; funext x
    change fg.1 (k⁻¹ * x) = fg.1 x
    rw [hfg_int, hfg_int]; congr 1
    rw [← integral_mul_left_eq_self (μ := μ)
      (fun y => (cosetInd K hK 1).1 y * (eK μ K hK).1 (g⁻¹ * (y⁻¹ * (k⁻¹ * x)))) k⁻¹]
    congr 1; funext y
    have h1L : (cosetInd K hK 1).1 (k⁻¹ * y) = (cosetInd K hK 1).1 y :=
      congrArg (fun f : CcInfty G => f.1 y) (leftTrans_cosetInd_one_of_mem K hK hk)
    rw [h1L, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc k k⁻¹ x, mul_inv_cancel, one_mul]
  · simp only [fg, map_smul, map_sum]
    congr 1; apply Finset.sum_congr rfl; intro k₁ _
    apply Subtype.ext; funext x
    change (eK μ K hK).1 ((k₁ * g)⁻¹ * (x * k)) = (eK μ K hK).1 ((k₁ * g)⁻¹ * x)
    have hR := congrArg (fun f : CcInfty G => f.1 ((k₁ * g)⁻¹ * x)) (eK_right_inv μ K hK hk)
    rw [← mul_assoc]; exact hR
  · intro v hv
    have hgv : π g v ∈ fixedSubspace π K' := by
      intro k' hk'
      have hgkg : g⁻¹ * k' * g ∈ K :=
        (congrArg (· ∈ K) (congrArg (g⁻¹ * k' * ·) (inv_inv g))).mp hk'.2
      calc π k' (π g v) = π (k' * g) v := by rw [map_mul]; rfl
        _ = π (g * (g⁻¹ * k' * g)) v := by simp [mul_assoc]
        _ = π g (π (g⁻¹ * k' * g) v) := by rw [map_mul]; rfl
        _ = π g v := by rw [hv _ hgkg]
    have hpi_eK : piOp μ π (eK μ K hK) (π g v) =
        ((t.card : ℂ)⁻¹) • ∑ k ∈ t, π k (π g v) := by
      have h1 : piOp μ π (cosetInd K hK 1) (π g v) =
          ((μ (K' : Set G)).toReal : ℂ) • ∑ k ∈ t, π k (π g v) := by
        rw [hsum, piOp_finset_sum μ π hG hSmooth, LinearMap.sum_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [← mul_one k, ← leftTrans_cosetInd K' hK'_comp k 1, piOp_leftTrans μ π hG hSmooth,
          piOp_cosetInd_one_of_mem μ π hG hSmooth K' hK'_comp hgv, map_smul, mul_one]
      rw [eK, piOp_smul μ π hG hSmooth, LinearMap.smul_apply, h1, smul_smul, hcard, mul_inv]
      have hpos : ((μ (K' : Set G)).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K' hK'_comp).ne'
      rw [mul_assoc, inv_mul_cancel₀ hpos, mul_one]
    rw [hpi_eK]
    simp only [fg, piOp_smul μ π hG hSmooth, piOp_finset_sum μ π hG hSmooth,
      LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1; apply Finset.sum_congr rfl; intro k _
    rw [piOp_leftTrans μ π hG hSmooth, piOp_eK_of_mem μ π hG hSmooth K hK hv, map_mul]
    rfl

end HaarAndPiOp

section IsoAndSurj

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G →* (V ≃ₗᵢ[ℂ] V))

/-- The canonical `G`-equivariant linear map `V → SmoothHomG π`, `v ↦ (f ↦ π(f) v)`. -/
noncomputable def vecToSmoothHom (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) :
    V →ₗ[ℂ] SmoothHomG π where
  toFun v :=
    ⟨⟨{ toFun := fun f => piOp μ π f v
        map_add' := fun f₁ f₂ => by rw [piOp_add μ π hG hSmooth]; rfl
        map_smul' := fun c f => by rw [piOp_smul μ π hG hSmooth]; rfl },
      fun g f => piOp_leftTrans μ π hG hSmooth g f v⟩,
      by
        obtain ⟨K, hK, hv⟩ := hSmooth v
        refine Or.inr ⟨K, hK, fun k hk => ?_⟩
        apply Subtype.ext; ext f
        change piOp μ π (rightTrans k⁻¹ f) v = piOp μ π f v
        rw [piOp_rightTrans μ π hG hSmooth, inv_inv, hv k hk]⟩
  map_add' v₁ v₂ := by apply Subtype.ext; apply Subtype.ext; ext f; exact map_add (piOp μ π f) v₁ v₂
  map_smul' c v := by apply Subtype.ext; apply Subtype.ext; ext f; exact map_smul (piOp μ π f) c v

lemma vecToSmoothHom_equivariant (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (h : G) (v : V) :
    rightActSmoothHom π h (vecToSmoothHom μ π hG hSmooth v) =
      vecToSmoothHom μ π hG hSmooth (π h v) := by
  apply Subtype.ext; apply Subtype.ext; ext f
  change piOp μ π (rightTrans h⁻¹ f) v = piOp μ π f (π h v)
  rw [piOp_rightTrans μ π hG hSmooth, inv_inv]

lemma vecToSmoothHom_bijective (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) :
    Function.Bijective (vecToSmoothHom μ π hG hSmooth) := by
  constructor
  · intro v₁ v₂ h
    have h0 : vecToSmoothHom μ π hG hSmooth (v₁ - v₂) = 0 := by
      rw [map_sub, h, sub_self]
    obtain ⟨K, hK, hv⟩ := hSmooth (v₁ - v₂)
    have hev : (vecToSmoothHom μ π hG hSmooth (v₁ - v₂)).1.1 (eK μ K hK) = 0 := by
      rw [h0]; rfl
    change piOp μ π (eK μ K hK) (v₁ - v₂) = 0 at hev
    rw [piOp_eK_of_mem μ π hG hSmooth K hK hv] at hev
    exact sub_eq_zero.mp hev
  · intro l
    rcases l.2 with h0 | ⟨K, hK, hfix⟩
    · refine ⟨0, ?_⟩
      apply Subtype.ext; rw [map_zero]; exact h0.symm
    · let v : V := l.1.1 (eK μ K hK)
      have hv : v ∈ fixedSubspace π K := by
        intro k hk
        change π k (l.1.1 (eK μ K hK)) = l.1.1 (eK μ K hK)
        rw [← l.1.2 k (eK μ K hK), eK_left_inv μ K hK hk]
      refine ⟨v, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext f
      change piOp μ π f v = l.1.1 f
      obtain ⟨Kf, hKf, hbi⟩ := exists_compact_open_bi_invariant hG f
      let K' := K ⊓ Kf
      have hK' : IsCompact (K' : Set G) := hK.inter_right Kf.isClosed
      obtain ⟨s, _, _, hsum⟩ := eq_finset_sum_cosetInd K' hK' f (fun k hk => (hbi k hk.2).2)
      have hbase : piOp μ π (cosetInd K' hK' 1) v = l.1.1 (cosetInd K' hK' 1) := by
        obtain ⟨t, ht_ne, htK, _, hcos⟩ :=
          exists_finset_left_cosets_in_subgroup inf_le_left hK hK'
        have hcard : ((μ (K : Set G)).toReal : ℂ) =
            (t.card : ℂ) * ((μ (K' : Set G)).toReal : ℂ) :=
          haar_eq_card_mul_of_coset_sum μ hK hK' t hcos
        have hright_cos : cosetInd K hK 1 = ∑ g ∈ t, rightTrans g (cosetInd K' hK' 1) := by
          apply Subtype.ext; funext x
          have hx := congrArg (fun h : CcInfty G => h.1 x⁻¹) hcos
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at hx
          have hL : (cosetInd K hK 1).1 x⁻¹ = (cosetInd K hK 1).1 x := by
            simp only [cosetInd_apply]
            have hmem : x⁻¹ ∈ leftCoset (1 : G) K ↔ x ∈ leftCoset (1 : G) K := by
              simp only [mem_leftCoset, inv_one, one_mul, inv_mem_iff]
            by_cases hxm : x ∈ leftCoset (1 : G) K
            · rw [Set.indicator_of_mem (hmem.mpr hxm), Set.indicator_of_mem hxm]
            · rw [Set.indicator_of_notMem (mt hmem.mp hxm), Set.indicator_of_notMem hxm]
          rw [hL] at hx
          rw [hx, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          apply Finset.sum_congr rfl; intro g _
          change Set.indicator (leftCoset g K') (fun _ => (1 : ℂ)) x⁻¹ =
            Set.indicator (leftCoset (1 : G) K') (fun _ => (1 : ℂ)) (x * g)
          have hmem : x⁻¹ ∈ leftCoset g K' ↔ x * g ∈ leftCoset (1 : G) K' := by
            simp only [mem_leftCoset, inv_one, one_mul]
            constructor
            · intro h; have := K'.inv_mem h; simpa [mul_inv_rev] using this
            · intro h; have := K'.inv_mem h; simpa [mul_inv_rev] using this
          by_cases hxm : x * g ∈ leftCoset (1 : G) K'
          · rw [Set.indicator_of_mem (hmem.mpr hxm), Set.indicator_of_mem hxm]
          · rw [Set.indicator_of_notMem (mt hmem.mp hxm), Set.indicator_of_notMem hxm]
        have hlK : l.1.1 (cosetInd K hK 1) = (t.card : ℂ) • l.1.1 (cosetInd K' hK' 1) := by
          rw [hright_cos, map_sum]
          have heq : ∀ g ∈ t, l.1.1 (rightTrans g (cosetInd K' hK' 1)) =
              l.1.1 (cosetInd K' hK' 1) := by
            intro g hgt
            have hgK : g⁻¹ ∈ K := K.inv_mem (htK g hgt)
            have := congrArg (fun m : HomG π => m.1 (cosetInd K' hK' 1)) (hfix g⁻¹ hgK)
            simpa [rightActHom] using this
          rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.cast_smul_eq_nsmul]
        have hv' : v ∈ fixedSubspace π K' := fun k hk => hv k hk.1
        rw [piOp_cosetInd_one_of_mem μ π hG hSmooth K' hK' hv']
        have hposK : ((μ (K : Set G)).toReal : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (haar_toReal_pos μ K hK).ne'
        have hposT : (t.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne.card_pos.ne'
        have hv_eq : ((μ (K : Set G)).toReal : ℂ) • v = l.1.1 (cosetInd K hK 1) := by
          change ((μ (K : Set G)).toReal : ℂ) • l.1.1 (eK μ K hK) = _
          rw [eK, map_smul, smul_smul, mul_inv_cancel₀ hposK, one_smul]
        have hmul : (t.card : ℂ) • (((μ (K' : Set G)).toReal : ℂ) • v) =
            (t.card : ℂ) • l.1.1 (cosetInd K' hK' 1) := by
          rw [smul_smul, ← hcard, hv_eq, hlK]
        have := congrArg (((t.card : ℂ)⁻¹) • ·) hmul
        simpa [smul_smul, inv_mul_cancel₀ hposT] using this
      rw [hsum, piOp_finset_sum μ π hG hSmooth, LinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [piOp_smul μ π hG hSmooth, LinearMap.smul_apply, map_smul,
        ← mul_one g, ← leftTrans_cosetInd K' hK' g 1, piOp_leftTrans μ π hG hSmooth, l.1.2, hbase]

end IsoAndSurj

section EvalAndPhi

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G →* (V ≃ₗᵢ[ℂ] V))

/-- `evalTensor π` is always injective over the field `ℂ`. -/
lemma evalTensor_injective : Function.Injective (evalTensor π) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset x
  let W : Submodule ℂ V := Submodule.span ℂ ((s.image Prod.snd : Finset V) : Set V)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let b := Module.finBasis ℂ W
  have hmemW : ∀ p ∈ s, p.2 ∈ W := fun p hp =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hp))
  let coeff : HomGStar π × V → Fin (Module.finrank ℂ W) → ℂ := fun p j =>
    if h : p.2 ∈ W then b.repr ⟨p.2, h⟩ j else 0
  let β : Fin (Module.finrank ℂ W) → HomGStar π := fun j => ∑ p ∈ s, coeff p j • p.1
  have hx_eq : (∑ p ∈ s, p.1 ⊗ₜ[ℂ] p.2) = ∑ j, β j ⊗ₜ[ℂ] (b j : V) := by
    have hterm : ∀ p ∈ s, p.1 ⊗ₜ[ℂ] p.2 = ∑ j, (coeff p j • p.1) ⊗ₜ[ℂ] (b j : V) := by
      intro p hp
      have hpW : p.2 ∈ W := hmemW p hp
      have hsum : p.2 = ∑ j, coeff p j • (b j : V) := by
        have hb := congrArg (Subtype.val : W → V) (b.sum_repr ⟨p.2, hpW⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at hb
        simpa [coeff, hpW] using hb.symm
      conv_lhs => rw [hsum, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [smul_tmul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [TensorProduct.sum_tmul]
  rw [hx_eq] at hx ⊢
  have hβ0 : ∀ j, β j = 0 := by
    intro j
    apply Subtype.ext; ext l
    have hzl : (∑ i, (β i).1 l • b i : W) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have hl : evalTensor π (∑ i, β i ⊗ₜ[ℂ] (b i : V)) l = 0 := by rw [hx]; rfl
      rw [map_sum, LinearMap.sum_apply] at hl
      exact hl
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (β i).1 l) hzl j
  simp [hβ0]

/-- Existence of the canonical map `Φ : CcInfty G →ₗ[ℂ] HomGStar π ⊗[ℂ] V`. -/
lemma exists_canonical_Phi (hG : IsLocallyProfinite G) (hAdm : IsAdmissibleRep π) :
    ∃ Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V), (evalTensor π).comp Φ = evalCc π := by
  have hmem : ∀ f : CcInfty G, ∃ y : HomGStar π ⊗[ℂ] V, evalTensor π y = evalCc π f := by
    intro f
    obtain ⟨K, hK, hbi⟩ := exists_compact_open_bi_invariant hG f
    have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
    let b := Module.finBasis ℂ (fixedSubspace π K)
    have hval_mem : ∀ l : SmoothHomG π, l.1.1 f ∈ fixedSubspace π K := by
      intro l k hk
      rw [← l.1.2 k f, (hbi k hk).1]
    let αi : Fin (Module.finrank ℂ (fixedSubspace π K)) → HomGStar π := fun i =>
      ⟨{ toFun := fun l => b.repr ⟨l.1.1 f, hval_mem l⟩ i
         map_add' := fun l₁ l₂ => by
           have : (⟨(l₁ + l₂).1.1 f, hval_mem (l₁ + l₂)⟩ : fixedSubspace π K) =
               ⟨l₁.1.1 f, hval_mem l₁⟩ + ⟨l₂.1.1 f, hval_mem l₂⟩ := rfl
           rw [this, map_add, Finsupp.add_apply]
         map_smul' := fun c l => by
           have : (⟨(c • l).1.1 f, hval_mem (c • l)⟩ : fixedSubspace π K) =
               c • ⟨l.1.1 f, hval_mem l⟩ := rfl
           rw [this, map_smul, Finsupp.smul_apply]; rfl },
        Or.inr ⟨K, hK, fun k hk l => by
          have hEq : (⟨(rightActSmoothHom π k l).1.1 f,
              hval_mem (rightActSmoothHom π k l)⟩ : fixedSubspace π K) =
              ⟨l.1.1 f, hval_mem l⟩ :=
            Subtype.ext (congrArg l.1.1 (hbi k⁻¹ (K.inv_mem hk)).2)
          exact congrArg (fun z => b.repr z i) hEq⟩⟩
    refine ⟨∑ i, αi i ⊗ₜ[ℂ] (b i : V), ?_⟩
    ext l
    rw [map_sum, LinearMap.sum_apply]
    change ∑ i, (b.repr ⟨l.1.1 f, hval_mem l⟩ i) • (b i : V) = l.1.1 f
    have hsum := congrArg (Subtype.val : fixedSubspace π K → V) (b.sum_repr ⟨l.1.1 f, hval_mem l⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at hsum
    exact hsum
  choose φ hφ using hmem
  refine ⟨{
    toFun := φ
    map_add' := fun f₁ f₂ => evalTensor_injective π (by rw [map_add, hφ, hφ, hφ, map_add])
    map_smul' := fun c f => evalTensor_injective π (by simp [hφ])
  }, LinearMap.ext hφ⟩

lemma phi_equivariant (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V))
    (hΦ : (evalTensor π).comp Φ = evalCc π) (g : G) (f : CcInfty G) :
    Φ (leftTrans g f) = tensorLeftAct π g (Φ f) := by
  apply evalTensor_injective π
  have hcomm : ∀ y : HomGStar π ⊗[ℂ] V, ∀ l : SmoothHomG π,
      evalTensor π (tensorLeftAct π g y) l = π g (evalTensor π y l) := by
    intro y l
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul α v =>
      change α.1 l • π g v = π g (α.1 l • v)
      exact (map_smul (π g) _ _).symm
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
  ext l
  rw [hcomm]
  have h1 : evalTensor π (Φ (leftTrans g f)) = evalCc π (leftTrans g f) :=
    LinearMap.congr_fun hΦ (leftTrans g f)
  have h2 : evalTensor π (Φ f) = evalCc π f := LinearMap.congr_fun hΦ f
  rw [h1, h2]
  exact l.1.2 g f

end EvalAndPhi

section Surjectivity

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G →* (V ≃ₗᵢ[ℂ] V))

omit [μ.IsMulRightInvariant] in
/-- Burnside / Jacobson density for the Hecke algebra on `V^K`: for an irreducible admissible
smooth representation `π`, the bi-`K`-invariant operators surject onto `End_ℂ(V^K)`. -/
lemma hecke_surjective_end (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (hIrred : IsIrreducibleRep π)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    ∀ T : Module.End ℂ (fixedSubspace π K),
      ∃ f : CcInfty G, (∀ k ∈ K, leftTrans k f = f ∧ rightTrans k f = f) ∧
        ∀ v : fixedSubspace π K, piOp μ π f v.1 = (T v).1 := by
  classical
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  by_cases hnt : Nontrivial (fixedSubspace π K)
  · let AK : Subalgebra ℂ (Module.End ℂ (fixedSubspace π K)) :=
      { carrier := {S | ∃ f : CcInfty G, (∀ k ∈ K, leftTrans k f = f ∧ rightTrans k f = f) ∧
          ∀ v : fixedSubspace π K, piOp μ π f v.1 = (S v).1}
        mul_mem' := by
          rintro S₁ S₂ ⟨f₁, hf₁, hS₁⟩ ⟨f₂, hf₂, hS₂⟩
          obtain ⟨f₃, hf₃, hcomp⟩ := exists_bi_inv_comp μ π hG hSmooth K hK f₁ f₂ hf₁ hf₂
          refine ⟨f₃, hf₃, fun v => ?_⟩
          rw [hcomp, LinearMap.comp_apply, hS₂ v, hS₁ (S₂ v)]; rfl
        one_mem' := ⟨eK μ K hK, fun k hk => ⟨eK_left_inv μ K hK hk, eK_right_inv μ K hK hk⟩,
          fun v => piOp_eK_of_mem μ π hG hSmooth K hK v.2⟩
        add_mem' := by
          rintro S₁ S₂ ⟨f₁, hf₁, hS₁⟩ ⟨f₂, hf₂, hS₂⟩
          refine ⟨f₁ + f₂, fun k hk =>
            ⟨by rw [map_add, (hf₁ k hk).1, (hf₂ k hk).1],
             by rw [map_add, (hf₁ k hk).2, (hf₂ k hk).2]⟩,
            fun v => by rw [piOp_add μ π hG hSmooth, LinearMap.add_apply, hS₁ v, hS₂ v]; rfl⟩
        zero_mem' := ⟨0, fun _ _ => ⟨map_zero _, map_zero _⟩,
          fun v => by rw [piOp_zero μ π hG hSmooth]; rfl⟩
        algebraMap_mem' := fun c =>
          ⟨c • eK μ K hK,
            fun k hk => ⟨by rw [map_smul, eK_left_inv μ K hK hk],
              by rw [map_smul, eK_right_inv μ K hK hk]⟩,
            fun v => by
              rw [piOp_smul μ π hG hSmooth, LinearMap.smul_apply,
                piOp_eK_of_mem μ π hG hSmooth K hK v.2]; rfl⟩ }
    have hSimple : IsSimpleModule AK (fixedSubspace π K) :=
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun W => by
          by_cases hW : W = ⊥
          · exact Or.inl hW
          · right
            rw [eq_top_iff]
            obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
            have hx0V : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
            let U : Submodule ℂ V := Submodule.span ℂ (Set.range fun g : G => π g x.1)
            have hU_inv : ∀ (g : G) (v : V), v ∈ U → π g v ∈ U := by
              intro g v hv
              induction hv using Submodule.span_induction with
              | mem _ h =>
                rcases h with ⟨h₀, rfl⟩
                exact Submodule.subset_span ⟨g * h₀, by dsimp only; rw [map_mul]; rfl⟩
              | zero => rw [map_zero]; exact zero_mem U
              | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
              | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem U c ha
            have hU_ne : U ≠ ⊥ := by
              intro hbot
              have hxU : x.1 ∈ U := Submodule.subset_span ⟨1, by simp⟩
              rw [hbot, Submodule.mem_bot] at hxU
              exact hx0V hxU
            have hU_top : U = ⊤ := (hIrred.2 U hU_inv).resolve_left hU_ne
            intro y _
            have hyU : y.1 ∈ U := hU_top ▸ Submodule.mem_top
            have hproj : ∀ v : V, v ∈ U →
                (⟨piOp μ π (eK μ K hK) v, piOp_eK_mem_fixed μ π hG hSmooth K hK v⟩ :
                  fixedSubspace π K) ∈ W := by
              intro v hv
              induction hv using Submodule.span_induction with
              | mem _ h =>
                rcases h with ⟨g, rfl⟩
                obtain ⟨fg, hfg, hact⟩ := exists_bi_inv_proj_pi μ π hG hSmooth K hK g
                let Sg : Module.End ℂ (fixedSubspace π K) :=
                  (piOp μ π fg).restrict (fun w _ =>
                    piOp_range_le_fixed μ π hG hSmooth K fg (fun k hk => (hfg k hk).1) ⟨w, rfl⟩)
                have hSg_mem : Sg ∈ AK := ⟨fg, hfg, fun _ => rfl⟩
                have hEq : (⟨Sg, hSg_mem⟩ : AK) • x =
                    ⟨piOp μ π (eK μ K hK) (π g x.1),
                      piOp_eK_mem_fixed μ π hG hSmooth K hK (π g x.1)⟩ :=
                  Subtype.ext (hact x.1 x.2)
                rw [← hEq]
                exact W.smul_mem ⟨Sg, hSg_mem⟩ hxW
              | zero =>
                have : (⟨piOp μ π (eK μ K hK) 0,
                    piOp_eK_mem_fixed μ π hG hSmooth K hK 0⟩ : fixedSubspace π K) = 0 :=
                  Subtype.ext (map_zero _)
                rw [this]; exact zero_mem W
              | add a b _ _ ha hb =>
                have : (⟨piOp μ π (eK μ K hK) (a + b),
                    piOp_eK_mem_fixed μ π hG hSmooth K hK (a + b)⟩ : fixedSubspace π K) =
                    ⟨piOp μ π (eK μ K hK) a, piOp_eK_mem_fixed μ π hG hSmooth K hK a⟩ +
                    ⟨piOp μ π (eK μ K hK) b, piOp_eK_mem_fixed μ π hG hSmooth K hK b⟩ :=
                  Subtype.ext (map_add _ a b)
                rw [this]; exact add_mem ha hb
              | smul c a _ ha =>
                have : (⟨piOp μ π (eK μ K hK) (c • a),
                    piOp_eK_mem_fixed μ π hG hSmooth K hK (c • a)⟩ : fixedSubspace π K) =
                    (algebraMap ℂ AK c) •
                      ⟨piOp μ π (eK μ K hK) a, piOp_eK_mem_fixed μ π hG hSmooth K hK a⟩ :=
                  Subtype.ext (map_smul _ c a)
                rw [this]; exact W.smul_mem _ ha
            have hy_eq : y = ⟨piOp μ π (eK μ K hK) y.1,
                piOp_eK_mem_fixed μ π hG hSmooth K hK y.1⟩ :=
              Subtype.ext (piOp_eK_of_mem μ π hG hSmooth K hK y.2).symm
            rw [hy_eq]; exact hproj y.1 hyU }
    have hSchur : ∀ ψ : Module.End AK (fixedSubspace π K), ∃ c : ℂ, ∀ v, ψ v = c • v := by
      intro ψ
      let ψC : Module.End ℂ (fixedSubspace π K) :=
        { toFun := ψ
          map_add' := ψ.map_add
          map_smul' := fun c v => ψ.map_smul (algebraMap ℂ AK c) v }
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ψC
      let ψSub : Module.End AK (fixedSubspace π K) :=
        { toFun := fun v => ψ v - c • v
          map_add' := fun v₁ v₂ => by rw [map_add, smul_add]; abel
          map_smul' := fun a v => by
            rw [RingHom.id_apply, map_smul, smul_sub]
            congr 1
            exact (a.1.map_smul c v).symm }
      let kerSub : Submodule AK (fixedSubspace π K) := LinearMap.ker ψSub
      have hne : kerSub ≠ ⊥ := by
        rw [Module.End.HasEigenvalue] at hc
        intro hbot
        apply hc
        rw [Submodule.eq_bot_iff]
        intro v hv
        have : v ∈ kerSub := by
          change ψ v - c • v = 0
          have hv' : ψC v = c • v := Module.End.mem_eigenspace_iff.mp hv
          exact sub_eq_zero.mpr hv'
        rw [hbot, Submodule.mem_bot] at this
        exact this
      have htop : kerSub = ⊤ := (hSimple.eq_bot_or_eq_top kerSub).resolve_left hne
      refine ⟨c, fun v => ?_⟩
      have hv : v ∈ kerSub := htop ▸ Submodule.mem_top
      exact sub_eq_zero.mp hv
    intro T
    let TC : Module.End (Module.End AK (fixedSubspace π K)) (fixedSubspace π K) :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun ψ v => by
          obtain ⟨c, hc⟩ := hSchur ψ
          change T (ψ v) = ψ (T v)
          rw [hc v, hc (T v), map_smul] }
    have : IsSemisimpleModule AK (fixedSubspace π K) := inferInstance
    let b := Module.finBasis ℂ (fixedSubspace π K)
    let s : Finset (fixedSubspace π K) := Finset.univ.image b
    obtain ⟨⟨S, hS⟩, hST⟩ := jacobson_density (R := AK) TC s
    have hEq : S = T := by
      apply b.ext; intro i
      have hi : b i ∈ s := Finset.mem_image_of_mem b (Finset.mem_univ i)
      exact (hST (b i) hi).symm
    subst hEq; exact hS
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro T
    refine ⟨0, fun _ _ => ⟨map_zero _, map_zero _⟩, fun v => ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    have hTv : T v = 0 := Subsingleton.elim (T v) 0
    rw [hTv, hv, piOp_zero μ π hG hSmooth]; rfl

include μ in
lemma phi_surjective (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (hIrred : IsIrreducibleRep π)
    (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V)) (hΦ : (evalTensor π).comp Φ = evalCc π) :
    Function.Surjective Φ := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero Φ⟩
  | add x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨f₁, rfl⟩; rcases h₂ with ⟨f₂, rfl⟩
    exact ⟨f₁ + f₂, map_add Φ f₁ f₂⟩
  | tmul α v =>
    rcases α.2 with hα0 | ⟨K₁, hK₁, hαK₁⟩
    · refine ⟨0, ?_⟩
      have hαz : α = 0 := Subtype.ext hα0
      rw [hαz, zero_tmul, map_zero]
    · obtain ⟨K₂, _, hvK₂⟩ := hSmooth v
      let K := K₁ ⊓ K₂
      have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
      have hvK : v ∈ fixedSubspace π K := fun k hk => hvK₂ k hk.2
      have hαK : ∀ k ∈ K, ∀ l : SmoothHomG π, α.1 (rightActSmoothHom π k l) = α.1 l :=
        fun k hk l => hαK₁ k hk.1 l
      have hα_proj : ∀ w : V,
          α.1 (vecToSmoothHom μ π hG hSmooth (piOp μ π (eK μ K hK) w)) =
            α.1 (vecToSmoothHom μ π hG hSmooth w) := by
        intro w
        obtain ⟨Kw, _, hw⟩ := hSmooth w
        let K' := K ⊓ Kw
        have hK' : IsCompact (K' : Set G) := hK.inter_right Kw.isClosed
        obtain ⟨t, ht_ne, htK, havg⟩ :=
          piOp_eK_eq_finite_avg μ π hG hSmooth inf_le_left hK hK' (fun k hk => hw k hk.2)
        rw [havg, map_smul, map_sum, map_smul, map_sum]
        have heq : ∀ g ∈ t, α.1 (vecToSmoothHom μ π hG hSmooth (π g w)) =
            α.1 (vecToSmoothHom μ π hG hSmooth w) := by
          intro g hgt
          rw [← vecToSmoothHom_equivariant μ π hG hSmooth g w]
          exact hαK g (htK g hgt) _
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hpos : (t.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne.card_pos.ne'
        rw [inv_mul_cancel₀ hpos, one_mul]
      let T : Module.End ℂ (fixedSubspace π K) :=
        { toFun := fun w => α.1 (vecToSmoothHom μ π hG hSmooth w.1) • ⟨v, hvK⟩
          map_add' := fun w₁ w₂ => by
            change α.1 (vecToSmoothHom μ π hG hSmooth (w₁.1 + w₂.1)) • _ = _
            rw [map_add, map_add, add_smul]
          map_smul' := fun c w => by
            change α.1 (vecToSmoothHom μ π hG hSmooth (c • w.1)) • _ = _
            rw [map_smul, map_smul, smul_eq_mul, mul_smul]; rfl }
      have hT_ex := hecke_surjective_end μ π hG hSmooth hAdm hIrred K hK T
      rcases hT_ex with ⟨f, hfbi, hfT⟩
      refine ⟨f, ?_⟩
      apply evalTensor_injective π
      have hΦf : evalTensor π (Φ f) = evalCc π f := LinearMap.congr_fun hΦ f
      refine hΦf.trans ?_
      ext l
      change l.1.1 f = α.1 l • v
      obtain ⟨w, rfl⟩ := (vecToSmoothHom_bijective μ π hG hSmooth).2 l
      change piOp μ π f w = α.1 (vecToSmoothHom μ π hG hSmooth w) • v
      have hpi_proj : piOp μ π f (piOp μ π (eK μ K hK) w) = piOp μ π f w := by
        obtain ⟨Kw, _, hw⟩ := hSmooth w
        let K' := K ⊓ Kw
        have hK' : IsCompact (K' : Set G) := hK.inter_right Kw.isClosed
        obtain ⟨t, ht_ne, htK, havg⟩ :=
          piOp_eK_eq_finite_avg μ π hG hSmooth inf_le_left hK hK' (fun k hk => hw k hk.2)
        rw [havg, map_smul, map_sum]
        have heq : ∀ g ∈ t, piOp μ π f (π g w) = piOp μ π f w := by
          intro g hgt
          have := piOp_rightTrans μ π hG hSmooth g⁻¹ f w
          rw [inv_inv] at this
          rw [← this, (hfbi g⁻¹ (K.inv_mem (htK g hgt))).2]
        rw [Finset.sum_congr rfl heq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ t.card,
          smul_smul]
        have hpos : (t.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne.card_pos.ne'
        rw [inv_mul_cancel₀ hpos, one_smul]
      rw [← hpi_proj, hfT ⟨piOp μ π (eK μ K hK) w, piOp_eK_mem_fixed μ π hG hSmooth K hK w⟩]
      change α.1 (vecToSmoothHom μ π hG hSmooth (piOp μ π (eK μ K hK) w)) • v = _
      rw [hα_proj w]

end Surjectivity

section TraceLemmas

/-- For any finite-dimensional subspace `W` containing `range T`, `finiteRankTrace T` equals
`LinearMap.trace ℂ W (T|_W)`. -/
lemma finiteRankTrace_eq_restrict {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W] (hW : LinearMap.range T ≤ W) :
    finiteRankTrace T =
      LinearMap.trace ℂ W (T.restrict fun x _ => hW (LinearMap.mem_range_self T x)) := by
  have : FiniteDimensional ℂ (LinearMap.range T) := Submodule.finiteDimensional_of_le hW
  let ι : LinearMap.range T →ₗ[ℂ] W := Submodule.inclusion hW
  let T₀ : W →ₗ[ℂ] LinearMap.range T :=
    { toFun := fun w => ⟨T w.1, LinearMap.mem_range_self T w.1⟩
      map_add' := fun w₁ w₂ => Subtype.ext (map_add T w₁.1 w₂.1)
      map_smul' := fun c w => Subtype.ext (map_smul T c w.1) }
  have h1 : T₀.comp ι = T.restrict (fun x _ => LinearMap.mem_range_self T x) := by
    ext ⟨_, _⟩; rfl
  have h2 : ι.comp T₀ = T.restrict (fun x _ => hW (LinearMap.mem_range_self T x)) := by
    ext ⟨_, _⟩; rfl
  unfold finiteRankTrace
  rw [← h1, ← h2]
  exact LinearMap.trace_comp_comm' ι T₀

/-- Conjugation invariance of `finiteRankTrace`. -/
lemma finiteRankTrace_conj {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (e : V ≃ₗ[ℂ] V)
    [FiniteDimensional ℂ (LinearMap.range T)] :
    finiteRankTrace ((e.toLinearMap.comp T).comp e.symm.toLinearMap) = finiteRankTrace T := by
  let S := (e.toLinearMap.comp T).comp e.symm.toLinearMap
  have hrange : LinearMap.range S = (LinearMap.range T).map e.toLinearMap := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨T (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by change e (T (e.symm (e x))) = e (T x); rw [e.symm_apply_apply]⟩
  let eR : LinearMap.range T ≃ₗ[ℂ] LinearMap.range S :=
    (e.submoduleMap (LinearMap.range T)).trans (LinearEquiv.ofEq _ _ hrange.symm)
  have hconj : eR.conj (T.restrict fun x _ => LinearMap.mem_range_self T x) =
      S.restrict (fun x _ => LinearMap.mem_range_self S x) := by
    ext ⟨y, _⟩; rfl
  unfold finiteRankTrace
  rw [← hconj]
  exact LinearMap.trace_conj' _ eR

/-- Orthonormal basis formula for trace on a finite-dimensional inner product space. -/
lemma trace_eq_sum_orthonormalBasis {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (S : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W S =
      ∑ i : Fin (Module.finrank ℂ W),
        inner ℂ (stdOrthonormalBasis ℂ W i) (S (stdOrthonormalBasis ℂ W i)) := by
  let b := stdOrthonormalBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis S, Matrix.trace]
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]

lemma starCc_add {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f₁ f₂ : CcInfty G) : starCc (f₁ + f₂) = starCc f₁ + starCc f₂ := by
  apply Subtype.ext; funext x; change star (f₁.1 x⁻¹ + f₂.1 x⁻¹) = _; exact star_add _ _

lemma starCc_smul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (c : ℂ) (f : CcInfty G) : starCc (c • f) = star c • starCc f := by
  apply Subtype.ext; funext x; change star (c * f.1 x⁻¹) = _; exact star_mul' c _

end TraceLemmas

section TraceAndFactorization

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G →* (V ≃ₗᵢ[ℂ] V))

/-- Explicit positive-Hermitian expansion of `traceForm μ π f₁ f₂` on any `V^K` where `f₁` is
left-`K`-invariant. -/
lemma traceForm_eq_sum_inner (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (K : OpenSubgroup G) [FiniteDimensional ℂ (fixedSubspace π K)]
    (f₁ f₂ : CcInfty G) (hf₁L : ∀ k ∈ K, leftTrans k f₁ = f₁) :
    traceForm μ π f₁ f₂ =
      ∑ i : Fin (Module.finrank ℂ (fixedSubspace π K)),
        inner ℂ (piOp μ π (starCc f₁) (stdOrthonormalBasis ℂ (fixedSubspace π K) i).1)
          (piOp μ π (starCc f₂) (stdOrthonormalBasis ℂ (fixedSubspace π K) i).1) := by
  have hrange : LinearMap.range ((piOp μ π f₁).comp (piOp μ π (starCc f₂))) ≤
      fixedSubspace π K := by
    rintro _ ⟨v, rfl⟩
    exact piOp_range_le_fixed μ π hG hSmooth K f₁ hf₁L ⟨piOp μ π (starCc f₂) v, rfl⟩
  unfold traceForm
  rw [finiteRankTrace_eq_restrict _ (fixedSubspace π K) hrange,
    trace_eq_sum_orthonormalBasis]
  apply Finset.sum_congr rfl; intro i _
  exact (piOp_starCc_adj μ π hG hSmooth f₁ _ _).symm

lemma piOp_starCc_leftTrans (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (g : G) (f : CcInfty G) (w : V) :
    piOp μ π (starCc (leftTrans g f)) w = piOp μ π (starCc f) (π g⁻¹ w) := by
  apply eq_of_forall_inner_eq; intro v
  rw [← inner_conj_symm v (piOp μ π (starCc (leftTrans g f)) w),
    ← inner_conj_symm v (piOp μ π (starCc f) (π g⁻¹ w))]
  congr 1
  rw [piOp_starCc_adj μ π hG hSmooth, piOp_leftTrans μ π hG hSmooth,
    piOp_starCc_adj μ π hG hSmooth]
  have := (π g).inner_map_map (π g⁻¹ w) (piOp μ π f v)
  simpa [← map_mul] using this

lemma traceForm_add_left (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (f₁ f₂ g : CcInfty G) :
    traceForm μ π (f₁ + f₂) g = traceForm μ π f₁ g + traceForm μ π f₂ g := by
  obtain ⟨K₁, hK₁, hf₁⟩ := exists_compact_open_bi_invariant hG f₁
  obtain ⟨K₂, _, hf₂⟩ := exists_compact_open_bi_invariant hG f₂
  let K := K₁ ⊓ K₂
  have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  have hf₁L : ∀ k ∈ K, leftTrans k f₁ = f₁ := fun k hk => (hf₁ k hk.1).1
  have hf₂L : ∀ k ∈ K, leftTrans k f₂ = f₂ := fun k hk => (hf₂ k hk.2).1
  have hf12L : ∀ k ∈ K, leftTrans k (f₁ + f₂) = f₁ + f₂ :=
    fun k hk => by rw [map_add, hf₁L k hk, hf₂L k hk]
  rw [traceForm_eq_sum_inner μ π hG hSmooth K (f₁ + f₂) g hf12L,
    traceForm_eq_sum_inner μ π hG hSmooth K f₁ g hf₁L,
    traceForm_eq_sum_inner μ π hG hSmooth K f₂ g hf₂L, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [starCc_add, piOp_add μ π hG hSmooth, LinearMap.add_apply, inner_add_left]

lemma traceForm_smul_left (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (c : ℂ) (f g : CcInfty G) :
    traceForm μ π (c • f) g = c * traceForm μ π f g := by
  obtain ⟨K, hK, hf⟩ := exists_compact_open_bi_invariant hG f
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  have hfL : ∀ k ∈ K, leftTrans k f = f := fun k hk => (hf k hk).1
  have hcfL : ∀ k ∈ K, leftTrans k (c • f) = c • f :=
    fun k hk => by rw [map_smul, hfL k hk]
  rw [traceForm_eq_sum_inner μ π hG hSmooth K (c • f) g hcfL,
    traceForm_eq_sum_inner μ π hG hSmooth K f g hfL, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [starCc_smul, piOp_smul μ π hG hSmooth, LinearMap.smul_apply, inner_smul_left,
    starRingEnd_apply, star_star]

lemma traceForm_add_right (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (f g₁ g₂ : CcInfty G) :
    traceForm μ π f (g₁ + g₂) = traceForm μ π f g₁ + traceForm μ π f g₂ := by
  obtain ⟨K, hK, hf⟩ := exists_compact_open_bi_invariant hG f
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  have hfL : ∀ k ∈ K, leftTrans k f = f := fun k hk => (hf k hk).1
  rw [traceForm_eq_sum_inner μ π hG hSmooth K f (g₁ + g₂) hfL,
    traceForm_eq_sum_inner μ π hG hSmooth K f g₁ hfL,
    traceForm_eq_sum_inner μ π hG hSmooth K f g₂ hfL, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [starCc_add, piOp_add μ π hG hSmooth, LinearMap.add_apply, inner_add_right]

lemma traceForm_smul_right (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (c : ℂ) (f g : CcInfty G) :
    traceForm μ π f (c • g) = star c * traceForm μ π f g := by
  obtain ⟨K, hK, hf⟩ := exists_compact_open_bi_invariant hG f
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  have hfL : ∀ k ∈ K, leftTrans k f = f := fun k hk => (hf k hk).1
  rw [traceForm_eq_sum_inner μ π hG hSmooth K f (c • g) hfL,
    traceForm_eq_sum_inner μ π hG hSmooth K f g hfL, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [starCc_smul, piOp_smul μ π hG hSmooth, LinearMap.smul_apply, inner_smul_right]

lemma traceForm_conj_symm (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (f g : CcInfty G) :
    traceForm μ π g f = star (traceForm μ π f g) := by
  obtain ⟨K₁, hK₁, hf⟩ := exists_compact_open_bi_invariant hG f
  obtain ⟨K₂, _, hg⟩ := exists_compact_open_bi_invariant hG g
  let K := K₁ ⊓ K₂
  have hK : IsCompact (K : Set G) := hK₁.inter_right K₂.isClosed
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  rw [traceForm_eq_sum_inner μ π hG hSmooth K g f (fun k hk => (hg k hk.2).1),
    traceForm_eq_sum_inner μ π hG hSmooth K f g (fun k hk => (hf k hk.1).1), star_sum]
  apply Finset.sum_congr rfl; intro i _
  exact (inner_conj_symm _ _).symm

lemma traceForm_self_nonneg (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (f : CcInfty G) :
    0 ≤ (traceForm μ π f f).re ∧ (traceForm μ π f f).im = 0 := by
  obtain ⟨K, hK, hf⟩ := exists_compact_open_bi_invariant hG f
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  rw [traceForm_eq_sum_inner μ π hG hSmooth K f f (fun k hk => (hf k hk).1)]
  have hterm : ∀ i : Fin (Module.finrank ℂ (fixedSubspace π K)),
      inner ℂ (piOp μ π (starCc f) (stdOrthonormalBasis ℂ (fixedSubspace π K) i).1)
        (piOp μ π (starCc f) (stdOrthonormalBasis ℂ (fixedSubspace π K) i).1) =
        ((‖piOp μ π (starCc f) (stdOrthonormalBasis ℂ (fixedSubspace π K) i).1‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  simp_rw [hterm, ← Complex.ofReal_sum]
  exact ⟨by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun i _ => sq_nonneg _,
    Complex.ofReal_im _⟩

lemma traceForm_leftTrans_inv (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (g : G) (f₁ f₂ : CcInfty G) :
    traceForm μ π (leftTrans g f₁) (leftTrans g f₂) = traceForm μ π f₁ f₂ := by
  obtain ⟨K, hK, hf₁⟩ := exists_compact_open_bi_invariant hG f₁
  have : FiniteDimensional ℂ (fixedSubspace π K) := hAdm K hK
  have : FiniteDimensional ℂ (LinearMap.range ((piOp μ π f₁).comp (piOp μ π (starCc f₂)))) :=
    Submodule.finiteDimensional_of_le (by
      rintro _ ⟨v, rfl⟩
      exact piOp_range_le_fixed μ π hG hSmooth K f₁ (fun k hk => (hf₁ k hk).1) ⟨_, rfl⟩)
  unfold traceForm
  have hcomp : (piOp μ π (leftTrans g f₁)).comp (piOp μ π (starCc (leftTrans g f₂))) =
      (((π g).toLinearEquiv.toLinearMap).comp
        ((piOp μ π f₁).comp (piOp μ π (starCc f₂)))).comp
        (π g).toLinearEquiv.symm.toLinearMap := by
    ext v
    change piOp μ π (leftTrans g f₁) (piOp μ π (starCc (leftTrans g f₂)) v) =
      π g (piOp μ π f₁ (piOp μ π (starCc f₂) ((π g).symm v)))
    have hsymm : (π g).symm v = π g⁻¹ v := by
      apply (π g).injective
      simp
    rw [piOp_leftTrans μ π hG hSmooth, piOp_starCc_leftTrans μ π hG hSmooth, hsymm]
  rw [hcomp]
  exact finiteRankTrace_conj _ (π g).toLinearEquiv

end TraceAndFactorization

lemma traceForm_congr {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (μ : Measure G) (π : G →* (V ≃ₗᵢ[ℂ] V)) {f₁ f₁' f₂ f₂' : CcInfty G}
    (h₁ : piOp μ π f₁ = piOp μ π f₁') (h₂ : piOp μ π (starCc f₂) = piOp μ π (starCc f₂')) :
    traceForm μ π f₁ f₂ = traceForm μ π f₁' f₂' := by
  unfold traceForm; rw [h₁, h₂]

lemma sesquilinear_of_surj {G A W : Type}
    (addA : A → A → A) (smulA : ℂ → A → A) (actA : G → A → A)
    (addW : W → W → W) (smulW : ℂ → W → W) (actW : G → W → W)
    (T : A → A → ℂ) (Φ : A → W)
    (hΦ_add : ∀ f₁ f₂, Φ (addA f₁ f₂) = addW (Φ f₁) (Φ f₂))
    (hΦ_smul : ∀ c f, Φ (smulA c f) = smulW c (Φ f))
    (hΦ_eqv : ∀ g f, Φ (actA g f) = actW g (Φ f))
    (hΦ_surj : Function.Surjective Φ)
    (hT_addL : ∀ f₁ f₂ g, T (addA f₁ f₂) g = T f₁ g + T f₂ g)
    (hT_smulL : ∀ (c : ℂ) f g, T (smulA c f) g = c * T f g)
    (hT_addR : ∀ f g₁ g₂, T f (addA g₁ g₂) = T f g₁ + T f g₂)
    (hT_smulR : ∀ (c : ℂ) f g, T f (smulA c g) = star c * T f g)
    (hT_symm : ∀ f g, T g f = star (T f g))
    (hT_pos : ∀ f, 0 ≤ (T f f).re ∧ (T f f).im = 0)
    (hT_inv : ∀ g f₁ f₂, T (actA g f₁) (actA g f₂) = T f₁ f₂)
    (B : W → W → ℂ) (hB_fac : ∀ f₁ f₂, T f₁ f₂ = B (Φ f₁) (Φ f₂)) :
    (∀ x₁ x₂ y, B (addW x₁ x₂) y = B x₁ y + B x₂ y) ∧
    (∀ (c : ℂ) x y, B (smulW c x) y = c * B x y) ∧
    (∀ x y₁ y₂, B x (addW y₁ y₂) = B x y₁ + B x y₂) ∧
    (∀ (c : ℂ) x y, B x (smulW c y) = star c * B x y) ∧
    (∀ x y, B y x = star (B x y)) ∧
    (∀ x, 0 ≤ (B x x).re ∧ (B x x).im = 0) ∧
    (∀ g x y, B (actW g x) (actW g y) = B x y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    rcases hΦ_surj x₁ with ⟨f₁, rfl⟩
    rcases hΦ_surj x₂ with ⟨f₂, rfl⟩
    rcases hΦ_surj y with ⟨g, rfl⟩
    rw [← hΦ_add, ← hB_fac, ← hB_fac, ← hB_fac]; exact hT_addL f₁ f₂ g
  · intro c x y
    rcases hΦ_surj x with ⟨f, rfl⟩
    rcases hΦ_surj y with ⟨g, rfl⟩
    rw [← hΦ_smul, ← hB_fac, ← hB_fac]; exact hT_smulL c f g
  · intro x y₁ y₂
    rcases hΦ_surj x with ⟨f, rfl⟩
    rcases hΦ_surj y₁ with ⟨g₁, rfl⟩
    rcases hΦ_surj y₂ with ⟨g₂, rfl⟩
    rw [← hΦ_add, ← hB_fac, ← hB_fac, ← hB_fac]; exact hT_addR f g₁ g₂
  · intro c x y
    rcases hΦ_surj x with ⟨f, rfl⟩
    rcases hΦ_surj y with ⟨g, rfl⟩
    rw [← hΦ_smul, ← hB_fac, ← hB_fac]; exact hT_smulR c f g
  · intro x y
    rcases hΦ_surj x with ⟨f, rfl⟩
    rcases hΦ_surj y with ⟨g, rfl⟩
    rw [← hB_fac, ← hB_fac]; exact hT_symm f g
  · intro x
    rcases hΦ_surj x with ⟨f, rfl⟩
    rw [← hB_fac]; exact hT_pos f
  · intro g x y
    rcases hΦ_surj x with ⟨f₁, rfl⟩
    rcases hΦ_surj y with ⟨f₂, rfl⟩
    rw [← hΦ_eqv, ← hΦ_eqv, ← hB_fac, ← hB_fac]; exact hT_inv g f₁ f₂

lemma exists_unique_factored_form {G A W : Type}
    (addA : A → A → A) (smulA : ℂ → A → A) (actA : G → A → A)
    (addW : W → W → W) (smulW : ℂ → W → W) (actW : G → W → W)
    (T : A → A → ℂ) (Φ : A → W)
    (hΦ_add : ∀ f₁ f₂, Φ (addA f₁ f₂) = addW (Φ f₁) (Φ f₂))
    (hΦ_smul : ∀ c f, Φ (smulA c f) = smulW c (Φ f))
    (hΦ_eqv : ∀ g f, Φ (actA g f) = actW g (Φ f))
    (hΦ_surj : Function.Surjective Φ)
    (hT_ker : ∀ {f₁ f₁' f₂ f₂'}, Φ f₁ = Φ f₁' → Φ f₂ = Φ f₂' → T f₁ f₂ = T f₁' f₂')
    (hT_addL : ∀ f₁ f₂ g, T (addA f₁ f₂) g = T f₁ g + T f₂ g)
    (hT_smulL : ∀ (c : ℂ) f g, T (smulA c f) g = c * T f g)
    (hT_addR : ∀ f g₁ g₂, T f (addA g₁ g₂) = T f g₁ + T f g₂)
    (hT_smulR : ∀ (c : ℂ) f g, T f (smulA c g) = star c * T f g)
    (hT_symm : ∀ f g, T g f = star (T f g))
    (hT_pos : ∀ f, 0 ≤ (T f f).re ∧ (T f f).im = 0)
    (hT_inv : ∀ g f₁ f₂, T (actA g f₁) (actA g f₂) = T f₁ f₂) :
    ∃! B : W → W → ℂ,
      ((∀ x₁ x₂ y, B (addW x₁ x₂) y = B x₁ y + B x₂ y) ∧
       (∀ (c : ℂ) x y, B (smulW c x) y = c * B x y) ∧
       (∀ x y₁ y₂, B x (addW y₁ y₂) = B x y₁ + B x y₂) ∧
       (∀ (c : ℂ) x y, B x (smulW c y) = star c * B x y) ∧
       (∀ x y, B y x = star (B x y)) ∧
       (∀ x, 0 ≤ (B x x).re ∧ (B x x).im = 0) ∧
       (∀ g x y, B (actW g x) (actW g y) = B x y)) ∧
      ∀ f₁ f₂ : A, T f₁ f₂ = B (Φ f₁) (Φ f₂) := by
  let B : W → W → ℂ := fun x y => T (Classical.choose (hΦ_surj x)) (Classical.choose (hΦ_surj y))
  have hB_fac : ∀ f₁ f₂ : A, T f₁ f₂ = B (Φ f₁) (Φ f₂) := fun f₁ f₂ =>
    hT_ker (Classical.choose_spec (hΦ_surj (Φ f₁))).symm
      (Classical.choose_spec (hΦ_surj (Φ f₂))).symm
  refine ⟨B, ⟨sesquilinear_of_surj addA smulA actA addW smulW actW T Φ hΦ_add hΦ_smul hΦ_eqv
    hΦ_surj hT_addL hT_smulL hT_addR hT_smulR hT_symm hT_pos hT_inv B hB_fac, hB_fac⟩,
    fun B' ⟨_, hB'_fac⟩ => ?_⟩
  funext x y
  rcases hΦ_surj x with ⟨f₁, rfl⟩
  rcases hΦ_surj y with ⟨f₂, rfl⟩
  exact (hB'_fac f₁ f₂).symm.trans (hB_fac f₁ f₂)

lemma traceForm_eq_of_phi_eq {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V)) (hΦ : (evalTensor π).comp Φ = evalCc π)
    {f₁ f₁' f₂ f₂' : CcInfty G} (h₁ : Φ f₁ = Φ f₁') (h₂ : Φ f₂ = Φ f₂') :
    traceForm μ π f₁ f₂ = traceForm μ π f₁' f₂' := by
  have hpi : ∀ {f f' : CcInfty G}, Φ f = Φ f' → piOp μ π f = piOp μ π f' := by
    intro f f' hff'
    ext v
    exact congrArg (fun m => m (vecToSmoothHom μ π hG hSmooth v))
      ((LinearMap.congr_fun hΦ f).symm.trans
        ((congrArg (evalTensor π) hff').trans (LinearMap.congr_fun hΦ f')))
  have hstar : piOp μ π (starCc f₂) = piOp μ π (starCc f₂') := by
    ext w
    apply eq_of_forall_inner_eq; intro v
    rw [← inner_conj_symm v (piOp μ π (starCc f₂) w),
      ← inner_conj_symm v (piOp μ π (starCc f₂') w)]
    congr 1
    rw [piOp_starCc_adj μ π hG hSmooth, hpi h₂, piOp_starCc_adj μ π hG hSmooth]
  exact traceForm_congr μ π (hpi h₁) hstar

lemma main_phi_add {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V)) :
    ∀ f₁ f₂ : CcInfty G, Φ (f₁ + f₂) = Φ f₁ + Φ f₂ :=
  fun f₁ f₂ => Φ.map_add f₁ f₂

lemma main_phi_smul {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V)) :
    ∀ (c : ℂ) (f : CcInfty G), Φ (c • f) = c • Φ f :=
  fun c f => Φ.map_smul c f

lemma main_factorization {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π) (hAdm : IsAdmissibleRep π)
    (Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V))
    (hΦ : (evalTensor π).comp Φ = evalCc π)
    (hΦ_eqv : ∀ g f, Φ (leftTrans g f) = tensorLeftAct π g (Φ f))
    (hΦ_surj : Function.Surjective Φ) :
    ∃! B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ,
      IsGInvariantSemiposHermitian π B ∧
      ∀ f₁ f₂ : CcInfty G, traceForm μ π f₁ f₂ = B (Φ f₁) (Φ f₂) :=
  exists_unique_factored_form (· + ·) (· • ·) (fun g f => leftTrans g f)
    (· + ·) (· • ·) (fun g x => tensorLeftAct π g x)
    (traceForm μ π) Φ (main_phi_add π Φ) (main_phi_smul π Φ) hΦ_eqv hΦ_surj
    (fun h₁ h₂ => traceForm_eq_of_phi_eq μ π hG hSmooth Φ hΦ h₁ h₂)
    (traceForm_add_left μ π hG hSmooth hAdm)
    (traceForm_smul_left μ π hG hSmooth hAdm)
    (traceForm_add_right μ π hG hSmooth hAdm)
    (traceForm_smul_right μ π hG hSmooth hAdm)
    (traceForm_conj_symm μ π hG hSmooth hAdm)
    (traceForm_self_nonneg μ π hG hSmooth hAdm)
    (traceForm_leftTrans_inv μ π hG hSmooth hAdm)

lemma exists_unique_of_eq_proj {α β : Type} (E : α → β) (c : β)
    (hE_inj : ∀ {x y : α}, E x = E y → x = y)
    (P Q R : α → Prop)
    (x : α) (hx : E x = c) (hP : P x) (hQ : Q x) (hR : R x) :
    ∃! y : α, E y = c ∧ P y ∧ Q y ∧ R y :=
  ⟨x, ⟨hx, hP, hQ, hR⟩, fun _ ⟨hy, _, _, _⟩ => hE_inj (hy.trans hx.symm)⟩

lemma main_phi_uniq {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    {Φ₁ Φ₂ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V)}
    (h : (evalTensor π).comp Φ₁ = (evalTensor π).comp Φ₂) : Φ₁ = Φ₂ :=
  LinearMap.ext fun f => evalTensor_injective π (LinearMap.congr_fun h f)

lemma main_proof_aux {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hG : IsLocallyProfinite G) (hSmooth : IsSmoothRep π)
    (hAdm : IsAdmissibleRep π) (hIrred : IsIrreducibleRep π) :
    ∃! Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V),
      (evalTensor π).comp Φ = evalCc π ∧
      (∀ g f, Φ (leftTrans g f) = tensorLeftAct π g (Φ f)) ∧
      Function.Surjective Φ ∧
      ∃! B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ,
        IsGInvariantSemiposHermitian π B ∧
        ∀ f₁ f₂ : CcInfty G, traceForm μ π f₁ f₂ = B (Φ f₁) (Φ f₂) := by
  obtain ⟨Φ, hΦ⟩ := exists_canonical_Phi π hG hAdm
  have hΦ_eqv : ∀ g f, Φ (leftTrans g f) = tensorLeftAct π g (Φ f) := phi_equivariant π Φ hΦ
  have hΦ_surj : Function.Surjective Φ := phi_surjective μ π hG hSmooth hAdm hIrred Φ hΦ
  exact exists_unique_of_eq_proj (fun ψ => (evalTensor π).comp ψ) (evalCc π)
    (fun h => main_phi_uniq π h)
    (fun ψ => ∀ g f, ψ (leftTrans g f) = tensorLeftAct π g (ψ f))
    (fun ψ => Function.Surjective ψ)
    (fun ψ => ∃! B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ,
      IsGInvariantSemiposHermitian π B ∧
      ∀ f₁ f₂ : CcInfty G, traceForm μ π f₁ f₂ = B (ψ f₁) (ψ f₂))
    Φ hΦ hΦ_eqv hΦ_surj (main_factorization μ π hG hSmooth hAdm Φ hΦ hΦ_eqv hΦ_surj)

theorem main_proof :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (π : G →* (V ≃ₗᵢ[ℂ] V)),
      IsLocallyProfinite G →
      IsSmoothRep π →
      IsAdmissibleRep π →
      IsIrreducibleRep π →
      ∃! Φ : CcInfty G →ₗ[ℂ] (HomGStar π ⊗[ℂ] V),
        (evalTensor π).comp Φ = evalCc π ∧
        (∀ g f, Φ (leftTrans g f) = tensorLeftAct π g (Φ f)) ∧
        Function.Surjective Φ ∧
        ∃! B : (HomGStar π ⊗[ℂ] V) → (HomGStar π ⊗[ℂ] V) → ℂ,
          IsGInvariantSemiposHermitian π B ∧
          ∀ f₁ f₂ : CcInfty G, traceForm μ π f₁ f₂ = B (Φ f₁) (Φ f₂) :=
  fun _ _ _ _ _ _ _ _ μ _ _ _ _ _ π hG hSmooth hAdm hIrred =>
    main_proof_aux μ π hG hSmooth hAdm hIrred

end PlancherelProof

theorem OMA.solution : type_of% @OMA.S_mo_312163.main :=
  PlancherelProof.main_proof
