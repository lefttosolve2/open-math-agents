import OMAReductions.R_wp_in_parallelohedron_R1

-- Reduction wp-in-parallelohedron.R1.H1.R1 of step wp-in-parallelohedron.R1.H1
-- Credit: @Carson1903

/-!
Standard Integer Lattice Normalization, Unit-Volume Fundamental Domain Theorem,
Minkowski Difference-Set Exclusion, and Dimensional Decomposition (d = 2, 3, 4, 5)
for Low-Dimensional Parallelohedra

This reduction transforms any parallelohedron `P ⊆ ℝᵈ` with `0 ∈ interior P` (`2 ≤ d ≤ 5`)
into a normalized unit-volume convex polytope `P' = L '' P` tiling `ℝᵈ` by the standard
integer lattice `ℤᵈ = lattice (PiLp.basisFun 2 ℝ (Fin d))`, proves:

1. **Integer coordinate characterization (`mem_stdLattice_iff`)**:
   `v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)) ↔ ∀ i, ∃ n : ℤ, v.ofLp i = (n : ℝ)`.
2. **Standard lattice normalization (`normalize_to_stdLattice`)**:
   via the basis equivalence `L = b.equiv (PiLp.basisFun 2 ℝ (Fin d)) (Equiv.refl _)`,
   `P' = L '' P` is a compact, closed, convex polytope containing `0` in its interior and
   tiling `ℝᵈ` by the standard integer lattice `ℤᵈ`.
3. **Minkowski difference-set lattice exclusion (`diff_not_mem_stdLattice`)**:
   no two distinct points of `interior P'` differ by a vector in `ℤᵈ`.
4. **Unit Lebesgue volume (`volume_eq_one_of_stdTiling`)**:
   since `frontier P'` has Haar measure zero (`Convex.addHaar_frontier`), `P'` is an
   `IsAddFundamentalDomain` for `ℤᵈ`, hence `MeasureTheory.volume P' = 1`.
5. **4-way dimensional decomposition (`H1`..`H4`)**:
   separates the four distinct classical theorems (`d = 2` Fedorov, `d = 3` Fedorov,
   `d = 4` Delone, `d = 5` Garber-Magazinov) on normalized unit-volume `ℤᵈ`-tiling polytopes.
-/

namespace OMA.R_wp_in_parallelohedron_R1_H1_R1

open OMA.S_wp_in_parallelohedron
open scoped Pointwise

private lemma mem_stdLattice_iff {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)) ↔ ∀ i : Fin d, ∃ n : ℤ, v.ofLp i = (n : ℝ) := by
  constructor
  · intro hv
    unfold lattice at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩ i
      rw [PiLp.basisFun_apply]
      by_cases hij : i = j
      · subst hij
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    · intro i
      exact ⟨0, by simp⟩
    · intro x y _ _ hx hy i
      obtain ⟨nx, hnx⟩ := hx i
      obtain ⟨ny, hny⟩ := hy i
      exact ⟨nx + ny, by simp [hnx, hny]⟩
    · intro k x _ hx i
      obtain ⟨nx, hnx⟩ := hx i
      exact ⟨k * nx, by simp [hnx]⟩
  · intro hv
    choose n hn using hv
    have hv_eq : v = ∑ j : Fin d, (n j) • PiLp.basisFun 2 ℝ (Fin d) j := by
      ext i
      rw [hn i, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [PiLp.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, if_pos rfl,
          zsmul_eq_mul, mul_one]
      · intro j _ hji
        rw [PiLp.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply,
          if_neg (Ne.symm hji), smul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hv_eq]
    unfold lattice
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩)

private lemma mem_lattice_map {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ lattice b) :
    L v ∈ lattice (b.map L) := by
  unfold lattice at hv ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, by simp⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro n x _ hx
    rw [map_zsmul]
    exact Submodule.smul_mem _ n hx

private lemma linear_interior_image {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    L '' interior P = interior (L '' P) := by
  exact L.toContinuousLinearEquiv.toHomeomorph.image_interior P

private lemma volume_stdFundamentalDomain (d : ℕ) :
    MeasureTheory.volume (ZSpan.fundamentalDomain (PiLp.basisFun 2 ℝ (Fin d))) = 1 := by
  have hpre :
      (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' ZSpan.fundamentalDomain (PiLp.basisFun 2 ℝ (Fin d)) =
        Set.univ.pi (fun _ : Fin d => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain, PiLp.basisFun_repr]
  have hmeas : MeasurableSet (ZSpan.fundamentalDomain (PiLp.basisFun 2 ℝ (Fin d))) :=
    ZSpan.fundamentalDomain_measurableSet (PiLp.basisFun 2 ℝ (Fin d))
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet, hpre,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma volume_eq_one_of_stdTiling {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P)
    (hclosed : IsClosed P)
    (hcov : ∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)), x - v ∈ P)
    (hdisj : ∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) :
    MeasureTheory.volume P = 1 := by
  let e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := PiLp.basisFun 2 ℝ (Fin d)
  let G : AddSubgroup (EuclideanSpace ℝ (Fin d)) :=
    (Submodule.span ℤ (Set.range e)).toAddSubgroup
  have hG_count : Countable G := by
    let φ : G → (Fin d → ℤ) := fun g i =>
      Classical.choose ((mem_stdLattice_iff g.1).mp g.2 i)
    refine Function.Injective.countable (f := φ) ?_
    intro g₁ g₂ hφ
    apply Subtype.ext
    ext i
    have h1 := Classical.choose_spec ((mem_stdLattice_iff g₁.1).mp g₁.2 i)
    have h2 := Classical.choose_spec ((mem_stdLattice_iff g₂.1).mp g₂.2 i)
    have hi : φ g₁ i = φ g₂ i := congrFun hφ i
    rw [h1, h2]
    exact_mod_cast hi
  have : Countable G := hG_count
  have hfd_std : MeasureTheory.IsAddFundamentalDomain G (ZSpan.fundamentalDomain e)
      MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain' e MeasureTheory.volume
  have hfront : MeasureTheory.volume (frontier P) = 0 :=
    hconv.addHaar_frontier MeasureTheory.volume
  have hfd_P : MeasureTheory.IsAddFundamentalDomain G P MeasureTheory.volume := by
    refine ⟨hclosed.measurableSet.nullMeasurableSet, ?_, ?_⟩
    · refine Filter.Eventually.of_forall (fun x => ?_)
      obtain ⟨v, hv, hxv⟩ := hcov x
      refine ⟨⟨-v, (Submodule.span ℤ (Set.range e)).neg_mem hv⟩, ?_⟩
      change -v + x ∈ P
      rwa [neg_add_eq_sub]
    · intro g₁ g₂ hne
      have hsub : ((g₁ +ᵥ P) ∩ (g₂ +ᵥ P)) ⊆
          (g₁ +ᵥ frontier P) ∪ (g₂ +ᵥ frontier P) := by
        intro x ⟨hx1, hx2⟩
        rcases hx1 with ⟨y₁, hy₁, rfl⟩
        rcases hx2 with ⟨y₂, hy₂, hxy⟩
        by_cases h1 : y₁ ∈ interior P
        · by_cases h2 : y₂ ∈ interior P
          · exfalso
            have hvne : (g₁ : EuclideanSpace ℝ (Fin d)) ≠ (g₂ : EuclideanSpace ℝ (Fin d)) :=
              fun h => hne (Subtype.ext h)
            have hd := hdisj g₁.1 g₁.2 g₂.1 g₂.2 hvne
            have hm1 : g₁.1 + y₁ ∈ (fun z => g₁.1 + z) '' interior P := ⟨y₁, h1, rfl⟩
            have hm2 : g₁.1 + y₁ ∈ (fun z => g₂.1 + z) '' interior P :=
              ⟨y₂, h2, hxy⟩
            exact Set.disjoint_left.mp hd hm1 hm2
          · right
            refine ⟨y₂, ⟨?_, h2⟩, hxy⟩
            rwa [hclosed.closure_eq]
        · left
          refine ⟨y₁, ⟨?_, h1⟩, rfl⟩
          rwa [hclosed.closure_eq]
      have hzero1 : MeasureTheory.volume (g₁ +ᵥ frontier P) = 0 := by
        rw [MeasureTheory.measure_vadd]
        exact hfront
      have hzero2 : MeasureTheory.volume (g₂ +ᵥ frontier P) = 0 := by
        rw [MeasureTheory.measure_vadd]
        exact hfront
      change MeasureTheory.volume ((g₁ +ᵥ P) ∩ (g₂ +ᵥ P)) = 0
      exact MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_union_null hzero1 hzero2)
  rw [hfd_P.measure_eq hfd_std]
  exact volume_stdFundamentalDomain d

private lemma diff_not_mem_stdLattice {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : ∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P))
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interior P) (hy : y ∈ interior P)
    (hxy : ∀ i : Fin d, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) :
    x = y := by
  by_contra hne
  have hv_mem : x - y ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)) := by
    rw [mem_stdLattice_iff]
    intro i
    simpa using hxy i
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)) :=
    (Submodule.span ℤ (Set.range (PiLp.basisFun 2 ℝ (Fin d)))).zero_mem
  have hv_ne : (0 : EuclideanSpace ℝ (Fin d)) ≠ x - y := by
    intro h
    exact hne (sub_eq_zero.mp h.symm)
  have hd := hdisj 0 h0_mem (x - y) hv_mem hv_ne
  have hm0 : x ∈ (fun z => (0 : EuclideanSpace ℝ (Fin d)) + z) '' interior P :=
    ⟨x, hx, by simp⟩
  have hmv : x ∈ (fun z => (x - y) + z) '' interior P :=
    ⟨y, hy, by abel_nf⟩
  exact Set.disjoint_left.mp hd hm0 hmv

private lemma normalize_to_stdLattice {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsParallelohedron P)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)), L '' P = convexHull ℝ (S : Set _)) ∧
      Convex ℝ (L '' P) ∧
      IsCompact (L '' P) ∧
      IsClosed (L '' P) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L '' P) ∧
      (∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)), x - v ∈ L '' P) ∧
      (∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)),
        ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin d)), v ≠ w →
        Disjoint ((fun x => v + x) '' interior (L '' P))
          ((fun x => w + x) '' interior (L '' P))) ∧
      (∀ x ∈ interior (L '' P), ∀ y ∈ interior (L '' P),
        (∀ i : Fin d, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y) ∧
      MeasureTheory.volume (L '' P) = 1 := by
  obtain ⟨⟨S, hPS⟩, _, b, hcov, hdisj⟩ := hP
  let e : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := PiLp.basisFun 2 ℝ (Fin d)
  let L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.equiv e (Equiv.refl (Fin d))
  have hbL : b.map L = e := by
    ext i
    simp [L]
  have heL : e.map L.symm = b := by
    ext i
    simp [L]
  have hpoly : ∃ S' : Finset (EuclideanSpace ℝ (Fin d)), L '' P = convexHull ℝ (S' : Set _) := by
    refine ⟨S.image (⇑L), ?_⟩
    rw [Finset.coe_image, hPS]
    exact L.toLinearMap.image_convexHull (S : Set _)
  have hconv : Convex ℝ (L '' P) := by
    obtain ⟨S', hS'⟩ := hpoly
    rw [hS']
    exact convex_convexHull ℝ _
  have hcomp : IsCompact (L '' P) := by
    obtain ⟨S', hS'⟩ := hpoly
    rw [hS']
    exact S'.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed (L '' P) := hcomp.isClosed
  have h0' : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L '' P) := by
    rw [← linear_interior_image L P]
    exact ⟨0, h0, map_zero L⟩
  have hcov' : ∀ x, ∃ v ∈ lattice e, x - v ∈ L '' P := by
    intro x
    obtain ⟨v, hv, hxv⟩ := hcov (L.symm x)
    refine ⟨L v, ?_, ?_⟩
    · rw [← hbL]
      exact mem_lattice_map b L hv
    · refine ⟨L.symm x - v, hxv, ?_⟩
      rw [map_sub, L.apply_symm_apply]
  have hdisj' : ∀ v ∈ lattice e, ∀ w ∈ lattice e, v ≠ w →
      Disjoint ((fun x => v + x) '' interior (L '' P))
        ((fun x => w + x) '' interior (L '' P)) := by
    intro v hv w hw hvw
    have hv' : L.symm v ∈ lattice b := by
      rw [← heL]
      exact mem_lattice_map e L.symm hv
    have hw' : L.symm w ∈ lattice b := by
      rw [← heL]
      exact mem_lattice_map e L.symm hw
    have hvw' : L.symm v ≠ L.symm w := fun h => hvw (L.symm.injective h)
    have hd := hdisj _ hv' _ hw' hvw'
    rw [← linear_interior_image L P]
    rw [Set.disjoint_left] at hd ⊢
    rintro z ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨c, hc, rfl⟩, hzc⟩
    have hm1 : L.symm v + a ∈ (fun x => L.symm v + x) '' interior P := ⟨a, ha, rfl⟩
    have hm2 : L.symm v + a ∈ (fun x => L.symm w + x) '' interior P := by
      refine ⟨c, hc, ?_⟩
      apply L.injective
      rw [map_add, map_add, L.apply_symm_apply, L.apply_symm_apply]
      exact hzc
    exact hd hm1 hm2
  have hdiff' : ∀ x ∈ interior (L '' P), ∀ y ∈ interior (L '' P),
      (∀ i : Fin d, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y :=
    fun _ hx _ hy hxy => diff_not_mem_stdLattice hdisj' hx hy hxy
  have hvol' : MeasureTheory.volume (L '' P) = 1 :=
    volume_eq_one_of_stdTiling hconv hclosed hcov' hdisj'
  exact ⟨L, hpoly, hconv, hcomp, hclosed, h0', hcov', hdisj', hdiff', hvol'⟩

/-- Dimension 2 (Fedorov 1885): every normalized unit-volume convex polytope tiling `ℝ²` by the
standard integer lattice `ℤ²` with `0 ∈ interior P` is an affine image of a Voronoi cell. -/
def H1 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 2)),
    (∃ S : Finset (EuclideanSpace ℝ (Fin 2)), P = convexHull ℝ (S : Set _)) →
    Convex ℝ P →
    IsCompact P →
    IsClosed P →
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P →
    (∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 2)), x - v ∈ P) →
    (∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 2)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin 2)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
    (∀ x ∈ interior P, ∀ y ∈ interior P,
      (∀ i : Fin 2, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y) →
    MeasureTheory.volume P = 1 →
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      A '' P = voronoiCell b

/-- Dimension 3 (Fedorov 1885): every normalized unit-volume convex polytope tiling `ℝ³` by the
standard integer lattice `ℤ³` with `0 ∈ interior P` is an affine image of a Voronoi cell. -/
def H2 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 3)),
    (∃ S : Finset (EuclideanSpace ℝ (Fin 3)), P = convexHull ℝ (S : Set _)) →
    Convex ℝ P →
    IsCompact P →
    IsClosed P →
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P →
    (∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 3)), x - v ∈ P) →
    (∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 3)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin 3)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
    (∀ x ∈ interior P, ∀ y ∈ interior P,
      (∀ i : Fin 3, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y) →
    MeasureTheory.volume P = 1 →
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      A '' P = voronoiCell b

/-- Dimension 4 (Delone 1929): every normalized unit-volume convex polytope tiling `ℝ⁴` by the
standard integer lattice `ℤ⁴` with `0 ∈ interior P` is an affine image of a Voronoi cell. -/
def H3 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 4)),
    (∃ S : Finset (EuclideanSpace ℝ (Fin 4)), P = convexHull ℝ (S : Set _)) →
    Convex ℝ P →
    IsCompact P →
    IsClosed P →
    (0 : EuclideanSpace ℝ (Fin 4)) ∈ interior P →
    (∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 4)), x - v ∈ P) →
    (∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 4)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin 4)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
    (∀ x ∈ interior P, ∀ y ∈ interior P,
      (∀ i : Fin 4, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y) →
    MeasureTheory.volume P = 1 →
    ∃ (A : EuclideanSpace ℝ (Fin 4) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 4))
      (b : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))),
      A '' P = voronoiCell b

/-- Dimension 5 (Garber-Magazinov 2020): every normalized unit-volume convex polytope tiling `ℝ⁵`
by the standard integer lattice `ℤ⁵` with `0 ∈ interior P` is an affine image of a Voronoi cell. -/
def H4 : Prop :=
  ∀ P : Set (EuclideanSpace ℝ (Fin 5)),
    (∃ S : Finset (EuclideanSpace ℝ (Fin 5)), P = convexHull ℝ (S : Set _)) →
    Convex ℝ P →
    IsCompact P →
    IsClosed P →
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ interior P →
    (∀ x, ∃ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 5)), x - v ∈ P) →
    (∀ v ∈ lattice (PiLp.basisFun 2 ℝ (Fin 5)),
      ∀ w ∈ lattice (PiLp.basisFun 2 ℝ (Fin 5)), v ≠ w →
      Disjoint ((fun x => v + x) '' interior P) ((fun x => w + x) '' interior P)) →
    (∀ x ∈ interior P, ∀ y ∈ interior P,
      (∀ i : Fin 5, ∃ n : ℤ, x.ofLp i - y.ofLp i = (n : ℝ)) → x = y) →
    MeasureTheory.volume P = 1 →
    ∃ (A : EuclideanSpace ℝ (Fin 5) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 5))
      (b : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5))),
      A '' P = voronoiCell b

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_in_parallelohedron_R1.H1 := by
  intro h1 h2 h3 h4 d hd2 hd5 _hvor P hP h0
  obtain ⟨L, hpoly, hconv, hcomp, hclosed, h0', hcov', hdisj', hdiff', hvol'⟩ :=
    normalize_to_stdLattice hP h0
  have hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd with rfl | rfl | rfl | rfl
  · obtain ⟨A', b', hA'⟩ := h1 (L '' P) hpoly hconv hcomp hclosed h0' hcov' hdisj' hdiff' hvol'
    refine ⟨L.toAffineEquiv.trans A', b', ?_⟩
    simpa only [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp] using hA'
  · obtain ⟨A', b', hA'⟩ := h2 (L '' P) hpoly hconv hcomp hclosed h0' hcov' hdisj' hdiff' hvol'
    refine ⟨L.toAffineEquiv.trans A', b', ?_⟩
    simpa only [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp] using hA'
  · obtain ⟨A', b', hA'⟩ := h3 (L '' P) hpoly hconv hcomp hclosed h0' hcov' hdisj' hdiff' hvol'
    refine ⟨L.toAffineEquiv.trans A', b', ?_⟩
    simpa only [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp] using hA'
  · obtain ⟨A', b', hA'⟩ := h4 (L '' P) hpoly hconv hcomp hclosed h0' hcov' hdisj' hdiff' hvol'
    refine ⟨L.toAffineEquiv.trans A', b', ?_⟩
    simpa only [AffineEquiv.coe_trans, LinearEquiv.coe_toAffineEquiv, Set.image_comp] using hA'

end OMA.R_wp_in_parallelohedron_R1_H1_R1
