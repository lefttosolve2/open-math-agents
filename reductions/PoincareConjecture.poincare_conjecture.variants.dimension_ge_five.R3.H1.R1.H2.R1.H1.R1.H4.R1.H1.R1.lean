import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# A compact manifold with the homology of a sphere is connected: reduction to the ℤ/2 fundamental class

The step (H1 of the parent reduction): a compact Hausdorff n-manifold M (n at least 1) with zero
integral homology in the degrees strictly between 0 and n and infinite cyclic homology in degree n
is connected.

Proof in `main`. If M is not connected it splits into two nonempty open and closed pieces. Each
piece is a retract of M (send the other piece to a point), so the homology of each piece is a
direct summand of that of M: it vanishes in the degrees 0 < k < n, and in degree n the two pieces
embed together into the infinite cyclic group, so one of them, W, has zero homology in degree n.
A connected component C of W is again open and closed, hence a closed connected n-manifold with
zero integral homology in all degrees 1 to n. By the two hypotheses (one per dimension range) C
has nonzero homology in degree n with coefficients in ℤ/2:

* H1 (Hatcher, Algebraic Topology, Theorem 3.26 with coefficients in ℤ/2; every manifold is
  ℤ/2-orientable): a closed connected n-manifold, n at least 2, has nonzero ℤ/2 homology in
  degree n.
* H2 (the same for n = 1, where it also follows from the classification of closed 1-manifolds:
  C is a circle): a closed connected 1-manifold has nonzero ℤ/2 homology in degree 1.

The Bockstein part of the universal coefficient theorem (Hatcher, Theorem 3A.3) is proved here
(`bockstein`, from the short exact coefficient sequence ℤ → ℤ → ℤ/2 and the long exact homology
sequence): since the integral homology of C vanishes in degree n, the integral homology of C in
degree n - 1 has a nonzero element of order two. For n at least 2 that degree is one of the
vanishing ones; for n = 1 it is degree 0, whose integral homology is free (`H0_no_two_torsion`).

H1 and H2 are statements about ℤ/2 homology of closed manifolds only; neither mentions homology
spheres, integral homology or connectedness of a disconnected space, and each is a textbook
theorem. They are not the connected case of the step: they concern ℤ/2 coefficients in the top
degree and carry no hypothesis on lower homology. They are split by dimension because the
case n = 1 has its own classical proof. Nothing here is a finite computation, so there are no
tested ranges; the hypotheses were checked on paper against spheres, real projective spaces
(their ℤ/2 homology in the top degree is ℤ/2), the circle and disjoint unions.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

open Classical in
/-- a nonempty clopen subspace is a retract, with the complement sent to a given point -/
lemma exists_retr {X : Type} [TopologicalSpace X] (U : Set X) (hU : IsClopen U) (u0 : ↥U) :
    ∃ r : TopCat.of X ⟶ TopCat.of ↥U,
      CategoryStruct.comp (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥U ⟶ TopCat.of X) r = 𝟙 _ ∧ ∀ x : X, x ∉ U → r x = u0 := by
  refine ⟨TopCat.ofHom ⟨fun x => ⟨U.piecewise id (fun _ => u0.1) x, by
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [Set.piecewise_eq_of_notMem _ _ _ hx]⟩, by
    apply Continuous.subtype_mk
    apply Continuous.piecewise
    · intro a ha
      simp [hU.frontier_eq] at ha
    · exact continuous_id
    · exact continuous_const⟩, ?_, ?_⟩
  · ext x
    simp
  · intro x hx
    apply Subtype.ext
    simp [Set.piecewise_eq_of_notMem _ _ _ hx]

lemma H_retract {X : Type} [TopologicalSpace X] (U : Set X) (r : TopCat.of X ⟶ TopCat.of ↥U)
    (hr : CategoryStruct.comp (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥U ⟶ TopCat.of X) r = 𝟙 _) (k : ℕ) :
    CategoryStruct.comp
      (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥U ⟶ TopCat.of X))
      (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).map r) = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id]

/-- A1: a nonempty clopen piece is a retract, so its homology vanishes where that of X does. -/
theorem isZero_of_clopen {X : Type} [TopologicalSpace X] (U : Set X) (hU : IsClopen U)
    (hne : U.Nonempty) (k : ℕ) (h : IsZero ((((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)))) : IsZero ((((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥U))) := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨r, hr, -⟩ := exists_retr U hU ⟨u, hu⟩
  rw [IsZero.iff_id_eq_zero, ← H_retract U r hr k]
  rw [h.eq_zero_of_tgt (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥U ⟶ TopCat.of X)), zero_comp]

lemma cross_zero {X : Type} [TopologicalSpace X] (U : Set X) (u0 : ↥U)
    (r : TopCat.of X ⟶ TopCat.of ↥U) (hr : ∀ x : X, x ∉ U → r x = u0)
    (n : ℕ) (hn : 1 ≤ n) :
    CategoryStruct.comp
      (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥(Uᶜ) ⟶ TopCat.of X))
      (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map r) = 0 := by
  have hz : IsZero (((singularHomologyFunctor AddCommGrpCat n).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of PUnit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (by omega)
  have hf : CategoryStruct.comp (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥(Uᶜ) ⟶ TopCat.of X) r =
      CategoryStruct.comp (TopCat.ofHom (⟨fun _ => PUnit.unit, continuous_const⟩ :
        C(↥(Uᶜ), PUnit))) (TopCat.ofHom (⟨fun _ => u0, continuous_const⟩ : C(PUnit, ↥U))) := by
    ext x
    have hx : x.1 ∉ U := x.2
    simp [hr x.1 hx]
  rw [← CategoryTheory.Functor.map_comp, hf, CategoryTheory.Functor.map_comp]
  rw [hz.eq_zero_of_tgt (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).map _), zero_comp]

lemma exists_ne_of_not_isZero {A : AddCommGrpCat} (h : ¬ IsZero A) : ∃ a : A, a ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (@AddCommGrpCat.isZero_of_subsingleton A ⟨fun a b => by rw [hc a, hc b]⟩)

/-- A2: if X splits into two nonempty clopen pieces and H_n(X) ≅ ℤ (n ≥ 1), one piece has
zero H_n. -/
theorem clopen_split_top {X : Type} [TopologicalSpace X] (U : Set X) (hU : IsClopen U)
    (h1 : U.Nonempty) (h2 : (Uᶜ).Nonempty) (n : ℕ) (hn : 1 ≤ n)
    (e : (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) ≅ AddCommGrpCat.of ℤ) : IsZero ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥U))) ∨ IsZero ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥(Uᶜ)))) := by
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hc
  obtain ⟨a, ha⟩ := exists_ne_of_not_isZero hA
  obtain ⟨b, hb⟩ := exists_ne_of_not_isZero hB
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  obtain ⟨rUm, hrU, hrU'⟩ := exists_retr U hU ⟨u, hu⟩
  obtain ⟨rVm, hrV, -⟩ := exists_retr Uᶜ hU.compl ⟨v, hv⟩
  have rU := ConcreteCategory.congr_hom (H_retract U rUm hrU n) a
  have rV := ConcreteCategory.congr_hom (H_retract Uᶜ rVm hrV n) b
  have cz := ConcreteCategory.congr_hom (cross_zero U ⟨u, hu⟩ rUm hrU' n hn) b
  have ei := fun z => ConcreteCategory.congr_hom e.hom_inv_id z
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at rU rV cz ei
  have cz' : (ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
      (AddCommGrpCat.of ℤ)).map rUm))
      ((ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
        (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥(Uᶜ) ⟶ TopCat.of X))) b) = 0 := by
    rw [cz]; rfl
  generalize ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
    (AddCommGrpCat.of ℤ)).map rUm) = pU at rU cz'
  generalize ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
    (AddCommGrpCat.of ℤ)).map rVm) = pV at rV
  generalize ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
    (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥U ⟶ TopCat.of X)) = iU at rU
  generalize ConcreteCategory.hom (((singularHomologyFunctor AddCommGrpCat n).obj
    (AddCommGrpCat.of ℤ)).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of ↥(Uᶜ) ⟶ TopCat.of X)) = iV at rV cz'
  generalize ConcreteCategory.hom e.hom = f at ei
  generalize ConcreteCategory.hom e.inv = g at ei
  clear cz
  have hx : f (iU a) ≠ 0 := by
    intro h0
    apply ha
    rw [← rU, ← ei (iU a), h0, map_zero, map_zero]
  have hy : f (iV b) ≠ 0 := by
    intro h0
    apply hb
    rw [← rV, ← ei (iV b), h0, map_zero, map_zero]
  have key : f (iV b) • a = 0 := by
    calc f (iV b) • a = pU (g (f (iV b) • f (iU a))) := by
          rw [map_zsmul, ei, map_zsmul, rU]
      _ = pU (g (f (iU a) • f (iV b))) := by
          rw [smul_eq_mul, smul_eq_mul, mul_comm]
      _ = 0 := by
          rw [map_zsmul, ei, map_zsmul, cz', smul_zero]
  have h3 : f (iU (f (iV b) • a)) = f (iV b) * f (iU a) := by
    rw [map_zsmul, map_zsmul, smul_eq_mul]
  rw [key, map_zero, map_zero] at h3
  exact mul_ne_zero hy hx h3.symm



theorem H0_no_two_torsion (X : Type) [TopologicalSpace X] (y : (((singularHomologyFunctor AddCommGrpCat 0).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) (hy : 2 • y = 0) :
    y = 0 := by
  let e := TopCat.singularHomology₀Iso (TopCat.of X) (AddCommGrpCat.of ℤ)
  let F := Discrete.functor (fun (_ : ZerothHomotopy (TopCat.of X)) => AddCommGrpCat.of ℤ)
  let φ : F ⟶ F := (2 : ℕ) • 𝟙 F
  have hφ : Mono φ := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ φ (fun j => ?_)
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    have h2 : (2 : ℕ) • a = (2 : ℕ) • b := hab
    revert a b
    change ∀ a b : ℤ, _ → (2 : ℕ) • a = (2 : ℕ) • b → a = b
    intro a b _ h2
    simp only [nsmul_eq_mul] at h2
    omega
  have hm : Mono ((2 : ℕ) • 𝟙 (∐ (fun (_ : ZerothHomotopy (TopCat.of X)) => AddCommGrpCat.of ℤ))) :=
    colim.map_mono' φ (colimit.isColimit F) (colimit.isColimit F) _ (fun j => by
      simp [φ]
      erw [Category.comp_id])
  have hinj := (AddCommGrpCat.mono_iff_injective _).1 hm
  have h1 : e.hom y = 0 := by
    apply hinj
    simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, map_zero]
    rw [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, ← map_nsmul, hy, map_zero]
  have : y = e.inv (e.hom y) := by simp
  rw [this, h1, map_zero]

theorem isZero_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] (k : ℕ) :
    IsZero ((((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine IsZero.of_iso ?_ (singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat
      (AddCommGrpCat.of ℤ) (TopCat.of X))
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ (fun i => isEmptyElim i)
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat k
      (AddCommGrpCat.of ℤ) (TopCat.of X) (by omega)


/-- Coproducts of copies of a short exact sequence of abelian groups are short exact. -/
theorem sigma_shortExact (S : ShortComplex AddCommGrpCat.{0}) (hS : S.ShortExact) (I : Type) :
    (ShortComplex.mk (Limits.Sigma.map (fun _ : I => S.f)) (Limits.Sigma.map (fun _ : I => S.g))
      (by ext; simp)).ShortExact := by
  let S' : ShortComplex (Discrete I ⥤ AddCommGrpCat.{0}) :=
    { X₁ := Discrete.functor (fun _ => S.X₁)
      X₂ := Discrete.functor (fun _ => S.X₂)
      X₃ := Discrete.functor (fun _ => S.X₃)
      f := Discrete.natTrans (fun _ => S.f)
      g := Discrete.natTrans (fun _ => S.g)
      zero := by ext; simp }
  have hS' : S'.ShortExact := by
    have := hS.mono_f
    have := hS.epi_g
    have : ∀ X, Mono (S'.f.app X) := fun _ => hS.mono_f
    have : ∀ X, Epi (S'.g.app X) := fun _ => hS.epi_g
    have h1 : Mono S'.f := NatTrans.mono_of_mono_app _
    have h2 : Epi S'.g := NatTrans.epi_of_epi_app _
    refine ShortComplex.ShortExact.mk' ?_ h1 h2
    rw [ShortComplex.exact_iff_isZero_homology]
    apply Functor.isZero
    intro j
    exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 hS.exact) (S'.mapHomologyIso ((evaluation _ _).obj j)).symm
  exact hS'.map_of_exact colim


/-- HB, Bockstein piece of the universal coefficient theorem (Hatcher Theorem 3A.3). -/
theorem bockstein (X : Type) [TopologicalSpace X] (m : ℕ) (h0 : IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))))
    (h2 : ¬ IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of X)))) : ∃ y : (((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)), y ≠ 0 ∧ 2 • y = 0 := by
  let S0 : ShortComplex AddCommGrpCat.{0} :=
    { X₁ := AddCommGrpCat.of ℤ
      X₂ := AddCommGrpCat.of ℤ
      X₃ := AddCommGrpCat.of (ZMod 2)
      f := 2 • 𝟙 _
      g := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))
      zero := by
        ext
        simp
        rfl }
  have hS0 : S0.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ab_exact_iff]
      intro x hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      refine ⟨k, ?_⟩
      simp [S0, hk]
    · rw [AddCommGrpCat.mono_iff_injective]
      intro (a : ℤ) (b : ℤ) h
      have h1 : (2 : ℕ) • a = (2 : ℕ) • b := h
      simp only [nsmul_eq_mul] at h1
      push_cast at h1
      change a = b
      omega
    · rw [AddCommGrpCat.epi_iff_surjective]
      intro (z : ZMod 2)
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨n, rfl⟩
  let F : AddCommGrpCat.{0} ⥤ ChainComplex AddCommGrpCat.{0} ℕ :=
    singularChainComplexFunctor AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (TopCat.of X)
  let T := S0.map F
  have hT : T.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n => sigma_shortExact S0 hS0 _)
  have hmono : Mono (hT.δ (m + 1) m rfl) := hT.mono_δ _ _ _ h0
  obtain ⟨x, hx⟩ : ∃ x : (((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of X)), x ≠ 0 := by
    by_contra hne
    push Not at hne
    apply h2
    have : Subsingleton ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of X))) := ⟨fun a b => (hne a).trans (hne b).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton _
  refine ⟨hT.δ (m + 1) m rfl x, ?_, ?_⟩
  · intro h
    apply hx
    exact (injective_iff_map_eq_zero (hT.δ (m + 1) m rfl).hom).1
      ((AddCommGrpCat.mono_iff_injective _).1 hmono) x h
  · have hc := hT.δ_comp (m + 1) m rfl
    have hh : HomologicalComplex.homologyMap T.f m = (2 • 𝟙 ((((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) : (((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) ⟶ (((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) := by
      change (HomologicalComplex.homologyFunctor _ _ m).map (F.map (2 • 𝟙 (AddCommGrpCat.of ℤ))) = _
      rw [F.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    have h3 : (HomologicalComplex.homologyMap T.f m).hom (hT.δ (m + 1) m rfl x) = 0 := by
      change (CategoryStruct.comp (hT.δ (m + 1) m rfl) (HomologicalComplex.homologyMap T.f m)).hom x = 0
      rw [hc]
      rfl
    rw [hh] at h3
    exact h3


theorem eq_zero_of_isZero {G : AddCommGrpCat} (h : IsZero G) (y : G) : y = 0 :=
  (AddCommGrpCat.subsingleton_of_isZero h).elim y 0

/-- a closed manifold whose integral homology vanishes in degrees 1 to n contradicts HA and HB -/
theorem comp_false
    (hA : ∀ (n : ℕ), 1 ≤ n → ∀ (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
      [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) C], ¬ IsZero ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of C))))
    (hB : ∀ (X : Type) [TopologicalSpace X] (m : ℕ), IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) →
      ¬ IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of X))) → ∃ y : (((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)), y ≠ 0 ∧ 2 • y = 0)
    (n : ℕ) (hn : 1 ≤ n) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (x : X)
    (hz : ∀ k : ℕ, 0 < k → k ≤ n → IsZero ((((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)))) : False := by
  have _ : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have hCo : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have hzC : ∀ k : ℕ, 0 < k → k ≤ n → IsZero ((((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥(connectedComponent x)))) := fun k h1 h2 =>
    isZero_of_clopen _ hCo ⟨x, mem_connectedComponent⟩ k (hz k h1 h2)
  have _ : CompactSpace ↥(connectedComponent x) :=
    isCompact_iff_compactSpace.mp hCo.isClosed.isCompact
  have _ : ConnectedSpace ↥(connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(connectedComponent x) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n))
      ↥(⟨connectedComponent x, hCo.isOpen⟩ : TopologicalSpace.Opens X))
  have h2 := hA n hn ↥(connectedComponent x)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨y, hy0, hy2⟩ := hB ↥(connectedComponent x) m (hzC (m + 1) (by omega) le_rfl) h2
  rcases m with _ | m
  · exact hy0 (H0_no_two_torsion _ y hy2)
  · exact hy0 (eq_zero_of_isZero (hzC (m + 1) (by omega) (by omega)) y)


/-- Every closed connected manifold of dimension at least 2 has nonzero top homology with
coefficients in ℤ/2 (Hatcher, Theorem 3.26 with R = ℤ/2: every manifold is ℤ/2-orientable). -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) C],
    ¬ IsZero (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of (ZMod 2))).obj
      (TopCat.of C))

/-- A closed connected 1-manifold has nonzero first homology with coefficients in ℤ/2 (it is a
circle: classification of 1-manifolds, Milnor, Topology from the Differentiable Viewpoint,
Appendix; Hatcher, Theorem 3.26 with R = ℤ/2 also gives it). -/
def H2 : Prop :=
  ∀ (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
    [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C],
    ¬ IsZero (((singularHomologyFunctor AddCommGrpCat 1).obj (AddCommGrpCat.of (ZMod 2))).obj
      (TopCat.of C))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro hA2 hA1 n hn M _ _ _ _ hlow hZ
  have hA : ∀ (n : ℕ), 1 ≤ n → ∀ (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C]
      [ConnectedSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin n)) C], ¬ IsZero ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of C))) := by
    intro n hn C _ _ _ _ _
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact hA1 C
    · exact hA2 n h C
  have hB : ∀ (X : Type) [TopologicalSpace X] (m : ℕ), IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X))) →
      ¬ IsZero ((((singularHomologyFunctor AddCommGrpCat (m + 1)).obj (AddCommGrpCat.of (ZMod 2))).obj (TopCat.of X))) → ∃ y : (((singularHomologyFunctor AddCommGrpCat m).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)), y ≠ 0 ∧ 2 • y = 0 :=
    fun X _ m h0 h2 => bockstein X m h0 h2
  by_contra hc
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨e⟩ := hZ
    have hz : IsZero (AddCommGrpCat.of ℤ) := (isZero_of_isEmpty M n).of_iso e.symm
    have := eq_zero_of_isZero hz (1 : ℤ)
    exact one_ne_zero this
  · have hnp : ¬ PreconnectedSpace M := fun h => hc (@ConnectedSpace.mk _ _ h hM)
    rw [preconnectedSpace_iff_clopen] at hnp
    push Not at hnp
    obtain ⟨U, hU, hU0, hU1⟩ := hnp
    have piece : ∀ W : Set M, IsClopen W → W.Nonempty → IsZero ((((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of ↥W))) → False := by
      intro W hW hWne hWn
      have _ : CompactSpace ↥W := isCompact_iff_compactSpace.mp hW.isClosed.isCompact
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥W :=
        inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n))
          ↥(⟨W, hW.isOpen⟩ : TopologicalSpace.Opens M))
      obtain ⟨w, hw⟩ := hWne
      refine comp_false hA hB n hn ↥W ⟨w, hw⟩ fun k hk1 hk2 => ?_
      rcases lt_or_eq_of_le hk2 with hk | rfl
      · exact isZero_of_clopen W hW ⟨w, hw⟩ k (hlow k hk1 hk)
      · exact hWn
    have h1 : U.Nonempty := hU0
    have h2 : (Uᶜ).Nonempty := nonempty_compl.mpr hU1
    rcases clopen_split_top U hU h1 h2 n hn hZ.some with h | h
    · exact piece U hU h1 h
    · exact piece Uᶜ hU.compl h2 h

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
