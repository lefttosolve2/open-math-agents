import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# About maps inducing bijections on homotopy classes

Source: https://mathoverflow.net/questions/151031

Let `f : X → Y` be a continuous map of connected CW complexes such that for every finite CW
complex `K`, the induced map `f_* : [K, X] → [K, Y]` on free homotopy classes of continuous maps
is a bijection. If `L` is a system of local coefficients on `Y`, thought of as a `ℤ[π₁(Y)]`-module,
such that `π₁(Y)` acts through an abelian group, is the induced map
`f_* : H_*(X, f^* L) → H_*(Y, L)` on homology with local coefficients an isomorphism in every
degree?
-/

namespace OMA.S_mo_151031

universe u v w

open Topology

noncomputable section

/-- The set `[K, Z]` of free (unbased) homotopy classes of continuous maps from `K` to `Z`. -/
def FreeHomotopyClasses (K : Type u) (Z : Type v) [TopologicalSpace K]
    [TopologicalSpace Z] : Type (max u v) :=
  Quot (@ContinuousMap.Homotopic K Z _ _)

/-- The postcomposition map `f_* : [K, X] → [K, Y]` on free homotopy classes induced by a
continuous map `f : C(X, Y)`. -/
def freeHomotopyMap (K : Type u) {X : Type v} {Y : Type w} [TopologicalSpace K]
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    FreeHomotopyClasses K X → FreeHomotopyClasses K Y :=
  Quot.map (fun g : C(K, X) => f.comp g)
    (fun _ _ h => (ContinuousMap.Homotopic.refl f).comp h)

/-- A `ℤ[G]`-module `L` on which the group `G` acts through an abelian group `A`. -/
def ActsThroughAbelianGroup (G : Type u) [Group G] (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ G) L] : Prop :=
  ∃ (A : Type u) (hA : CommGroup A) (φ : G →* A)
      (mA : @Module (MonoidAlgebra ℤ A) L (@MonoidAlgebra.semiring ℤ A _ hA.toMonoid) _),
    ∀ (g : G) (l : L),
      (MonoidAlgebra.single g (1 : ℤ)) • l =
        @SMul.smul _ _ mA.toSMul (MonoidAlgebra.single (φ g) (1 : ℤ)) l

/-- The `j`-th face map `δ_j : C(Δⁿ, Δⁿ⁺¹)` between standard topological simplices. -/
def simplexFace (n : ℕ) (j : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map (S := ℝ) j.succAbove, stdSimplex.continuous_map j.succAbove⟩

/-- The affine edge path from vertex `0` to vertex `1` in the standard `(n + 1)`-simplex `Δⁿ⁺¹`. -/
def simplexEdge01 (n : ℕ) :
    Path (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 2)))
      (stdSimplex.vertex (S := ℝ) (1 : Fin (n + 2))) :=
  let e : Fin 2 → Fin (n + 2) := fun b => if b = 0 then 0 else 1
  { toFun := stdSimplex.map (S := ℝ) e ∘ stdSimplexHomeomorphUnitInterval.symm
    continuous_toFun :=
      (stdSimplex.continuous_map (S := ℝ) e).comp
        stdSimplexHomeomorphUnitInterval.symm.continuous
    source' :=
      (congrArg (stdSimplex.map (S := ℝ) e)
        (stdSimplexHomeomorphUnitInterval.injective
          ((stdSimplexHomeomorphUnitInterval.apply_symm_apply 0).trans
            stdSimplexHomeomorphUnitInterval_zero.symm))).trans
        (stdSimplex.map_vertex (S := ℝ) e (0 : Fin 2))
    target' :=
      (congrArg (stdSimplex.map (S := ℝ) e)
        (stdSimplexHomeomorphUnitInterval.injective
          ((stdSimplexHomeomorphUnitInterval.apply_symm_apply 1).trans
            stdSimplexHomeomorphUnitInterval_one.symm))).trans
        (stdSimplex.map_vertex (S := ℝ) e (1 : Fin 2)) }

/-- A singular `n`-simplex in `(Z, z₀)` equipped with a path-homotopy lift of its initial vertex
from `z₀`, representing a singular `n`-simplex in the universal cover of `(Z, z₀)`. -/
structure LiftedSimplex (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (n : ℕ) : Type u where
  /-- The underlying singular `n`-simplex in `Z`. -/
  simplex : C(stdSimplex ℝ (Fin (n + 1)), Z)
  /-- Relative homotopy class of paths in `Z` from `z₀` to the `0`-th vertex of `simplex`. -/
  lift : Path.Homotopic.Quotient z₀ (simplex (stdSimplex.vertex (S := ℝ) 0))

/-- The `0`-th face of a lifted `(n + 1)`-simplex, transporting the lift along the `01`-edge. -/
def liftedFaceZero {Z : Type u} [TopologicalSpace Z] {z₀ : Z} {n : ℕ}
    (s : LiftedSimplex Z z₀ (n + 1)) : LiftedSimplex Z z₀ n where
  simplex := s.simplex.comp (simplexFace n 0)
  lift :=
    (s.lift.trans (Path.Homotopic.Quotient.mk ((simplexEdge01 n).map s.simplex.continuous))).cast
      rfl (congrArg s.simplex
        (stdSimplex.map_vertex (S := ℝ) (Fin.succAbove (0 : Fin (n + 2))) 0))

/-- The `(j + 1)`-th face of a lifted `(n + 1)`-simplex, preserving the initial vertex lift. -/
def liftedFaceSucc {Z : Type u} [TopologicalSpace Z] {z₀ : Z} {n : ℕ}
    (s : LiftedSimplex Z z₀ (n + 1)) (j : Fin (n + 1)) : LiftedSimplex Z z₀ n where
  simplex := s.simplex.comp (simplexFace n j.succ)
  lift :=
    s.lift.cast rfl
      (congrArg s.simplex (stdSimplex.map_vertex (S := ℝ) (Fin.succAbove j.succ) 0))

/-- The deck-transformation balancing subgroup identifying `(s · γ) ⊗ m` with `s ⊗ (γ • m)` in
`LiftedSimplex Z z₀ n →₀ M` for a left `ℤ[π₁(Z, z₀)]`-module `M`. -/
def localDeckRel (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) :
    AddSubgroup (LiftedSimplex Z z₀ n →₀ M) :=
  AddSubgroup.closure
    {c | ∃ (s : LiftedSimplex Z z₀ n) (γ : FundamentalGroup Z z₀) (m : M),
      c = Finsupp.single ⟨s.simplex, γ.toPath.trans s.lift⟩ m -
        Finsupp.single s ((MonoidAlgebra.single γ (1 : ℤ)) • m)}

/-- The group `C_n(Z, M) = C_n(Z̃) ⊗_{ℤ[π₁(Z, z₀)]} M` of singular `n`-chains of `(Z, z₀)` with
coefficients in the local system `M`. -/
abbrev LocalChain (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) : Type (max u v) :=
  (LiftedSimplex Z z₀ n →₀ M) ⧸ localDeckRel Z z₀ M n

/-- Unquotiented singular boundary operator `(LiftedSimplex Z z₀ (n + 1) →₀ M) →+ LocalChain`. -/
def preLocalBoundary (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) :
    (LiftedSimplex Z z₀ (n + 1) →₀ M) →+ LocalChain Z z₀ M n :=
  Finsupp.liftAddHom fun s =>
    (QuotientAddGroup.mk' (localDeckRel Z z₀ M n)).comp
      (Finsupp.singleAddHom (M := M) (liftedFaceZero s) +
        ∑ j : Fin (n + 1),
          (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.singleAddHom (M := M) (liftedFaceSucc s j))

/-- The singular boundary homomorphism `∂ : C_{n+1}(Z, M) →+ C_n(Z, M)` with local coefficients. -/
def localBoundary (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) :
    LocalChain Z z₀ M (n + 1) →+ LocalChain Z z₀ M n :=
  QuotientAddGroup.lift (localDeckRel Z z₀ M (n + 1)) (preLocalBoundary Z z₀ M n)
    ((AddSubgroup.closure_le _).mpr fun _ hc =>
      Exists.elim hc fun s hc => Exists.elim hc fun γ hc => Exists.elim hc fun m hcm =>
        let gm : M := (MonoidAlgebra.single γ (1 : ℤ)) • m
        let sγ : LiftedSimplex Z z₀ (n + 1) := ⟨s.simplex, γ.toPath.trans s.lift⟩
        let mkQ := QuotientAddGroup.mk' (localDeckRel Z z₀ M n)
        have hcast : ∀ {a b : Z} (h : b = a) (p : Path.Homotopic.Quotient z₀ a),
            (γ.toPath.trans p).cast rfl h = γ.toPath.trans (p.cast rfl h) :=
          fun {a _} h => Eq.rec (motive := fun _ hx => ∀ (p : Path.Homotopic.Quotient z₀ a),
            (γ.toPath.trans p).cast rfl hx.symm = γ.toPath.trans (p.cast rfl hx.symm))
            (fun _ => (Path.Homotopic.Quotient.cast_rfl_rfl _).trans
              (congrArg (γ.toPath.trans ·) (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)) h.symm
        let ep : Path.Homotopic.Quotient (s.simplex (stdSimplex.vertex (S := ℝ) 0))
            (s.simplex (stdSimplex.vertex (S := ℝ) 1)) :=
          Path.Homotopic.Quotient.mk ((simplexEdge01 n).map s.simplex.continuous)
        let heq0 := congrArg s.simplex
          (stdSimplex.map_vertex (S := ℝ) (Fin.succAbove (0 : Fin (n + 2))) 0)
        have hz : liftedFaceZero sγ =
            ⟨(liftedFaceZero s).simplex, γ.toPath.trans (liftedFaceZero s).lift⟩ :=
          congrArg (LiftedSimplex.mk (liftedFaceZero s).simplex)
            ((congrArg (fun q : Path.Homotopic.Quotient z₀
                (s.simplex (stdSimplex.vertex (S := ℝ) 1)) => q.cast rfl heq0)
              (Path.Homotopic.Quotient.trans_assoc γ.toPath s.lift ep)).trans
              (hcast heq0 (s.lift.trans ep)))
        have h0 : Finsupp.single (liftedFaceZero sγ) m -
            Finsupp.single (liftedFaceZero s) gm ∈ localDeckRel Z z₀ M n :=
          hz ▸ AddSubgroup.subset_closure ⟨liftedFaceZero s, γ, m, rfl⟩
        have hsj : ∀ j : Fin (n + 1),
            (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc sγ j) m -
              (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc s j) gm ∈
              localDeckRel Z z₀ M n := fun j =>
          have hj : liftedFaceSucc sγ j =
              ⟨(liftedFaceSucc s j).simplex, γ.toPath.trans (liftedFaceSucc s j).lift⟩ :=
            congrArg (LiftedSimplex.mk (liftedFaceSucc s j).simplex) (hcast _ s.lift)
          (zsmul_sub (Finsupp.single (liftedFaceSucc sγ j) m)
            (Finsupp.single (liftedFaceSucc s j) gm) ((-1 : ℤ) ^ (j : ℕ).succ)) ▸
            AddSubgroup.zsmul_mem _
              (hj ▸ AddSubgroup.subset_closure ⟨liftedFaceSucc s j, γ, m, rfl⟩) _
        have hval : ∀ (t : LiftedSimplex Z z₀ (n + 1)) (x : M),
            preLocalBoundary Z z₀ M n (Finsupp.single t x) =
              mkQ (Finsupp.single (liftedFaceZero t) x +
                ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ).succ •
                  Finsupp.single (liftedFaceSucc t j) x) := fun t x =>
          (Finsupp.liftAddHom_apply_single _ t x).trans
            (congrArg mkQ (congrArg (Finsupp.single (liftedFaceZero t) x + ·)
              (AddMonoidHom.finsetSum_apply _ _ x)))
        have hsum : (∑ j : Fin (n + 1),
              (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc sγ j) m) -
            (∑ j : Fin (n + 1),
              (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc s j) gm) ∈
            localDeckRel Z z₀ M n :=
          (Finset.sum_sub_distrib
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc sγ j) m)
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.single (liftedFaceSucc s j) gm)) ▸
            sum_mem fun j _ => hsj j
        have hdiff : preLocalBoundary Z z₀ M n (Finsupp.single sγ m - Finsupp.single s gm) = 0 :=
          ((preLocalBoundary Z z₀ M n).map_sub _ _).trans
            (((congrArg₂ (· - ·) (hval sγ m) (hval s gm)).trans
              (mkQ.map_sub _ _).symm).trans
              ((QuotientAddGroup.eq_zero_iff _).mpr
                ((add_sub_add_comm (Finsupp.single (liftedFaceZero sγ) m) _
                  (Finsupp.single (liftedFaceZero s) gm) _) ▸
                  AddSubgroup.add_mem _ h0 hsum)))
        hcm ▸ hdiff)

/-- Subgroup of `n`-cycles in `C_n(Z, M)` (all `0`-chains when `n = 0`, `ker ∂` when `n ≥ 1`). -/
def localCycles (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] :
    (n : ℕ) → AddSubgroup (LocalChain Z z₀ M n)
  | 0 => ⊤
  | n + 1 => (localBoundary Z z₀ M n).ker

/-- Subgroup of `n`-boundaries `im(∂ : C_{n+1}(Z, M) → C_n(Z, M))`. -/
def localBoundaries (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) :
    AddSubgroup (LocalChain Z z₀ M n) :=
  (localBoundary Z z₀ M n).range

/-- Singular homology group `H_n(Z, M)` of `(Z, z₀)` with coefficients in the local system `M`. -/
abbrev LocalHomology (Z : Type u) [TopologicalSpace Z] (z₀ : Z) (M : Type v) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Z z₀)) M] (n : ℕ) : Type (max u v) :=
  ↥(localCycles Z z₀ M n) ⧸
    (localBoundaries Z z₀ M n).comap (localCycles Z z₀ M n).subtype

/-- The pulled-back `ℤ[π₁(X, x₀)]`-module structure `f^* L` on `L` induced by `f : C(X, Y)`. -/
abbrev pullbackModule {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] :
    Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L :=
  Module.compHom L
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (FundamentalGroup.map f x₀)).toRingHom

/-- Pushforward of lifted singular `n`-simplices along a continuous map `f : C(X, Y)`. -/
def liftedSimplexMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (n : ℕ) (s : LiftedSimplex X x₀ n) : LiftedSimplex Y (f x₀) n where
  simplex := f.comp s.simplex
  lift := s.lift.map f

/-- Induced chain homomorphism `f_* : C_n(X, f^* L) →+ C_n(Y, L)`. -/
def localChainMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] (n : ℕ) :
    @LocalChain X _ x₀ L _ (pullbackModule f x₀ L) n →+ LocalChain Y (f x₀) L n :=
  let mX : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
  QuotientAddGroup.map (@localDeckRel X _ x₀ L _ mX n) (localDeckRel Y (f x₀) L n)
    (Finsupp.mapDomain.addMonoidHom (liftedSimplexMap f x₀ n))
    ((AddSubgroup.closure_le _).mpr fun _ hc =>
      Exists.elim hc fun s hc => Exists.elim hc fun γ hc => Exists.elim hc fun m hcm =>
        let mx : L := @SMul.smul _ _ mX.toSMul (MonoidAlgebra.single γ (1 : ℤ)) m
        let sγ : LiftedSimplex X x₀ n := ⟨s.simplex, γ.toPath.trans s.lift⟩
        let mp : (LiftedSimplex X x₀ n →₀ L) →+ (LiftedSimplex Y (f x₀) n →₀ L) :=
          Finsupp.mapDomain.addMonoidHom (liftedSimplexMap f x₀ n)
        have htr0 : ∀ (p : Path.Homotopic.Quotient x₀ x₀),
            (p.trans s.lift).map f = (p.map f).trans (s.lift.map f) :=
          fun p => Path.Homotopic.Quotient.ind₂
            (fun a b => congrArg Path.Homotopic.Quotient.mk (Path.map_trans a b f.continuous))
            p s.lift
        have htr : (γ.toPath.trans s.lift).map f =
            (FundamentalGroup.map f x₀ γ).toPath.trans (s.lift.map f) := htr0 γ.toPath
        have hls : liftedSimplexMap f x₀ n sγ =
            ⟨(liftedSimplexMap f x₀ n s).simplex,
              (FundamentalGroup.map f x₀ γ).toPath.trans (liftedSimplexMap f x₀ n s).lift⟩ :=
          congrArg (LiftedSimplex.mk (f.comp s.simplex)) htr
        have hsm : mx = (MonoidAlgebra.single (FundamentalGroup.map f x₀ γ) (1 : ℤ)) • m :=
          congrArg (· • m) (MonoidAlgebra.mapDomain_single (f := FundamentalGroup.map f x₀))
        have h1 : mp (Finsupp.single sγ m) =
            Finsupp.single ⟨(liftedSimplexMap f x₀ n s).simplex,
              (FundamentalGroup.map f x₀ γ).toPath.trans (liftedSimplexMap f x₀ n s).lift⟩ m :=
          Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · m) hls)
        have h2 : mp (Finsupp.single s mx) =
            Finsupp.single (liftedSimplexMap f x₀ n s)
              ((MonoidAlgebra.single (FundamentalGroup.map f x₀ γ) (1 : ℤ)) • m) :=
          Finsupp.mapDomain_single.trans (congrArg (Finsupp.single _) hsm)
        have hmem : mp (Finsupp.single sγ m - Finsupp.single s mx) ∈
            localDeckRel Y (f x₀) L n :=
          ((mp.map_sub _ _).trans (congrArg₂ (· - ·) h1 h2)).symm ▸
            AddSubgroup.subset_closure
              ⟨liftedSimplexMap f x₀ n s, FundamentalGroup.map f x₀ γ, m, rfl⟩
        hcm ▸ hmem)

/-- Induced homomorphism `f_* : H_n(X, f^* L) →+ H_n(Y, L)` on singular homology with local
coefficients. -/
def localHomologyMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (L : Type v) [AddCommGroup L]
    [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L] (n : ℕ) :
    @LocalHomology X _ x₀ L _ (pullbackModule f x₀ L) n →+ LocalHomology Y (f x₀) L n :=
  let mX : Module (MonoidAlgebra ℤ (FundamentalGroup X x₀)) L := pullbackModule f x₀ L
  have hcomm : ∀ (k : ℕ) (c : @LocalChain X _ x₀ L _ mX (k + 1)),
      localChainMap f x₀ L k (@localBoundary X _ x₀ L _ mX k c) =
        localBoundary Y (f x₀) L k (localChainMap f x₀ L (k + 1) c) := fun k =>
    Quotient.ind fun x =>
      Finsupp.induction_linear x
        (((localBoundary X x₀ L k).map_zero.symm ▸ (localChainMap f x₀ L k).map_zero).trans
          ((localChainMap f x₀ L (k + 1)).map_zero.symm ▸
            (localBoundary Y (f x₀) L k).map_zero).symm)
        (fun a b ha hb =>
          (((congrArg (localChainMap f x₀ L k)
            ((@localBoundary X _ x₀ L _ mX k).map_add a b)).trans
            ((localChainMap f x₀ L k).map_add _ _)).trans (congrArg₂ (· + ·) ha hb)).trans
            (((localBoundary Y (f x₀) L k).map_add _ _).symm.trans
              (congrArg (localBoundary Y (f x₀) L k)
                ((localChainMap f x₀ L (k + 1)).map_add a b).symm)))
        fun s m =>
          let sY := liftedSimplexMap f x₀ (k + 1) s
          have hfz : liftedSimplexMap f x₀ k (liftedFaceZero s) = liftedFaceZero sY :=
            congrArg (LiftedSimplex.mk (f.comp (s.simplex.comp (simplexFace k 0))))
              ((Path.Homotopic.Quotient.map_cast _).trans
                (congrArg (fun q : Path.Homotopic.Quotient (f x₀)
                    (f (s.simplex (stdSimplex.vertex (S := ℝ) 1))) =>
                  q.cast rfl (congrArg sY.simplex (stdSimplex.map_vertex (S := ℝ)
                    (Fin.succAbove (0 : Fin (k + 2))) 0)))
                  (Path.Homotopic.Quotient.ind
                    (motive := fun p =>
                      (p.trans (Path.Homotopic.Quotient.mk
                        ((simplexEdge01 k).map s.simplex.continuous))).map f =
                      (p.map f).trans (Path.Homotopic.Quotient.mk
                        ((simplexEdge01 k).map sY.simplex.continuous)))
                    (fun a => congrArg Path.Homotopic.Quotient.mk
                      (Path.map_trans a ((simplexEdge01 k).map s.simplex.continuous)
                        f.continuous)) s.lift)))
          have hfs : ∀ j : Fin (k + 1),
              liftedSimplexMap f x₀ k (liftedFaceSucc s j) = liftedFaceSucc sY j := fun j =>
            congrArg (LiftedSimplex.mk (f.comp (s.simplex.comp (simplexFace k j.succ))))
              (Path.Homotopic.Quotient.map_cast _)
          let g : (LiftedSimplex X x₀ k →₀ L) →+ (LiftedSimplex Y (f x₀) k →₀ L) :=
            Finsupp.mapDomain.addMonoidHom (liftedSimplexMap f x₀ k)
          let mkX := QuotientAddGroup.mk' (@localDeckRel X _ x₀ L _ mX k)
          let mkY := QuotientAddGroup.mk' (localDeckRel Y (f x₀) L k)
          let mkY1 := QuotientAddGroup.mk' (localDeckRel Y (f x₀) L (k + 1))
          let bX0 : LiftedSimplex X x₀ k →₀ L :=
            Finsupp.single (liftedFaceZero s) m +
              ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ).succ •
                Finsupp.single (liftedFaceSucc s j) m
          let bY0 : LiftedSimplex Y (f x₀) k →₀ L :=
            Finsupp.single (liftedFaceZero sY) m +
              ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ).succ •
                Finsupp.single (liftedFaceSucc sY j) m
          have hvalX : @localBoundary X _ x₀ L _ mX k ⟦Finsupp.single s m⟧ = mkX bX0 :=
            (Finsupp.liftAddHom_apply_single _ s m).trans
              (congrArg mkX (congrArg (Finsupp.single (liftedFaceZero s) m + ·)
                (AddMonoidHom.finsetSum_apply
                  (fun j : Fin (k + 1) =>
                    (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.singleAddHom (M := L) (liftedFaceSucc s j))
                  Finset.univ m)))
          have hvalY : localBoundary Y (f x₀) L k (mkY1 (Finsupp.single sY m)) = mkY bY0 :=
            (Finsupp.liftAddHom_apply_single _ sY m).trans
              (congrArg mkY (congrArg (Finsupp.single (liftedFaceZero sY) m + ·)
                (AddMonoidHom.finsetSum_apply
                  (fun j : Fin (k + 1) =>
                    (-1 : ℤ) ^ (j : ℕ).succ • Finsupp.singleAddHom (M := L) (liftedFaceSucc sY j))
                  Finset.univ m)))
          have hsum : g bX0 = bY0 :=
            (g.map_add _ _).trans (congrArg₂ (· + ·)
              (Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · m) hfz))
              ((map_sum g _ Finset.univ).trans (Finset.sum_congr rfl fun j _ =>
                (map_zsmul g _ _).trans (congrArg ((-1 : ℤ) ^ (j : ℕ).succ • ·)
                  (Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · m) (hfs j)))))))
          have hmap : localChainMap f x₀ L (k + 1) ⟦Finsupp.single s m⟧ =
              mkY1 (Finsupp.single sY m) :=
            congrArg mkY1 (Finsupp.mapDomain_single (f := liftedSimplexMap f x₀ (k + 1)))
          (congrArg (localChainMap f x₀ L k) hvalX).trans
            ((congrArg mkY hsum : localChainMap f x₀ L k (mkX bX0) = mkY bY0).trans
              (hvalY.symm.trans (congrArg (localBoundary Y (f x₀) L k) hmap.symm)))
  have hcyc : ∀ (m : ℕ), ∀ c ∈ @localCycles X _ x₀ L _ mX m,
      localChainMap f x₀ L m c ∈ localCycles Y (f x₀) L m := fun m =>
    Nat.casesOn m (fun _ _ => trivial) fun k c hc =>
      (hcomm k c).symm.trans ((congrArg (localChainMap f x₀ L k) hc).trans
        (AddMonoidHom.map_zero _))
  let cX := @localCycles X _ x₀ L _ mX n
  let cY := localCycles Y (f x₀) L n
  let bX := @localBoundaries X _ x₀ L _ mX n
  let bY := localBoundaries Y (f x₀) L n
  let rmap : ↥cX →+ ↥cY :=
    { toFun := fun z => ⟨localChainMap f x₀ L n z.1, hcyc n z.1 z.2⟩
      map_zero' := Subtype.ext ((localChainMap f x₀ L n).map_zero)
      map_add' := fun a b => Subtype.ext ((localChainMap f x₀ L n).map_add a.1 b.1) }
  QuotientAddGroup.map (bX.comap cX.subtype) (bY.comap cY.subtype) rmap
    (fun _ hz => Exists.elim hz fun b hb =>
      ⟨localChainMap f x₀ L (n + 1) b, (hcomm n b).symm.trans (congrArg _ hb)⟩)

/-- Every continuous map `f : X → Y` between connected CW complexes inducing bijections
`f_* : [K, X] → [K, Y]` on free homotopy classes for all finite CW complexes `K` is an abelian
homology equivalence: for every `ℤ[π₁(Y)]`-module `L` on which `π₁(Y)` acts through an abelian
group, `f_* : H_n(X, f^* L) → H_n(Y, L)` is an isomorphism in every degree `n`. -/
theorem main :
    ∀ {X Y : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
      [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)]
      [ConnectedSpace Y] (f : C(X, Y)),
      (∀ (K : Type u) [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
          [CWComplex.Finite (Set.univ : Set K)],
        Function.Bijective (freeHomotopyMap K f)) →
      ∀ (x₀ : X) (L : Type v) [AddCommGroup L]
        [Module (MonoidAlgebra ℤ (FundamentalGroup Y (f x₀))) L],
        ActsThroughAbelianGroup (FundamentalGroup Y (f x₀)) L →
        ∀ n : ℕ, Function.Bijective (localHomologyMap f x₀ L n) := by
  sorry

end

end OMA.S_mo_151031
