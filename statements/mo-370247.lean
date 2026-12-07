import Mathlib

/-!
# Homotopy limits of section spaces

Source: https://mathoverflow.net/questions/370247 (posed by user126256, 2020-08-27)

Let `𝒰 = {U i}` be an open cover of a topological space `B`, and let `p : E → B` be a fibration.
Restricting local sections along inclusions of finite intersections of members of `𝒰` equips the
section spaces (each with the compact-open topology) with the structure of a cosimplicial
topological space `Γ(E)_𝒰`, together with a canonical comparison map `Γ(E) → holim Γ(E)_𝒰` from the
space of global sections to the homotopy limit.

Question 1 asks whether this comparison map is always a weak equivalence.

Conventions:
* `main` formalizes Question 1 for arbitrary topological spaces `B`, open covers `U` of `B`, and
  Hurewicz fibrations `p : E → B`. (The source writes "(Serre? Hurewicz?) fibration"; every
  Hurewicz fibration is a Serre fibration, so the Hurewicz formulation is the stronger hypothesis
  when testing whether `main` holds in general.)
* Global and local section spaces carry the subspace topology from Mathlib's compact-open topology
  on `C(B, E)` and `C(V, E)`. In cosimplicial degree `n : SimplexCategory`, `Γ(E)_𝒰(n)` is the
  product over tuples `α : Fin (n.len + 1) → ι` of the section spaces on `⋂ j, U (α j)`.
* `CosimplicialHolim` is the standard Bousfield-Kan homotopy limit `holim_Δ X` of a cosimplicial
  space `X : SimplexCategory ⥤ TopCat`, formed as the topological end of compact-open mapping
  spaces `C(|N(Over n)|, X(n))` using Mathlib's `CategoryTheory.Over`, `CategoryTheory.nerve`, and
  geometric realization `SSet.toTop`.
* `IsWeakHomotopyEquivalence` asks that the induced maps on `π₀` (`ZerothHomotopy`) and on all
  higher homotopy groups `π_{k+1}` (`HomotopyGroup.Pi (k + 1)`) at every basepoint be bijective.
* Question 2 (concerning singular cochain DGAs) is not formalized here.
-/

namespace OMA.S_mo_370247

open CategoryTheory TopologicalSpace

/-- A continuous map `p : E → B` satisfying the Hurewicz homotopy lifting property with respect to
all topological spaces `Z`. -/
def IsHurewiczFibration {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) : Prop :=
  Continuous p ∧
    ∀ (Z : Type) [TopologicalSpace Z] (f : C(Z, E)) (H : C(Z × unitInterval, B)),
      (∀ z : Z, H (z, 0) = p (f z)) →
      ∃ G : C(Z × unitInterval, E),
        (∀ z : Z, G (z, 0) = f z) ∧ ∀ (z : Z) (t : unitInterval), p (G (z, t)) = H (z, t)

/-- The space `Γ(E)` of continuous global sections of `p : E → B`, carrying the subspace topology
from the compact-open topology on `C(B, E)`. -/
def GlobalSectionSpace {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) : Type :=
  { s : C(B, E) // ∀ b : B, p (s b) = b }

instance instTopologicalSpaceGlobalSectionSpace {B E : Type} [TopologicalSpace B]
    [TopologicalSpace E] (p : E → B) : TopologicalSpace (GlobalSectionSpace p) :=
  instTopologicalSpaceSubtype

/-- The space `Γ(E|_V)` of continuous local sections of `p : E → B` over an open subset `V` of `B`,
carrying the subspace topology from the compact-open topology on `C(V, E)`. -/
def LocalSectionSpace {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (V : Opens B) : Type :=
  { s : C(V, E) // ∀ x : V, p (s x) = x.1 }

instance instTopologicalSpaceLocalSectionSpace {B E : Type} [TopologicalSpace B]
    [TopologicalSpace E] (p : E → B) (V : Opens B) : TopologicalSpace (LocalSectionSpace p V) :=
  instTopologicalSpaceSubtype

/-- Continuous restriction `Γ(E|_W) → Γ(E|_V)` along an inclusion `V ≤ W` of open sets. -/
def restrictLocalSection {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) {V W : Opens B} (h : V ≤ W) :
    C(LocalSectionSpace p W, LocalSectionSpace p V) :=
  ⟨fun s => ⟨s.1.comp ⟨Set.inclusion h, continuous_inclusion h⟩, fun x => s.2 ⟨x.1, h x.2⟩⟩,
    Continuous.subtype_mk
      ((ContinuousMap.continuous_precomp
        ⟨Set.inclusion h, continuous_inclusion h⟩).comp continuous_subtype_val) _⟩

/-- Continuous restriction `Γ(E) → Γ(E|_V)` from global sections to an open subset `V`. -/
def restrictGlobalSection {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (V : Opens B) :
    C(GlobalSectionSpace p, LocalSectionSpace p V) :=
  ⟨fun s => ⟨s.1.comp ⟨Subtype.val, continuous_subtype_val⟩, fun x => s.2 x.1⟩,
    Continuous.subtype_mk
      ((ContinuousMap.continuous_precomp
        ⟨Subtype.val, continuous_subtype_val⟩).comp continuous_subtype_val) _⟩

/-- The finite intersection `⋂ j, U (α j)` indexed by a tuple `α : Fin (n.len + 1) → ι`. -/
def cechOpen {B ι : Type} [TopologicalSpace B] (U : ι → Opens B)
    (n : SimplexCategory) (α : Fin (n.len + 1) → ι) : Opens B :=
  ⨅ j : Fin (n.len + 1), U (α j)

/-- Degree-`n` space of the Čech cosimplicial section space `Γ(E)_𝒰`. -/
def cechSectionSpace {B E ι : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (U : ι → Opens B) (n : SimplexCategory) : Type :=
  ∀ α : Fin (n.len + 1) → ι, LocalSectionSpace p (cechOpen U n α)

instance instTopologicalSpaceCechSectionSpace {B E ι : Type} [TopologicalSpace B]
    [TopologicalSpace E] (p : E → B) (U : ι → Opens B) (n : SimplexCategory) :
    TopologicalSpace (cechSectionSpace p U n) :=
  Pi.topologicalSpace

/-- The cosimplicial topological space `Γ(E)_𝒰 : SimplexCategory ⥤ TopCat` of local sections over
the Čech nerve of `U`. -/
def cechSectionCosimplicial {B E ι : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (U : ι → Opens B) : SimplexCategory ⥤ TopCat.{0} where
  obj n := TopCat.of (cechSectionSpace p U n)
  map θ := TopCat.ofHom
    ⟨fun s α =>
        restrictLocalSection p (le_iInf (fun i => iInf_le (fun j => U (α j)) (θ.toOrderHom i)))
          (s (fun i => α (θ.toOrderHom i))),
      continuous_pi (fun α =>
        (restrictLocalSection p
          (le_iInf (fun i => iInf_le (fun j => U (α j)) (θ.toOrderHom i)))).continuous.comp
          (continuous_apply (fun i => α (θ.toOrderHom i))))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Geometric realization `|N(Δ ↓ n)|` of the nerve of the overcategory `Over n`. -/
noncomputable abbrev overNerveRealization (n : SimplexCategory) : TopCat.{0} :=
  SSet.toTop.{0}.obj (nerve (Over n))

/-- Functorial action `|N(Δ ↓ m)| → |N(Δ ↓ n)|` of a morphism `θ : m ⟶ n` in `SimplexCategory`. -/
noncomputable def overNerveRealizationMap {m n : SimplexCategory} (θ : m ⟶ n) :
    C(overNerveRealization m, overNerveRealization n) :=
  (SSet.toTop.{0}.map (nerveMap (Over.map θ))).hom

/-- The Bousfield-Kan homotopy limit `holim_Δ X` of a cosimplicial space `X`, defined as the end
of compact-open function spaces `C(|N(Δ ↓ n)|, X(n))` with the induced subspace topology. -/
noncomputable def CosimplicialHolim (X : SimplexCategory ⥤ TopCat.{0}) : Type :=
  { Φ : ∀ n : SimplexCategory, C(overNerveRealization n, X.obj n) //
    ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n) (z : overNerveRealization m),
      (X.map θ).hom (Φ m z) = Φ n (overNerveRealizationMap θ z) }

noncomputable instance instTopologicalSpaceCosimplicialHolim (X : SimplexCategory ⥤ TopCat.{0}) :
    TopologicalSpace (CosimplicialHolim X) :=
  instTopologicalSpaceSubtype

/-- The canonical comparison map `Γ(E) → holim_Δ Γ(E)_𝒰` sending a global section to its constant
family of restrictions over all Čech intersections. -/
noncomputable def sectionHolimComparison {B E ι : Type} [TopologicalSpace B] [TopologicalSpace E]
    (p : E → B) (U : ι → Opens B) :
    C(GlobalSectionSpace p, CosimplicialHolim (cechSectionCosimplicial p U)) :=
  ⟨fun s =>
    ⟨fun n => ContinuousMap.const (overNerveRealization n)
        (fun α => restrictGlobalSection p (cechOpen U n α) s),
      fun _ _ _ _ => rfl⟩,
    Continuous.subtype_mk
      (continuous_pi (fun n =>
        ContinuousMap.continuous_of_continuous_uncurry
          (fun s : GlobalSectionSpace p =>
            ContinuousMap.const (overNerveRealization n)
              (fun α => restrictGlobalSection p (cechOpen U n α) s))
          (continuous_pi (fun α =>
            (restrictGlobalSection p (cechOpen U n α)).continuous.comp continuous_fst)))) _⟩

/-- The induced map `π₀(X) → π₀(Y)` on path components. -/
def zerothHomotopyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f (fun _ _ h => Nonempty.elim h (fun γ => ⟨γ.map f.continuous⟩))

/-- Pushforward of a based `N`-loop along a continuous map `f : C(X, Y)`. -/
def mapGenLoop {N X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (g : GenLoop N X x) : GenLoop N Y (f x) :=
  ⟨f.comp g.1, fun y hy => congrArg f (g.2 y hy)⟩

/-- The induced map `π_k(X, x) → π_k(Y, f x)` on homotopy groups. -/
def homotopyGroupMap (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : HomotopyGroup.Pi k X x → HomotopyGroup.Pi k Y (f x) :=
  Quotient.map' (mapGenLoop f)
    (fun _ _ h => Nonempty.elim h (fun H => ⟨H.compContinuousMap f⟩))

/-- A continuous map `f : C(X, Y)` is a weak homotopy equivalence if it induces bijections on `π₀`
and on `π_{k+1}(-, x)` for every `k : ℕ` and every basepoint `x : X`. -/
def IsWeakHomotopyEquivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap f) ∧
    ∀ (k : ℕ) (x : X), Function.Bijective (homotopyGroupMap (k + 1) f x)

/-- Question 1 of MathOverflow 370247: for every open cover `U` of a topological space `B` and
every Hurewicz fibration `p : E → B`, is the canonical comparison map `Γ(E) → holim_Δ Γ(E)_𝒰` a
weak homotopy equivalence? -/
theorem main :
    ∀ (B E ι : Type) [TopologicalSpace B] [TopologicalSpace E]
      (p : E → B) (U : ι → Opens B),
      IsHurewiczFibration p →
      (∀ b : B, ∃ i : ι, b ∈ U i) →
      IsWeakHomotopyEquivalence (sectionHolimComparison p U) := by
  sorry

end OMA.S_mo_370247
