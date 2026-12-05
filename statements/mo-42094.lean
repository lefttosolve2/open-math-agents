import Mathlib

/-!
# Canonical seminorms on the p-adic Schwartz–Bruhat space

Source: https://mathoverflow.net/questions/42094.
In https://mathoverflow.net/a/99493 Emerton describes the natural
locally convex inductive limit over finite-dimensional spaces with fixed
compact support and a fixed radius of local constancy.

Here is a family of seminorms defined without choosing a basis.
Give every compact open U a nonnegative weight w(U). For each finite
indicator expansion f = sum a(U) 1_U, charge sum w(U) |a(U)|.
Take the infimum of these costs over all expansions of f. Varying w
gives the ordinary Schwartz–Bruhat topology.

Each locally constant f has finitely many nonzero values on its compact
support and every nonzero fiber is compact open, so such an expansion
always exists. Compactness also gives a common radius of local
constancy. A fixed support and radius allow evaluation on a finite net
to distinguish all members of that stage.

Every algebraic seminorm q is dominated by the displayed seminorm for
w(U) = q(1_U). The generated topology is therefore the finest locally
convex topology, as seen in the universal property below: the inclusions
of the finite-dimensional stages are continuous, and a linear map to
any seminorm-defined complex space is continuous exactly when all of
its restrictions to these stages are continuous.
-/

noncomputable section
open Set Function TopologicalSpace
open scoped BigOperators NNReal
namespace OMA.S_mo_42094

def testSub (X : Type*) [TopologicalSpace X] : Submodule ℂ (LocallyConstant X ℂ) where
  carrier := {f | HasCompactSupport (f : X → ℂ)}
  zero_mem' := by change HasCompactSupport (0 : X → ℂ); simp [HasCompactSupport]
  add_mem' := fun hf hg => HasCompactSupport.add hf hg
  smul_mem' := fun c f hf => by
    change HasCompactSupport ((fun _ : X => c) • (f : X → ℂ))
    exact HasCompactSupport.smul_left hf

abbrev Test (X : Type*) [TopologicalSpace X] := ↥(testSub X)

abbrev CompactOpen (X : Type*) [TopologicalSpace X] := {U : Set X // IsCompact U ∧ IsClopen U}

def charFun {X : Type*} [TopologicalSpace X] (U : CompactOpen X) : Test X := by
  classical
  let g := (LocallyConstant.const X (1 : ℂ)).indicator U.property.2
  refine ⟨g, ?_⟩
  change IsCompact (closure (Function.support (g : X → ℂ)))
  apply U.property.1.of_isClosed_subset isClosed_closure
  apply closure_minimal _ U.property.2.isClosed
  intro x hx
  by_contra hn
  exact hx (LocallyConstant.indicator_of_notMem _ _ hn)

def level {X : Type*} [MetricSpace X] (K : Set X) (r : ℝ) : Submodule ℂ (Test X) where
  carrier := {f | (∀ x, x ∉ K → f.val x = 0) ∧
    (∀ x y, dist x y < r → f.val x = f.val y)}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun x hx => by change f.val x + g.val x = 0; rw [hf x hx,hg x hx,add_zero],
      fun x y hd => by change f.val x + g.val x = _; rw [hf' x y hd,hg' x y hd]; rfl⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨fun x hx => by change c * f.val x = 0; rw [hf x hx,mul_zero],
      fun x y hd => by change c * f.val x = _; rw [hf' x y hd]; rfl⟩

def weightedSum {I : Type*} (w : I → ℝ≥0) (v : I →₀ ℂ) : ℝ :=
  v.sum (fun i a => (w i : ℝ) * ‖a‖)

def expand (X : Type*) [TopologicalSpace X] : (CompactOpen X →₀ ℂ) →ₗ[ℂ] Test X :=
  Finsupp.linearCombination ℂ charFun

def IsTestTopology {X : Type*} [MetricSpace X]
    (P : SeminormFamily ℂ (Test X) (CompactOpen X → ℝ≥0)) : Prop :=
  letI := P.moduleFilterBasis.topology
  (∀ (K : Set X) (_ : IsCompact K) (r : ℝ) (_ : 0 < r),
     @Continuous (level K r) (Test X) (moduleTopology ℂ (level K r)) _
       (level K r).subtype) ∧
  (∀ (F : Type) [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]
     (L : Test X →ₗ[ℂ] F), Continuous L ↔
       ∀ (K : Set X) (_ : IsCompact K) (r : ℝ) (_ : 0 < r),
         @Continuous (level K r) F (moduleTopology ℂ (level K r)) _ (L.comp (level K r).subtype))

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    let X := ℚ_[p]
    (∀ f : Test X, ∃ K : Set X, IsCompact K ∧ ∃ r : ℝ, 0 < r ∧ f ∈ level K r) ∧
    (∀ (K : Set X) (_ : IsCompact K) (r : ℝ), 0 < r → FiniteDimensional ℂ (level K r)) ∧
    ∃ P : SeminormFamily ℂ (Test X) (CompactOpen X → ℝ≥0),
      (∀ w f, P w f = sInf {t : ℝ | ∃ a : CompactOpen X →₀ ℂ,
        expand X a = f ∧ weightedSum w a = t}) ∧
      (∀ q : Seminorm ℂ (Test X), q ≤ P (fun U => (q (charFun U)).toNNReal)) ∧
      IsTestTopology P := by
  sorry

end OMA.S_mo_42094
