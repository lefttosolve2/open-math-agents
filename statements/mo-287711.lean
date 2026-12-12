import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Defs.Sequences
import Mathlib.Topology.Separation.Hausdorff

/-!
# Small cardinals related to topological convergence

Source: https://mathoverflow.net/questions/287711
Credit: @shayan621993

Santi Spadaro asks whether `csnf = 𝔞` and `snf = 𝔟` in ZFC. Here `snf` is the least
character of a Hausdorff sequential space that is not Fréchet–Urysohn. The minimum `csnf`
also requires compactness. The conventions for `𝔞` and `𝔟` follow Angelo Bella,
*On sequential implying Fréchet*, Questions 8–9 and the definitions on p. 99.
Reference: https://www.jstage.jst.go.jp/article/qagt/39/2/39_99/_article
-/

namespace OMA.S_mo_287711

universe u

open Filter
open scoped Topology

/-- The least cardinality of a neighborhood basis at a point. -/
noncomputable def pointCharacter {X : Type u} [TopologicalSpace X] (x : X) : Cardinal.{u} :=
  sInf {κ | ∃ B : Set (Set X), Cardinal.mk ↥B = κ ∧
    (∀ V ∈ B, V ∈ 𝓝 x) ∧ ∀ U ∈ 𝓝 x, ∃ V ∈ B, V ⊆ U}

/-- The character of a space is the supremum of its point characters. -/
noncomputable def spaceCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, pointCharacter x

/-- The least size of a family of functions `ℕ → ℕ` unbounded under eventual domination. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (ℕ → ℕ), Cardinal.mk ↥F = κ ∧
    ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ (∀ᶠ n in atTop, f n ≤ g n)}

/-- The least size of an infinite maximal almost-disjoint family of infinite sets of naturals. -/
noncomputable def almostDisjointnessNumber : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (Set ℕ), Cardinal.mk ↥F = κ ∧ F.Infinite ∧
    (∀ A ∈ F, A.Infinite) ∧ F.Pairwise (fun A B => (A ∩ B).Finite) ∧
    ∀ A : Set ℕ, A.Infinite → ∃ B ∈ F, (A ∩ B).Infinite}

/-- The least character of a Hausdorff sequential space that is not Fréchet–Urysohn. -/
noncomputable def snf : Cardinal.{u} :=
  sInf {κ | ∃ (X : Type u) (t : TopologicalSpace X),
    @T2Space X t ∧ @SequentialSpace X t ∧ ¬ @FrechetUrysohnSpace X t ∧
    @spaceCharacter X t = κ}

/-- The least character of a compact Hausdorff sequential space that is not Fréchet–Urysohn. -/
noncomputable def csnf : Cardinal.{u} :=
  sInf {κ | ∃ (X : Type u) (t : TopologicalSpace X),
    @T2Space X t ∧ @CompactSpace X t ∧ @SequentialSpace X t ∧ ¬ @FrechetUrysohnSpace X t ∧
    @spaceCharacter X t = κ}

theorem main : csnf.{u} = Cardinal.lift.{u, 0} almostDisjointnessNumber ∧
    snf.{u} = Cardinal.lift.{u, 0} boundingNumber := by
  sorry

end OMA.S_mo_287711

