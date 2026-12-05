import Mathlib

/-!
# Explicit dense open families for nowhere Baire powers

The question asks how to prove the nowhere Baire assertion in the
Fleissner–Kunen example, and whether its proposed dense open family works.
Source: https://mathoverflow.net/questions/334400/nowhere-baire-spaces.
Original construction: W. G. Fleissner and K. Kunen, Barely Baire spaces,
Fundamenta Mathematicae 101 (1978), 229–240, doi:10.4064/fm-101-3-229-240.

Each row consists of a color sequence y and a height sequence f. Its supremum
belongs to a stationary set A_s whose label s differs from y at every
coordinate. Use the product topology of discrete colors and heights. Height
is the ordinary supremum of the sequence, as in the question.

For every ordered pair i,j and every k require some height in row j to exceed
the kth height in row i. These conditions are open and dense and force all
suprema to coincide. Disjointness of the A_s gives a single label s avoided by
every row. For finite m add the open dense condition that some column k has
entry i in row i for each color i. The row indexed by s(k) contradicts
avoidance. For countable m use one open dense condition for each color a:
some row takes color a at coordinate zero. Apply it with a=s(0).

Pairwise distinct row labels alone only settle the two-color case. For three
or more colors, mark a different position in each row using two colors and
use a single third color as the common forbidden label. A cofinal sequence
strictly below a point of countable cofinality in that label's stationary set
supplies all rows with the same supremum and puts each entry strictly below
it, as the proposed dense sets require for distinct rows. If the original
indices i=j are included literally, the stated inequality y_i≠y_i is
impossible. The question concerns the nowhere Baire power; the smaller
powers being Baire is background from the source construction.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace OMA.S_mo_334400

/-- y is the color sequence and f is the ordinal sequence, with the subspace
topology from the two products of discrete spaces. The label of sup(range f)
has a different color at every coordinate of y. -/
def Space {ι κ : Type} [LinearOrder κ] (A : (ℕ → ι) → Set κ) :=
  {p : (ℕ → ι) × (ℕ → κ) //
    ∃ (s : ℕ → ι) (γ : κ), γ ∈ A s ∧ IsLUB (range p.2) γ ∧ ∀ k, p.1 k ≠ s k}

instance {ι κ : Type} [LinearOrder κ] [TopologicalSpace ι] [TopologicalSpace κ]
    (A : (ℕ → ι) → Set κ) : TopologicalSpace (Space A) := inferInstanceAs
      (TopologicalSpace (Subtype _))

section
variable {ι κ : Type} [LinearOrder κ] [TopologicalSpace ι] [TopologicalSpace κ]
  [DiscreteTopology ι] [DiscreteTopology κ] {A : (ℕ → ι) → Set κ}
def cross {J : Type} (i j : J) (k : ℕ) : Set (J → Space A) :=
  {z | ∃ n, (z i).val.2 k < (z j).val.2 n}
end

/-- A countable family of dense open sets with empty total intersection. -/
def NowhereBaire (X : Type) [TopologicalSpace X] : Prop :=
  ∃ S : Set (Set X), S.Countable ∧ (∀ U ∈ S, IsOpen U ∧ Dense U) ∧ ⋂₀ S = ∅

theorem main :
    (∀ (ι κ : Type) [Finite ι] [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
        [Nonempty κ] [LinearOrder κ] [NoMaxOrder κ] [TopologicalSpace κ] [DiscreteTopology κ]
        (A : (ℕ → ι) → Set κ), (∀ s, IsStationary (A s)) →
      Pairwise (fun s t => Disjoint (A s) (A t)) → NowhereBaire (ι → Space A)) ∧
    (∀ (κ : Type) [Nonempty κ] [LinearOrder κ] [NoMaxOrder κ] [TopologicalSpace κ]
        [DiscreteTopology κ] (A : (ℕ → ℕ) → Set κ), (∀ s, IsStationary (A s)) →
      Pairwise (fun s t => Disjoint (A s) (A t)) → NowhereBaire (ℕ → Space A)) ∧
    (∀ (ι κ : Type) [Countable ι] [LinearOrder κ] (A : (ℕ → ι) → Set κ)
        (a b c : ι), a ≠ b → a ≠ c → b ≠ c → ∀ γ ∈ A (fun _ => c),
      ∀ t : ℕ → κ, IsLUB (range t) γ → (∀ k, t k < γ) →
      ∃ z : ι → Space A, Function.Injective (fun i => (z i).val.1) ∧
        ∀ i, IsLUB (range (z i).val.2) γ ∧ ∀ k, (z i).val.2 k < γ) ∧
    (∀ (κ : Type) [LinearOrder κ] [TopologicalSpace κ] [DiscreteTopology κ]
        (A : (ℕ → Fin 2) → Set κ), Pairwise (fun s t => Disjoint (A s) (A t)) →
      ∀ (z : Fin 2 → Space A), (∀ i j k, z ∈ cross i j k) → (z 0).val.1 = (z 1).val.1) := by
  sorry

end OMA.S_mo_334400
