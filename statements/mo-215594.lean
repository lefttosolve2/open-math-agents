import Mathlib

/-!
# Subsequences giving a prescribed pointed ultralimit
Source: https://mathoverflow.net/questions/215594
Credit: @treybeathard-jpg

The usual complete Riemannian interpretation has a positive answer. The
stated Ricci bound gives uniform finite net bounds by volume comparison.
If completeness is omitted a bounded flat open comb gives a negative
answer. Both parts below are metric statements. The proof file gives
the comparison argument and an explicit open subset of the plane.

An ultralimit of bounded sequences has a surjective quotient map (extended
arbitrarily off the bounded sequences). Distances are limits along a free
ultrafilter. We work more generally with any nontrivial filter with these
properties. At scale m we use paired nets covering the m-balls, including
the basepoints, with radius and distance error at most 1/(m+1). Centers
may lie in the slightly larger ambient spaces, as usual for pointed GH.
-/
namespace OMA.S_mo_215594
open Filter Topology TopologicalSpace
variable {X : Type} [MetricSpace X] {M : ℕ → Type} [∀ i, MetricSpace (M i)]

def Bdd (o u : ∀ i, M i) : Prop := ∃ R : ℝ, ∀ i, dist (u i) (o i) ≤ R

structure Limit (F : Filter ℕ) (o : ∀ i, M i) (q : (∀ i, M i) → X) : Prop where
  onto : ∀ x, ∃ u, Bdd o u ∧ q u = x
  metric : ∀ u v, Bdd o u → Bdd o v →
    Tendsto (fun i => dist (u i) (v i)) F (𝓝 (dist (q u) (q v)))

def UniformNets (o : ∀ i, M i) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ N : ℕ, ∀ i, ∃ a : Fin N → M i,
    (∀ j, dist (a j) (o i) ≤ R) ∧
    ∀ x, dist x (o i) ≤ R → ∃ j, dist x (a j) ≤ ε

def Paired {Y : Type} [MetricSpace Y] (p : X) (o : Y) (R ε : ℝ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → X) (b : Fin N → Y),
    (∀ x, dist x p ≤ R → ∃ j, dist x (a j) ≤ ε) ∧
    (∀ y, dist y o ≤ R → ∃ j, dist y (b j) ≤ ε) ∧
    (∀ j, |dist (a j) p - dist (b j) o| ≤ ε) ∧
    (∀ j k, |dist (a j) (a k) - dist (b j) (b k)| ≤ ε)
theorem main :
    ∀ (X : Type) [MetricSpace X] (M : ℕ → Type) [∀ i, MetricSpace (M i)]
      (o : ∀ i, M i) (F : Filter ℕ) [F.NeBot] (_ : F ≤ atTop)
      (q : (∀ i, M i) → X), Limit F o q →
    (UniformNets o → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ,
      Paired (q o) (o (φ m)) m (1 / (m + 1 : ℝ))) ∧
    (∀ (a : ∀ i, ℕ → M i), (∀ i j, dist (a i j) (o i) ≤ 4) →
      (∀ i j k, j ≠ k → 1 ≤ dist (a i j) (a i k)) →
      ∀ (Y : Type) [MetricSpace Y] [SeparableSpace Y] (f : X → Y),
        ¬ ∀ x y, |dist (f x) (f y) - dist x y| ≤ 1/2) := by
  sorry
end OMA.S_mo_215594
