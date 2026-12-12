import Mathlib

/-!
# A primitive-period criterion and an open class of index-bounded metrics
Source: https://mathoverflow.net/questions/365159
Credit: @treybeathard-jpg

A consists of unit initial vectors paired with positive return times.
Length is the return time, so energy on the unit parameter interval is
length squared (up to the conventional factor 1/2). I is the periodic
Morse index, D is the fixed-endpoint index, counting interior conjugate
points with multiplicity. We state explicitly the inputs from the index
form, the periodic flow and compactness. The proof file derives them for
closed Riemannian manifolds. Constant loops have zero energy and can be
omitted. We treat all iterates.

In the second result P parametrizes metrics, V is the compact space of
initial directions and U j is the open locus where the first j+1 units of
geodesic have a strictly negative fixed-endpoint variation. The last
hypothesis is the index lower bound by independent disjoint blocks.
-/
namespace OMA.S_mo_365159
open Set Filter Topology

def IndexBounded {A : Type} (L : A → ℝ) (I : A → ℕ) : Prop :=
  ∀ k, ∃ B : ℝ, ∀ a, I a = k → L a ^ 2 ≤ B

structure Returns {A : Type} [TopologicalSpace A]
    (L : A → ℝ) (I D : A → ℕ) (prim : Set A) (it : A → ℕ → A) (n : ℕ) : Prop where
  pos : ∀ a, 0 < L a
  compact : ∀ R, IsCompact {a | L a ≤ R}
  lower : ∀ a, D a ≤ I a
  upper : ∀ a, I a ≤ D a + n
  first : ∀ a, it a 1 = a
  scale : ∀ a m, 0 < m → L (it a m) = m * L a
  generate : ∀ a, ∃ b ∈ prim, ∃ m, 0 < m ∧ it b m = a
  unstable : ∀ m, IsOpen {a | 0 < D (it a (m+1))}
  blocks : ∀ a m r s, 0 < m → 0 < r → r*m ≤ s → r * D (it a m) ≤ D (it a s)
theorem main :
    (∀ (A : Type) [TopologicalSpace A] (L : A → ℝ) (I D : A → ℕ)
       (prim : Set A) (it : A → ℕ → A) (n : ℕ), Returns L I D prim it n →
      (IndexBounded L I ↔
        (∀ k : ℕ, ∃ B : ℝ, ∀ a ∈ prim, D a ≤ k → L a ≤ B) ∧
        (∀ a, ∃ m : ℕ, 0 < D (it a (m+1))))) ∧
    ∀ (P V : Type) [TopologicalSpace P] [TopologicalSpace V] [CompactSpace V]
      (A : P → Type) (L : ∀ g, A g → ℝ) (I : ∀ g, A g → ℕ)
      (U : ℕ → Set (P × V)) (g₀ : P),
      (∀ j, IsOpen (U j)) → Monotone U → (∀ x, ∃ j, (g₀, x) ∈ U j) →
      (∀ g j, (∀ x, (g,x) ∈ U j) → ∀ a : A g, ∀ r : ℕ,
        (r:ℝ) * (j+1) ≤ L g a → r ≤ I g a) →
      ∃ j : ℕ, ∀ᶠ g in 𝓝 g₀, ∀ a : A g, L g a < (I g a + 1 : ℝ) * (j+1) := by
  sorry
end OMA.S_mo_365159
