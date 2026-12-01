import Mathlib

/-!
# OEIS A045831

Number of 4-core partitions of n.

Conjecturally, `Sum_n a(n) q^(8n+5)` equals the theta series of sodalite.

Convention: the theta series is taken about the centre of a sodalite cage. The vertices
are the integer points whose coordinates are, modulo 4, a permutation of `(0, ±1, 2)`.
The nearest shell has 24 vertices (squared norm 5) and `a(0) = 1`, so the series is
normalised by 24: the number of vertices of squared norm `8n+5` is `24 * a(n)`.
Every vertex has squared norm congruent to 5 mod 8, so no other powers of q occur.

Source: https://oeis.org/A045831

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a045831

/-- A partition is a 4-core if no hook length of its Young diagram is divisible by 4.
With parts in decreasing order, the hook length of cell `(i, j)` (0-indexed) is
`(l_i - j) + #{k > i : l_k > j}`. -/
def IsFourCore {n : ℕ} (p : Nat.Partition n) : Prop :=
  let l := p.parts.sort (· ≥ ·)
  ∀ i ∈ List.range l.length, ∀ j ∈ List.range (l.getD i 0),
    ¬ 4 ∣ (l.getD i 0 - j) + (l.drop (i + 1)).countP (fun m => decide (j < m))

instance {n : ℕ} (p : Nat.Partition n) : Decidable (IsFourCore p) := by
  unfold IsFourCore
  infer_instance

/-- The number of 4-core partitions of `n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => IsFourCore p)).card

/-- Membership in the sodalite vertex set, in coordinates centred on a cage. -/
def IsSodaliteVertex (v : ℤ × ℤ × ℤ) : Prop :=
  let r : Multiset ℤ := {v.1 % 4, v.2.1 % 4, v.2.2 % 4}
  r = {0, 1, 2} ∨ r = {0, 3, 2}

instance (v : ℤ × ℤ × ℤ) : Decidable (IsSodaliteVertex v) := by
  unfold IsSodaliteVertex
  infer_instance

/-- The number of sodalite vertices of squared norm `N`.
The box `[-N, N]^3` contains every such point. -/
def sodaliteCount (N : ℕ) : ℕ :=
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  ((I ×ˢ I ×ˢ I).filter (fun v =>
    IsSodaliteVertex v ∧ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = (N : ℤ))).card

theorem main : ∀ n : ℕ, sodaliteCount (8 * n + 5) = 24 * a n := by
  sorry

end OMA.S_oeis_a045831
