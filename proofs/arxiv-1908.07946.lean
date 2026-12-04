import OMAStatements.S_arxiv_1908_07946
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1908.07946`: Bounded morphisms of permutation modules

For any `x : X →₀ ℚ`, its `ℓ¹` norm `l1 x = ∑ a ∈ x.support, |x a|` is nonnegative, subadditive,
homogeneous (`l1 (q • x) = |q| * l1 x`), and invariant under domain bijections
(`l1 (x.equivMapDomain e) = l1 x`).

Let `C = 1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) > 0`. Given any `a : X`, pick `r ∈ R` and `g : G`
with `g • r = a`. Then `Finsupp.single a 1 = (Finsupp.single r 1).equivMapDomain (MulAction.toPerm g)`,
so `G`-equivariance of `φ` and permutation invariance of `l1` give
`l1 (φ (Finsupp.single a 1)) = l1 (φ (Finsupp.single r 1)) ≤ C`. Expanding
`x = ∑ a ∈ x.support, x a • Finsupp.single a 1` and applying linearity and subadditivity yields
`l1 (φ x) ≤ C * l1 x`.
-/

open OMA.S_arxiv_1908_07946

private lemma l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1_eq_sum_of_subset {X : Type*} (x : X →₀ ℚ) (s : Finset X) (hs : x.support ⊆ s) :
    l1 x = ∑ a ∈ s, |x a| := by
  dsimp only [l1, Finsupp.sum]
  exact Finset.sum_subset hs fun a _ ha => by rw [Finsupp.notMem_support_iff.mp ha, abs_zero]

private lemma l1_add_le {X : Type*} (x y : X →₀ ℚ) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  let s := x.support ∪ y.support
  rw [l1_eq_sum_of_subset (x + y) s Finsupp.support_add,
    l1_eq_sum_of_subset x s Finset.subset_union_left,
    l1_eq_sum_of_subset y s Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [Finsupp.add_apply]; exact abs_add_le (x a) (y a)

private lemma l1_smul {X : Type*} (q : ℚ) (x : X →₀ ℚ) : l1 (q • x) = |q| * l1 x := by
  rw [l1_eq_sum_of_subset (q • x) x.support Finsupp.support_smul]
  dsimp only [l1, Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

private lemma l1_sum_le {ι X : Type*} (s : Finset ι) (f : ι → (X →₀ ℚ)) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma l1_equivMapDomain {X Y : Type*} (e : X ≃ Y) (x : X →₀ ℚ) :
    l1 (x.equivMapDomain e) = l1 x := by
  dsimp only [l1, Finsupp.sum, Finsupp.equivMapDomain]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR _ φ hφ
  let C : ℚ := 1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1))
  have hsum_nonneg : 0 ≤ ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) :=
    Finset.sum_nonneg fun r _ => l1_nonneg _
  have hCpos : 0 < C := by
    dsimp only [C]
    linarith
  have hbound : ∀ a : X, l1 (φ (Finsupp.single a 1)) ≤ C := by
    intro a
    rcases hR a with ⟨r, hrR, g, hgr⟩
    have hsingle : Finsupp.single a (1 : ℚ) =
        (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) := by
      rw [Finsupp.equivMapDomain_single]
      congr 1
      exact hgr.symm
    rw [hsingle, hφ g (Finsupp.single r 1), l1_equivMapDomain]
    have hle : l1 (φ (Finsupp.single r 1)) ≤ ∑ r' ∈ R, l1 (φ (Finsupp.single r' 1)) :=
      Finset.single_le_sum (fun r' _ => l1_nonneg _) hrR
    dsimp only [C]
    linarith
  refine ⟨C, hCpos, fun x => ?_⟩
  have hx : x = ∑ a ∈ x.support, x a • Finsupp.single a (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    dsimp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  calc
    l1 (φ x) = l1 (∑ a ∈ x.support, x a • φ (Finsupp.single a 1)) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => map_smul φ (x a) (Finsupp.single a 1)
    _ ≤ ∑ a ∈ x.support, l1 (x a • φ (Finsupp.single a 1)) := l1_sum_le _ _
    _ = ∑ a ∈ x.support, |x a| * l1 (φ (Finsupp.single a 1)) :=
      Finset.sum_congr rfl fun a _ => l1_smul (x a) _
    _ ≤ ∑ a ∈ x.support, |x a| * C :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (abs_nonneg _)
    _ = C * l1 x := by
      dsimp only [l1, Finsupp.sum]
      rw [← Finset.sum_mul, mul_comm]
