import OMAStatements.S_arxiv_2608_11325
import Mathlib

/-!
In each degree, rank-nullity for `d (k-1)` gives `dim C_k = dim Z_k + r_k`, and the quotient formula
gives `dim Z_k = dim H_k + r_{k+1}` (the boundaries sit inside the cycles since `d ∘ d = 0`).
Summing against `x^k` in any commutative ring, and shifting the `r_k` sum using `r_0 = 0` and
`r_{n+1} = 0`, gives the polynomial identity; evaluating at `x = -1` gives the Euler identity.
-/

open OMA.S_arxiv_2608_11325 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hd n hn
  have hA : ∀ k, Module.finrank K (C k) =
      Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
    intro k
    have hle : LinearMap.range (d k) ≤ Z C d k := by
      cases k with
      | zero =>
        show _ ≤ (⊤ : Submodule K (C 0))
        exact le_top
      | succ j =>
        show LinearMap.range (d (j + 1)) ≤ LinearMap.ker (d j)
        exact LinearMap.range_le_ker_iff.mpr (hd j)
    have h1 := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (d k)).comap (Z C d k).subtype)
    have h2 := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    have h3 : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
      cases k with
      | zero =>
        show Module.finrank K (⊤ : Submodule K (C 0)) + 0 = _
        rw [finrank_top, add_zero]
      | succ j =>
        have := LinearMap.finrank_range_add_finrank_ker (d j)
        show Module.finrank K (LinearMap.ker (d j)) + Module.finrank K (LinearMap.range (d j)) = _
        omega
    have h4 : r C d (k + 1) = Module.finrank K (LinearMap.range (d k)) := rfl
    rw [← h3, ← h1, h2, h4]
    ring
  have hr0 : r C d 0 = 0 := rfl
  have hrn : r C d (n + 1) = 0 := by
    have : Subsingleton (C (n + 1)) := hn (n + 1) (Nat.lt_succ_self n)
    have h1 : Module.finrank K (C (n + 1)) = 0 := Module.finrank_zero_of_subsingleton
    have h2 := LinearMap.finrank_range_add_finrank_ker (d n)
    show Module.finrank K (LinearMap.range (d n)) = 0
    omega
  have hT : ∀ (R : Type) [CommRing R] (x : R),
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : R) * x ^ k =
        ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : R) * x ^ k +
          (1 + x) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : R) * x ^ k := by
    intro R _ x
    have hshift : ∑ k ∈ Finset.range (n + 1), (r C d k : R) * x ^ k =
        x * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : R) * x ^ k := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [hr0, hrn, Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e : ∀ k, (Module.finrank K (C k) : R) * x ^ k =
        (Module.finrank K (H C d k) : R) * x ^ k + (r C d k : R) * x ^ k +
          (r C d (k + 1) : R) * x ^ k := fun k => by
      rw [hA k]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift]
    ring
  refine ⟨hA, hT _ Polynomial.X, ?_⟩
  rw [hT ℤ (-1)]
  ring
