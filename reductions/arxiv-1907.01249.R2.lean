import OMAStatements.S_arxiv_1907_01249
import Mathlib

/-!
# One path and a residual union of cycles

Credit: @tyagishubham177
Source: https://arxiv.org/abs/1907.01249, Conjecture 1.

Use a permutation σ on positions, with prime labels given by π.
Discard the arc from t back to position zero. The remaining edges form
one open path on positions 0 through t, and a permutation on the rest.
A loop or two-cycle there would violate positivity or distinctness.
The first problem is a degree-constrained rainbow packing. The second
is strict growth of the open component, allowing a change of packing.
-/

namespace OMA.R_arxiv_1907_01249_R2

open Finset OMA.S_arxiv_1907_01249
open scoped Classical

/-- An injective assignment on all tails except one uses every color. -/
def H1 : Prop :=
  ∀ (n : ℕ) (t : Fin n) (f : Fin n → ℕ),
    (∀ i, i ≠ t → ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ f i = 2 * k) →
    (∀ i j, i ≠ t → j ≠ t → f i = f j → i = j) →
    ∀ k, 1 ≤ k → k ≤ n - 1 → ∃ i, i ≠ t ∧ f i = 2 * k

/-- The finite range of the accompanying computational search. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10000 → ∃ π : Equiv.Perm (Fin n), IsElegantPath n π

/-- Find a packing. Its path component can even be an isolated vertex. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → ∃ t : Fin n,
      ∃ π σ : Equiv.Perm (Fin n),
        (σ t).val = 0 ∧
        (∀ i j : Fin n, j.val = i.val + 1 → j.val ≤ t.val → σ i = j) ∧
        (let f := fun i : Fin n =>
           Int.natAbs ((oddPrime (π (σ i)).val : ℤ) - oddPrime (π i).val)
         (∀ i, i ≠ t → ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ f i = 2 * k) ∧
         (∀ i j, i ≠ t → j ≠ t → f i = f j → i = j))

/-- If there are residual cycles, increase the order of the open component. -/
def H4 : Prop :=
  ∀ n : ℕ, 10000 < n → ∀ C : Fin n → Prop,
    (∀ t, C t ↔
      ∃ π σ : Equiv.Perm (Fin n),
        (σ t).val = 0 ∧
        (∀ i j : Fin n, j.val = i.val + 1 → j.val ≤ t.val → σ i = j) ∧
        (let f := fun i : Fin n =>
           Int.natAbs ((oddPrime (π (σ i)).val : ℤ) - oddPrime (π i).val)
         (∀ i, i ≠ t → ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ f i = 2 * k) ∧
         (∀ i j, i ≠ t → j ≠ t → f i = f j → i = j))) →
    ∀ t, C t → t.val + 1 < n → ∃ u, C u ∧ t.val < u.val

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1907_01249.main := by
  intro colors small pack grow n hn
  by_cases h : n ≤ 10000
  · exact small n hn h
  have big : 10000 < n := lt_of_not_ge h
  let C := fun t : Fin n =>
      ∃ π σ : Equiv.Perm (Fin n),
        (σ t).val = 0 ∧
        (∀ i j : Fin n, j.val = i.val + 1 → j.val ≤ t.val → σ i = j) ∧
        (let f := fun i : Fin n =>
           Int.natAbs ((oddPrime (π (σ i)).val : ℤ) - oddPrime (π i).val)
         (∀ i, i ≠ t → ∃ k, 1 ≤ k ∧ k ≤ n - 1 ∧ f i = 2 * k) ∧
         (∀ i j, i ≠ t → j ≠ t → f i = f j → i = j))
  let S := univ.filter C
  obtain ⟨a, ha⟩ := pack n big
  have ne : S.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  obtain ⟨t, ht, best⟩ := exists_max_image S Fin.val ne
  have ct : C t := (mem_filter.mp ht).2
  have last : t.val + 1 = n := by
    by_contra bad
    obtain ⟨u, cu, hu⟩ := grow n big C (fun _ => Iff.rfl) t ct (by omega)
    exact (not_lt_of_ge (best u (mem_filter.mpr ⟨mem_univ u, cu⟩))) hu
  obtain ⟨π, σ, _, consecutive, allowed, distinct⟩ := ct
  let f := fun i : Fin n =>
    Int.natAbs ((oddPrime (π (σ i)).val : ℤ) - oddPrime (π i).val)
  have allColors := colors n t f allowed distinct
  refine ⟨π, ?_⟩
  unfold IsElegantPath
  ext d
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    have hit := consecutive i j hj (by omega)
    have ne' : i ≠ t := by intro eq; subst i; omega
    obtain ⟨k, lo, up, ed⟩ := allowed i ne'
    refine ⟨k, lo, up, ?_⟩
    rw [← hit]
    exact ed
  · rintro ⟨k, lo, up, rfl⟩
    obtain ⟨i, hi, ed⟩ := allColors k lo up
    have different : i.val ≠ t.val := fun eq => hi (Fin.ext eq)
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hj : j.val = i.val + 1 := rfl
    have hit := consecutive i j hj (by omega)
    refine ⟨i, j, hj, ?_⟩
    rw [← hit]
    exact ed.symm

end OMA.R_arxiv_1907_01249_R2
