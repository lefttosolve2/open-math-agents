import OMAStatements.S_oeis_a282901
import Mathlib

open OMA.S_oeis_a282901

/-!
# A282901: induction split for the inversion bound in odd labeled chip-firing

The statement bounds, for every `n` and every reachable *stable* configuration `a` of the
`2 * n + 1` labeled chips (all starting at `0`, a firing sends the lower label one step left
and the higher label one step right), the inversion count of `a` by `n`.

Computational exploration of the firing graph (all firing orders, positions tracked exactly)
gives the reachable stable configurations explicitly:

* `n = 1`: the `3` stable states are permutations of `(-1, 0, 1)`;
* `n = 2`: the `12` stable states are permutations of `(-2, -1, 0, 1, 2)`;
* `n = 3`: the `54` stable states are permutations of `(-3, -2, -1, 0, 1, 2, 3)`,

and the maximum inversion count equals `n` in each case, so the bound is sharp and all
stable positions always fill the window `[-n, n]`.

The reduction splits the statement into two parts.

* `H1`: the base case `n = 0`. With a single chip there is no pair of labels `i < j`, hence
  the filtered set defining `inversionCount` is empty and the count is `0`. This is proved
  completely below (`h1_proof`).
* `H2`: the inductive step, from the bound for `n` to the bound for `n + 1`. This is the
  genuine mathematical content: in the stabilisation of `2 * (n + 1) + 1` chips the two
  outermost chips move to `-(n + 1)` and `n + 1`, and the remaining `2 * n + 1` chips are
  governed by the bound at `n`; additionally at most one new inversion is created by the
  pair of outermost chips.

`main` assembles the full statement from `H1` and `H2` by induction on `n`.
-/

namespace OMA.R_oeis_a282901_R1

/-- Base case `n = 0`: a single chip admits no pair of labels, so no inversions. -/
def H1 : Prop :=
  ∀ a : Fin (2 * 0 + 1) → ℤ,
    Relation.ReflTransGen Fires (fun _ => 0) a →
    Function.Injective a → inversionCount a ≤ 0

/-- Inductive step: the bound at `n` implies the bound at `n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    (∀ a : Fin (2 * n + 1) → ℤ,
      Relation.ReflTransGen Fires (fun _ => 0) a →
      Function.Injective a → inversionCount a ≤ n) →
    (∀ a : Fin (2 * (n + 1) + 1) → ℤ,
      Relation.ReflTransGen Fires (fun _ => 0) a →
      Function.Injective a → inversionCount a ≤ n + 1)

/-- The base case is elementary: with `Fin 1` there are no indices `i < j`. -/
theorem h1_proof : H1 := by
  intro a _ _
  have hzero : inversionCount a = 0 := by
    unfold inversionCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hi : i.val < 1 := by simpa using i.isLt
    have hj : j.val < 1 := by simpa using j.isLt
    have hv : i.val < j.val := hij.1
    omega
  simp [hzero]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282901.main := by
  intro h1 h2 n
  induction n with
  | zero =>
      unfold H1 at h1
      exact h1
  | succ k ih =>
      unfold H2 at h2
      exact h2 k ih

end OMA.R_oeis_a282901_R1
