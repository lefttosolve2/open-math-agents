import Mathlib

/-!
# Can primitive recursive functions be simulated in the smallest reasonable primitive recursive group? (Q1)

Source: https://mathoverflow.net/questions/370703
Credit: @isaiahadams7

The post asks:
'Q1: if $S$ contains only translations over $\mathbb{Z}^1$, does the resulting group,
$R_*(\{++\})$, contain a zero-testing bijection ? Such
a function is any bijection from $\mathbb{Z}^p$ to itself that maps $(z, 0, 0_{p-2})$ to some $(z, b, w_{p-2}(z))$, with $b=1$ if $z=0$, else $0$.'

`main` states that the smallest subgroup of the bijections of integer sequences that contains
the unit translation of the first coordinate and is closed under exponentiation and under
permutations of arguments contains a zero-testing bijection. Q2 (about orthogonal groups) is
not covered.

Reading choices:
* A bijection of fixed arity, padded by the identity (the post's identification of $U_*$ with
  bijections acting on zero-padded words), is modelled as an element of
  `Equiv.Perm (ℕ → ℤ)`; coordinate `i` is the `i`-th argument. The smallest subgroup with the
  closure properties below automatically consists of bijections of finite arity, so it is the
  post's $R_*(S)$ inside $U_*$.
* The translation $++$ is `incr`: add 1 to coordinate 0, leave all others unchanged.
* Exponentiation `expo f` sends $(z, w)$ to $(z, f^z(w))$, with $z$ the coordinate 0 and $w$
  the remaining coordinates (shifted down by one), $f^z$ the integer power in the group.
* Closure under permutations of (finitely many) function arguments is read literally: if `f`
  is in the group and `σ` is a permutation of `ℕ` moving only finitely many points, then the
  map `v ↦ f (v ∘ σ)` is in the group. (With the identity this puts the coordinate
  permutations themselves in the group, as the answer on the page uses.)
* `primRecGroup S` is the infimum of all subgroups containing `S` with these closure
  properties.
* A zero-testing bijection is an element `f` of the group with, for every integer `z`,
  `f (z, 0, 0, ...)` having coordinate 0 equal to `z` and coordinate 1 equal to `1` if `z = 0`
  and `0` otherwise; the other coordinates are unconstrained, as in the post.
* The answer is read as yes: `main` is the existence of such an `f` in `primRecGroup {incr}`.

Disclosure: the only answer on the page, by the asker François Jurain, says Q1 has a positive
answer and sketches a construction via base 2 digit sums. The construction used in the proof
is different (parity of 2 to the power z squared).
-/

open Equiv

namespace OMA.S_mo_370703

/-- The coordinate reordering bijection `v ↦ v ∘ σ` of integer sequences. -/
def argPerm (σ : Equiv.Perm ℕ) : Equiv.Perm (ℕ → ℤ) where
  toFun v := v ∘ σ
  invFun v := v ∘ σ.symm
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

/-- Prepend the integer `a` to the sequence `w`. -/
def consSeq (a : ℤ) (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => a
  | i + 1 => w i

/-- Drop the first entry of a sequence. -/
def tailSeq (v : ℕ → ℤ) : ℕ → ℤ := fun i => v (i + 1)

/-- The exponentiated bijection: `(z, w) ↦ (z, f ^ z w)`, `z` being coordinate 0. -/
def expo (f : Equiv.Perm (ℕ → ℤ)) : Equiv.Perm (ℕ → ℤ) where
  toFun v := consSeq (v 0) ((f ^ v 0) (tailSeq v))
  invFun v := consSeq (v 0) ((f ^ (-v 0)) (tailSeq v))
  left_inv v := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      show ((f ^ (-v 0)) ((f ^ v 0) (tailSeq v))) i = v (i + 1)
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
  right_inv v := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      show ((f ^ v 0) ((f ^ (-v 0)) (tailSeq v))) i = v (i + 1)
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
      rfl

/-- The unit translation `++` acting on coordinate 0. -/
def incr : Equiv.Perm (ℕ → ℤ) where
  toFun v := Function.update v 0 (v 0 + 1)
  invFun v := Function.update v 0 (v 0 - 1)
  left_inv v := by funext i; by_cases h : i = 0 <;> simp [Function.update, h]
  right_inv v := by funext i; by_cases h : i = 0 <;> simp [Function.update, h]

/-- A subgroup is minimally recursive if it is closed under exponentiation and under
permutations of finitely many arguments. -/
def IsMinRec (H : Subgroup (Equiv.Perm (ℕ → ℤ))) : Prop :=
  (∀ f ∈ H, expo f ∈ H) ∧
    ∀ f ∈ H, ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite → f * argPerm σ ∈ H

/-- The primitive recursive group `R_*(S)`: the smallest minimally recursive subgroup
containing `S`. -/
def primRecGroup (S : Set (Equiv.Perm (ℕ → ℤ))) : Subgroup (Equiv.Perm (ℕ → ℤ)) :=
  sInf {H | S ⊆ H ∧ IsMinRec H}

/-- `R_*({++})` contains a zero-testing bijection. -/
theorem main : ∃ f ∈ primRecGroup {incr}, ∀ z : ℤ,
    f (fun i => if i = 0 then z else 0) 0 = z ∧
      f (fun i => if i = 0 then z else 0) 1 = if z = 0 then 1 else 0 := by
  sorry

end OMA.S_mo_370703
