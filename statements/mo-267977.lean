import Mathlib

/-!
# Values attained by the coheight of $(H \setminus H^\times)^k$ as a function of $H$ and $k$
Source: https://mathoverflow.net/questions/267977

QUESTION (in your own words):  For a multiplicatively written commutative monoid `H`,
let `M = H \ Hˣ` be the set of non-units, and for `k ≥ 1` let `M^k` be the set of
products of `k` elements of `M`.  Write `μ_k(H)` for the supremum of the lengths `n`
of chains of prime ideals `p_1 ⊊ ⋯ ⊊ p_n` of `H` with `M^k ⊊ p_1` (and `0` when there
is no such chain).  The final question of the post (Q3) is whether `μ_k(H) ≤ 1` for
every commutative monoid `H` and every `k ≥ 1`.

ANSWER:  Yes.  In fact any prime ideal `p` that contains `M^k` must equal `M`: if
`x ∈ M` and `x ∉ p` then `x^k ∉ p` since the complement of a prime ideal is a
subsemigroup, but `x^k ∈ M^k ⊆ p`, a contradiction.  Hence `M ⊆ p`, and a proper
ideal that contains all non-units is contained in `M`, so `p = M`.  A prime ideal
containing `M^k` being forced to be the single maximal prime ideal `M` rules out
chains of length `≥ 2`.

HOW THE LEAN STATEMENT ENCODES IT:  `nonunits H` is `M`; `IsIdeal` is the closure
condition `I * H ⊆ I` (equivalent to `IH = I` because `1 ∈ H`); `IsPrimeIdeal`
says `I ≠ H` and that the complement of `I` is closed under multiplication (a
subsemigroup); `powSet H M k` is the set of all `k`-fold products of elements of
`M`.  The statement says that there are no prime ideals `P ⊊ Q` with
`M^k ⊊ P`, which is exactly `μ_k(H) ≤ 1` (a chain of length `2` would be such a
pair `P, Q`, and chains are closed under taking initial segments).

The answer is not in the literature; it is a two-line argument that the asker's
own note on the atomic case suggests but does not state in this generality.
-/

namespace OMA.S_mo_267977

/-- The set `M = H \ Hˣ` of non-units of a commutative monoid. -/
def nonunits (H : Type*) [CommMonoid H] : Set H := {x | ¬ IsUnit x}

/-- `I` is an ideal: `I * H ⊆ I`.  Since `1 ∈ H`, this is equivalent to `I * H = I`. -/
def IsIdeal (H : Type*) [CommMonoid H] (I : Set H) : Prop :=
  ∀ x ∈ I, ∀ h : H, x * h ∈ I

/-- A prime ideal: a proper ideal whose complement is a subsemigroup. -/
def IsPrimeIdeal (H : Type*) [CommMonoid H] (I : Set H) : Prop :=
  IsIdeal H I ∧ I ≠ Set.univ ∧ ∀ x y : H, x ∉ I → y ∉ I → x * y ∉ I

/-- `M^k`, the set of products of `k` elements of `M`. -/
def powSet (H : Type*) [CommMonoid H] (M : Set H) (k : ℕ) : Set H :=
  {x | ∃ f : Fin k → H, (∀ i, f i ∈ M) ∧ ∏ i, f i = x}

/-- Q3: `μ_k(H) ≤ 1`, i.e. there is no chain `M^k ⊊ P ⊊ Q` of prime ideals. -/
theorem main :
    ∀ (H : Type) [CommMonoid H] (k : ℕ), 1 ≤ k →
      ∀ P Q : Set H, IsPrimeIdeal H P → IsPrimeIdeal H Q →
        powSet H (nonunits H) k ⊂ P → P ⊂ Q → False := by
  sorry

end OMA.S_mo_267977
