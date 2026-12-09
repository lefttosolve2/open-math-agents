import Mathlib

/-!
# Values attained by the coheight of the powers of the set of non-units
Source: https://mathoverflow.net/questions/267977

Q3 asks whether the coheight `μ_k(H)` of the ordered product set `M^k` is
at most one for every monoid and every positive `k`, where `M` is the set
of non-units. The answer is yes. The values for a fixed monoid form a bounded
interval, answering Q1 as well. The author resolves Q2 in the question edit.

A prime ideal is a proper right ideal with multiplicatively closed complement,
using the post's convention. The product of a list gives the ordered product
of its entries. Coheight is the supremum in `ℕ∞` of the lengths of the strictly
increasing chains that start at `M^k` and have prime ideals at all later steps.
The posted answer uses the power argument for the atomic commutative case.
-/

namespace OMA.S_mo_267977

/-- `I` is a right ideal: `I * H ⊆ I`.  Since `1 ∈ H`, this is equivalent to `I * H = I`. -/
def IsIdeal (H : Type*) [Monoid H] (I : Set H) : Prop :=
  ∀ x ∈ I, ∀ h : H, x * h ∈ I

/-- A prime ideal: a proper ideal whose complement is a subsemigroup. -/
def IsPrimeIdeal (H : Type*) [Monoid H] (I : Set H) : Prop :=
  IsIdeal H I ∧ I ≠ Set.univ ∧ ∀ x y : H, x ∉ I → y ∉ I → x * y ∉ I

/-- `M^k`, the set of products of `k` elements of `M`. -/
def powSet (H : Type*) [Monoid H] (M : Set H) (k : ℕ) : Set H :=
  {x | ∃ f : Fin k → H, (∀ i, f i ∈ M) ∧ (List.ofFn f).prod = x}

noncomputable def coheight (H : Type*) [Monoid H] (k : ℕ) : ℕ∞ :=
  sSup {l | ∃ n : ℕ, l = (n : ℕ∞) ∧
    ∃ p : Fin (n + 1) → Set H, p 0 = powSet H (nonunits H) k ∧
      StrictMono p ∧ ∀ i : Fin n, IsPrimeIdeal H (p i.succ)}

theorem main :
    (∀ (H : Type) [Monoid H] (k : ℕ), 1 ≤ k → coheight H k ≤ 1) ∧
    (∀ (H : Type) [Monoid H],
      Set.OrdConnected (Set.range (fun k : {k : ℕ // 1 ≤ k} => coheight H k))) := by
  sorry

end OMA.S_mo_267977
