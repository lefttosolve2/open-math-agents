import Mathlib

/-!
# Nearly self-distributive Laver-table-like sequences whose row periods grow fast

Source: https://mathoverflow.net/questions/221409

**Question.** A sequence of operations `*ₙ` on `{1, …, 2ⁿ}` (`n ∈ ω`) is a Laver-table like
sequence if
1. `2ⁿ *ₙ x = x` for every `x`;
2. `x *ₙ 1 = x + 1` whenever `1 ≤ x < 2ⁿ`;
3. `x *ₙ 2ⁿ = 2ⁿ` for every `x`;
4. the map `φₙ : {1, …, 2ⁿ⁺¹} → {1, …, 2ⁿ}` with `φₙ(x) = x` for `x ≤ 2ⁿ` and
   `φₙ(x) = x - 2ⁿ` for `x > 2ⁿ` is a homomorphism from `*ₙ₊₁` to `*ₙ`;
5. for every `x` there is `m ≤ n` such that `(x *ₙ 1, …, x *ₙ 2ᵐ)` is strictly increasing and
   `x *ₙ y = x *ₙ (y + 2ᵐ)` whenever `1 ≤ y < y + 2ᵐ ≤ 2ⁿ`; this `m` is written `o(*ₙ, x)`.
The classical Laver tables (the case where every `*ₙ` is self-distributive) satisfy these
conditions. If `δ < 1` and `v` is a natural number, does there exist a Laver-table like sequence
such that
(i) for every `n`, at least a fraction `δ` of the triples `(x, y, z) ∈ {1, …, 2ⁿ}³` satisfy
    `x *ₙ (y *ₙ z) = (x *ₙ y) *ₙ (x *ₙ z)`, and
(ii) there is a primitive recursive `f : ℕ → ℕ` with `o(*_{f(n)}, v) ≥ n` for all `n`?

The post has no answer (for `δ = 1` the only choice is the classical Laver tables, where the
answer is negative). `main` states the positive answer for every `δ < 1` and every `v ≥ 1`; a
disproof is a pair `δ < 1`, `v` for which no such sequence exists. The follow-up variants of the
post (other identities, `tₙ < 1` for some `n`) are not part of `main`.

Formalization.
* A sequence of operations is `op : ℕ → ℕ → ℕ → ℕ`, where `op n x y` stands for `x *ₙ y`; only
  its values on `{1, …, 2ⁿ}²` matter, and `IsLaverLike op` requires them to lie in `{1, …, 2ⁿ}`.
* `RowPeriod op n x m` is condition 5 for the exponent `m`. Such an `m` is unique (a strictly
  increasing first period rules out a smaller period), so `o(*ₙ, x) ≥ k` says that some `m ≥ k`
  satisfies `RowPeriod op n x m`.
* `sdCount op n` counts the self-distributive triples in `{1, …, 2ⁿ}³`, and (i) reads
  `δ * 8ⁿ ≤ sdCount op n` for all `n`. Primitive recursion is Mathlib's `Nat.Primrec`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_221409

/-- The projection `φₙ : {1, …, 2ⁿ⁺¹} → {1, …, 2ⁿ}`. -/
def phi (n x : ℕ) : ℕ :=
  if x ≤ 2 ^ n then x else x - 2 ^ n

/-- Condition 5 for the row of `x` in `*ₙ` with exponent `m`: the row is strictly increasing on
`{1, …, 2ᵐ}` and periodic with period `2ᵐ`. -/
def RowPeriod (op : ℕ → ℕ → ℕ → ℕ) (n x m : ℕ) : Prop :=
  m ≤ n ∧ StrictMonoOn (op n x) (Set.Icc 1 (2 ^ m)) ∧
    ∀ y : ℕ, 1 ≤ y → y + 2 ^ m ≤ 2 ^ n → op n x y = op n x (y + 2 ^ m)

/-- `op` is a Laver-table like sequence of operations on the sets `{1, …, 2ⁿ}`. -/
def IsLaverLike (op : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ,
    (∀ x ∈ Finset.Icc 1 (2 ^ n), ∀ y ∈ Finset.Icc 1 (2 ^ n), op n x y ∈ Finset.Icc 1 (2 ^ n)) ∧
    (∀ x ∈ Finset.Icc 1 (2 ^ n), op n (2 ^ n) x = x) ∧
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n → op n x 1 = x + 1) ∧
    (∀ x ∈ Finset.Icc 1 (2 ^ n), op n x (2 ^ n) = 2 ^ n) ∧
    (∀ x ∈ Finset.Icc 1 (2 ^ (n + 1)), ∀ y ∈ Finset.Icc 1 (2 ^ (n + 1)),
      phi n (op (n + 1) x y) = op n (phi n x) (phi n y)) ∧
    ∀ x ∈ Finset.Icc 1 (2 ^ n), ∃ m : ℕ, RowPeriod op n x m

/-- The number of triples `(x, y, z) ∈ {1, …, 2ⁿ}³` with `x *ₙ (y *ₙ z) = (x *ₙ y) *ₙ (x *ₙ z)`. -/
def sdCount (op : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ n) ×ˢ Finset.Icc 1 (2 ^ n) ×ˢ Finset.Icc 1 (2 ^ n)).filter fun t =>
    op n t.1 (op n t.2.1 t.2.2) = op n (op n t.1 t.2.1) (op n t.1 t.2.2)).card

/-- For every `δ < 1` and every `v ≥ 1` there is a Laver-table like sequence in which, at every
level, at least a fraction `δ` of the triples are self-distributive, and whose period exponent
`o(*_{f(n)}, v)` is at least `n` for a primitive recursive `f`. -/
theorem main :
    ∀ δ : ℝ, δ < 1 → ∀ v : ℕ, 1 ≤ v →
      ∃ op : ℕ → ℕ → ℕ → ℕ, IsLaverLike op ∧ (∀ n : ℕ, δ * 8 ^ n ≤ (sdCount op n : ℝ)) ∧
        ∃ f : ℕ → ℕ, Nat.Primrec f ∧
          ∀ n : ℕ, v ≤ 2 ^ f n ∧ ∃ m : ℕ, n ≤ m ∧ RowPeriod op (f n) v m := by
  sorry

end OMA.S_mo_221409
