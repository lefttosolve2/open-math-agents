import Mathlib

/-!
# Associativity of Dynkin's series in a Banach–Lie algebra

MathOverflow question by Marcos Gonzalez, https://mathoverflow.net/questions/427087

The scalar field is taken to be `ℝ`. A continuous bilinear bracket is a curried
continuous linear map on the same real Banach space, with alternation and the
Leibniz form of the Jacobi identity. The space is infinite-dimensional as in the
question.

The outer index `k` starts at zero and represents `k + 1` Dynkin blocks. A block
is a pair of natural multiplicities whose sum is positive. Each block gives the
indicated repetitions of the first letter followed by the second letter. The
right-normed bracket starts from the final letter, including when a block ends
with zero repetitions of the second letter. Each inner term divides by the total
word length and the product of the factorials of the multiplicities.

For each fixed number of blocks the inner sum is taken over all block tuples.
It is absolutely summable for a continuous bracket, by the factorial denominators.
The outer series uses ordinary convergence of its ordered partial sums, allowing
conditional convergence in this index. The four series are required to converge
to the four specified values before the two outer compositions are compared.
-/

namespace OMA.S_mo_427087

open Filter
open scoped BigOperators Topology

universe u

private def Blocks (k : ℕ) :=
  {p : Fin (k + 1) → ℕ × ℕ // ∀ i, 0 < (p i).1 + (p i).2}

private noncomputable def rightBracket {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (bracket : L →L[ℝ] L →L[ℝ] L) (word : List L) : L :=
  match word.reverse with
  | [] => 0
  | last :: rest => rest.foldl (fun tail letter => bracket letter tail) last

private noncomputable def innerTerm {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (bracket : L →L[ℝ] L →L[ℝ] L) (a b : L) (k : ℕ) (blocks : Blocks k) : L :=
  let word := (List.ofFn blocks.val).flatMap fun p =>
    List.replicate p.1 a ++ List.replicate p.2 b
  let factorials : ℝ := ∏ i : Fin (k + 1),
    (Nat.factorial (blocks.val i).1 : ℝ) * (Nat.factorial (blocks.val i).2 : ℝ)
  ((word.length : ℝ) * factorials)⁻¹ • rightBracket bracket word

private def IsDynkinSum {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (bracket : L →L[ℝ] L →L[ℝ] L) (a b value : L) : Prop :=
  (∀ k, Summable (innerTerm bracket a b k)) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • (∑' blocks, innerTerm bracket a b k blocks))
      atTop (𝓝 value)

theorem main :
    ∀ (L : Type u) [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L],
      ¬ FiniteDimensional ℝ L →
      ∀ bracket : L →L[ℝ] L →L[ℝ] L,
        (∀ x, bracket x x = 0) →
        (∀ x y z, bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z)) →
        ∀ a b c ab bc lhs rhs : L,
          IsDynkinSum bracket a b ab → IsDynkinSum bracket b c bc →
          IsDynkinSum bracket ab c lhs → IsDynkinSum bracket a bc rhs → lhs = rhs := by
  sorry

end OMA.S_mo_427087
