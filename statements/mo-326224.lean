import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Can the admissible threads and matrices in MO 326224 exist?

Source: https://mathoverflow.net/questions/326224 (Joseph Van Name, CC BY-SA).
Formalization: @Midvoy.

At level n the labels are 1 through 2^n. Residue zero represents the last
label. Products of words are folded from the left, as in the prefix products
in the question. Admissibility is required for every nonempty finite word,
including repetitions. A midpoint is taken at a positive level.

We give the negative answer for arbitrary further requirements on the
matrices and their products. These include the convergence, closed form
and computational requirements of the question. The obstruction already
holds for words of length at most three and does not depend on the matrices.
We also test the single-letter thread 1 mentioned in the source comments.
-/

namespace OMA.S_mo_326224

def label (n a : ℕ) : ℕ := if a = 0 then 2 ^ n else a

/-- Projection to every lower level is a homomorphism. This is the
composition of the successive reduction maps in the question. -/
structure Tables where
  mul : ℕ → ℕ → ℕ → ℕ
  bound : ∀ n a b, a < 2 ^ n → b < 2 ^ n → mul n a b < 2 ^ n
  leftTop : ∀ n a, a < 2 ^ n → mul n 0 a = a
  successor : ∀ n a, a < 2 ^ n → mul n a (1 % 2 ^ n) = (a + 1) % 2 ^ n
  project : ∀ m n a b, m ≤ n → a < 2 ^ n → b < 2 ^ n →
    mul n a b % 2 ^ m = mul m (a % 2 ^ m) (b % 2 ^ m)
  rows : ∀ n a, a < 2 ^ n → ∃ m ≤ n,
    (∀ i j, 0 < i → i < j → j ≤ 2 ^ m →
      label n (mul n a (i % 2 ^ n)) < label n (mul n a (j % 2 ^ n))) ∧
    mul n a (2 ^ m % 2 ^ n) = 0 ∧
    ∀ j, 0 < j → j < 2 ^ n - 2 ^ m →
      mul n a (j % 2 ^ n) = mul n a ((j + 2 ^ m) % 2 ^ n)

def Coherent (x : ℕ → ℕ) : Prop :=
  (∀ n, x n < 2 ^ n) ∧ ∀ m n, m ≤ n → x n % 2 ^ m = x m

def word {ι : Type} (S : Tables) (x : ι → ℕ → ℕ) (i : ι) (tail : List ι) (n : ℕ) : ℕ :=
  tail.foldl (fun a j => S.mul n a (x j n)) (x i n)

/-- The level is n+1, with midpoint 2^n. The head and j following letters
form the proper nonempty prefixes as j ranges below the length of the tail. -/
def FirstHit {ι : Type} (S : Tables) (x : ι → ℕ → ℕ) (i : ι) (tail : List ι) : Prop :=
  ∃ n : ℕ, word S x i tail (n + 1) = 2 ^ n ∧ ∀ j < tail.length,
    label (n + 1) (word S x i (tail.take j) (n + 1)) < 2 ^ n

def Admissible {ι : Type} (S : Tables) (x : ι → ℕ → ℕ) : Prop :=
  ∀ i tail, FirstHit S x i tail

abbrev Mat (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ

/-- Critical values use the eventual gcd, with the source's positive labels. -/
def Critical (x : ℕ → ℕ) (v : ℕ) : Prop :=
  (∃ n, x n ≠ 0) ∧ ∃ N, ∀ n ≥ N, Nat.gcd (label n (x n)) (2 ^ n) = v

/-- The arguments of the remaining predicate specify the alphabet size
and matrix dimension (each offset by one), tables, letters, matrices and
critical values through their dependent types. Any additional requirements
on these data may be imposed. -/
def Example (extra : ∀ k d : ℕ, Tables → (Fin (k + 1) → ℕ → ℕ) →
    (Fin (k + 1) → Mat d) → (Fin (k + 1) → ℕ) → Prop) : Prop :=
  ∃ (k d : ℕ) (S : Tables) (x : Fin (k + 1) → ℕ → ℕ) (A : Fin (k + 1) → Mat d)
    (c : Fin (k + 1) → ℕ),
    (∀ i, Coherent (x i)) ∧ Admissible S x ∧
    (∀ i u v, IsAlgebraic ℚ (A i u v)) ∧ (∀ i, Critical (x i) (c i)) ∧
    (∀ a : ℕ, IsUnit (∑ i ∈ Finset.univ.filter (fun i => c i = a), A i)) ∧
    extra k d S x A c

theorem main :
    (∀ (S : Tables) (k : ℕ) (x : Fin (k + 1) → ℕ → ℕ), (∀ i, Coherent (x i)) →
      ∀ i, ¬ (FirstHit S x i [] ∧ FirstHit S x i [i] ∧ FirstHit S x i [i, i])) ∧
    (∀ extra, ¬ Example extra) ∧
    (∀ (k d : ℕ) (c : Fin k → ℕ) (A : Fin k → Mat d),
      ∃ a : ℕ, ¬ IsUnit (∑ i ∈ Finset.univ.filter (fun i => c i = a), A i)) ∧
    (∀ S : Tables, let x := fun (_ : Unit) (n : ℕ) => 1 % 2 ^ n
      Coherent (x ()) ∧ ∀ r : ℕ, FirstHit S x () (List.replicate r ()) ↔
        ∃ n : ℕ, r + 1 = 2 ^ n) := by
  sorry

end OMA.S_mo_326224
