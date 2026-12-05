import Mathlib

/-!
# Asymmetric random Rado threshold

Aigner-Horev and Person, Conjecture 1.5, https://arxiv.org/abs/1906.05614.
The paper proves the limit of one above the proposed threshold (Theorem 1.4
there). The statement includes both limits from the conjecture. Entries of a
solution in the random set are distinct, as in the solution hypergraphs in
Section 5 of the paper.

A Rado matrix is an irredundant, partition regular integer matrix of full row
rank with at least one row. The row count must be positive. A matrix with no
rows has full row rank, every vector solves its empty system, and its
parameter m(A) equals 1, whereas every irredundant partition regular matrix
with a row has m(A) > 1 (Section 4 of the paper, after Hancock, Staden and
Treglown, Proposition 4.3). For matrices with no rows the first limit below
fails: the property then only asks for enough elements in the random set, the
proposed threshold is of order 1/n, and the number of chosen elements stays
bounded in probability there.

For a Rado matrix with l rows and k columns one has l + 2 ≤ k, and every set W
of at least two columns has projected dimension at least 2. Hence no
denominator below vanishes and each supremum is a maximum over a finite
nonempty set.
-/

namespace OMA.S_arxiv_1906_05614

open scoped BigOperators
open Filter

abbrev PositiveNat := {a : ℕ // 0 < a}

def Solves {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) (x : Fin k → ℕ) : Prop :=
  ∀ i : Fin l, ∑ j : Fin k, A i j * (x j : ℤ) = 0

noncomputable def rationalRank {V W : Type} [Fintype W] (A : Matrix V W ℤ) : ℕ :=
  (A.map fun a => (a : ℚ)).rank

def IsRadoMatrix {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) : Prop :=
  1 ≤ l ∧ 2 ≤ k ∧ rationalRank A = l ∧
    (∃ x : Fin k → PositiveNat, Function.Injective x ∧ Solves A (fun j => (x j).val)) ∧
    (∀ (q : ℕ), 0 < q → ∀ color : PositiveNat → Fin q,
      ∃ (i : Fin q) (x : Fin k → PositiveNat),
        Solves A (fun j => (x j).val) ∧ ∀ j, color (x j) = i)

/-- Keep the columns indexed by the complement of W when taking the second rank. -/
noncomputable def projectedDimension {l k : ℕ}
    (A : Matrix (Fin l) (Fin k) ℤ) (W : Finset (Fin k)) : ℝ :=
  let complement := A.submatrix (fun i : Fin l => i)
    (fun j : {j : Fin k // j ∉ W} => j.val)
  (W.card : ℝ) - rationalRank A + rationalRank complement

noncomputable def density {l k : ℕ} (A : Matrix (Fin l) (Fin k) ℤ) : ℝ :=
  sSup {v : ℝ | ∃ W : Finset (Fin k), 2 ≤ W.card ∧
    v = ((W.card : ℝ) - 1) / (projectedDimension A W - 1)}

noncomputable def asymmetricDensity {l k l' k' : ℕ}
    (A : Matrix (Fin l) (Fin k) ℤ) (B : Matrix (Fin l') (Fin k') ℤ) : ℝ :=
  sSup {v : ℝ | ∃ W : Finset (Fin k), 2 ≤ W.card ∧
    v = (W.card : ℝ) / (projectedDimension A W - 1 + (density B)⁻¹)}

/-- Represent [n] by Fin n, with a vertex of index v carrying the integer v + 1. -/
def HasAsymmetricRadoProperty {r n : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (X : Finset (Fin n)) : Prop :=
  ∀ color : {v : Fin n // v ∈ X} → Fin r,
    ∃ (i : Fin r) (x : Fin (cols i) → {v : Fin n // v ∈ X}),
      Function.Injective x ∧ Solves (A i) (fun j => (x j).val.val + 1) ∧
      ∀ j, color (x j) = i

noncomputable def radoProbability {r : ℕ} {rows cols : Fin r → ℕ}
    (A : ∀ i : Fin r, Matrix (Fin (rows i)) (Fin (cols i)) ℤ) (n : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ X : Finset (Fin n),
    if HasAsymmetricRadoProperty A X then p ^ X.card * (1 - p) ^ (n - X.card) else 0

theorem main : ∀ (r : ℕ) (rows cols : Fin (r + 2) → ℕ)
    (A : ∀ i : Fin (r + 2), Matrix (Fin (rows i)) (Fin (cols i)) ℤ),
    (∀ i, IsRadoMatrix (A i)) →
    (∀ i j, i ≤ j → density (A j) ≤ density (A i)) →
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
        let exponent := -(asymmetricDensity (A 0) (A 1))⁻¹
        let prob := fun n : ℕ => radoProbability A n (p n).val
        ((∀ᶠ (n : ℕ) in atTop, C * (n : ℝ) ^ exponent ≤ (p n).val) →
          Tendsto prob atTop (nhds 1)) ∧
        ((∀ᶠ (n : ℕ) in atTop, (p n).val ≤ c * (n : ℝ) ^ exponent) →
          Tendsto prob atTop (nhds 0)) := by
  sorry

end OMA.S_arxiv_1906_05614
