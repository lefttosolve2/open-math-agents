import Mathlib

/-! MathOverflow 391316, "Condition number of random submatrices".
https://mathoverflow.net/questions/391316

Sample k distinct columns of a real square matrix uniformly, without
replacement. Squared singular values are the eigenvalues of the sampled
Gram matrix. The coefficient identity is an unnormalized expectation.
The next two clauses describe the distribution for matrices with one
exceptional singular value and give equal-spectrum examples.
-/
namespace OMA.S_mo_391316

open Matrix Polynomial Finset
open scoped Matrix

def columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : Matrix (Fin n) S ℝ :=
  A.submatrix id Subtype.val

noncomputable def gram {I J : Type*} [Fintype I] (A : Matrix I J ℝ) := Aᵀ * A

/-- Extremal squared singular values give the square of the spectral condition number. -/
def hasConditionSq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix I J ℝ)
    (q : ℝ) : Prop :=
  ∃ lo hi : ℝ, 0<lo ∧ IsLeast (spectrum ℝ (gram A)) lo ∧
    IsGreatest (spectrum ℝ (gram A)) hi ∧ hi=q*lo

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (j k : ℕ), j≤k → k≤n →
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (gram (columns A S)).charpoly.coeff (k-j)) =
      ((n-j).choose (k-j):ℝ) * (gram A).charpoly.coeff (n-j)) ∧
    (∀ (n : ℕ), 0<n → ∀ a : ℝ, 1≤a → ∀ p : Fin n → ℝ,
      (∀ i, 0≤p i) → (∑ i, p i)=1 →
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        (gram A).charpoly=(X-1)^(n-1)*(X-C (a^2)) ∧
        ∀ S : Finset (Fin n), 2≤S.card →
          hasConditionSq (columns A S) (1+(a^2-1)*∑ i ∈ S,p i)) ∧
    (∀ (n k : ℕ), k≤n → 2≤k → ∀ a : ℝ, 1≤a → ∀ i : Fin n,
      ∃ A B : Matrix (Fin n) (Fin n) ℝ, (gram A).charpoly=(gram B).charpoly ∧
        (∀ S : Finset (Fin n), S.card=k →
          hasConditionSq (columns A S) (if i∈S then a^2 else 1) ∧
          hasConditionSq (columns B S) (1+(a^2-1)*(k/n:ℝ))) ∧
        ((univ.powersetCard k).filter (fun S : Finset (Fin n) => i∈S)).card =
          (n-1).choose (k-1) ∧ ((univ : Finset (Fin n)).powersetCard k).card=n.choose k) := by
  sorry

end OMA.S_mo_391316
