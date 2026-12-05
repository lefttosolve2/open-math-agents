import Mathlib

/-!
# Random-walk versus symmetric normalized adjacency matrices of weighted graphs

Source: https://mathoverflow.net/questions/349145
Credit: @jaredwilder

READING CHOICES:
- The source asks about walk normalization D⁻¹A versus symmetric normalization D⁻¹/² A D⁻¹/², their row sums, spectral relationship, and interpretation.
- Work over a finite vertex type and a symmetric real adjacency matrix A; a nonnegative adjacency is the graph case, but the proof also holds for arbitrary symmetric real weights.
- Encode a positive degree d(i) as the square r(i)^2 with r(i)>0, making r(i)=sqrt(d(i)). The identity sum_j A(i,j)=r(i)^2 keeps exactly the source weighted-degree relation.
- Define the walk matrix P=diag(r⁻¹)diag(r⁻¹)A and symmetric-normalized matrix N=diag(r⁻¹)A diag(r⁻¹). These are literally D⁻¹A and D⁻¹/² A D⁻¹/².
- The key normalization is similarity: N=diag(r) P diag(r)⁻¹, and conversely P=diag(r)⁻¹ N diag(r). Thus eigenvalues and characteristic polynomials agree, but only N is symmetric whenever A is symmetric.
- P has all row sums equal to one; N instead fixes the vector of square-root degrees r, not generally the all-ones vector.
- An explicit symmetric positive-weight graph with three vertices, adjacency 0,1/2,1/2; 1/2,0,7/2; 1/2,7/2,0 has square-root weighted degrees (1,2,2); N has first row sum 1/2 (not 1), while P has every row sum 1.
- This answers the first and structural parts of the source question; the term better refers to symmetry/selfadjointness for spectral analysis, not a claim of a universal performance advantage for all algorithms.
-/

namespace OMA.S_mo_349145

def R (ι : Type*) [DecidableEq ι] (r : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal r

noncomputable def Ri (ι : Type*) [DecidableEq ι] (r : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (r i)⁻¹)

noncomputable def P {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ι → ℝ) : Matrix ι ι ℝ :=
  Ri ι r * Ri ι r * A

noncomputable def N {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ι → ℝ) : Matrix ι ι ℝ :=
  Ri ι r * A * Ri ι r

noncomputable def tri : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1/2, 1/2; 1/2, 0, 7/2; 1/2, 7/2, 0]

def rootDegree (i : Fin 3) : ℝ := if i = 0 then 1 else 2

/-- For every symmetric weighted adjacency with positive degree, the walk and
symmetric normalizations are diagonally similar; only the walk version is
row-stochastic, whereas the symmetric version is selfadjoint and has the
square-root-degree eigenvector. A concrete weighted triangle witnesses the
failure of unit row sums for symmetric normalization. -/
theorem main :
  (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (r : ι → ℝ),
    (∀ i, 0 < r i) →
    A.transpose = A →
    (∀ i, ∑ j, A i j = r i ^ 2) →
      (R ι r * P A r * Ri ι r = N A r) ∧
      (Ri ι r * N A r * R ι r = P A r) ∧
      ((N A r).transpose = N A r) ∧
      (∀ i, (P A r).mulVec (fun _ => (1 : ℝ)) i = 1) ∧
      (∀ i, (N A r).mulVec r i = r i)) ∧
    ((N tri rootDegree).mulVec (fun _ => (1 : ℝ)) 0 = 1/2 ∧
     (P tri rootDegree).mulVec (fun _ => (1 : ℝ)) 0 = 1) := by
  sorry

end OMA.S_mo_349145
