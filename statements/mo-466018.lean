import Mathlib

namespace OMA.S_mo_466018

universe u

/-- The closed unit disk `O = {x ∈ K | ‖x‖ ≤ 1}` of a non-archimedean normed field `K`. -/
def unitDiskSubring (K : Type u) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' hx hy := (norm_mul _ _).le.trans (mul_le_one₀ hx (norm_nonneg _) hy)
  one_mem' := norm_one.le
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := norm_zero.le.trans zero_le_one
  neg_mem' hx := (norm_neg _).le.trans hx

/-- The open unit disk `m = {x ∈ O | ‖x‖ < 1}` as an ideal of `O`. -/
def openDiskIdeal (K : Type u) [NormedField K] [IsUltrametricDist K] :
    Ideal (unitDiskSubring K) where
  carrier := {x : unitDiskSubring K | ‖(x : K)‖ < 1}
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  zero_mem' := norm_zero.trans_lt zero_lt_one
  smul_mem' c x hx :=
    (norm_mul (c : K) (x : K)).le.trans_lt
      ((mul_le_of_le_one_left (norm_nonneg (x : K)) c.2).trans_lt hx)

/-- The residue field `k = O / m` of a non-archimedean normed field `K`. -/
def ResidueField (K : Type u) [NormedField K] [IsUltrametricDist K] : Type u :=
  unitDiskSubring K ⧸ openDiskIdeal K

instance residueFieldCommRing (K : Type u) [NormedField K] [IsUltrametricDist K] :
    CommRing (ResidueField K) :=
  Ideal.Quotient.commRing (openDiskIdeal K)

/-- Quotient map `O → k = O / m`. -/
def residueMk (K : Type u) [NormedField K] [IsUltrametricDist K] :
    unitDiskSubring K →+* ResidueField K :=
  Ideal.Quotient.mk (openDiskIdeal K)

/-- The Tate algebra with integral coefficients `O⟨T₁, …, T_d⟩`. -/
structure TateAlgebraO (K : Type u) [NormedField K] (d : ℕ) where
  coeff : (Fin d →₀ ℕ) → K
  norm_le_one : ∀ I, ‖coeff I‖ ≤ 1
  tendsto_zero : Filter.Tendsto (fun I => ‖coeff I‖) Filter.cofinite (nhds 0)

/-- Evaluation of a restricted power series `f ∈ O⟨T₁, …, T_d⟩` at a point `x ∈ K^d`. -/
noncomputable def tateEval {K : Type u} [NormedField K] {d : ℕ}
    (f : TateAlgebraO K d) (x : Fin d → K) : K :=
  ∑' I : Fin d →₀ ℕ, f.coeff I * ∏ i : Fin d, x i ^ (I i)

/-- `z ∈ k^(n+1)` is a homogeneous coordinate representative of the reduction of
`P(w) ∈ P^n(K) = P^n(O)` modulo `m`. -/
def IsProjReduction {K : Type u} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (w : Fin (n + 1) → K) (z : Fin (n + 1) → ResidueField K) : Prop :=
  ∃ (c : K) (u : Fin (n + 1) → unitDiskSubring K),
    c ≠ 0 ∧ (∀ i, (u i : K) = c * w i) ∧ (∃ i, ‖(u i : K)‖ = 1) ∧
    ∀ i, z i = residueMk K (u i)

/-- Necessary hypersurface consequence of Question 1: whenever `d < n`, the image `F(O^d) ⊆ O^n`
lies in the zero locus of a nonzero restricted power series `G ∈ O⟨U₁, …, U_n⟩`. -/
def Question1Hypersurface : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d n : ℕ), d < n → ∀ F : Fin n → TateAlgebraO K d,
      ∃ G : TateAlgebraO K n, (∃ I, G.coeff I ≠ 0) ∧
        ∀ x : Fin d → unitDiskSubring K,
          tateEval G (fun i => tateEval (F i) (fun j => (x j : K))) = 0

/-- Question 2: the projective reduction `Z ⊆ P^n(k)` of `F(O^d) \ {0}` is contained in a closed
algebraic subvariety of `P^n_k` of dimension at most `d` (homogeneous coordinate ring of Krull
dimension at most `d + 1`). -/
def Question2 : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d n : ℕ) (F : Fin (n + 1) → TateAlgebraO K d),
      ∃ I : Ideal (MvPolynomial (Fin (n + 1)) (ResidueField K)),
        (∀ p ∈ I, ∀ k : ℕ, MvPolynomial.homogeneousComponent k p ∈ I) ∧
        ringKrullDim (MvPolynomial (Fin (n + 1)) (ResidueField K) ⧸ I) ≤
          ((d + 1 : ℕ) : WithBot ℕ∞) ∧
        ∀ (x : Fin d → unitDiskSubring K) (z : Fin (n + 1) → ResidueField K),
          IsProjReduction (fun i => tateEval (F i) (fun j => (x j : K))) z →
          ∀ p ∈ I, MvPolynomial.eval z p = 0

/-- Complete resolution of MO 466018: Question 1 is false (even the weaker proper-hypersurface
containment fails), while Question 2 is true for every complete non-archimedean field `K`. -/
theorem main : (¬ Question1Hypersurface) ∧ Question2.{u} := by
  sorry

end OMA.S_mo_466018
