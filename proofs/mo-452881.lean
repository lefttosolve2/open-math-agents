import OMAStatements.S_mo_452881

/-!
# Proof of a criterion for nonnegative traces over rectangular diagonal blocks

We prove that for symmetric real matrices `H` and `S` and block-labeling maps
`r : Fin m → Fin s` and `c : Fin n → Fin s`, the trace `(Aᵀ * H * A * S).trace`
is nonnegative for all block-diagonal matrices `A` (supported on `r i = c j`)
if and only if `D * (S ⊗ₖ H) * D` is positive semidefinite, where `D` is the
diagonal projection onto the supported index pairs.

The proof establishes symmetry of `D * (S ⊗ₖ H) * D` and the exact quadratic
form identity relating `star x ⬝ᵥ (D * (S ⊗ₖ H) * D).mulVec x` to
`(A_xᵀ * H * A_x * S).trace` for `A_x i j = if r i = c j then x (j, i) else 0`.
-/

open Matrix
open scoped Kronecker

private lemma isHermitian_diag_kronecker {m n s : ℕ}
    (r : Fin m → Fin s) (c : Fin n → Fin s)
    {H : Matrix (Fin m) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hS : S.IsSymm) :
    let D := diagonal (fun p : Fin n × Fin m => if r p.2 = c p.1 then (1 : ℝ) else 0)
    (D * (S ⊗ₖ H) * D).IsHermitian := by
  intro D
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp only [conjTranspose_apply, star_trivial, D, mul_diagonal, diagonal_mul,
    kroneckerMap_apply]
  rw [hS.apply j₂ j₁, hH.apply i₂ i₁]
  ring

private lemma quadForm_eq_trace {m n s : ℕ}
    (r : Fin m → Fin s) (c : Fin n → Fin s)
    {H : Matrix (Fin m) (Fin m) ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (x : Fin n × Fin m → ℝ) :
    let D := diagonal (fun p : Fin n × Fin m => if r p.2 = c p.1 then (1 : ℝ) else 0)
    let A : Matrix (Fin m) (Fin n) ℝ := fun i j => if r i = c j then x (j, i) else 0
    star x ⬝ᵥ (D * (S ⊗ₖ H) * D).mulVec x = (A.transpose * H * A * S).trace := by
  intro D A
  simp only [dotProduct, mulVec, star_trivial, D, mul_diagonal, diagonal_mul,
    kroneckerMap_apply]
  simp only [trace, diag, mul_apply, transpose_apply]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  simp only [A]
  rw [hS.apply j₂ j₁]
  split_ifs <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_452881.main := by
  intro m n s r c H S hH hS D
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨isHermitian_diag_kronecker r c hH hS, fun x => ?_⟩
    rw [quadForm_eq_trace r c hS x]
    apply h
    intro i j hij
    simp [hij]
  · intro hpsd A hA
    let x : Fin n × Fin m → ℝ := fun p => A p.2 p.1
    have hAx : (fun i j => if r i = c j then x (j, i) else 0) = A := by
      ext i j
      by_cases hij : r i = c j
      · simp [x, hij]
      · simp [hij, hA i j hij]
    have hq := quadForm_eq_trace r c (H := H) hS x
    dsimp only at hq
    rw [hAx] at hq
    rw [← hq]
    exact hpsd.2 x
