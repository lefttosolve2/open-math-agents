import OMAStatements.S_mo_369125

/-!
# Proof of mo-369125: Expected squared norm of random rank-one update matrix products

Source: https://mathoverflow.net/questions/369125
Credit: @zebramaster

We prove both equivalences in `OMA.S_mo_369125.main`:
1. `expectedNormSq x a n = (T_mat x a^[n] 1).trace`, where
   `T_mat x a M = (1 / m) • ∑ i, stepMatrix a (x i) * M * stepMatrix a (x i)`.
2. For any symmetric `M`, `(M * T_mat x a M).trace = (M * M).trace - a * (2 * (M * secondMoment x * M).trace - a * fourthMomentQuad x M)`.
3. On the finite-dimensional real inner product space `SymSub d` of symmetric `d × d` matrices
   with Frobenius inner product `⟪M, N⟫ = (M * N).trace`, `T_op` is self-adjoint and preserves
   nonnegative rank-one sums. Hence every symmetric `M = M_+ - M_-` with `|M| = M_+ + M_-`
   satisfies `|⟪M, T M⟫| ≤ ⟪|M|, T |M|⟫`, so `ρ(T) = λ_max(T)`.
4. If `T(E) = -E` and `T ⪯ I`, then `E_+` and `E_-` both have rank at most 1 and equal traces,
   so `Tr(E) = 0`. Thus `-1` eigenvalues contribute `0` to `Tr(T^n(I)) = ∑ λ_r^n ⟪b_r, I⟫^2`,
   proving existence of a finite limit whenever `λ_max(T) ≤ 1` (and limit `0` iff `λ_max(T) < 1`).
5. Conversely, if `∃ M` with `⟪M, T M⟫ > ⟪M, M⟫` (resp. `≥` for `M ≠ 0`), then `P = |M|`
   satisfies `c = ⟪P, T P⟫ / ⟪P, P⟫ > 1` (resp. `≥ 1`), and Jensen's inequality on `t ↦ t^(2k)`
   combined with `P ⪯ ‖P‖_F • I` gives `Tr(T^(2k)(I)) ≥ c^(2k)`, ruling out convergence
   (resp. convergence to `0`).
-/

namespace OMA.P_mo_369125

noncomputable section
open Finset Matrix Filter Topology
open scoped BigOperators RealInnerProductSpace
open OMA.S_mo_369125

/-- Outer product `u uᵀ`. -/
private def rankOne {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * u j

private lemma rankOne_isSymm {d : ℕ} (u : Fin d → ℝ) : (rankOne u).IsSymm := by
  ext i j
  simp [rankOne, mul_comm]

private lemma stepMatrix_isSymm {d : ℕ} (a : ℝ) (v : Fin d → ℝ) :
    (stepMatrix a v).IsSymm := by
  ext i j
  simp [stepMatrix, Matrix.one_apply, eq_comm, mul_comm]

private lemma frobNormSq_eq_trace_mul_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq M = (M * Mᵀ).trace := by
  simp [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

private lemma frobNormSq_eq_trace_mul_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) : frobNormSq M = (M * M).trace := by
  rw [frobNormSq_eq_trace_mul_transpose, hM.eq]

/-- The covariance transition operator `T(M) = (1 / m) ∑ i, A_i M A_i`. -/
private def Tmat {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (m : ℝ)) • ∑ i : Fin m, stepMatrix a (x i) * M * stepMatrix a (x i)

private lemma Tmat_isSymm {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) : (Tmat x a M).IsSymm := by
  rw [Matrix.IsSymm, Tmat, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (stepMatrix_isSymm a (x i)).eq, hM.eq,
    Matrix.mul_assoc]

private lemma Tmat_add {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    (M N : Matrix (Fin d) (Fin d) ℝ) :
    Tmat x a (M + N) = Tmat x a M + Tmat x a N := by
  simp only [Tmat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

private lemma Tmat_smul {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) (c : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    Tmat x a (c • M) = c • Tmat x a M := by
  simp only [Tmat, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma Tmat_trace_symm {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    (M N : Matrix (Fin d) (Fin d) ℝ) :
    (M * Tmat x a N).trace = (Tmat x a M * N).trace := by
  simp only [Tmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  have h1 : (M * (stepMatrix a (x i) * N * stepMatrix a (x i))).trace =
      (stepMatrix a (x i) * M * stepMatrix a (x i) * N).trace := by
    calc
      (M * (stepMatrix a (x i) * N * stepMatrix a (x i))).trace
          = ((M * stepMatrix a (x i) * N) * stepMatrix a (x i)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (stepMatrix a (x i) * (M * stepMatrix a (x i) * N)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (stepMatrix a (x i) * M * stepMatrix a (x i) * N).trace := by
            simp only [Matrix.mul_assoc]
  exact h1

/-- Exact identity relating the sum of `P * Pᵀ` over all `m^n` trajectories to `Tmat^[n] 1`. -/
private lemma sum_prodMatrix_mul_transpose {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) (a : ℝ) :
    ∀ n : ℕ,
      (∑ idx : Fin n → Fin m, prodMatrix x a n idx * (prodMatrix x a n idx)ᵀ) =
        ((m : ℝ) ^ n) • (Tmat x a)^[n] (1 : Matrix (Fin d) (Fin d) ℝ)
  | 0 => by
      simp [prodMatrix]
  | n + 1 => by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      let e : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) :=
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin m))
      have hsum :
          (∑ idx : Fin (n + 1) → Fin m, prodMatrix x a (n + 1) idx * (prodMatrix x a (n + 1) idx)ᵀ) =
            ∑ p : Fin m × (Fin n → Fin m),
              stepMatrix a (x p.1) * (prodMatrix x a n p.2 * (prodMatrix x a n p.2)ᵀ) *
                stepMatrix a (x p.1) := by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl ?_
        intro p _
        have h0 : e p 0 = p.1 := by simp [e]
        have hs : (fun k : Fin n => e p k.succ) = p.2 := by
          funext k; simp [e]
        simp only [prodMatrix, h0, hs, Matrix.transpose_mul,
          (stepMatrix_isSymm a (x p.1)).eq, Matrix.mul_assoc]
      rw [hsum, Fintype.sum_prod_type]
      have hfactor :
          (∑ i : Fin m, ∑ g : Fin n → Fin m,
              stepMatrix a (x i) * (prodMatrix x a n g * (prodMatrix x a n g)ᵀ) *
                stepMatrix a (x i)) =
            ∑ i : Fin m,
              stepMatrix a (x i) *
                (∑ g : Fin n → Fin m, prodMatrix x a n g * (prodMatrix x a n g)ᵀ) *
                stepMatrix a (x i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [hfactor, sum_prodMatrix_mul_transpose hm x a n]
      have hsmul :
          (∑ i : Fin m,
              stepMatrix a (x i) * (((m : ℝ) ^ n) • (Tmat x a)^[n] 1) * stepMatrix a (x i)) =
            ((m : ℝ) ^ n) • ∑ i : Fin m,
              stepMatrix a (x i) * ((Tmat x a)^[n] 1) * stepMatrix a (x i) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
      rw [hsmul, Function.iterate_succ_apply']
      simp only [Tmat, smul_smul, pow_succ]
      congr 1
      field_simp [hm0]

private lemma expectedNormSq_eq_trace_iterate {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) (a : ℝ) (n : ℕ) :
    expectedNormSq x a n = ((Tmat x a)^[n] (1 : Matrix (Fin d) (Fin d) ℝ)).trace := by
  have hmpow : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
  unfold expectedNormSq
  simp_rw [frobNormSq_eq_trace_mul_transpose]
  rw [← Matrix.trace_sum, sum_prodMatrix_mul_transpose hm x a n, Matrix.trace_smul,
    smul_eq_mul, mul_div_cancel_left₀ _ hmpow]

/-- Explicit expansion of `Tr(M * Tmat M)` in terms of `secondMoment` and `fourthMomentQuad`. -/
private lemma trace_mul_Tmat_eq {d m : ℕ} (hm : 0 < m) (x : Fin m → Fin d → ℝ) (a : ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    (M * Tmat x a M).trace =
      (M * M).trace - a * (2 * (M * secondMoment x * M).trace - a * fourthMomentQuad x M) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hstep : ∀ i : Fin m,
      (M * (stepMatrix a (x i) * M * stepMatrix a (x i))).trace =
        (M * M).trace - 2 * a * (M * rankOne (x i) * M).trace +
          a ^ 2 * (∑ j : Fin d, ∑ k : Fin d, M j k * x i j * x i k) ^ 2 := by
    intro i
    set P : Matrix (Fin d) (Fin d) ℝ := rankOne (x i)
    have hA : stepMatrix a (x i) = 1 - a • P := rfl
    rw [hA]
    have hexp :
        M * ((1 - a • P) * M * (1 - a • P)) =
          M * M - a • (M * P * M) - a • (M * M * P) + (a ^ 2) • (M * P * M * P) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, sq, Matrix.mul_assoc]
      module
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hcyc : (M * M * P).trace = (M * P * M).trace := by
      calc
        (M * M * P).trace = (M * (M * P)).trace := by rw [Matrix.mul_assoc]
        _ = ((M * P) * M).trace := Matrix.trace_mul_comm _ _
    have hquad :
        (M * P * M * P).trace = (∑ j : Fin d, ∑ k : Fin d, M j k * x i j * x i k) ^ 2 := by
      have hMP : ∀ r s : Fin d, (M * P) r s = (∑ j : Fin d, M r j * x i j) * x i s := by
        intro r s
        simp only [Matrix.mul_apply, P, rankOne, Matrix.of_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      have htr : (M * P * M * P).trace = ∑ r : Fin d, ∑ s : Fin d, (M * P) r s * (M * P) s r := by
        have hre : M * P * M * P = (M * P) * (M * P) := by simp only [Matrix.mul_assoc]
        rw [hre]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [htr]
      simp_rw [hMP]
      have hrearr :
          (∑ r : Fin d, ∑ s : Fin d,
              ((∑ j : Fin d, M r j * x i j) * x i s) * ((∑ k : Fin d, M s k * x i k) * x i r)) =
            (∑ r : Fin d, (∑ j : Fin d, M r j * x i j) * x i r) *
              (∑ s : Fin d, (∑ k : Fin d, M s k * x i k) * x i s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro s _
        ring
      rw [hrearr, ← sq]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hsym : M r j = M j r := congrFun (congrFun hM.eq j) r
      rw [hsym]
      ring
    rw [hcyc, hquad]
    ring
  have hLHS :
      (M * Tmat x a M).trace =
        (1 / (m : ℝ)) * ∑ i : Fin m, (M * (stepMatrix a (x i) * M * stepMatrix a (x i))).trace := by
    simp only [Tmat, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
      smul_eq_mul]
  have hSec :
      (M * secondMoment x * M).trace =
        (1 / (m : ℝ)) * ∑ i : Fin m, (M * rankOne (x i) * M).trace := by
    simp only [secondMoment, rankOne, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
  rw [hLHS, hSec]
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  unfold fourthMomentQuad
  field_simp [hm0]
  ring

private lemma quad_le_iff_trace_Tmat_le {d m : ℕ} (hm : 0 < m) (x : Fin m → Fin d → ℝ)
    {a : ℝ} (ha : 0 < a) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    a * fourthMomentQuad x M ≤ 2 * (M * secondMoment x * M).trace ↔
      (M * Tmat x a M).trace ≤ (M * M).trace := by
  rw [trace_mul_Tmat_eq hm x a hM]
  constructor <;> intro h
  · nlinarith
  · nlinarith

private lemma quad_lt_iff_trace_Tmat_lt {d m : ℕ} (hm : 0 < m) (x : Fin m → Fin d → ℝ)
    {a : ℝ} (ha : 0 < a) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    a * fourthMomentQuad x M < 2 * (M * secondMoment x * M).trace ↔
      (M * Tmat x a M).trace < (M * M).trace := by
  rw [trace_mul_Tmat_eq hm x a hM]
  constructor <;> intro h
  · nlinarith
  · nlinarith

/-- Symmetric matrices as a subspace of `EuclideanSpace ℝ (Fin d × Fin d)`. -/
private def SymSub (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) where
  carrier := {u | ∀ i j, u.ofLp (i, j) = u.ofLp (j, i)}
  zero_mem' := by intro i j; rfl
  add_mem' := by
    intro u v hu hv i j
    change u.ofLp (i, j) + v.ofLp (i, j) = u.ofLp (j, i) + v.ofLp (j, i)
    rw [hu i j, hv i j]
  smul_mem' := by
    intro c u hu i j
    change c * u.ofLp (i, j) = c * u.ofLp (j, i)
    rw [hu i j]

private def symToMat {d : ℕ} (u : SymSub d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u.val.ofLp (i, j)

private lemma symToMat_isSymm {d : ℕ} (u : SymSub d) : (symToMat u).IsSymm := by
  ext i j
  exact u.property j i

private def matToSym {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) : SymSub d :=
  ⟨WithLp.toLp 2 (fun p : Fin d × Fin d => M p.1 p.2), by
    intro i j
    exact congrFun (congrFun hM.eq i) j |>.symm⟩

private lemma symToMat_matToSym {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) :
    symToMat (matToSym M hM) = M := by
  ext i j; rfl

private lemma matToSym_symToMat {d : ℕ} (u : SymSub d) :
    matToSym (symToMat u) (symToMat_isSymm u) = u := by
  ext p; rfl

private lemma symToMat_add {d : ℕ} (u v : SymSub d) :
    symToMat (u + v) = symToMat u + symToMat v := by
  ext i j; rfl

private lemma symToMat_smul {d : ℕ} (c : ℝ) (u : SymSub d) :
    symToMat (c • u) = c • symToMat u := by
  ext i j; rfl

private lemma symToMat_zero {d : ℕ} : symToMat (0 : SymSub d) = 0 := by
  ext i j; rfl

private lemma symToMat_eq_zero_iff {d : ℕ} (u : SymSub d) : symToMat u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext p
    exact congrFun (congrFun h p.1) p.2
  · rintro rfl; exact symToMat_zero

private lemma inner_sym_eq_trace {d : ℕ} (u v : SymSub d) :
    ⟪u, v⟫ = (symToMat u * symToMat v).trace := by
  change ⟪u.val, v.val⟫ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, symToMat, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [v.property j i, mul_comm]

private def Top {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) : SymSub d →ₗ[ℝ] SymSub d where
  toFun u := matToSym (Tmat x a (symToMat u)) (Tmat_isSymm x a (symToMat_isSymm u))
  map_add' u v := by
    ext p
    change (Tmat x a (symToMat (u + v))) p.1 p.2 =
      (Tmat x a (symToMat u)) p.1 p.2 + (Tmat x a (symToMat v)) p.1 p.2
    rw [symToMat_add, Tmat_add]
    rfl
  map_smul' c u := by
    ext p
    change (Tmat x a (symToMat (c • u))) p.1 p.2 = c * (Tmat x a (symToMat u)) p.1 p.2
    rw [symToMat_smul, Tmat_smul]
    rfl

private lemma symToMat_Top {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) (u : SymSub d) :
    symToMat (Top x a u) = Tmat x a (symToMat u) := rfl

private lemma symToMat_Top_iterate {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    (u : SymSub d) : ∀ n : ℕ, symToMat ((Top x a)^[n] u) = (Tmat x a)^[n] (symToMat u)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', symToMat_Top,
        symToMat_Top_iterate x a u n]

private lemma Top_isSymmetric {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) :
    (Top x a).IsSymmetric := by
  intro u v
  rw [inner_sym_eq_trace, inner_sym_eq_trace, symToMat_Top, symToMat_Top]
  exact (Tmat_trace_symm x a (symToMat u) (symToMat v)).symm

private def idSym (d : ℕ) : SymSub d :=
  matToSym (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.isSymm_one

private lemma symToMat_idSym (d : ℕ) : symToMat (idSym d) = 1 := rfl

private lemma inner_idSym_Top_iterate {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) (a : ℝ) (n : ℕ) :
    ⟪idSym d, (Top x a)^[n] (idSym d)⟫ = expectedNormSq x a n := by
  rw [inner_sym_eq_trace, symToMat_idSym, symToMat_Top_iterate, symToMat_idSym,
    Matrix.one_mul, expectedNormSq_eq_trace_iterate hm x a n]

/-- Trace of a product of two rank-one matrices with a middle matrix `B`:
`Tr(u uᵀ * B * w wᵀ * Bᵀ) = (uᵀ B w)^2`. -/
private lemma trace_rankOne_mul_conj {d : ℕ} (u w : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    (rankOne u * (B * rankOne w * Bᵀ)).trace =
      (∑ i : Fin d, ∑ j : Fin d, u i * B i j * w j) ^ 2 := by
  have h1 : ∀ r s : Fin d, (rankOne u * B) r s = u r * ∑ i : Fin d, u i * B i s := by
    intro r s
    simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have h2 : ∀ s r : Fin d, (rankOne w * Bᵀ) s r = w s * ∑ j : Fin d, w j * B r j := by
    intro s r
    simp only [Matrix.mul_apply, rankOne, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hassoc : rankOne u * (B * rankOne w * Bᵀ) = (rankOne u * B) * (rankOne w * Bᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have htr : ((rankOne u * B) * (rankOne w * Bᵀ)).trace =
      ∑ r : Fin d, ∑ s : Fin d, (rankOne u * B) r s * (rankOne w * Bᵀ) s r := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  simp_rw [h1, h2]
  have hfact :
      (∑ r : Fin d, ∑ s : Fin d,
          (u r * ∑ i : Fin d, u i * B i s) * (w s * ∑ j : Fin d, w j * B r j)) =
        (∑ r : Fin d, ∑ j : Fin d, u r * B r j * w j) *
          (∑ s : Fin d, ∑ i : Fin d, u i * B i s * w s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    have hinner :
        (u r * ∑ i : Fin d, u i * B i s) * (w s * ∑ j : Fin d, w j * B r j) =
          (∑ j : Fin d, u r * B r j * w j) * (∑ i : Fin d, u i * B i s * w s) := by
      have hA : (∑ j : Fin d, u r * B r j * w j) = u r * ∑ j : Fin d, w j * B r j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _; ring
      have hB : (∑ i : Fin d, u i * B i s * w s) = w s * ∑ i : Fin d, u i * B i s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _; ring
      rw [hA, hB]; ring
    exact hinner
  rw [hfact, Finset.sum_comm (s := univ) (t := univ) (f := fun s i => u i * B i s * w s), ← sq]

/-- Trace inner product of two nonnegative rank-one sums against `Tmat^[n]` is nonnegative. -/
private lemma trace_rankOneSum_Tmat_iterate_nonneg {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) (a : ℝ) (n : ℕ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (hc : ∀ r, 0 ≤ c r) (u : ι → Fin d → ℝ)
    (e : κ → ℝ) (he : ∀ s, 0 ≤ e s) (w : κ → Fin d → ℝ) :
    0 ≤ ((∑ r : ι, c r • rankOne (u r)) *
      (Tmat x a)^[n] (∑ s : κ, e s • rankOne (w s))).trace := by
  -- Express `Tmat^[n] Q` via `prodMatrix` average!
  have hiter :
      ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (k : ℕ),
        (∑ idx : Fin k → Fin m, prodMatrix x a k idx * Q * (prodMatrix x a k idx)ᵀ) =
          ((m : ℝ) ^ k) • (Tmat x a)^[k] Q := by
    intro Q k
    induction k with
    | zero =>
        simp [prodMatrix]
    | succ k ih =>
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        let ev : (Fin m × (Fin k → Fin m)) ≃ (Fin (k + 1) → Fin m) :=
          Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)
        have hsum :
            (∑ idx : Fin (k + 1) → Fin m,
                prodMatrix x a (k + 1) idx * Q * (prodMatrix x a (k + 1) idx)ᵀ) =
              ∑ p : Fin m × (Fin k → Fin m),
                stepMatrix a (x p.1) *
                  (prodMatrix x a k p.2 * Q * (prodMatrix x a k p.2)ᵀ) *
                  stepMatrix a (x p.1) := by
          rw [← Equiv.sum_comp ev]
          refine Finset.sum_congr rfl ?_
          intro p _
          have h0 : ev p 0 = p.1 := by simp [ev]
          have hs : (fun t : Fin k => ev p t.succ) = p.2 := by funext t; simp [ev]
          simp only [prodMatrix, h0, hs, Matrix.transpose_mul,
            (stepMatrix_isSymm a (x p.1)).eq, Matrix.mul_assoc]
        rw [hsum, Fintype.sum_prod_type]
        have hfact :
            (∑ i : Fin m, ∑ g : Fin k → Fin m,
                stepMatrix a (x i) * (prodMatrix x a k g * Q * (prodMatrix x a k g)ᵀ) *
                  stepMatrix a (x i)) =
              ∑ i : Fin m,
                stepMatrix a (x i) *
                  (∑ g : Fin k → Fin m, prodMatrix x a k g * Q * (prodMatrix x a k g)ᵀ) *
                  stepMatrix a (x i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Matrix.mul_sum, Matrix.sum_mul]
        rw [hfact, ih]
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum,
          Function.iterate_succ_apply', Tmat, smul_smul, pow_succ]
        congr 1
        field_simp [hm0]
  have hmpow : (0 : ℝ) < (m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hm) n
  have hscaled :
      0 ≤ ((m : ℝ) ^ n) * ((∑ r : ι, c r • rankOne (u r)) *
        (Tmat x a)^[n] (∑ s : κ, e s • rankOne (w s))).trace := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, ← hiter]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_nonneg ?_
    intro r _
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_nonneg ?_
    intro idx _
    have hinner :
        (c r • rankOne (u r) *
            (prodMatrix x a n idx * (∑ s : κ, e s • rankOne (w s)) *
              (prodMatrix x a n idx)ᵀ)).trace =
          ∑ s : κ, c r * e s *
            (rankOne (u r) * (prodMatrix x a n idx * rankOne (w s) *
              (prodMatrix x a n idx)ᵀ)).trace := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl ?_
      intro s _
      ring
    rw [hinner]
    refine Finset.sum_nonneg ?_
    intro s _
    rw [trace_rankOne_mul_conj]
    exact mul_nonneg (mul_nonneg (hc r) (he s)) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right hscaled hmpow

/-- Spectral expansion of a real symmetric matrix `M = ∑ r, μ r • rankOne (u r)`
with orthonormal basis `u : Fin d → Fin d → ℝ`. -/
private lemma spectral_rankOne_decomp {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    ∃ (μ : Fin d → ℝ) (u : Fin d → Fin d → ℝ),
      (∀ r s, (∑ i : Fin d, u r i * u s i) = if r = s then 1 else 0) ∧
      M = ∑ r : Fin d, μ r • rankOne (u r) ∧
      (1 : Matrix (Fin d) (Fin d) ℝ) = ∑ r : Fin d, (1 : ℝ) • rankOne (u r) := by
  have hH : M.IsHermitian := hM
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  let u : Fin d → Fin d → ℝ := fun r i => (b r).ofLp i
  have horth : ∀ r s : Fin d, (∑ i : Fin d, u r i * u s i) = if r = s then 1 else 0 := by
    intro r s
    have h := b.orthonormal
    have hi : ⟪b r, b s⟫ = if r = s then 1 else 0 := by
      by_cases hrs : r = s
      · subst hrs; simp [h.1 r]
      · simp [hrs, h.2 hrs]
    rw [PiLp.inner_apply] at hi
    simp only [RCLike.inner_apply, conj_trivial] at hi
    convert hi using 1
    refine Finset.sum_congr rfl ?_
    intro i _; exact mul_comm _ _
  have hmulVec_eq : ∀ (A B : Matrix (Fin d) (Fin d) ℝ),
      (∀ s : Fin d, A *ᵥ u s = B *ᵥ u s) → A = B := by
    intro A B hAB
    have hlin : Matrix.toLin' A = Matrix.toLin' B := by
      apply LinearMap.ext
      intro v
      let ev : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
      have hexp : ∑ s : Fin d, ⟪b s, ev⟫ • b s = ev := b.sum_repr' ev
      have hv : v = ∑ s : Fin d, ⟪b s, ev⟫ • u s := by
        funext i
        have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z.ofLp i) hexp
        simpa [ev, u] using this.symm
      change A *ᵥ v = B *ᵥ v
      rw [hv, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hAB s]
    exact Matrix.toLin'.injective hlin
  have hrankOne_mulVec : ∀ (r s : Fin d),
      rankOne (u r) *ᵥ u s = (if r = s then (1 : ℝ) else 0) • u r := by
    intro r s
    funext i
    simp only [Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have : (∑ j : Fin d, u r i * u r j * u s j) = u r i * ∑ j : Fin d, u r j * u s j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _; ring
    rw [this, horth r s, mul_comm]
  have hM_eq : M = ∑ r : Fin d, μ r • rankOne (u r) := by
    apply hmulVec_eq
    intro s
    have hev : M *ᵥ u s = μ s • u s := by
      simpa [u, b, μ] using hH.mulVec_eigenvectorBasis s
    rw [hev, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hrankOne_mulVec, smul_smul]
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hI_eq : (1 : Matrix (Fin d) (Fin d) ℝ) = ∑ r : Fin d, (1 : ℝ) • rankOne (u r) := by
    apply hmulVec_eq
    intro s
    rw [Matrix.one_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hrankOne_mulVec, smul_smul]
    simp only [one_mul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  exact ⟨μ, u, horth, hM_eq, hI_eq⟩

private lemma trace_rankOneSum_mul_rankOneSum {d : ℕ}
    (u : Fin d → Fin d → ℝ)
    (horth : ∀ r s, (∑ i : Fin d, u r i * u s i) = if r = s then 1 else 0)
    (c e : Fin d → ℝ) :
    ((∑ r : Fin d, c r • rankOne (u r)) * (∑ s : Fin d, e s • rankOne (u s))).trace =
      ∑ r : Fin d, c r * e r := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  have hterm : ∀ s : Fin d, (rankOne (u r) * rankOne (u s)).trace = if r = s then 1 else 0 := by
    intro s
    have htr : (rankOne (u r) * rankOne (u s)).trace =
        (∑ i : Fin d, u r i * u s i) ^ 2 := by
      have := trace_rankOne_mul_conj (u r) (u s) 1
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at this
      rw [this]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      have h1 : (∑ j : Fin d, u r i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * u s j) = u r i * u s i := by
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact h1
    rw [htr, horth r s]
    split_ifs <;> norm_num
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hterm,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Absolute value matrix `|M| = ∑ r, |μ r| • u_r u_rᵀ` dominates `|Tr(M * Tmat M)|`. -/
private lemma exists_abs_dominating {d m : ℕ} (hm : 0 < m) (x : Fin m → Fin d → ℝ) (a : ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    ∃ (P : Matrix (Fin d) (Fin d) ℝ), P.IsSymm ∧
      (P * P).trace = (M * M).trace ∧
      |(M * Tmat x a M).trace| ≤ (P * Tmat x a P).trace ∧
      (∀ n : ℕ, (P * (Tmat x a)^[n] P).trace ≤ (P * P).trace * ((Tmat x a)^[n] 1).trace) := by
  obtain ⟨μ, u, horth, hM_eq, hI_eq⟩ := spectral_rankOne_decomp hM
  let cp : Fin d → ℝ := fun r => max (μ r) 0
  let cm : Fin d → ℝ := fun r => max (-μ r) 0
  let ca : Fin d → ℝ := fun r => |μ r|
  have hcp : ∀ r, 0 ≤ cp r := fun r => le_max_right _ _
  have hcm : ∀ r, 0 ≤ cm r := fun r => le_max_right _ _
  have hca : ∀ r, 0 ≤ ca r := fun r => abs_nonneg _
  let Mp : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, cp r • rankOne (u r)
  let Mm : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, cm r • rankOne (u r)
  let P : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, ca r • rankOne (u r)
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Matrix.transpose_smul, (rankOne_isSymm (u r)).eq]
  have hM_split : M = Mp - Mm := by
    rw [hM_eq]
    simp only [Mp, Mm, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl ?_
    intro r _
    congr 1
    simp only [cp, cm]
    rcases le_total 0 (μ r) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hP_split : P = Mp + Mm := by
    simp only [P, Mp, Mm, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl ?_
    intro r _
    congr 1
    simp only [ca, cp, cm]
    rcases le_total 0 (μ r) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  have hPP : (P * P).trace = (M * M).trace := by
    rw [hM_eq, trace_rankOneSum_mul_rankOneSum u horth ca ca,
      trace_rankOneSum_mul_rankOneSum u horth μ μ]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp only [ca, ← sq, sq_abs]
  have hpp : 0 ≤ (Mp * Tmat x a Mp).trace := by
    simpa using trace_rankOneSum_Tmat_iterate_nonneg hm x a 1 cp hcp u cp hcp u
  have hmm : 0 ≤ (Mm * Tmat x a Mm).trace := by
    simpa using trace_rankOneSum_Tmat_iterate_nonneg hm x a 1 cm hcm u cm hcm u
  have hpm : 0 ≤ (Mp * Tmat x a Mm).trace := by
    simpa using trace_rankOneSum_Tmat_iterate_nonneg hm x a 1 cp hcp u cm hcm u
  have hmp_eq : (Mm * Tmat x a Mp).trace = (Mp * Tmat x a Mm).trace := by
    rw [Tmat_trace_symm, Matrix.trace_mul_comm]
  have hMT : (M * Tmat x a M).trace =
      (Mp * Tmat x a Mp).trace + (Mm * Tmat x a Mm).trace - 2 * (Mp * Tmat x a Mm).trace := by
    rw [hM_split]
    have hTsub : Tmat x a (Mp - Mm) = Tmat x a Mp - Tmat x a Mm := by
      rw [sub_eq_add_neg, Tmat_add, ← neg_one_smul ℝ Mm, Tmat_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hTsub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, hmp_eq]
    ring
  have hPT : (P * Tmat x a P).trace =
      (Mp * Tmat x a Mp).trace + (Mm * Tmat x a Mm).trace + 2 * (Mp * Tmat x a Mm).trace := by
    rw [hP_split, Tmat_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, hmp_eq]
    ring
  have habs : |(M * Tmat x a M).trace| ≤ (P * Tmat x a P).trace := by
    rw [hMT, hPT, abs_le]
    constructor <;> linarith
  -- Prove `(P * T^[n] P).trace ≤ (P * P).trace * (T^[n] 1).trace` using `P ⪯ ‖P‖_F • I`.
  have hdom : ∀ n : ℕ, (P * (Tmat x a)^[n] P).trace ≤ (P * P).trace * ((Tmat x a)^[n] 1).trace := by
    intro n
    set s : ℝ := Real.sqrt (∑ r : Fin d, ca r ^ 2)
    have hsum_nn : 0 ≤ ∑ r : Fin d, ca r ^ 2 := Finset.sum_nonneg (fun r _ => sq_nonneg _)
    have hs_sq : s ^ 2 = (P * P).trace := by
      rw [Real.sq_sqrt hsum_nn, trace_rankOneSum_mul_rankOneSum u horth ca ca]
      refine Finset.sum_congr rfl ?_
      intro r _; rw [sq]
    have hs_ge : ∀ r : Fin d, ca r ≤ s := by
      intro r
      have hle : ca r ^ 2 ≤ ∑ t : Fin d, ca t ^ 2 :=
        Finset.single_le_sum (fun t _ => sq_nonneg (ca t)) (Finset.mem_univ r)
      have hsq : Real.sqrt (ca r ^ 2) ≤ s := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (hca r)] at hsq
    let diff : Fin d → ℝ := fun r => s - ca r
    have hdiff_nn : ∀ r, 0 ≤ diff r := fun r => sub_nonneg.mpr (hs_ge r)
    have hdiff_mat : (∑ r : Fin d, diff r • rankOne (u r)) = s • (1 : Matrix (Fin d) (Fin d) ℝ) - P := by
      rw [hI_eq]
      simp only [P, diff, Finset.smul_sum, smul_smul, mul_one, ← Finset.sum_sub_distrib, ← sub_smul]
    have hTiter_linear :
        ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (c₁ : ℝ) (k : ℕ),
          (Tmat x a)^[k] (c₁ • A - B) = c₁ • (Tmat x a)^[k] A - (Tmat x a)^[k] B := by
      intro A B c₁ k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, sub_eq_add_neg, Tmat_add, Tmat_smul,
            ← neg_one_smul ℝ ((Tmat x a)^[k] B), Tmat_smul, neg_one_smul, ← sub_eq_add_neg]
    have h1 : 0 ≤ (P * (Tmat x a)^[n] (s • 1 - P)).trace := by
      rw [← hdiff_mat]
      exact trace_rankOneSum_Tmat_iterate_nonneg hm x a n ca hca u diff hdiff_nn u
    rw [hTiter_linear, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul] at h1
    have h2 : 0 ≤ ((s • 1 - P) * (Tmat x a)^[n] 1).trace := by
      rw [← hdiff_mat, hI_eq]
      exact trace_rankOneSum_Tmat_iterate_nonneg hm x a n diff hdiff_nn u
        (fun _ => (1 : ℝ)) (fun _ => zero_le_one) u
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at h2
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hstep1 : (P * (Tmat x a)^[n] P).trace ≤ s * (P * (Tmat x a)^[n] 1).trace := by linarith
    have hstep2 : (P * (Tmat x a)^[n] 1).trace ≤ s * ((Tmat x a)^[n] 1).trace := by linarith
    calc
      (P * (Tmat x a)^[n] P).trace ≤ s * (P * (Tmat x a)^[n] 1).trace := hstep1
      _ ≤ s * (s * ((Tmat x a)^[n] 1).trace) := mul_le_mul_of_nonneg_left hstep2 hs_nn
      _ = s ^ 2 * ((Tmat x a)^[n] 1).trace := by ring
      _ = (P * P).trace * ((Tmat x a)^[n] 1).trace := by rw [hs_sq]
  exact ⟨P, hP_symm, hPP, habs, hdom⟩

/-- Key structural lemma: if `T(E) = -E` and `T ⪯ I` on symmetric matrices, then `Tr(E) = 0`. -/
private lemma trace_eq_zero_of_eigenvalue_neg_one {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) {a : ℝ} (_ha : 0 < a)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsSymm)
    (hneg : Tmat x a E = -E)
    (hbound : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → (M * Tmat x a M).trace ≤ (M * M).trace) :
    E.trace = 0 := by
  obtain ⟨μ, u, horth, hE_eq, _⟩ := spectral_rankOne_decomp hE
  let cp : Fin d → ℝ := fun r => max (μ r) 0
  let cm : Fin d → ℝ := fun r => max (-μ r) 0
  let ca : Fin d → ℝ := fun r => |μ r|
  have hcp : ∀ r, 0 ≤ cp r := fun r => le_max_right _ _
  have hcm : ∀ r, 0 ≤ cm r := fun r => le_max_right _ _
  let Ep : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, cp r • rankOne (u r)
  let Em : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, cm r • rankOne (u r)
  let Ea : Matrix (Fin d) (Fin d) ℝ := ∑ r : Fin d, ca r • rankOne (u r)
  have hEa_symm : Ea.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Matrix.transpose_smul, (rankOne_isSymm (u r)).eq]
  have hE_split : E = Ep - Em := by
    rw [hE_eq]
    simp only [Ep, Em, ← Finset.sum_sub_distrib, ← sub_smul]
    refine Finset.sum_congr rfl ?_
    intro r _
    congr 1
    simp only [cp, cm]
    rcases le_total 0 (μ r) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hEa_split : Ea = Ep + Em := by
    simp only [Ea, Ep, Em, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl ?_
    intro r _
    congr 1
    simp only [ca, cp, cm]
    rcases le_total 0 (μ r) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  have hEE_eq : (Ea * Ea).trace = (E * E).trace := by
    rw [hE_eq, trace_rankOneSum_mul_rankOneSum u horth ca ca,
      trace_rankOneSum_mul_rankOneSum u horth μ μ]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp only [ca, ← sq, sq_abs]
  have hpp_nn : 0 ≤ (Ep * Tmat x a Ep).trace := by
    simpa using trace_rankOneSum_Tmat_iterate_nonneg hm x a 1 cp hcp u cp hcp u
  have hmm_nn : 0 ≤ (Em * Tmat x a Em).trace := by
    simpa using trace_rankOneSum_Tmat_iterate_nonneg hm x a 1 cm hcm u cm hcm u
  have hmp_eq : (Em * Tmat x a Ep).trace = (Ep * Tmat x a Em).trace := by
    rw [Tmat_trace_symm, Matrix.trace_mul_comm]
  have hET : (E * Tmat x a E).trace = -(E * E).trace := by
    rw [hneg, Matrix.mul_neg, Matrix.trace_neg]
  have hET_exp : (E * Tmat x a E).trace =
      (Ep * Tmat x a Ep).trace + (Em * Tmat x a Em).trace - 2 * (Ep * Tmat x a Em).trace := by
    rw [hE_split]
    have hTsub : Tmat x a (Ep - Em) = Tmat x a Ep - Tmat x a Em := by
      rw [sub_eq_add_neg, Tmat_add, ← neg_one_smul ℝ Em, Tmat_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hTsub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, hmp_eq]
    ring
  have hEaT_exp : (Ea * Tmat x a Ea).trace =
      (Ep * Tmat x a Ep).trace + (Em * Tmat x a Em).trace + 2 * (Ep * Tmat x a Em).trace := by
    rw [hEa_split, Tmat_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, hmp_eq]
    ring
  have hEa_le : (Ea * Tmat x a Ea).trace ≤ (E * E).trace := by
    rw [← hEE_eq]; exact hbound Ea hEa_symm
  have hpp_zero : (Ep * Tmat x a Ep).trace = 0 := by linarith
  have hmm_zero : (Em * Tmat x a Em).trace = 0 := by linarith
  have hcross : 2 * (Ep * Tmat x a Em).trace = (E * E).trace := by linarith
  -- Formula for `(∑ c • u_r u_rᵀ) * Tmat (∑ e • u_s u_sᵀ)`
  have hquad_form : ∀ (c e : Fin d → ℝ),
      ((∑ r : Fin d, c r • rankOne (u r)) *
        Tmat x a (∑ s : Fin d, e s • rankOne (u s))).trace =
        (1 / (m : ℝ)) * ∑ i : Fin m, ∑ r : Fin d, ∑ s : Fin d,
          c r * e s * (∑ k : Fin d, ∑ l : Fin d, u r k * stepMatrix a (x i) k l * u s l) ^ 2 := by
    intro c e
    rw [Tmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl ?_
    intro s _
    have htr := trace_rankOne_mul_conj (u r) (u s) (stepMatrix a (x i))
    rw [(stepMatrix_isSymm a (x i)).eq] at htr
    rw [← htr]
    ring
  -- Compute `u_rᵀ A_i u_s` explicitly using `A_i = I - a x_i x_iᵀ`
  have hstep_bilin : ∀ (i : Fin m) (r s : Fin d),
      (∑ k : Fin d, ∑ l : Fin d, u r k * stepMatrix a (x i) k l * u s l) =
        (if r = s then 1 else 0) - a * (∑ k : Fin d, u r k * x i k) * (∑ l : Fin d, u s l * x i l) := by
    intro i r s
    simp only [stepMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hdiag : (∑ k : Fin d, ∑ l : Fin d, u r k * (if k = l then (1 : ℝ) else 0) * u s l) =
        if r = s then 1 else 0 := by
      rw [← horth r s]
      refine Finset.sum_congr rfl ?_
      intro k _
      simp
    have hrank :
        (∑ k : Fin d, ∑ l : Fin d, u r k * (a * (x i k * x i l)) * u s l) =
          a * (∑ k : Fin d, u r k * x i k) * (∑ l : Fin d, u s l * x i l) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      ring
    rw [hdiag, hrank]
  -- Helper: if `((∑ c u_r u_rᵀ) * Tmat (∑ c u_r u_rᵀ)).trace = 0` with `c ≥ 0`, then at most one `r` has `c r > 0`
  have hvanish : ∀ (c : Fin d → ℝ), (∀ r, 0 ≤ c r) →
      ((∑ r : Fin d, c r • rankOne (u r)) *
        Tmat x a (∑ s : Fin d, c s • rankOne (u s))).trace = 0 →
      ∀ (i : Fin m) (r s : Fin d), 0 < c r → 0 < c s →
        (if r = s then (1 : ℝ) else 0) =
          a * (∑ k : Fin d, u r k * x i k) * (∑ l : Fin d, u s l * x i l) := by
    intro c hc hzero i r s hcr hcs
    rw [hquad_form c c] at hzero
    have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
    have hsum0 : (∑ i' : Fin m, ∑ r' : Fin d, ∑ s' : Fin d,
        c r' * c s' *
          (∑ k : Fin d, ∑ l : Fin d, u r' k * stepMatrix a (x i') k l * u s' l) ^ 2) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hm_pos)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
      Finset.sum_nonneg (fun r' _ => Finset.sum_nonneg (fun s' _ =>
        mul_nonneg (mul_nonneg (hc r') (hc s')) (sq_nonneg _))))).mp hsum0 i (Finset.mem_univ i)
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ =>
      Finset.sum_nonneg (fun s' _ =>
        mul_nonneg (mul_nonneg (hc r') (hc s')) (sq_nonneg _)))).mp hi0 r (Finset.mem_univ r)
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ =>
      mul_nonneg (mul_nonneg (hc r) (hc s')) (sq_nonneg _))).mp hr0 s (Finset.mem_univ s)
    have hsq0 : (∑ k : Fin d, ∑ l : Fin d, u r k * stepMatrix a (x i) k l * u s l) ^ 2 = 0 :=
      (mul_eq_zero.mp hs0).resolve_left (ne_of_gt (mul_pos hcr hcs))
    have hlin0 : (∑ k : Fin d, ∑ l : Fin d, u r k * stepMatrix a (x i) k l * u s l) = 0 :=
      sq_eq_zero_iff.mp hsq0
    rw [hstep_bilin] at hlin0
    linarith
  have huniq : ∀ (c : Fin d → ℝ), (∀ r, 0 ≤ c r) →
      ((∑ r : Fin d, c r • rankOne (u r)) *
        Tmat x a (∑ s : Fin d, c s • rankOne (u s))).trace = 0 →
      ∀ r s : Fin d, 0 < c r → 0 < c s → r = s := by
    intro c hc hzero r s hcr hcs
    by_contra hne
    let i₀ : Fin m := ⟨0, hm⟩
    have hrr := hvanish c hc hzero i₀ r r hcr hcr
    have hss := hvanish c hc hzero i₀ s s hcs hcs
    have hrs := hvanish c hc hzero i₀ r s hcr hcs
    simp only [↓reduceIte, hne] at hrr hss hrs
    have hprod : (a * (∑ k : Fin d, u r k * x i₀ k) * (∑ l : Fin d, u s l * x i₀ l)) ^ 2 =
        (a * (∑ k : Fin d, u r k * x i₀ k) * (∑ k : Fin d, u r k * x i₀ k)) *
        (a * (∑ l : Fin d, u s l * x i₀ l) * (∑ l : Fin d, u s l * x i₀ l)) := by ring
    rw [← hrs, ← hrr, ← hss] at hprod
    norm_num at hprod
  have huniq_p : ∀ r s : Fin d, 0 < cp r → 0 < cp s → r = s := huniq cp hcp hpp_zero
  have huniq_m : ∀ r s : Fin d, 0 < cm r → 0 < cm s → r = s := huniq cm hcm hmm_zero
  -- Check whether `E = 0` or both positive and negative parts exist uniquely
  have hE_trace : E.trace = ∑ r : Fin d, μ r := by
    rw [hE_eq, Matrix.trace_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Matrix.trace_smul, smul_eq_mul]
    have htr1 : (rankOne (u r)).trace = 1 := by
      have := horth r r
      simp only [↓reduceIte] at this
      simpa [rankOne, Matrix.trace, Matrix.diag] using this
    rw [htr1, mul_one]
  by_cases hE0 : (E * E).trace = 0
  · rw [hE_eq, trace_rankOneSum_mul_rankOneSum u horth μ μ] at hE0
    have hμ0 : ∀ r : Fin d, μ r = 0 := by
      intro r
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by
        rw [← sq]; exact sq_nonneg _)).mp hE0 r (Finset.mem_univ r)
      exact mul_self_eq_zero.mp h
    rw [hE_trace]
    simp [hμ0]
  · have hEE_pos : 0 < (E * E).trace := by
      rw [← frobNormSq_eq_trace_mul_self hE]
      have hnn : 0 ≤ frobNormSq E := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      have hne : frobNormSq E ≠ 0 := by rwa [frobNormSq_eq_trace_mul_self hE]
      exact lt_of_le_of_ne hnn hne.symm
    have hcross_pos : 0 < (Ep * Tmat x a Em).trace := by linarith
    have hex_p : ∃ r : Fin d, 0 < cp r := by
      by_contra hno
      push Not at hno
      have hcp0 : ∀ r, cp r = 0 := fun r => le_antisymm (hno r) (hcp r)
      have hEp0 : Ep = 0 := by simp [Ep, hcp0]
      rw [hEp0, Matrix.zero_mul, Matrix.trace_zero] at hcross_pos
      exact lt_irrefl 0 hcross_pos
    have hex_m : ∃ s : Fin d, 0 < cm s := by
      by_contra hno
      push Not at hno
      have hcm0 : ∀ s, cm s = 0 := fun s => le_antisymm (hno s) (hcm s)
      have hEm0 : Em = 0 := by simp [Em, hcm0]
      have hT0 : Tmat x a 0 = 0 := by simp [Tmat]
      rw [hEm0, hT0, Matrix.mul_zero, Matrix.trace_zero] at hcross_pos
      exact lt_irrefl 0 hcross_pos
    obtain ⟨rp, hrp⟩ := hex_p
    obtain ⟨rm, hrm⟩ := hex_m
    have hne_pm : rp ≠ rm := by
      intro heq
      subst heq
      simp only [cp, cm] at hrp hrm
      have h1 : 0 < μ rp := by
        rcases le_total (μ rp) 0 with h | h
        · rw [max_eq_right h] at hrp; exact absurd hrp (lt_irrefl 0)
        · rwa [max_eq_left h] at hrp
      have h2 : 0 < -μ rp := by
        rcases le_total (-μ rp) 0 with h | h
        · rw [max_eq_right h] at hrm; exact absurd hrm (lt_irrefl 0)
        · rwa [max_eq_left h] at hrm
      linarith
    have hcp_other : ∀ r, r ≠ rp → cp r = 0 := by
      intro r hne
      by_contra h0
      exact hne (huniq_p r rp (lt_of_le_of_ne (hcp r) (Ne.symm h0)) hrp)
    have hcm_other : ∀ s, s ≠ rm → cm s = 0 := by
      intro s hne
      by_contra h0
      exact hne (huniq_m s rm (lt_of_le_of_ne (hcm s) (Ne.symm h0)) hrm)
    -- Compute `(Ep * Tmat x a Em).trace = cp rp * cm rm`
    have hcross_val : (Ep * Tmat x a Em).trace = cp rp * cm rm := by
      rw [hquad_form cp cm]
      have hinner : ∀ i : Fin m,
          (∑ r : Fin d, ∑ s : Fin d,
              cp r * cm s * (∑ k : Fin d, ∑ l : Fin d, u r k * stepMatrix a (x i) k l * u s l) ^ 2) =
            cp rp * cm rm := by
        intro i
        rw [Finset.sum_eq_single rp]
        · rw [Finset.sum_eq_single rm]
          · have h1 := hvanish cp hcp hpp_zero i rp rp hrp hrp
            have h2 := hvanish cm hcm hmm_zero i rm rm hrm hrm
            simp only [↓reduceIte] at h1 h2
            rw [hstep_bilin i rp rm, if_neg hne_pm, zero_sub, neg_sq]
            have hsq1 : (a * (∑ k : Fin d, u rp k * x i k) * (∑ l : Fin d, u rm l * x i l)) ^ 2 =
                (a * (∑ k : Fin d, u rp k * x i k) * (∑ k : Fin d, u rp k * x i k)) *
                (a * (∑ l : Fin d, u rm l * x i l) * (∑ l : Fin d, u rm l * x i l)) := by ring
            rw [hsq1, ← h1, ← h2]
            ring
          · intro s _ hne; simp [hcm_other s hne]
          · intro h; exact absurd (Finset.mem_univ rm) h
        · intro r _ hne
          refine Finset.sum_eq_zero ?_
          intro s _; simp [hcp_other r hne]
        · intro h; exact absurd (Finset.mem_univ rp) h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [hm0]
    -- Compute `(E * E).trace = (cp rp)^2 + (cm rm)^2`
    have hEE_val : (E * E).trace = (cp rp) ^ 2 + (cm rm) ^ 2 := by
      rw [hE_eq, trace_rankOneSum_mul_rankOneSum u horth μ μ]
      have hterm : ∀ r : Fin d, μ r * μ r = cp r ^ 2 + cm r ^ 2 := by
        intro r
        simp only [cp, cm]
        rcases le_total 0 (μ r) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single rp (fun r _ hne => by simp [hcp_other r hne])
            (fun h => absurd (Finset.mem_univ rp) h),
          Finset.sum_eq_single rm (fun s _ hne => by simp [hcm_other s hne])
            (fun h => absurd (Finset.mem_univ rm) h)]
    have heq_ab : cp rp = cm rm := by
      have hsq0 : (cp rp - cm rm) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    rw [hE_trace]
    have hμ_split : ∀ r : Fin d, μ r = cp r - cm r := by
      intro r
      simp only [cp, cm]
      rcases le_total 0 (μ r) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    simp_rw [hμ_split, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single rp (fun r _ hne => hcp_other r hne)
          (fun h => absurd (Finset.mem_univ rp) h),
        Finset.sum_eq_single rm (fun s _ hne => hcm_other s hne)
          (fun h => absurd (Finset.mem_univ rm) h), heq_ab, sub_self]

/-- Spectral expansion of `⟪u, (Top x a)^[n] u⟫` in the orthonormal eigenbasis of `Top x a`. -/
private lemma inner_Top_iterate_eq_sum {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    {N : ℕ} (hn : Module.finrank ℝ (SymSub d) = N)
    (u : SymSub d) (n : ℕ) :
    let hT := Top_isSymmetric x a
    let b := hT.eigenvectorBasis hn
    let ev := hT.eigenvalues hn
    ⟪u, (Top x a)^[n] u⟫ = ∑ r : Fin N, (ev r) ^ n * ⟪b r, u⟫ ^ 2 := by
  intro hT b ev
  have hiter_b : ∀ (r : Fin N) (k : ℕ), (Top x a)^[k] (b r) = (ev r ^ k) • b r := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, hT.apply_eigenvectorBasis hn r,
          smul_smul, pow_succ']
        simp only [RCLike.ofReal_real_eq_id, id_eq, mul_comm, ev, b]
  have hiter_u : (Top x a)^[n] u = ∑ r : Fin N, (ev r ^ n * ⟪b r, u⟫) • b r := by
    conv_lhs => rw [← b.sum_repr' u]
    have hmap : ∀ (k : ℕ) (w : Fin N → SymSub d),
        (Top x a)^[k] (∑ r : Fin N, w r) = ∑ r : Fin N, (Top x a)^[k] (w r) := by
      intro k w
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl ?_
          intro r _; rw [Function.iterate_succ_apply']
    have hsmul : ∀ (k : ℕ) (c : ℝ) (v : SymSub d),
        (Top x a)^[k] (c • v) = c • (Top x a)^[k] v := by
      intro k c v
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [hmap]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [hsmul, hiter_b r n, smul_smul, mul_comm]
  rw [hiter_u, inner_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  change ⟪u.val, (ev r ^ n * ⟪(b r).val, u.val⟫) • (b r).val⟫ = ev r ^ n * ⟪(b r).val, u.val⟫ ^ 2
  rw [real_inner_smul_right, real_inner_comm u.val (b r).val]
  ring

/-- Jensen lower bound: if `c = ⟪p, Top p⟫ / ⟪p, p⟫ ≥ 0` for `p ≠ 0`, then
`c ^ (2 * k) * ⟪p, p⟫ ≤ ⟪p, (Top)^[2 * k] p⟫`. -/
private lemma jensen_even_iterate_lower {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ)
    {p : SymSub d} (hp : p ≠ 0) (hc0 : 0 ≤ ⟪p, Top x a p⟫) (k : ℕ) :
    (⟪p, Top x a p⟫ / ⟪p, p⟫) ^ (2 * k) * ⟪p, p⟫ ≤ ⟪p, (Top x a)^[2 * k] p⟫ := by
  let N := Module.finrank ℝ (SymSub d)
  let hT := Top_isSymmetric x a
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (SymSub d) = N)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ (SymSub d) = N)
  have hpp_pos : 0 < ⟪p, p⟫ := real_inner_self_pos.mpr hp
  have hpp_eq : ⟪p, p⟫ = ∑ r : Fin N, ⟪b r, p⟫ ^ 2 := by
    simpa using inner_Top_iterate_eq_sum x a (rfl : Module.finrank ℝ (SymSub d) = N) p 0
  have h1 : ⟪p, Top x a p⟫ = ∑ r : Fin N, ev r * ⟪b r, p⟫ ^ 2 := by
    simpa using inner_Top_iterate_eq_sum x a (rfl : Module.finrank ℝ (SymSub d) = N) p 1
  have h2k : ⟪p, (Top x a)^[2 * k] p⟫ = ∑ r : Fin N, ev r ^ (2 * k) * ⟪b r, p⟫ ^ 2 :=
    inner_Top_iterate_eq_sum x a (rfl : Module.finrank ℝ (SymSub d) = N) p (2 * k)
  let w : Fin N → ℝ := fun r => ⟪b r, p⟫ ^ 2 / ⟪p, p⟫
  have hw_nn : ∀ r ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w r := fun r _ =>
    div_nonneg (sq_nonneg _) (le_of_lt hpp_pos)
  have hw_sum : ∑ r ∈ (Finset.univ : Finset (Fin N)), w r = 1 := by
    simp only [w, ← Finset.sum_div, ← hpp_eq, div_self (ne_of_gt hpp_pos)]
  have hjensen : (∑ r : Fin N, w r * |ev r|) ^ (2 * k) ≤ ∑ r : Fin N, w r * |ev r| ^ (2 * k) := by
    have hconv := convexOn_pow (𝕜 := ℝ) (2 * k)
    simpa [smul_eq_mul] using
      hconv.map_sum_le hw_nn hw_sum (fun r _ => Set.mem_Ici.mpr (abs_nonneg (ev r)))
  have hle_abs : ⟪p, Top x a p⟫ / ⟪p, p⟫ ≤ ∑ r : Fin N, w r * |ev r| := by
    rw [h1, Finset.sum_div]
    refine Finset.sum_le_sum ?_
    intro r _
    have hrew : ev r * ⟪b r, p⟫ ^ 2 / ⟪p, p⟫ = w r * ev r := by simp only [w]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (le_abs_self (ev r)) (hw_nn r (Finset.mem_univ r))
  have hpow_le : (⟪p, Top x a p⟫ / ⟪p, p⟫) ^ (2 * k) ≤ (∑ r : Fin N, w r * |ev r|) ^ (2 * k) :=
    pow_le_pow_left₀ (div_nonneg hc0 (le_of_lt hpp_pos)) hle_abs (2 * k)
  have hrhs_eq : (∑ r : Fin N, w r * |ev r| ^ (2 * k)) * ⟪p, p⟫ = ⟪p, (Top x a)^[2 * k] p⟫ := by
    rw [h2k, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro r _
    have habs_even : |ev r| ^ (2 * k) = ev r ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [habs_even]
    simp only [w]
    field_simp [ne_of_gt hpp_pos]
  calc
    (⟪p, Top x a p⟫ / ⟪p, p⟫) ^ (2 * k) * ⟪p, p⟫
        ≤ (∑ r : Fin N, w r * |ev r|) ^ (2 * k) * ⟪p, p⟫ :=
          mul_le_mul_of_nonneg_right hpow_le (le_of_lt hpp_pos)
    _ ≤ (∑ r : Fin N, w r * |ev r| ^ (2 * k)) * ⟪p, p⟫ :=
          mul_le_mul_of_nonneg_right hjensen (le_of_lt hpp_pos)
    _ = ⟪p, (Top x a)^[2 * k] p⟫ := hrhs_eq

/-- Lower bound `expectedNormSq x a (2 * k) ≥ c ^ (2 * k)` whenever some symmetric `M ≠ 0`
has `⟪M, T M⟫ ≥ c * ⟪M, M⟫` with `c ≥ 0`. -/
private lemma expectedNormSq_even_ge_of_witness {d m : ℕ} (hm : 0 < m)
    (x : Fin m → Fin d → ℝ) (a : ℝ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (hMne : M ≠ 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hMc : c * (M * M).trace ≤ (M * Tmat x a M).trace) (k : ℕ) :
    c ^ (2 * k) ≤ expectedNormSq x a (2 * k) := by
  obtain ⟨P, hP_symm, hPP, habs, hdom⟩ := exists_abs_dominating hm x a hM
  let p : SymSub d := matToSym P hP_symm
  have hM_tr_pos : 0 < (M * M).trace := by
    have hnn : 0 ≤ frobNormSq M := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hne : frobNormSq M ≠ 0 := by
      intro h0
      apply hMne
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg (fun j' _ => sq_nonneg (M i' j')))).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        sq_nonneg (M i j'))).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    rw [← frobNormSq_eq_trace_mul_self hM]
    exact lt_of_le_of_ne hnn hne.symm
  have hpp_eq : ⟪p, p⟫ = (P * P).trace := by
    rw [inner_sym_eq_trace, symToMat_matToSym]
  have hpp_pos : 0 < ⟪p, p⟫ := by rw [hpp_eq, hPP]; exact hM_tr_pos
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hpp_pos; exact lt_irrefl 0 hpp_pos
  have hpT_ge : c * ⟪p, p⟫ ≤ ⟪p, Top x a p⟫ := by
    rw [hpp_eq, inner_sym_eq_trace, symToMat_Top, symToMat_matToSym, hPP]
    exact le_trans hMc (le_trans (le_abs_self _) habs)
  have hpT_nn : 0 ≤ ⟪p, Top x a p⟫ := le_trans (mul_nonneg hc0 (le_of_lt hpp_pos)) hpT_ge
  have hc_le : c ≤ ⟪p, Top x a p⟫ / ⟪p, p⟫ := (le_div_iff₀ hpp_pos).mpr hpT_ge
  have hj := jensen_even_iterate_lower x a hp_ne hpT_nn k
  have hdom2k : ⟪p, (Top x a)^[2 * k] p⟫ ≤ ⟪p, p⟫ * expectedNormSq x a (2 * k) := by
    rw [inner_sym_eq_trace, symToMat_Top_iterate, symToMat_matToSym, hpp_eq,
      expectedNormSq_eq_trace_iterate hm x a (2 * k)]
    exact hdom (2 * k)
  have hmul : c ^ (2 * k) * ⟪p, p⟫ ≤ expectedNormSq x a (2 * k) * ⟪p, p⟫ := by
    calc
      c ^ (2 * k) * ⟪p, p⟫
          ≤ (⟪p, Top x a p⟫ / ⟪p, p⟫) ^ (2 * k) * ⟪p, p⟫ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc_le (2 * k)) (le_of_lt hpp_pos)
      _ ≤ ⟪p, (Top x a)^[2 * k] p⟫ := hj
      _ ≤ ⟪p, p⟫ * expectedNormSq x a (2 * k) := hdom2k
      _ = expectedNormSq x a (2 * k) * ⟪p, p⟫ := mul_comm _ _
  exact le_of_mul_le_mul_right hmul hpp_pos

end

end OMA.P_mo_369125

open Filter Topology OMA.S_mo_369125 OMA.P_mo_369125
open scoped BigOperators RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro d m hm x a ha
  constructor
  · -- Clause 1: existence of finite limit ↔ non-strict Defossez-Bach condition
    constructor
    · intro ⟨L, hL⟩ M hM
      rw [quad_le_iff_trace_Tmat_le hm x ha hM]
      by_contra hgt
      push Not at hgt
      have hMne : M ≠ 0 := by
        intro h0
        rw [h0, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero] at hgt
        exact lt_irrefl (0 : ℝ) hgt
      have hMM_pos : 0 < (M * M).trace := by
        have hnn : 0 ≤ frobNormSq M :=
          Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
        have hne : frobNormSq M ≠ 0 := by
          intro h0
          apply hMne
          ext i j
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
            Finset.sum_nonneg (fun j' _ => sq_nonneg (M i' j')))).mp h0 i (Finset.mem_univ i)
          have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
            sq_nonneg (M i j'))).mp hi j (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp hj
        rw [← frobNormSq_eq_trace_mul_self hM]
        exact lt_of_le_of_ne hnn hne.symm
      set c : ℝ := (M * Tmat x a M).trace / (M * M).trace
      have hc1 : 1 < c := (one_lt_div hMM_pos).mpr hgt
      have hMc : c * (M * M).trace ≤ (M * Tmat x a M).trace := by
        simp only [c, div_mul_cancel₀ _ (ne_of_gt hMM_pos), le_rfl]
      have heven_tendsto : Tendsto (fun k : ℕ => expectedNormSq x a (2 * k)) atTop (𝓝 L) :=
        hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
      have hpow_atTop : Tendsto (fun k : ℕ => (c ^ 2) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)
      have hbdd : ∃ K : ℕ, ∀ k ≥ K, expectedNormSq x a (2 * k) < L + 1 := by
        have hev := (tendsto_order.mp heven_tendsto).2 (L + 1) (by linarith)
        exact Filter.eventually_atTop.mp hev
      obtain ⟨K, hK⟩ := hbdd
      obtain ⟨K', hK'⟩ := Filter.eventually_atTop.mp (hpow_atTop.eventually_gt_atTop (L + 1))
      let k₀ := max K K'
      have h1 : expectedNormSq x a (2 * k₀) < L + 1 := hK k₀ (le_max_left _ _)
      have h2 : L + 1 < (c ^ 2) ^ k₀ := hK' k₀ (le_max_right _ _)
      have h3 : (c ^ 2) ^ k₀ ≤ expectedNormSq x a (2 * k₀) := by
        rw [← pow_mul]
        exact expectedNormSq_even_ge_of_witness hm x a hM hMne (by linarith) hMc k₀
      linarith
    · intro hcond
      have hbound : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
          (M * Tmat x a M).trace ≤ (M * M).trace := fun M hM =>
        (quad_le_iff_trace_Tmat_le hm x ha hM).mp (hcond M hM)
      let N := Module.finrank ℝ (SymSub d)
      let hT := Top_isSymmetric x a
      let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (SymSub d) = N)
      let ev := hT.eigenvalues (rfl : Module.finrank ℝ (SymSub d) = N)
      have hev_le : ∀ r : Fin N, |ev r| ≤ 1 := by
        intro r
        have hbr : ⟪b r, b r⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow]
        have htr_br : (symToMat (b r) * symToMat (b r)).trace = 1 := by
          rw [← inner_sym_eq_trace, hbr]
        have hev_eq : ev r = (symToMat (b r) * Tmat x a (symToMat (b r))).trace := by
          rw [← symToMat_Top, ← inner_sym_eq_trace, hT.apply_eigenvectorBasis _ r,
            real_inner_smul_right, hbr, mul_one]
          simp [ev]
        obtain ⟨P, hP_symm, hPP, habs, _⟩ :=
          exists_abs_dominating hm x a (symToMat_isSymm (b r))
        rw [hev_eq]
        calc
          |(symToMat (b r) * Tmat x a (symToMat (b r))).trace|
              ≤ (P * Tmat x a P).trace := habs
          _ ≤ (P * P).trace := hbound P hP_symm
          _ = 1 := by rw [hPP, htr_br]
      refine ⟨∑ r : Fin N, if ev r = 1 then ⟪b r, idSym d⟫ ^ 2 else 0, ?_⟩
      have hfun : expectedNormSq x a = fun n : ℕ => ∑ r : Fin N, ev r ^ n * ⟪b r, idSym d⟫ ^ 2 := by
        funext n
        rw [← inner_idSym_Top_iterate hm x a n]
        exact inner_Top_iterate_eq_sum x a (rfl : Module.finrank ℝ (SymSub d) = N) (idSym d) n
      rw [hfun]
      refine tendsto_finsetSum Finset.univ ?_
      intro r _
      by_cases h1 : ev r = 1
      · simp only [h1, one_pow, one_mul, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [h1, ↓reduceIte]
        by_cases hm1 : ev r = -1
        · have hneg : Tmat x a (symToMat (b r)) = -symToMat (b r) := by
            rw [← symToMat_Top, hT.apply_eigenvectorBasis _ r]
            have hsm : (RCLike.ofReal (hT.eigenvalues (rfl : Module.finrank ℝ (SymSub d) = N) r) : ℝ) = -1 := by
              simpa [ev] using hm1
            rw [hsm, neg_one_smul]
            ext i j; rfl
          have htr0 : (symToMat (b r)).trace = 0 :=
            trace_eq_zero_of_eigenvalue_neg_one hm x ha (symToMat_isSymm (b r)) hneg hbound
          have hinner0 : ⟪b r, idSym d⟫ = 0 := by
            rw [inner_sym_eq_trace, symToMat_idSym, Matrix.mul_one, htr0]
          simp only [hinner0, zero_pow (by decide : 2 ≠ 0), mul_zero]
          exact tendsto_const_nhds
        · have hlt1 : |ev r| < 1 := by
            have hle := hev_le r
            refine lt_of_le_of_ne hle ?_
            intro heq
            rcases eq_or_eq_neg_of_abs_eq heq with h | h
            · exact h1 h
            · exact hm1 h
          have hpow0 : Tendsto (fun n : ℕ => ev r ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt1
          simpa using hpow0.mul_const (⟪b r, idSym d⟫ ^ 2)
  · -- Clause 2: convergence to 0 ↔ strict Defossez-Bach condition
    constructor
    · intro h0 M hM hMne
      rw [quad_lt_iff_trace_Tmat_lt hm x ha hM]
      by_contra hge
      push Not at hge
      have hge1 : 1 * (M * M).trace ≤ (M * Tmat x a M).trace := by simpa using hge
      have heven_tendsto : Tendsto (fun k : ℕ => expectedNormSq x a (2 * k)) atTop (𝓝 0) :=
        h0.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp heven_tendsto).2 1 zero_lt_one)
      have hlt : expectedNormSq x a (2 * K) < 1 := hK K le_rfl
      have hge_one : (1 : ℝ) ^ (2 * K) ≤ expectedNormSq x a (2 * K) :=
        expectedNormSq_even_ge_of_witness hm x a hM hMne zero_le_one hge1 K
      rw [one_pow] at hge_one
      linarith
    · intro hstrict
      have hbound_strict : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → M ≠ 0 →
          (M * Tmat x a M).trace < (M * M).trace := fun M hM hMne =>
        (quad_lt_iff_trace_Tmat_lt hm x ha hM).mp (hstrict M hM hMne)
      let N := Module.finrank ℝ (SymSub d)
      let hT := Top_isSymmetric x a
      let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ (SymSub d) = N)
      let ev := hT.eigenvalues (rfl : Module.finrank ℝ (SymSub d) = N)
      have hfun : expectedNormSq x a = fun n : ℕ => ∑ r : Fin N, ev r ^ n * ⟪b r, idSym d⟫ ^ 2 := by
        funext n
        rw [← inner_idSym_Top_iterate hm x a n]
        exact inner_Top_iterate_eq_sum x a (rfl : Module.finrank ℝ (SymSub d) = N) (idSym d) n
      rw [hfun]
      have hzero : (0 : ℝ) = ∑ _r : Fin N, (0 : ℝ) := by simp
      rw [hzero]
      refine tendsto_finsetSum Finset.univ ?_
      intro r _
      have hbr : ⟪b r, b r⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow]
      have htr_br : (symToMat (b r) * symToMat (b r)).trace = 1 := by
        rw [← inner_sym_eq_trace, hbr]
      have hev_eq : ev r = (symToMat (b r) * Tmat x a (symToMat (b r))).trace := by
        rw [← symToMat_Top, ← inner_sym_eq_trace, hT.apply_eigenvectorBasis _ r,
          real_inner_smul_right, hbr, mul_one]
        simp [ev]
      obtain ⟨P, hP_symm, hPP, habs, _⟩ :=
        exists_abs_dominating hm x a (symToMat_isSymm (b r))
      have hPne : P ≠ 0 := by
        intro hP0
        rw [hP0, Matrix.zero_mul, Matrix.trace_zero] at hPP
        linarith
      have hlt1 : |ev r| < 1 := by
        rw [hev_eq]
        calc
          |(symToMat (b r) * Tmat x a (symToMat (b r))).trace|
              ≤ (P * Tmat x a P).trace := habs
          _ < (P * P).trace := hbound_strict P hP_symm hPne
          _ = 1 := by rw [hPP, htr_br]
      have hpow0 : Tendsto (fun n : ℕ => ev r ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt1
      simpa using hpow0.mul_const (⟪b r, idSym d⟫ ^ 2)
