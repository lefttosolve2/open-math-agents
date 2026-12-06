import OMAStatements.S_mo_126421
import Mathlib

open OMA.S_mo_126421
open Matrix

/-!
Disproof for n = 4: `B X Y = -1/2 tr(XY) + 1/4 P(X, Y)`, with `P` the polarized Pfaffian
`P(X, Y) = X01 Y23 + X23 Y01 - X02 Y13 - X13 Y02 + X03 Y12 + X12 Y03`, is a symmetric, positive
definite, Ad(SO(4))-invariant bilinear form on so(4) (because `Pf(g X gᵀ) = det g * Pf X`), but it
is not a multiple of the trace form: it agrees with it on `E01 - E10` and differs on
`(E01 - E10) + (E23 - E32)`.
-/

namespace OMA.Sol126421

/-- the polarized Pfaffian -/
noncomputable def pf (X Y : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  X 0 1 * Y 2 3 + X 2 3 * Y 0 1 - X 0 2 * Y 1 3 - X 1 3 * Y 0 2 + X 0 3 * Y 1 2 + X 1 2 * Y 0 3

lemma skew_eq (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : Xᵀ = -X) :
    X = !![0, X 0 1, X 0 2, X 0 3; -X 0 1, 0, X 1 2, X 1 3;
      -X 0 2, -X 1 2, 0, X 2 3; -X 0 3, -X 1 3, -X 2 3, 0] := by
  have h : ∀ i j, X j i = - X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa using this
  have h0 : ∀ i, X i i = 0 := fun i => by linarith [h i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

lemma det4 (g : Matrix (Fin 4) (Fin 4) ℝ) : g.det =
    g 0 0 * (g 1 1 * g 2 2 * g 3 3 - g 1 1 * g 2 3 * g 3 2 - g 1 2 * g 2 1 * g 3 3
      + g 1 2 * g 2 3 * g 3 1 + g 1 3 * g 2 1 * g 3 2 - g 1 3 * g 2 2 * g 3 1)
    - g 0 1 * (g 1 0 * g 2 2 * g 3 3 - g 1 0 * g 2 3 * g 3 2 - g 1 2 * g 2 0 * g 3 3
      + g 1 2 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 2 - g 1 3 * g 2 2 * g 3 0)
    + g 0 2 * (g 1 0 * g 2 1 * g 3 3 - g 1 0 * g 2 3 * g 3 1 - g 1 1 * g 2 0 * g 3 3
      + g 1 1 * g 2 3 * g 3 0 + g 1 3 * g 2 0 * g 3 1 - g 1 3 * g 2 1 * g 3 0)
    - g 0 3 * (g 1 0 * g 2 1 * g 3 2 - g 1 0 * g 2 2 * g 3 1 - g 1 1 * g 2 0 * g 3 2
      + g 1 1 * g 2 2 * g 3 0 + g 1 2 * g 2 0 * g 3 1 - g 1 2 * g 2 1 * g 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det_fin_three, Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.succ, Matrix.submatrix_apply]
  ring

lemma pf_conj (g : Matrix (Fin 4) (Fin 4) ℝ) (a b c d e f a' b' c' d' e' f' : ℝ) :
    pf (g * !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] * gᵀ)
      (g * !![0, a', b', c'; -a', 0, d', e'; -b', -d', 0, f'; -c', -e', -f', 0] * gᵀ)
    = g.det * pf !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
      !![0, a', b', c'; -a', 0, d', e'; -b', -d', 0, f'; -c', -e', -f', 0] := by
  rw [det4]
  simp [pf, Matrix.mul_apply, Fin.sum_univ_four]
  ring


/-- the 4×4 skew matrix with upper entries a b c d e f -/
noncomputable def sk (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

lemma sk_mem (a b c d e f : ℝ) : sk a b c d e f ∈ so 4 := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk]

lemma coe_eq_sk (X : so 4) : (X : Matrix (Fin 4) (Fin 4) ℝ) =
    sk ((X : Matrix (Fin 4) (Fin 4) ℝ) 0 1) ((X : Matrix (Fin 4) (Fin 4) ℝ) 0 2)
      ((X : Matrix (Fin 4) (Fin 4) ℝ) 0 3) ((X : Matrix (Fin 4) (Fin 4) ℝ) 1 2)
      ((X : Matrix (Fin 4) (Fin 4) ℝ) 1 3) ((X : Matrix (Fin 4) (Fin 4) ℝ) 2 3) :=
  skew_eq _ ((LieAlgebra.Orthogonal.mem_so _ _ _).1 X.2)

lemma trace_conj (g X Y : Matrix (Fin 4) (Fin 4) ℝ) (hg : gᵀ * g = 1) :
    trace (g * X * gᵀ * (g * Y * gᵀ)) = trace (X * Y) := by
  have : g * X * gᵀ * (g * Y * gᵀ) = g * (X * Y) * gᵀ := by
    calc g * X * gᵀ * (g * Y * gᵀ) = g * X * (gᵀ * g) * Y * gᵀ := by
          simp only [Matrix.mul_assoc]
      _ = g * (X * Y) * gᵀ := by rw [hg, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hg, Matrix.one_mul]

lemma cadd (X Y : so 4) : ((X + Y : so 4) : Matrix (Fin 4) (Fin 4) ℝ) = X + Y := rfl
lemma csmul (r : ℝ) (X : so 4) : ((r • X : so 4) : Matrix (Fin 4) (Fin 4) ℝ) = r • X := rfl

noncomputable def fB (X Y : so 4) : ℝ :=
  -(1 / 2) * trace ((X : Matrix (Fin 4) (Fin 4) ℝ) * (Y : Matrix (Fin 4) (Fin 4) ℝ))
    + 1 / 4 * pf X Y

noncomputable def B0 : LinearMap.BilinForm ℝ (so 4) :=
  LinearMap.mk₂ ℝ fB
    (by intro X X' Y; simp only [fB, cadd, Matrix.add_mul, Matrix.trace_add, pf,
          Matrix.add_apply]; ring)
    (by intro r X Y; simp only [fB, csmul, Matrix.smul_mul, Matrix.trace_smul, pf,
          Matrix.smul_apply, smul_eq_mul]; ring)
    (by intro X Y Y'; simp only [fB, cadd, Matrix.mul_add, Matrix.trace_add, pf,
          Matrix.add_apply]; ring)
    (by intro r X Y; simp only [fB, csmul, Matrix.mul_smul, Matrix.trace_smul, pf,
          Matrix.smul_apply, smul_eq_mul]; ring)

lemma B0_apply (X Y : so 4) : B0 X Y = fB X Y := rfl

lemma fB_sk (X Y : so 4) : fB X Y =
    let x := (X : Matrix (Fin 4) (Fin 4) ℝ); let y := (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (x 0 1 * y 0 1 + x 0 2 * y 0 2 + x 0 3 * y 0 3 + x 1 2 * y 1 2 + x 1 3 * y 1 3 + x 2 3 * y 2 3)
    + 1 / 4 * pf x y := by
  simp only [fB]
  rw [coe_eq_sk X, coe_eq_sk Y]
  simp [sk, pf, Matrix.trace, Fin.sum_univ_four]
  ring

lemma B0_isBi : IsBiInvariantMetric 4 B0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    simp only [B0_apply, fB_sk, pf]
    ring
  · intro X hX
    simp only [B0_apply, fB_sk, pf]
    set a := (X : Matrix (Fin 4) (Fin 4) ℝ) 0 1
    set b := (X : Matrix (Fin 4) (Fin 4) ℝ) 0 2
    set c := (X : Matrix (Fin 4) (Fin 4) ℝ) 0 3
    set d := (X : Matrix (Fin 4) (Fin 4) ℝ) 1 2
    set e := (X : Matrix (Fin 4) (Fin 4) ℝ) 1 3
    set f := (X : Matrix (Fin 4) (Fin 4) ℝ) 2 3
    have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 := by
      by_contra hle
      push Not at hle
      have ha : a = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      have hb : b = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      have hc : c = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      have hd : d = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      have he : e = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      have hf : f = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
      apply hX
      apply Subtype.ext
      rw [coe_eq_sk X]
      show sk a b c d e f = 0
      rw [ha, hb, hc, hd, he, hf]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sk]
    nlinarith [sq_nonneg (a + f), sq_nonneg (a - f), sq_nonneg (b + e), sq_nonneg (b - e),
               sq_nonneg (c + d), sq_nonneg (c - d)]
  · intro g hg X Y X' Y' hX' hY'
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hg
    have hg' : gᵀ * g = 1 := hg.1
    simp only [B0_apply, fB, hX', hY', trace_conj g _ _ hg']
    congr 1
    rw [coe_eq_sk X, coe_eq_sk Y, sk, sk, pf_conj, hg.2, one_mul]

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 B0 B0_isBi
  have h1 := hc ⟨sk 1 0 0 0 0 0, sk_mem _ _ _ _ _ _⟩ ⟨sk 1 0 0 0 0 0, sk_mem _ _ _ _ _ _⟩
  have h2 := hc ⟨sk 1 0 0 0 0 1, sk_mem _ _ _ _ _ _⟩ ⟨sk 1 0 0 0 0 1, sk_mem _ _ _ _ _ _⟩
  simp only [B0_apply, fB] at h1 h2
  simp [sk, pf, Matrix.trace, Fin.sum_univ_four] at h1 h2
  norm_num at h1 h2
  linarith

end OMA.Sol126421

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := OMA.Sol126421.disproof_aux
