import OMAStatements.S_mo_474252
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

section ProofHelpers

open Matrix OMA.S_mo_474252
open scoped Matrix.Norms.Elementwise

-- 1. Frobenius inner product and basic matrix algebra

private def frob {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Aᵀ * B).trace

private lemma frob_eq_sum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frob_symm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob A B = frob B A := by
  simp only [frob_eq_sum, mul_comm]

private lemma frob_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frob A A := by
  rw [frob_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma frob_self_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : frob A A = 0) : A = 0 := by
  rw [frob_eq_sum] at h
  ext i j
  have hi : ∑ k : Fin n, A i k * A i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _).1 h i (Finset.mem_univ i)
  have hij : A i j * A i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 hi j (Finset.mem_univ j)
  exact mul_self_eq_zero.1 hij

private lemma frob_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frob (A + B) C = frob A C + frob B C := by
  simp only [frob, Matrix.transpose_add, add_mul, Matrix.trace_add]

private lemma frob_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frob (A - B) C = frob A C - frob B C := by
  simp only [frob, Matrix.transpose_sub, sub_mul, Matrix.trace_sub]

private lemma frob_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frob A (B + C) = frob A B + frob A C := by
  rw [frob_symm, frob_add_left, frob_symm, frob_symm C A]

private lemma frob_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frob A (B - C) = frob A B - frob A C := by
  rw [frob_symm, frob_sub_left, frob_symm, frob_symm C A]

private lemma frob_smul_left {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob (c • A) B = c * frob A B := by
  simp only [frob, Matrix.transpose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private lemma frob_smul_right {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob A (c • B) = c * frob A B := by
  rw [frob_symm, frob_smul_left, frob_symm]

private lemma frob_neg_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob (-A) B = -frob A B := by
  simp only [frob, Matrix.transpose_neg, neg_mul, Matrix.trace_neg]

private lemma frob_neg_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob A (-B) = -frob A B := by
  rw [frob_symm, frob_neg_left, frob_symm]

private lemma frob_mul_orth_left {n : ℕ} {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : xᵀ * x = 1) (A B : Matrix (Fin n) (Fin n) ℝ) :
    frob (x * A) (x * B) = frob A B := by
  unfold frob
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᵀ x B, hx, one_mul]

private lemma frob_cauchy_schwarz {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (frob A B) ^ 2 ≤ frob A A * frob B B := by
  have h : ∀ t : ℝ, 0 ≤ frob (A + t • B) (A + t • B) := fun t => frob_self_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ frob B B * t ^ 2 + (2 * frob A B) * t + frob A A := fun t => by
    have := h t
    rw [frob_add_left, frob_add_right, frob_add_right, frob_smul_left, frob_smul_right,
      frob_smul_left, frob_smul_right, frob_symm B A] at this
    linarith
  by_cases hB : frob B B = 0
  · have hB0 : B = 0 := frob_self_eq_zero hB
    simp [hB0, frob]
  · have hBp : 0 < frob B B := lt_of_le_of_ne (frob_self_nonneg B) (Ne.symm hB)
    have := hq (-(frob A B) / frob B B)
    have hsimp : frob B B * (-(frob A B) / frob B B) ^ 2 +
        (2 * frob A B) * (-(frob A B) / frob B B) + frob A A =
        (frob A A * frob B B - (frob A B) ^ 2) / frob B B := by
      field_simp [hBp.ne']; ring
    rw [hsimp] at this
    have := (div_nonneg_iff.1 this).resolve_right (fun hc => by linarith [hc.2])
    linarith [this.1]

private lemma frob_triangle_sqrt {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (frob (A + B) (A + B)) ≤ Real.sqrt (frob A A) + Real.sqrt (frob B B) := by
  have hA := frob_self_nonneg A
  have hB := frob_self_nonneg B
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [frob_add_left, frob_add_right, frob_add_right, frob_symm B A]
  have hcs : frob A B ≤ Real.sqrt (frob A A) * Real.sqrt (frob B B) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (frob_cauchy_schwarz A B)
  have hsq : (Real.sqrt (frob A A) + Real.sqrt (frob B B)) ^ 2 =
      frob A A + 2 * (Real.sqrt (frob A A) * Real.sqrt (frob B B)) + frob B B := by
    ring_nf; rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

private lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dot_self_eq_zero {n : ℕ} {v : Fin n → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h i (Finset.mem_univ i))

private lemma dot_cauchy_schwarz {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hq : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ v) * t ^ 2 + 2 * (u ⬝ᵥ v) * t + (u ⬝ᵥ u) := fun t => by
    have := dot_self_nonneg (u + t • v)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm v u] at this
    linarith
  by_cases hv : v ⬝ᵥ v = 0
  · simp [dot_self_eq_zero hv]
  · have hvp : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm hv)
    have := hq (-(u ⬝ᵥ v) / (v ⬝ᵥ v))
    have hsimp : (v ⬝ᵥ v) * (-(u ⬝ᵥ v) / (v ⬝ᵥ v)) ^ 2 +
        2 * (u ⬝ᵥ v) * (-(u ⬝ᵥ v) / (v ⬝ᵥ v)) + (u ⬝ᵥ u) =
        ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) / (v ⬝ᵥ v) := by
      field_simp [hvp.ne']; ring
    rw [hsimp] at this
    have := (div_nonneg_iff.1 this).resolve_right (fun hc => by linarith [hc.2])
    linarith [this.1]

private lemma dot_skew_anticomm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : InSkew n X)
    (u v : Fin n → ℝ) : u ⬝ᵥ (X *ᵥ v) = -(v ⬝ᵥ (X *ᵥ u)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun hX j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h]; ring

private lemma dot_skew_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : InSkew n X)
    (v : Fin n → ℝ) : v ⬝ᵥ (X *ᵥ v) = 0 := by
  linarith [dot_skew_anticomm hX v v]

/-- Rank-2 skew-symmetric wedge matrix `v₁ v₂ᵀ - v₂ v₁ᵀ`. -/
private def wedge {n : ℕ} (v₁ v₂ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v₁ i * v₂ j - v₂ i * v₁ j

private lemma wedge_skew {n : ℕ} (v₁ v₂ : Fin n → ℝ) : InSkew n (wedge v₁ v₂) := by
  ext i j; simp [wedge]; ring

private lemma frob_wedge_skew {n : ℕ} (v₁ v₂ : Fin n → ℝ) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : InSkew n Z) : frob (wedge v₁ v₂) Z = 2 * (v₁ ⬝ᵥ (Z *ᵥ v₂)) := by
  rw [frob_eq_sum]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, wedge v₁ v₂ i j * Z i j =
      (∑ i : Fin n, ∑ j : Fin n, v₁ i * Z i j * v₂ j) -
        (∑ i : Fin n, ∑ j : Fin n, v₂ i * Z i j * v₁ j) := by
    simp only [wedge, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring)
  have hdot : ∀ a b : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, a i * Z i j * b j = a ⬝ᵥ (Z *ᵥ b) := fun a b => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hdot, hdot, dot_skew_anticomm hZ v₂ v₁]
  ring

private lemma frob_wedge_self {n : ℕ} (v₁ v₂ : Fin n → ℝ) :
    frob (wedge v₁ v₂) (wedge v₁ v₂) =
      2 * ((v₁ ⬝ᵥ v₁) * (v₂ ⬝ᵥ v₂) - (v₁ ⬝ᵥ v₂) ^ 2) := by
  rw [frob_wedge_skew v₁ v₂ (wedge_skew v₁ v₂)]
  have h : wedge v₁ v₂ *ᵥ v₂ = (v₂ ⬝ᵥ v₂) • v₁ - (v₁ ⬝ᵥ v₂) • v₂ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, wedge, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by ring)
  rw [h, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma frob_wedge_le {n : ℕ} (v₁ v₂ : Fin n → ℝ) :
    frob (wedge v₁ v₂) (wedge v₁ v₂) ≤ 2 * ((v₁ ⬝ᵥ v₁) * (v₂ ⬝ᵥ v₂)) := by
  rw [frob_wedge_self]
  nlinarith [sq_nonneg (v₁ ⬝ᵥ v₂)]

private lemma prodInner_symm {n : ℕ} (α r : ℝ) (u v : Ambient n) :
    prodInner n α r u v = prodInner n α r v u := by
  unfold prodInner
  change α * frob u.1 v.1 + _ = α * frob v.1 u.1 + _
  rw [frob_symm, dotProduct_comm]

private lemma prodInner_add_left {n : ℕ} (α r : ℝ) (u₁ u₂ v : Ambient n) :
    prodInner n α r (u₁ + u₂) v = prodInner n α r u₁ v + prodInner n α r u₂ v := by
  show α * frob (u₁.1 + u₂.1) v.1 + r ^ 2 * ((u₁.2 + u₂.2) ⬝ᵥ v.2) =
    (α * frob u₁.1 v.1 + r ^ 2 * (u₁.2 ⬝ᵥ v.2)) + (α * frob u₂.1 v.1 + r ^ 2 * (u₂.2 ⬝ᵥ v.2))
  rw [frob_add_left, add_dotProduct]; ring

private lemma prodInner_sub_left {n : ℕ} (α r : ℝ) (u₁ u₂ v : Ambient n) :
    prodInner n α r (u₁ - u₂) v = prodInner n α r u₁ v - prodInner n α r u₂ v := by
  show α * frob (u₁.1 - u₂.1) v.1 + r ^ 2 * ((u₁.2 - u₂.2) ⬝ᵥ v.2) =
    (α * frob u₁.1 v.1 + r ^ 2 * (u₁.2 ⬝ᵥ v.2)) - (α * frob u₂.1 v.1 + r ^ 2 * (u₂.2 ⬝ᵥ v.2))
  rw [frob_sub_left, sub_dotProduct]; ring

private lemma prodInner_smul_left {n : ℕ} (α r c : ℝ) (u v : Ambient n) :
    prodInner n α r (c • u) v = c * prodInner n α r u v := by
  show α * frob (c • u.1) v.1 + r ^ 2 * ((c • u.2) ⬝ᵥ v.2) =
    c * (α * frob u.1 v.1 + r ^ 2 * (u.2 ⬝ᵥ v.2))
  rw [frob_smul_left, smul_dotProduct, smul_eq_mul]; ring

private lemma prodInner_self_nonneg {n : ℕ} {α r : ℝ} (hα : 0 < α) (u : Ambient n) :
    0 ≤ prodInner n α r u u := by
  unfold prodInner
  change 0 ≤ α * frob u.1 u.1 + r ^ 2 * (u.2 ⬝ᵥ u.2)
  exact add_nonneg (mul_nonneg hα.le (frob_self_nonneg _))
    (mul_nonneg (sq_nonneg _) (dot_self_nonneg _))

private lemma prodInner_self_eq_zero {n : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {u : Ambient n} (h : prodInner n α r u u = 0) : u = 0 := by
  unfold prodInner at h
  change α * frob u.1 u.1 + r ^ 2 * (u.2 ⬝ᵥ u.2) = 0 at h
  have h1 : α * frob u.1 u.1 = 0 := by
    nlinarith [frob_self_nonneg u.1, dot_self_nonneg u.2, sq_nonneg r]
  have h2 : r ^ 2 * (u.2 ⬝ᵥ u.2) = 0 := by linarith
  have hf : frob u.1 u.1 = 0 := (mul_eq_zero.1 h1).resolve_left hα.ne'
  have hd : u.2 ⬝ᵥ u.2 = 0 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hr.ne')
  exact Prod.ext (frob_self_eq_zero hf) (dot_self_eq_zero hd)

-- 2. Properties of embedSO, embedAlg, and killingVec

private lemma embedAlg_transpose {n m : ℕ} (hm : m ≤ n) (Z : Matrix (Fin m) (Fin m) ℝ) :
    (embedAlg n m hm Z)ᵀ = embedAlg n m hm Zᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, embedAlg]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_skew {n m : ℕ} (hm : m ≤ n) {Z : Matrix (Fin m) (Fin m) ℝ}
    (hZ : InSkew m Z) : InSkew n (embedAlg n m hm Z) := by
  unfold InSkew
  rw [embedAlg_transpose, hZ]
  ext i j
  simp only [embedAlg, Matrix.neg_apply]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_add {n m : ℕ} (hm : m ≤ n) (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℝ) :
    embedAlg n m hm (Z₁ + Z₂) = embedAlg n m hm Z₁ + embedAlg n m hm Z₂ := by
  ext i j
  simp only [embedAlg, Matrix.add_apply]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_sub {n m : ℕ} (hm : m ≤ n) (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℝ) :
    embedAlg n m hm (Z₁ - Z₂) = embedAlg n m hm Z₁ - embedAlg n m hm Z₂ := by
  ext i j
  simp only [embedAlg, Matrix.sub_apply]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_smul {n m : ℕ} (hm : m ≤ n) (c : ℝ) (Z : Matrix (Fin m) (Fin m) ℝ) :
    embedAlg n m hm (c • Z) = c • embedAlg n m hm Z := by
  ext i j
  simp only [embedAlg, Matrix.smul_apply, smul_eq_mul]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_zero {n m : ℕ} (hm : m ≤ n) :
    embedAlg n m hm 0 = 0 := by
  ext i j
  simp only [embedAlg, Matrix.zero_apply]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1 <;> simp [hi, hj]

private lemma embedAlg_eq_self_of_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    embedAlg n n le_rfl Z = Z := by
  ext i j
  simp [embedAlg]

private lemma frob_embedAlg_self_eq {n m : ℕ} (hm : m ≤ n)
    (Z : Matrix (Fin m) (Fin m) ℝ) :
    frob (embedAlg n m hm Z) (embedAlg n m hm Z) = frob Z Z := by
  rw [frob_eq_sum, frob_eq_sum]
  let f : Fin n → ℝ := fun i =>
    ∑ j : Fin n, embedAlg n m hm Z i j * embedAlg n m hm Z i j
  have hf_zero : ∀ i : Fin n, ¬ (n - m ≤ i.1) → f i = 0 := fun i hi => by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [embedAlg, hi]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => n - m ≤ i.1)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ n - m ≤ i.1), f i = 0 :=
    Finset.sum_eq_zero fun i hi => hf_zero i (Finset.mem_filter.1 hi).2
  rw [h0, add_zero]
  refine (Finset.sum_bij (fun (a : Fin m) _ => (⟨n - m + a.1, by omega⟩ : Fin n))
    (fun a _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun a b _ _ h => Fin.ext (by simp at h; omega))
    (fun i hi => ⟨⟨i.1 - (n - m), by have := (Finset.mem_filter.1 hi).2; omega⟩,
      Finset.mem_univ _, by ext; have := (Finset.mem_filter.1 hi).2; simp; omega⟩)
    fun a _ => ?_).symm
  show ∑ b : Fin m, Z a b * Z a b = f ⟨n - m + a.1, by omega⟩
  unfold f
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => n - m ≤ j.1)]
  have h0j : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ n - m ≤ j.1),
      embedAlg n m hm Z ⟨n - m + a.1, by omega⟩ j *
        embedAlg n m hm Z ⟨n - m + a.1, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [embedAlg, (Finset.mem_filter.1 hj).2]
  rw [h0j, add_zero]
  refine Finset.sum_bij (fun (b : Fin m) _ => (⟨n - m + b.1, by omega⟩ : Fin n))
    (fun b _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right (n - m) b.1⟩)
    (fun b c _ _ h => Fin.ext (by simp at h; omega))
    (fun j hj => ⟨⟨j.1 - (n - m), by have hj' : n - m ≤ j.1 := (Finset.mem_filter.1 hj).2; omega⟩,
      Finset.mem_univ _, by
        ext
        have hj' : n - m ≤ j.1 := (Finset.mem_filter.1 hj).2
        show n - m + (j.1 - (n - m)) = j.1
        omega⟩)
    fun b _ => ?_
  have ha : n - m ≤ (n - m + a.1) := by omega
  have hb : n - m ≤ (n - m + b.1) := by omega
  simp [embedAlg, ha, hb]

private lemma embedSO_eq_one_add_embedAlg {n m : ℕ} (hm : m ≤ n)
    (g : Matrix (Fin m) (Fin m) ℝ) :
    embedSO n m hm g = 1 + embedAlg n m hm (g - 1) := by
  ext i j
  simp only [embedSO, embedAlg, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply]
  by_cases hi : n - m ≤ i.1 <;> by_cases hj : n - m ≤ j.1
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1 - (n - m), by omega⟩ : Fin m) ≠ ⟨j.1 - (n - m), by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simp at this; omega
      simp [hij, hne]
  · simp only [hi, hj, ↓reduceDIte, add_zero]
    have : i ≠ j := by intro h; subst h; exact hj hi
    simp [this]
  · simp only [hi, ↓reduceDIte, add_zero]
  · simp only [hi, ↓reduceDIte, add_zero]

private lemma killingVec_add {n m : ℕ} (hm : m ≤ n) (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℝ)
    (p : Ambient n) :
    killingVec n m hm (Z₁ + Z₂) p = killingVec n m hm Z₁ p + killingVec n m hm Z₂ p := by
  apply Prod.ext
  · show -(p.1 * embedAlg n m hm (Z₁ + Z₂)) =
        -(p.1 * embedAlg n m hm Z₁) + -(p.1 * embedAlg n m hm Z₂)
    rw [embedAlg_add, mul_add]; abel
  · show embedAlg n m hm (Z₁ + Z₂) *ᵥ p.2 = embedAlg n m hm Z₁ *ᵥ p.2 + embedAlg n m hm Z₂ *ᵥ p.2
    rw [embedAlg_add, add_mulVec]

private lemma killingVec_sub {n m : ℕ} (hm : m ≤ n) (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℝ)
    (p : Ambient n) :
    killingVec n m hm (Z₁ - Z₂) p = killingVec n m hm Z₁ p - killingVec n m hm Z₂ p := by
  apply Prod.ext
  · show -(p.1 * embedAlg n m hm (Z₁ - Z₂)) =
        -(p.1 * embedAlg n m hm Z₁) - -(p.1 * embedAlg n m hm Z₂)
    rw [embedAlg_sub, mul_sub]; abel
  · show embedAlg n m hm (Z₁ - Z₂) *ᵥ p.2 = embedAlg n m hm Z₁ *ᵥ p.2 - embedAlg n m hm Z₂ *ᵥ p.2
    rw [embedAlg_sub, sub_mulVec]

private lemma killingVec_smul {n m : ℕ} (hm : m ≤ n) (c : ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (p : Ambient n) :
    killingVec n m hm (c • Z) p = c • killingVec n m hm Z p := by
  apply Prod.ext <;> simp [killingVec, embedAlg_smul, smul_mulVec]

private lemma killingVec_zero {n m : ℕ} (hm : m ≤ n) (p : Ambient n) :
    killingVec n m hm 0 p = 0 := by
  apply Prod.ext <;> simp [killingVec, embedAlg_zero]

private lemma killingVec_tangent {n m : ℕ} (hm : m ≤ n) {p : Ambient n} (hp : InM n p)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : InSkew m Z) :
    IsTangent n p (killingVec n m hm Z p) := by
  refine ⟨?_, ?_⟩
  · show InSkew n (p.1ᵀ * -(p.1 * embedAlg n m hm Z))
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hp.1.1, one_mul]
    have hs := embedAlg_skew hm hZ
    unfold InSkew at hs ⊢
    rw [Matrix.transpose_neg, hs]
  · exact dot_skew_self (embedAlg_skew hm hZ) p.2 |> fun h => by
      rwa [dotProduct_comm] at h

private lemma hasDerivAt_matrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ℝ → Matrix ι κ ℝ} {f' : Matrix ι κ ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t :=
  ⟨fun h i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j,
   fun h => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j⟩

private lemma contDiff_matrix_iff {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Matrix ι κ ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) f ↔ ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => f z i j) :=
  ⟨fun h i j => contDiff_pi.1 (contDiff_pi.1 h i) j,
   fun h => contDiff_pi.2 fun i => contDiff_pi.2 fun j => h i j⟩

private lemma hasDerivAt_groupAction {n m : ℕ} (hm : m ≤ n)
    {g : ℝ → Matrix (Fin m) (Fin m) ℝ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (_hg0 : g 0 = 1) (hgd : HasDerivAt g Z 0) (hZ : InSkew m Z) (p : Ambient n) :
    HasDerivAt (fun t => groupAction n m hm (g t) p) (killingVec n m hm Z p) 0 := by
  have hemb_lin : HasDerivAt (fun t => embedAlg n m hm (g t - 1)) (embedAlg n m hm Z) 0 := by
    rw [hasDerivAt_matrix_iff]; intro i j
    unfold embedAlg
    by_cases hi : n - m ≤ i.1
    · by_cases hj : n - m ≤ j.1
      · simp only [hi, hj, ↓reduceDIte]
        let ia : Fin m := ⟨i.1 - (n - m), by omega⟩
        let jb : Fin m := ⟨j.1 - (n - m), by omega⟩
        have hcomp := (hasDerivAt_matrix_iff.1 hgd ia jb).sub_const
          ((1 : Matrix (Fin m) (Fin m) ℝ) ia jb)
        exact hcomp
      · simp only [hi, hj, ↓reduceDIte]; exact hasDerivAt_const 0 0
    · simp only [hi, ↓reduceDIte]; exact hasDerivAt_const 0 0
  have hemb : HasDerivAt (fun t => embedSO n m hm (g t)) (embedAlg n m hm Z) 0 := by
    have heq : (fun t => embedSO n m hm (g t)) =
        fun t => 1 + embedAlg n m hm (g t - 1) :=
      funext fun t => embedSO_eq_one_add_embedAlg hm (g t)
    rw [heq]
    exact hemb_lin.const_add (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1 : HasDerivAt (fun t => p.1 * (embedSO n m hm (g t))ᵀ) (-(p.1 * embedAlg n m hm Z)) 0 := by
    have htr : HasDerivAt (fun t => (embedSO n m hm (g t))ᵀ) (embedAlg n m hm Z)ᵀ 0 := by
      rw [hasDerivAt_matrix_iff]; intro i j
      exact hasDerivAt_matrix_iff.1 hemb j i
    rw [hasDerivAt_matrix_iff]; intro i j
    have hmul : HasDerivAt (fun t => ∑ k : Fin n, p.1 i k * (embedSO n m hm (g t))ᵀ k j)
        (∑ k : Fin n, p.1 i k * (embedAlg n m hm Z)ᵀ k j) 0 :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_matrix_iff.1 htr k j).const_mul (p.1 i k)
    have hneg : ∑ k : Fin n, p.1 i k * (embedAlg n m hm Z)ᵀ k j =
        (-(p.1 * embedAlg n m hm Z)) i j := by
      change (p.1 * (embedAlg n m hm Z)ᵀ) i j = _
      rw [embedAlg_skew hm hZ, Matrix.mul_neg]
    exact hmul.congr_deriv hneg
  have h2 : HasDerivAt (fun t => (embedSO n m hm (g t)) *ᵥ p.2) ((embedAlg n m hm Z) *ᵥ p.2) 0 := by
    rw [hasDerivAt_pi]; intro i
    have hsum : HasDerivAt (fun t => ∑ k : Fin n, embedSO n m hm (g t) i k * p.2 k)
        (∑ k : Fin n, embedAlg n m hm Z i k * p.2 k) 0 :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_matrix_iff.1 hemb i k).mul_const (p.2 k)
    simpa [Matrix.mulVec, dotProduct] using hsum
  exact h1.prodMk h2

-- 3. Smooth curves on SO(n) (Cayley transform) and S^{n-1} (great circle)

private lemma det_one_sub_skew_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : InSkew n X) (c : ℝ) : (1 - c • X).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hdot : v ⬝ᵥ ((1 - c • X) *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    dot_skew_self hX v, smul_zero, sub_zero] at hdot
  exact hv_ne (dot_self_eq_zero hdot)

private noncomputable def cayleyCurve {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - (t / 2) • X)⁻¹ * (1 + (t / 2) • X)

private lemma cayleyCurve_mem_SO {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : InSkew n X)
    (t : ℝ) : InSO n (cayleyCurve X t) := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1 - (t / 2) • X
  let B : Matrix (Fin n) (Fin n) ℝ := 1 + (t / 2) • X
  have hAdet : IsUnit A.det := isUnit_iff_ne_zero.2 (det_one_sub_skew_ne_zero hX (t / 2))
  have hAT : Aᵀ = B := by
    have hXt : Xᵀ = -X := hX
    simp only [A, B, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hXt,
      smul_neg, sub_neg_eq_add]
  have hBT : Bᵀ = A := by rw [← hAT, Matrix.transpose_transpose]
  have hBdet : IsUnit B.det := by rwa [← hAT, Matrix.det_transpose]
  have hcomm : A * B = B * A := by
    simp only [A, B, mul_add, add_mul, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hinv_comm : B * A⁻¹ = A⁻¹ * B := by
    calc B * A⁻¹ = A⁻¹ * (A * B) * A⁻¹ := by
          rw [← Matrix.mul_assoc A⁻¹ A B, Matrix.nonsing_inv_mul A hAdet, one_mul]
      _ = A⁻¹ * (B * A) * A⁻¹ := by rw [hcomm]
      _ = A⁻¹ * B * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * B := by rw [Matrix.mul_nonsing_inv A hAdet, mul_one]
  refine ⟨?_, ?_⟩
  · change (A⁻¹ * B)ᵀ * (A⁻¹ * B) = 1
    calc (A⁻¹ * B)ᵀ * (A⁻¹ * B)
        = Bᵀ * (A⁻¹)ᵀ * (A⁻¹ * B) := by rw [Matrix.transpose_mul]
      _ = A * B⁻¹ * (A⁻¹ * B) := by rw [Matrix.transpose_nonsing_inv, hAT, hBT]
      _ = A * (B⁻¹ * (A⁻¹ * B)) := by simp only [Matrix.mul_assoc]
      _ = A * (B⁻¹ * (B * A⁻¹)) := by rw [hinv_comm]
      _ = A * ((B⁻¹ * B) * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hBdet, one_mul]
      _ = 1 := Matrix.mul_nonsing_inv A hAdet
  · change (A⁻¹ * B).det = 1
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, ← hAT, Matrix.det_transpose]
    exact Ring.inverse_mul_cancel _ hAdet

private lemma contDiff_finset_prod {ι : Type*} [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ∏ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a t ha ih =>
    have heq : (fun z => ∏ i ∈ insert a t, f i z) = fun z => f a z * ∏ i ∈ t, f i z :=
      funext fun z => Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix κ κ ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (f z).det) := by
  have heq : (fun z => (f z).det) =
      fun z => ∑ σ : Equiv.Perm κ,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : κ, f z (σ i) i := by
    ext z; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by
      rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).contDiff.comp
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : κ => κ → ℝ) (σ i)).contDiff.comp hf))

private lemma contDiff_matrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix κ κ ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hdet : ∀ z, (f z).det ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (f z)⁻¹) := by
  have heq : (fun z => (f z)⁻¹) = fun z => ((f z).det)⁻¹ • (f z).adjugate := by
    ext z i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  refine (contDiff_det_matrix hf |>.inv hdet).smul ?_
  rw [contDiff_matrix_iff]; intro i j
  have hadj : (fun z => (f z).adjugate i j) =
      fun z => ((f z).updateRow j (Pi.single i 1)).det := by
    ext z; exact Matrix.adjugate_apply (f z) i j
  rw [hadj]
  refine contDiff_det_matrix ?_
  rw [contDiff_matrix_iff]; intro a b
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using contDiff_const
  · have hupd : (fun z => (f z).updateRow j (Pi.single i 1) a b) = fun z => f z a b :=
      funext fun z => by simp [Matrix.updateRow_ne ha]
    rw [hupd]
    exact contDiff_matrix_iff.1 hf a b

private lemma contDiff_matrix_mul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → Matrix (Fin n) (Fin n) ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => f z * g z) := by
  rw [contDiff_matrix_iff]; intro i j
  have : (fun z => (f z * g z) i j) = fun z => ∑ k : Fin n, f z i k * g z k j := by
    ext z; exact Matrix.mul_apply
  rw [this]
  refine ContDiff.sum fun k _ => ?_
  have hfij : ContDiff ℝ (⊤ : ℕ∞) (fun z => f z i k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => Fin n → ℝ) i).contDiff.comp hf)
  have hgij : ContDiff ℝ (⊤ : ℕ∞) (fun z => g z k j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => Fin n → ℝ) k).contDiff.comp hg)
  exact hfij.mul hgij

private lemma hasDerivAt_cayleyCurve {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : InSkew n X) :
    HasDerivAt (cayleyCurve X) X 0 := by
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - (t / 2) • X) :=
    contDiff_const.sub ((contDiff_id.div_const 2).smul contDiff_const)
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 + (t / 2) • X) :=
    contDiff_const.add ((contDiff_id.div_const 2).smul contDiff_const)
  have hC_cd : ContDiff ℝ (⊤ : ℕ∞) (cayleyCurve X) :=
    contDiff_matrix_mul (contDiff_matrix_inv hA_cd fun t => det_one_sub_skew_ne_zero hX (t / 2))
      hB_cd
  have hC_diff : DifferentiableAt ℝ (cayleyCurve X) 0 := hC_cd.differentiable (by simp) 0
  let C' := deriv (cayleyCurve X) 0
  have hC_d : HasDerivAt (cayleyCurve X) C' 0 := hC_diff.hasDerivAt
  have hC0 : cayleyCurve X 0 = 1 := by simp [cayleyCurve]
  have hid : ∀ t : ℝ, (1 - (t / 2) • X) * cayleyCurve X t = 1 + (t / 2) • X := fun t => by
    unfold cayleyCurve
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_one_sub_skew_ne_zero hX (t / 2))),
      one_mul]
  have hEq : C' = X := by
    ext i j
    let D : Matrix (Fin n) (Fin n) ℝ := -((1 / 2 : ℝ) • X) * 1 + 1 * C'
    have hL : HasDerivAt (fun t : ℝ => ((1 - (t / 2) • X) * cayleyCurve X t) i j)
        (D i j) 0 := by
      have hsum : HasDerivAt
          (fun t : ℝ => ∑ k : Fin n, (1 - (t / 2) • X) i k * cayleyCurve X t k j)
          (∑ k : Fin n, ((-((1 / 2 : ℝ) • X)) i k * (1 : Matrix (Fin n) (Fin n) ℝ) k j +
            (1 : Matrix (Fin n) (Fin n) ℝ) i k * C' k j)) 0 := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have ha : HasDerivAt (fun t : ℝ => (1 - (t / 2) • X) i k)
            ((-((1 / 2 : ℝ) • X)) i k) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (X i k)
          have hsub := this.const_sub ((1 : Matrix (Fin n) (Fin n) ℝ) i k)
          simpa [smul_eq_mul] using hsub
        have hc : HasDerivAt (fun t : ℝ => cayleyCurve X t k j) (C' k j) 0 :=
          hasDerivAt_matrix_iff.1 hC_d k j
        exact (ha.mul hc).congr_deriv (by simp [hC0])
      exact hsum.congr_deriv (by
        simp only [D, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])
    have hR : HasDerivAt (fun t : ℝ => (1 + (t / 2) • X) i j) (((1 / 2 : ℝ) • X) i j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (X i j)
      simpa [smul_eq_mul] using this.const_add ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    have hsame : (fun t : ℝ => ((1 - (t / 2) • X) * cayleyCurve X t) i j) =
        fun t : ℝ => (1 + (t / 2) • X) i j := funext fun t => by rw [hid t]
    rw [hsame] at hL
    have hu := hL.unique hR
    simp only [D, mul_one, one_mul, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hu
    linarith
  rwa [hEq] at hC_d

private noncomputable def sphereCurve {n : ℕ} (y v : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  if v ⬝ᵥ v = 0 then y
  else Real.cos (t * Real.sqrt (v ⬝ᵥ v)) • y +
    (Real.sin (t * Real.sqrt (v ⬝ᵥ v)) / Real.sqrt (v ⬝ᵥ v)) • v

private lemma sphereCurve_mem {n : ℕ} {y v : Fin n → ℝ}
    (hy : InSphere n y) (hv : v ⬝ᵥ y = 0) (t : ℝ) : InSphere n (sphereCurve y v t) := by
  have hy1 : y ⬝ᵥ y = 1 := hy
  unfold sphereCurve InSphere
  by_cases h0 : v ⬝ᵥ v = 0
  · simp [h0, hy1]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm h0)
    have hsne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hvy : y ⬝ᵥ v = 0 := by rwa [dotProduct_comm]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hy1, hv, hvy, mul_zero, add_zero, zero_add, mul_one]
    have hsq : (Real.sin (t * Real.sqrt (v ⬝ᵥ v)) / Real.sqrt (v ⬝ᵥ v)) *
        ((Real.sin (t * Real.sqrt (v ⬝ᵥ v)) / Real.sqrt (v ⬝ᵥ v)) * (v ⬝ᵥ v)) =
        (Real.sin (t * Real.sqrt (v ⬝ᵥ v))) ^ 2 := by
      have : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hpos.le
      field_simp [hsne]; rw [this]; ring
    rw [hsq, ← sq, Real.cos_sq_add_sin_sq]

private lemma sphereCurve_zero {n : ℕ} (y v : Fin n → ℝ) : sphereCurve y v 0 = y := by
  unfold sphereCurve
  by_cases h0 : v ⬝ᵥ v = 0 <;> simp [h0]

private lemma hasDerivAt_sphereCurve {n : ℕ} (y v : Fin n → ℝ) :
    HasDerivAt (sphereCurve y v) v 0 := by
  unfold sphereCurve
  by_cases h0 : v ⬝ᵥ v = 0
  · simp only [h0, ↓reduceIte]
    rw [dot_self_eq_zero h0]; exact hasDerivAt_const 0 y
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dot_self_nonneg v) (Ne.symm h0)
    set s := Real.sqrt (v ⬝ᵥ v)
    have hsne : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have harg : HasDerivAt (fun t : ℝ => t * s) s 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * s)) 0 0 := by
      have h := (Real.hasDerivAt_cos (0 * s)).comp (0 : ℝ) harg
      rw [zero_mul, Real.sin_zero, neg_zero, zero_mul] at h
      exact h
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * s) / s) 1 0 := by
      have h := ((Real.hasDerivAt_sin (0 * s)).comp (0 : ℝ) harg).div_const s
      rw [zero_mul, Real.cos_zero, one_mul, div_self hsne] at h
      exact h
    have htot := (hcos.smul_const y).add (hsin.smul_const v)
    rw [zero_smul, one_smul, zero_add] at htot
    exact htot

-- 4. Master O'Neill inner product identity:
--    g([Uf, Wf](p), Z*(p)) = -α * tr([X₁, X₂]ᵀ Z) + 2 * r² * (v₁ ⬝ᵥ (Z *ᵥ v₂))

private lemma hasDerivAt_prodInner {n : ℕ} (α r : ℝ)
    {f g : ℝ → Ambient n} {f' g' : Ambient n}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun t => prodInner n α r (f t) (g t))
      (prodInner n α r f' (g 0) + prodInner n α r (f 0) g') 0 := by
  have h1 : HasDerivAt (fun t => frob (f t).1 (g t).1)
      (frob f'.1 (g 0).1 + frob (f 0).1 g'.1) 0 := by
    simp_rw [frob_eq_sum]
    have hsum : HasDerivAt
        (fun t => ∑ i : Fin n, ∑ j : Fin n, (f t).1 i j * (g t).1 i j)
        (∑ i : Fin n, ∑ j : Fin n, (f'.1 i j * (g 0).1 i j + (f 0).1 i j * g'.1 i j)) 0 :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf.fst i) j).mul
          (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg.fst i) j)
    simpa [Finset.sum_add_distrib] using hsum
  have h2 : HasDerivAt (fun t => (f t).2 ⬝ᵥ (g t).2)
      (f'.2 ⬝ᵥ (g 0).2 + (f 0).2 ⬝ᵥ g'.2) 0 := by
    have hsum : HasDerivAt
        (fun t => ∑ i : Fin n, (f t).2 i * (g t).2 i)
        (∑ i : Fin n, (f'.2 i * (g 0).2 i + (f 0).2 i * g'.2 i)) 0 :=
      HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_pi.1 hf.snd i).mul (hasDerivAt_pi.1 hg.snd i)
    simpa [dotProduct, Finset.sum_add_distrib] using hsum
  have htot := (h1.const_mul α).add (h2.const_mul (r ^ 2))
  have heq : α * (frob f'.1 (g 0).1 + frob (f 0).1 g'.1) +
      r ^ 2 * (f'.2 ⬝ᵥ (g 0).2 + (f 0).2 ⬝ᵥ g'.2) =
      prodInner n α r f' (g 0) + prodInner n α r (f 0) g' := by
    unfold prodInner frob; ring
  rw [heq] at htot
  exact htot

private lemma oneill_diff_along {n m : ℕ} (hm : m ≤ n) (α r : ℝ)
    {p U : Ambient n} (hp : InM n p) (hU : IsTangent n p U)
    {W : Ambient n → Ambient n} (hWh : IsHorizField n m hm α r W)
    (hWd : DifferentiableAt ℝ W p) {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : InSkew m Z) :
    prodInner n α r (fderiv ℝ W p U) (killingVec n m hm Z p) +
      prodInner n α r (W p) (killingVec n m hm Z U) = 0 := by
  let X := p.1ᵀ * U.1
  have hX : InSkew n X := hU.1
  let γ : ℝ → Ambient n := fun t => (p.1 * cayleyCurve X t, sphereCurve p.2 U.2 t)
  have hγ_mem : ∀ t, InM n (γ t) := fun t => by
    refine ⟨⟨?_, ?_⟩, sphereCurve_mem hp.2 hU.2 t⟩
    · have hC := (cayleyCurve_mem_SO hX t).1
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc p.1ᵀ p.1, hp.1.1, one_mul, hC]
    · rw [Matrix.det_mul, hp.1.2, (cayleyCurve_mem_SO hX t).2, mul_one]
  have hγ0 : γ 0 = p := by
    apply Prod.ext <;> simp [γ, cayleyCurve, sphereCurve_zero]
  have hγd : HasDerivAt γ U 0 := by
    have h1 : HasDerivAt (fun t => p.1 * cayleyCurve X t) U.1 0 := by
      have hc := hasDerivAt_cayleyCurve hX
      rw [hasDerivAt_matrix_iff]; intro i j
      have hsum : HasDerivAt (fun t => ∑ k : Fin n, p.1 i k * cayleyCurve X t k j)
          (∑ k : Fin n, p.1 i k * X k j) 0 :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_matrix_iff.1 hc k j).const_mul (p.1 i k)
      have hxx : ∑ k : Fin n, p.1 i k * X k j = U.1 i j := by
        have hmul : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
        have hpX : p.1 * X = U.1 := by dsimp only [X]; rw [← Matrix.mul_assoc, hmul, one_mul]
        rw [← hpX]; rfl
      exact hsum.congr_deriv hxx
    exact h1.prodMk (hasDerivAt_sphereCurve p.2 U.2)
  have hWγ : HasDerivAt (fun t => W (γ t)) (fderiv ℝ W p U) 0 := by
    rw [← hγ0] at hWd ⊢
    exact hWd.hasFDerivAt.comp_hasDerivAt 0 hγd
  have hKγ : HasDerivAt (fun t => killingVec n m hm Z (γ t)) (killingVec n m hm Z U) 0 := by
    have h1 : HasDerivAt (fun t => -((γ t).1 * embedAlg n m hm Z))
        (-(U.1 * embedAlg n m hm Z)) 0 := by
      rw [hasDerivAt_matrix_iff]; intro i j
      have hsum : HasDerivAt (fun t => ∑ k : Fin n, (γ t).1 i k * embedAlg n m hm Z k j)
          (∑ k : Fin n, U.1 i k * embedAlg n m hm Z k j) 0 :=
        HasDerivAt.fun_sum fun k _ =>
          (hasDerivAt_matrix_iff.1 hγd.fst i k).mul_const _
      exact hsum.neg
    have h2 : HasDerivAt (fun t => embedAlg n m hm Z *ᵥ (γ t).2)
        (embedAlg n m hm Z *ᵥ U.2) 0 := by
      rw [hasDerivAt_pi]; intro i
      have hsum : HasDerivAt (fun t => ∑ k : Fin n, embedAlg n m hm Z i k * (γ t).2 k)
          (∑ k : Fin n, embedAlg n m hm Z i k * U.2 k) 0 :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 hγd.snd k).const_mul _
      simpa [Matrix.mulVec, dotProduct] using hsum
    exact h1.prodMk h2
  have hprod := hasDerivAt_prodInner α r hWγ hKγ
  have hzero : (fun t => prodInner n α r (W (γ t)) (killingVec n m hm Z (γ t))) = fun _ => 0 :=
    funext fun t => (hWh (γ t) (hγ_mem t)).2 Z hZ
  rw [hzero, hγ0] at hprod
  exact hprod.unique (hasDerivAt_const 0 0)

private lemma frob_comm_identity {n : ℕ} {X₁ X₂ Ze : Matrix (Fin n) (Fin n) ℝ}
    (hX₁ : InSkew n X₁) (hX₂ : InSkew n X₂) :
    frob X₁ (-(X₂ * Ze)) - frob X₂ (-(X₁ * Ze)) =
      frob (-(X₁ * X₂ - X₂ * X₁)) Ze := by
  unfold frob
  rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hX₁, hX₂]
  simp only [neg_mul, mul_neg, neg_neg, neg_sub, sub_mul, Matrix.trace_sub, Matrix.trace_neg,
    Matrix.mul_assoc]

private lemma oneill_inner_formula {n m : ℕ} (hm : m ≤ n) (α r : ℝ)
    {p U W : Ambient n} (hp : InM n p) (hU : IsTangent n p U) (hW : IsTangent n p W)
    {Uf Wf : Ambient n → Ambient n}
    (hUh : IsHorizField n m hm α r Uf) (hWh : IsHorizField n m hm α r Wf)
    (hUd : DifferentiableAt ℝ Uf p) (hWd : DifferentiableAt ℝ Wf p)
    (hUp : Uf p = U) (hWp : Wf p = W)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : InSkew m Z) :
    prodInner n α r (lieBracket n Uf Wf p) (killingVec n m hm Z p) =
      frob (-(α • ((p.1ᵀ * U.1) * (p.1ᵀ * W.1) - (p.1ᵀ * W.1) * (p.1ᵀ * U.1))) +
        r ^ 2 • wedge U.2 W.2) (embedAlg n m hm Z) := by
  have h1 := oneill_diff_along hm α r hp hU hWh hWd hZ
  have h2 := oneill_diff_along hm α r hp hW hUh hUd hZ
  rw [hWp] at h1
  rw [hUp] at h2
  unfold lieBracket
  rw [hUp, hWp, prodInner_sub_left]
  have hsub : prodInner n α r (fderiv ℝ Wf p U) (killingVec n m hm Z p) -
      prodInner n α r (fderiv ℝ Uf p W) (killingVec n m hm Z p) =
      prodInner n α r U (killingVec n m hm Z W) -
        prodInner n α r W (killingVec n m hm Z U) := by linarith
  rw [hsub]
  set X₁ := p.1ᵀ * U.1
  set X₂ := p.1ᵀ * W.1
  set Ze := embedAlg n m hm Z
  have hZe : InSkew n Ze := embedAlg_skew hm hZ
  have hxx : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
  have hU1 : p.1 * X₁ = U.1 := by dsimp only [X₁]; rw [← Matrix.mul_assoc, hxx, one_mul]
  have hW1 : p.1 * X₂ = W.1 := by dsimp only [X₂]; rw [← Matrix.mul_assoc, hxx, one_mul]
  have hmat : frob U.1 (-(W.1 * Ze)) - frob W.1 (-(U.1 * Ze)) =
      -(frob (X₁ * X₂ - X₂ * X₁) Ze) := by
    rw [← hU1, ← hW1,
      show -(p.1 * X₂ * Ze) = p.1 * (-(X₂ * Ze)) by simp [Matrix.mul_assoc],
      show -(p.1 * X₁ * Ze) = p.1 * (-(X₁ * Ze)) by simp [Matrix.mul_assoc],
      frob_mul_orth_left hp.1.1, frob_mul_orth_left hp.1.1, ← frob_neg_left]
    exact frob_comm_identity hU.1 hW.1
  have hvec : U.2 ⬝ᵥ (Ze *ᵥ W.2) - W.2 ⬝ᵥ (Ze *ᵥ U.2) = frob (wedge U.2 W.2) Ze := by
    rw [frob_wedge_skew U.2 W.2 hZe, dot_skew_anticomm hZe W.2 U.2]; ring
  rw [frob_add_left, frob_neg_left, frob_smul_left, frob_smul_left]
  unfold prodInner killingVec
  dsimp only
  change α * frob U.1 (-(W.1 * Ze)) + r ^ 2 * (U.2 ⬝ᵥ (Ze *ᵥ W.2)) -
      (α * frob W.1 (-(U.1 * Ze)) + r ^ 2 * (W.2 ⬝ᵥ (Ze *ᵥ U.2))) = _
  linear_combination α * hmat + r ^ 2 * hvec

-- 5. Sharp commutator inequality on so(n): ‖[X, Y]‖_F² ≤ ‖X‖_F² * ‖Y‖_F²

private lemma skew_complex_dot_self {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ} (hY : InSkew n Y)
    (v : Fin n → ℂ) : v ⬝ᵥ (Y.map Complex.ofReal *ᵥ v) = 0 := by
  let Yc := Y.map Complex.ofReal
  have hYc : Ycᵀ = -Yc := by
    ext i j
    have := congrFun (congrFun hY i) j
    simp only [Yc, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at this ⊢
    exact_mod_cast this
  have h1 : v ⬝ᵥ (Yc *ᵥ v) = -(v ⬝ᵥ (Yc *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h := congrFun (congrFun hYc j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    rw [h]; ring
  have h2 : v ⬝ᵥ (Yc *ᵥ v) + v ⬝ᵥ (Yc *ᵥ v) = 0 := eq_neg_iff_add_eq_zero.1 h1
  have h3 : (2 : ℂ) * (v ⬝ᵥ (Yc *ᵥ v)) = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.1 h3).resolve_left (by norm_num)

private lemma frob_comm_skew_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : InSkew n X) (hY : InSkew n Y) :
    frob (X * Y - Y * X) (X * Y - Y * X) ≤ frob X X * frob Y Y := by
  let Xc : Matrix (Fin n) (Fin n) ℂ := X.map Complex.ofReal
  let Yc : Matrix (Fin n) (Fin n) ℂ := Y.map Complex.ofReal
  let H : Matrix (Fin n) (Fin n) ℂ := Complex.I • Xc
  have hH : H.IsHermitian := by
    ext i j
    have hXij := congrFun (congrFun hX j) i
    simp only [Matrix.conjTranspose_apply, H, Xc, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hXij
    rw [hXij]; push_cast; ring
  let e := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hfrobC_unit : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((Uᴴ * A * U) i j) =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j) := fun A => by
    have htr : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        ((Mᴴ * M).trace).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (M i j) := fun M => by
      rw [Matrix.trace, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.mul_conj]; simp
    have h1 := htr (Uᴴ * A * U)
    have h2 := htr A
    have hconj : ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace = (Aᴴ * A).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (Uᴴ * (Aᴴ * U) * (Uᴴ * A * U)).trace
          = (Uᴴ * (Aᴴ * (U * Uᴴ) * A) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (Aᴴ * A) * U).trace := by rw [hU_mul', Matrix.mul_one]
        _ = (U * Uᴴ * (Aᴴ * A)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (Aᴴ * A).trace := by rw [hU_mul', one_mul]
    linarith [congrArg Complex.re hconj]
  have hdiag : Uᴴ * H * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    ext i j
    have heig : H *ᵥ (fun k => U k j) = (μ j : ℂ) • (fun k => U k j) := by
      simpa [U, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis j
    calc (Uᴴ * H * U) i j
        = ∑ k : Fin n, star (U k i) * (H *ᵥ (fun l => U l j)) k := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (μ j : ℂ) * ∑ k : Fin n, star (U k i) * U k j := by
          rw [heig, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp; ring
      _ = (μ j : ℂ) * (Uᴴ * U) i j := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = Matrix.diagonal (fun k => (μ k : ℂ)) i j := by
          rw [hU_mul, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases hij : i = j <;> simp [hij]
  let B : Matrix (Fin n) (Fin n) ℂ := Uᴴ * Yc * U
  have hsum_X : ∑ i : Fin n, (μ i) ^ 2 = frob X X := by
    have h1 := hfrobC_unit H
    rw [hdiag] at h1
    have hL : ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq (Matrix.diagonal (fun k => (μ k : ℂ)) i j) = ∑ i : Fin n, (μ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Complex.normSq_ofReal, sq]
      · intro j _ hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (H i j) = frob X X := by
      rw [frob_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [H, Xc, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]
    linarith
  have hsum_Y : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (B i j) = frob Y Y := by
    have h1 := hfrobC_unit Yc
    change ∑ i, ∑ j, Complex.normSq (B i j) = _ at h1
    rw [h1, frob_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Yc, Complex.normSq_ofReal]
  have hcomm_U : Uᴴ * (H * Yc - Yc * H) * U =
      Matrix.diagonal (fun i => (μ i : ℂ)) * B - B * Matrix.diagonal (fun i => (μ i : ℂ)) := by
    rw [← hdiag]
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have ha : Uᴴ * (H * (U * (Uᴴ * (Yc * U)))) = Uᴴ * (H * (Yc * U)) := by
      rw [← Matrix.mul_assoc U Uᴴ, hU_mul', one_mul]
    have hb : Uᴴ * (Yc * (U * (Uᴴ * (H * U)))) = Uᴴ * (Yc * (H * U)) := by
      rw [← Matrix.mul_assoc U Uᴴ, hU_mul', one_mul]
    rw [ha, hb]
  have hsum_C : frob (X * Y - Y * X) (X * Y - Y * X) =
      ∑ i : Fin n, ∑ j : Fin n, (μ i - μ j) ^ 2 * Complex.normSq (B i j) := by
    have h1 := hfrobC_unit (H * Yc - Yc * H)
    rw [hcomm_U] at h1
    have hL : ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq ((Matrix.diagonal (fun k => (μ k : ℂ)) * B -
          B * Matrix.diagonal (fun k => (μ k : ℂ))) i j) =
        ∑ i : Fin n, ∑ j : Fin n, (μ i - μ j) ^ 2 * Complex.normSq (B i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : (Matrix.diagonal (fun k => (μ k : ℂ)) * B -
          B * Matrix.diagonal (fun k => (μ k : ℂ))) i j = ((μ i - μ j : ℝ) : ℂ) * B i j := by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [he, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    have hR : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq ((H * Yc - Yc * H) i j) =
        frob (X * Y - Y * X) (X * Y - Y * X) := by
      rw [frob_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : (H * Yc - Yc * H) i j = Complex.I * (((X * Y - Y * X) i j : ℝ) : ℂ) := by
        simp only [H, Xc, Yc, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
        push_cast; ring
      rw [he, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    linarith
  -- Key conjugate-eigenvector facts: H (conj u_i) = -μ_i (conj u_i)
  have hconj_eig : ∀ i : Fin n,
      H *ᵥ (fun k => star (U k i)) = (-(μ i) : ℂ) • (fun k => star (U k i)) := fun i => by
    have he := hH.mulVec_eigenvectorBasis i
    ext k
    have hke := congrArg star (congrFun he k)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Complex.star_def] at hke ⊢
    calc ∑ l : Fin n, H k l * (starRingEnd ℂ) (U l i)
        = ∑ l : Fin n, -(starRingEnd ℂ (H k l) * (starRingEnd ℂ) (U l i)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [H, Xc, Complex.conj_I, Complex.conj_ofReal]
      _ = -(∑ l : Fin n, (starRingEnd ℂ) (H k l) * (starRingEnd ℂ) (U l i)) :=
          Finset.sum_neg_distrib _
      _ = -((μ i : ℂ) * (starRingEnd ℂ) (U k i)) := by
          have hke' : ∑ l : Fin n, (starRingEnd ℂ) (H k l) * (starRingEnd ℂ) (U l i) =
              (μ i : ℂ) * (starRingEnd ℂ) (U k i) := by
            simpa [U, μ, RCLike.real_smul_eq_coe_smul, Complex.conj_ofReal] using hke
          rw [hke']
      _ = (-(μ i : ℂ)) * (starRingEnd ℂ) (U k i) := by ring
  have horth_conj : ∀ i l : Fin n, μ l ≠ -μ i →
      ∑ k : Fin n, star (U k l) * star (U k i) = 0 := fun i l hne => by
    let c := ∑ k : Fin n, star (U k l) * star (U k i)
    have h1 : (μ l : ℂ) * c = (-(μ i) : ℂ) * c := by
      have hL : (μ l : ℂ) * c = ∑ k : Fin n, star ((H *ᵥ (fun a => U a l)) k) * star (U k i) := by
        rw [show H *ᵥ (fun a => U a l) = (μ l : ℂ) • (fun a => U a l) by
          simpa [U, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis l]
        simp only [c, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hR : (-(μ i) : ℂ) * c =
          ∑ k : Fin n, star (U k l) * (H *ᵥ (fun a => star (U a i))) k := by
        rw [hconj_eig i]
        simp only [c, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hL, hR]
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      have hHka := congrFun (congrFun hH k) a
      simp only [Matrix.conjTranspose_apply] at hHka
      rw [← hHka]; ring
    have hdiff : ((μ l + μ i : ℝ) : ℂ) * c = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.1 hdiff).resolve_left (Complex.ofReal_ne_zero.2 (by
      intro h; exact hne (by linarith)))
  have hex_neg : ∀ i : Fin n, ∃ l : Fin n, μ l = -μ i := fun i => by
    by_contra hall
    have h0 : ∀ l : Fin n, ∑ k : Fin n, star (U k l) * star (U k i) = 0 := fun l =>
      horth_conj i l (fun h => hall ⟨l, h⟩)
    have hnorm : ∑ k : Fin n, Complex.normSq (U k i) = 1 := by
      have := congrFun (congrFun hU_mul i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Complex.star_def] at this
      have hre := congrArg Complex.re this
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.mul_conj]; simp
    have hrecon : ∀ k : Fin n, star (U k i) = 0 := fun k => by
      calc star (U k i) = ((U * Uᴴ) *ᵥ (fun a => star (U a i))) k := by
            rw [hU_mul', one_mulVec]
        _ = ∑ l : Fin n, U k l * (∑ a : Fin n, star (U a l) * star (U a i)) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := Finset.sum_eq_zero fun l _ => by rw [h0 l, mul_zero]
    have : ∑ k : Fin n, Complex.normSq (U k i) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hk : U k i = 0 := star_eq_zero.1 (hrecon k)
        simp [hk]
    linarith
  have hterm_le : ∀ i j : Fin n,
      (μ i - μ j) ^ 2 * Complex.normSq (B i j) ≤
        (∑ l : Fin n, (μ l) ^ 2) * Complex.normSq (B i j) := fun i j => by
    by_cases hBij : B i j = 0
    · simp [hBij]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    by_cases heq : μ i = μ j
    · rw [heq, sub_self, zero_pow (by norm_num)]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · by_cases hneg : μ i = -μ j
      · -- μ_i = -μ_j ≠ 0: prove ∃ l₁ ≠ i with μ l₁ = μ i and ∃ l₂ ≠ j with μ l₂ = μ j
        have _hμj_ne : μ j ≠ 0 := fun h => heq (by rw [hneg, h, neg_zero])
        have hex_j : ∃ l₂ : Fin n, l₂ ≠ j ∧ μ l₂ = μ j := by
          by_contra hno
          have h0 : ∀ l : Fin n, l ≠ j → ∑ k : Fin n, star (U k l) * star (U k i) = 0 :=
            fun l hlj => horth_conj i l (fun h => hno ⟨l, hlj, by linarith⟩)
          set c := ∑ a : Fin n, star (U a j) * star (U a i)
          have hvec : ∀ k : Fin n, star (U k i) = U k j * c := fun k => by
            calc star (U k i) = ((U * Uᴴ) *ᵥ (fun a => star (U a i))) k := by
                  rw [hU_mul', one_mulVec]
              _ = ∑ l : Fin n, U k l * (∑ a : Fin n, star (U a l) * star (U a i)) := by
                  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
                    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
              _ = U k j * c := by
                  rw [Finset.sum_eq_single j]
                  · intro l _ hlj; rw [h0 l hlj, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ j) h
          have hB0 : B i j = 0 := by
            have : B i j = c * ((fun k => U k j) ⬝ᵥ (Yc *ᵥ (fun k => U k j))) := by
              simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hvec k]; ring
            rw [this, skew_complex_dot_self hY, mul_zero]
          exact hBij hB0
        have hex_i : ∃ l₁ : Fin n, l₁ ≠ i ∧ μ l₁ = μ i := by
          by_contra hno
          have h0 : ∀ l : Fin n, l ≠ i → ∑ k : Fin n, star (U k l) * star (U k j) = 0 :=
            fun l hli => horth_conj j l (fun h => hno ⟨l, hli, by linarith⟩)
          set c := ∑ a : Fin n, star (U a i) * star (U a j)
          have hvec : ∀ k : Fin n, star (U k j) = U k i * c := fun k => by
            calc star (U k j) = ((U * Uᴴ) *ᵥ (fun a => star (U a j))) k := by
                  rw [hU_mul', one_mulVec]
              _ = ∑ l : Fin n, U k l * (∑ a : Fin n, star (U a l) * star (U a j)) := by
                  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
                    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
              _ = U k i * c := by
                  rw [Finset.sum_eq_single i]
                  · intro l _ hli; rw [h0 l hli, mul_zero]
                  · intro h; exact absurd (Finset.mem_univ i) h
          have hB0 : B i j = 0 := by
            have hconj_v : ∀ k : Fin n, U k j = star (U k i) * star c := fun k => by
              have := congrArg star (hvec k); simpa [mul_comm] using this
            have : B i j = star c * ((fun k => star (U k i)) ⬝ᵥ
                (Yc *ᵥ (fun k => star (U k i)))) := by
              simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [hconj_v l]; ring
            rw [this, skew_complex_dot_self hY, mul_zero]
          exact hBij hB0
        obtain ⟨l₁, hl₁_ne, hl₁_eq⟩ := hex_i
        obtain ⟨l₂, hl₂_ne, hl₂_eq⟩ := hex_j
        let S : Finset (Fin n) := {i, l₁, j, l₂}
        have hij : i ≠ j := fun h => heq (by rw [h])
        have hil₂ : i ≠ l₂ := fun h => heq (by rw [h, hl₂_eq])
        have hl₁j : l₁ ≠ j := fun h => heq (by rw [← hl₁_eq, h])
        have hl₁l₂ : l₁ ≠ l₂ := fun h => heq (by rw [← hl₁_eq, h, hl₂_eq])
        have hsumS : ∑ l ∈ S, (μ l) ^ 2 = (μ i) ^ 2 + (μ l₁) ^ 2 + (μ j) ^ 2 + (μ l₂) ^ 2 := by
          have hi_nm : i ∉ ({l₁, j, l₂} : Finset (Fin n)) := by simp [hl₁_ne.symm, hij, hil₂]
          have hl1_nm : l₁ ∉ ({j, l₂} : Finset (Fin n)) := by simp [hl₁j, hl₁l₂]
          simp only [S, Finset.sum_insert hi_nm, Finset.sum_insert hl1_nm,
            Finset.sum_pair hl₂_ne.symm]
          ring
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := S) (f := fun l => (μ l) ^ 2)
          (fun _ => sq_nonneg _)
        rw [hsumS, hl₁_eq, hl₂_eq, hneg] at hle
        rw [hneg]; linarith
      · -- |μ_i| ≠ |μ_j|
        by_cases hμi : μ i = 0
        · obtain ⟨l₂, hl₂⟩ := hex_neg j
          have hμj : μ j ≠ 0 := fun h => heq (by rw [hμi, h])
          have hne : j ≠ l₂ := fun h => hμj (by linarith [h ▸ hl₂])
          have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({j, l₂} : Finset (Fin n)))
            (f := fun l => (μ l) ^ 2) (fun _ => sq_nonneg _)
          rw [Finset.sum_pair hne, hl₂] at hle
          rw [hμi]; nlinarith
        · by_cases hμj : μ j = 0
          · obtain ⟨l₁, hl₁⟩ := hex_neg i
            have hne : i ≠ l₁ := fun h => hμi (by linarith [h ▸ hl₁])
            have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({i, l₁} : Finset (Fin n)))
              (f := fun l => (μ l) ^ 2) (fun _ => sq_nonneg _)
            rw [Finset.sum_pair hne, hl₁] at hle
            rw [hμj]; nlinarith
          · obtain ⟨l₁, hl₁⟩ := hex_neg i
            obtain ⟨l₂, hl₂⟩ := hex_neg j
            have hi_l₁ : i ≠ l₁ := fun h => hμi (by linarith [h ▸ hl₁])
            have hi_j : i ≠ j := fun h => heq (by rw [h])
            have hi_l₂ : i ≠ l₂ := fun h => hneg (by rw [h, hl₂])
            have hl₁_j : l₁ ≠ j := fun h => hneg (by linarith [h ▸ hl₁])
            have hl₁_l₂ : l₁ ≠ l₂ := fun h => heq (by subst h; linarith)
            have hj_l₂ : j ≠ l₂ := fun h => hμj (by linarith [h ▸ hl₂])
            let S : Finset (Fin n) := {i, l₁, j, l₂}
            have hsumS : ∑ l ∈ S, (μ l) ^ 2 = (μ i) ^ 2 + (μ l₁) ^ 2 + (μ j) ^ 2 + (μ l₂) ^ 2 := by
              have hi_nm : i ∉ ({l₁, j, l₂} : Finset (Fin n)) := by simp [hi_l₁, hi_j, hi_l₂]
              have hl1_nm : l₁ ∉ ({j, l₂} : Finset (Fin n)) := by simp [hl₁_j, hl₁_l₂]
              simp only [S, Finset.sum_insert hi_nm, Finset.sum_insert hl1_nm,
                Finset.sum_pair hj_l₂]
              ring
            have hle := Finset.sum_le_univ_sum_of_nonneg (s := S) (f := fun l => (μ l) ^ 2)
              (fun _ => sq_nonneg _)
            rw [hsumS, hl₁, hl₂] at hle
            nlinarith [sq_nonneg (μ i + μ j)]
  rw [hsum_C, ← hsum_X, ← hsum_Y]
  calc ∑ i : Fin n, ∑ j : Fin n, (μ i - μ j) ^ 2 * Complex.normSq (B i j)
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ l : Fin n, (μ l) ^ 2) * Complex.normSq (B i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
    _ = (∑ l : Fin n, (μ l) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (B i j) := by
        simp only [← Finset.mul_sum]

-- 6. Explicit basis of so(m), Gram matrix, vertical projection, and smooth horizontal extension

private abbrev SkewIdx (m : ℕ) := { ab : Fin m × Fin m // ab.1 < ab.2 }

private def skewBasis (m : ℕ) (k : SkewIdx m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    if i = k.1.1 ∧ j = k.1.2 then 1
    else if i = k.1.2 ∧ j = k.1.1 then -1
    else 0

private lemma skewBasis_skew (m : ℕ) (k : SkewIdx m) : InSkew m (skewBasis m k) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewBasis]
  have hne : k.1.1 ≠ k.1.2 := k.2.ne
  by_cases h1 : i = k.1.1 ∧ j = k.1.2
  · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
  · by_cases h2 : i = k.1.2 ∧ j = k.1.1
    · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · have h1' : ¬ (j = k.1.1 ∧ i = k.1.2) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
      have h2' : ¬ (j = k.1.2 ∧ i = k.1.1) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
      simp [h1, h2, h1', h2']

private lemma frob_skewBasis_of_skew {m : ℕ} (k : SkewIdx m)
    {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : InSkew m Z) :
    frob (skewBasis m k) Z = 2 * Z k.1.1 k.1.2 := by
  rw [frob_eq_sum]
  have hne : k.1.1 ≠ k.1.2 := k.2.ne
  have hZji : Z k.1.2 k.1.1 = -Z k.1.1 k.1.2 := by
    have := congrFun (congrFun hZ k.1.1) k.1.2
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hi : ∀ i : Fin m, i ≠ k.1.1 → i ≠ k.1.2 →
      ∑ j : Fin m, skewBasis m k i j * Z i j = 0 := fun i h1 h2 =>
    Finset.sum_eq_zero fun j _ => by simp [skewBasis, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ ({k.1.1, k.1.2} : Finset (Fin m))) (fun i _ hni =>
    hi i (fun h => hni (by simp [h]))
      (fun h => hni (by simp [h])))]
  rw [Finset.sum_pair hne]
  have s1 : ∑ j : Fin m, skewBasis m k k.1.1 j * Z k.1.1 j = Z k.1.1 k.1.2 := by
    rw [Finset.sum_eq_single k.1.2]
    · simp [skewBasis]
    · intro j _ hj; simp [skewBasis, hj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : ∑ j : Fin m, skewBasis m k k.1.2 j * Z k.1.2 j = -Z k.1.2 k.1.1 := by
    rw [Finset.sum_eq_single k.1.1]
    · simp [skewBasis, hne.symm]
    · intro j _ hj; simp [skewBasis, hj, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [s1, s2, hZji]; ring

private lemma skew_eq_sum_basis {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : InSkew m Z) :
    Z = ∑ k : SkewIdx m, Z k.1.1 k.1.2 • skewBasis m k := by
  ext i j
  rw [Matrix.sum_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · let k₀ : SkewIdx m := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀, skewBasis]
    · intro k _ hkne
      simp only [Matrix.smul_apply, smul_eq_mul, skewBasis]
      by_cases h1 : i = k.1.1 ∧ j = k.1.2
      · exfalso; apply hkne; exact Subtype.ext (Prod.ext h1.1.symm h1.2.symm)
      · by_cases h2 : i = k.1.2 ∧ j = k.1.1
        · exfalso; have := k.2; rw [← h2.1, ← h2.2] at this; exact absurd hij (not_lt.2 this.le)
        · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · have hZii : Z i i = 0 := by
      have := congrFun (congrFun hZ i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linarith
    rw [hZii]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp only [Matrix.smul_apply, smul_eq_mul, skewBasis]
    have hne := k.2.ne
    have h1 : ¬ (i = k.1.1 ∧ i = k.1.2) := fun ⟨a, b⟩ => hne (a.symm.trans b)
    have h2 : ¬ (i = k.1.2 ∧ i = k.1.1) := fun ⟨a, b⟩ => hne (b.symm.trans a)
    simp [h1, h2]
  · let k₀ : SkewIdx m := ⟨(j, i), hji⟩
    rw [Finset.sum_eq_single k₀]
    · have hne : i ≠ j := hji.ne'
      have hZij : Z i j = -Z j i := by
        have := congrFun (congrFun hZ j) i
        simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
      simp [k₀, skewBasis, hne, hZij]
    · intro k _ hkne
      simp only [Matrix.smul_apply, smul_eq_mul, skewBasis]
      by_cases h1 : i = k.1.1 ∧ j = k.1.2
      · exfalso; have := k.2; rw [← h1.1, ← h1.2] at this; exact absurd hji (not_lt.2 this.le)
      · by_cases h2 : i = k.1.2 ∧ j = k.1.1
        · exfalso; apply hkne; exact Subtype.ext (Prod.ext h2.2.symm h2.1.symm)
        · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k₀) h

private def gramMat (n m : ℕ) (hm : m ≤ n) (α r : ℝ) (y : Fin n → ℝ) :
    Matrix (SkewIdx m) (SkewIdx m) ℝ :=
  fun a b =>
    α * frob (embedAlg n m hm (skewBasis m a)) (embedAlg n m hm (skewBasis m b)) +
      r ^ 2 * ((embedAlg n m hm (skewBasis m a) *ᵥ y) ⬝ᵥ
        (embedAlg n m hm (skewBasis m b) *ᵥ y))

private lemma gramMat_eq_prodInner {n m : ℕ} (hm : m ≤ n) (α r : ℝ)
    {p : Ambient n} (hp : InSO n p.1) (a b : SkewIdx m) :
    gramMat n m hm α r p.2 a b =
      prodInner n α r (killingVec n m hm (skewBasis m a) p)
        (killingVec n m hm (skewBasis m b) p) := by
  unfold gramMat prodInner killingVec
  dsimp only
  change α * _ + _ = α * frob (-(p.1 * embedAlg n m hm (skewBasis m a)))
    (-(p.1 * embedAlg n m hm (skewBasis m b))) + _
  rw [frob_neg_left, frob_neg_right, neg_neg, frob_mul_orth_left hp.1]

private lemma prodInner_sum_smul_left {ι : Type*} [DecidableEq ι] {n : ℕ} (α r : ℝ)
    (s : Finset ι) (c : ι → ℝ) (f : ι → Ambient n) (w : Ambient n) :
    prodInner n α r (∑ a ∈ s, c a • f a) w = ∑ a ∈ s, c a * prodInner n α r (f a) w := by
  induction s using Finset.induction_on with
  | empty => simp [prodInner]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, prodInner_add_left, prodInner_smul_left, ih, Finset.sum_insert ha]

private lemma gramMat_det_ne_zero {n m : ℕ} (hm : m ≤ n) {α r : ℝ} (hα : 0 < α)
    (y : Fin n → ℝ) : (gramMat n m hm α r y).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let Z : Matrix (Fin m) (Fin m) ℝ := ∑ a : SkewIdx m, c a • skewBasis m a
  let p : Ambient n := (1, y)
  have hp1 : InSO n p.1 := ⟨by simp [p], by simp [p]⟩
  have hKp : killingVec n m hm Z p =
      ∑ a : SkewIdx m, c a • killingVec n m hm (skewBasis m a) p := by
    dsimp only [Z]
    induction (Finset.univ : Finset (SkewIdx m)) using Finset.induction_on with
    | empty => simp [killingVec_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, killingVec_add, killingVec_smul, ih, Finset.sum_insert ha]
  have hquad : c ⬝ᵥ (gramMat n m hm α r y *ᵥ c) =
      prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) := by
    rw [hKp, prodInner_sum_smul_left]
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [prodInner_symm, prodInner_sum_smul_left]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gramMat_eq_prodInner hm α r hp1 a b, prodInner_symm]
    ring
  rw [hc0, dotProduct_zero] at hquad
  have hval : prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) =
      α * frob (embedAlg n m hm Z) (embedAlg n m hm Z) +
        r ^ 2 * ((embedAlg n m hm Z *ᵥ y) ⬝ᵥ (embedAlg n m hm Z *ᵥ y)) := by
    unfold prodInner killingVec
    dsimp only [p]
    change α * frob (-(1 * embedAlg n m hm Z)) (-(1 * embedAlg n m hm Z)) + _ = _
    rw [one_mul, frob_neg_left, frob_neg_right, neg_neg]
  rw [hval] at hquad
  have hf0 : frob (embedAlg n m hm Z) (embedAlg n m hm Z) = 0 := by
    have := mul_nonneg (sq_nonneg r) (dot_self_nonneg (embedAlg n m hm Z *ᵥ y))
    have := frob_self_nonneg (embedAlg n m hm Z)
    nlinarith
  rw [frob_embedAlg_self_eq] at hf0
  have hZ0 : Z = 0 := frob_self_eq_zero hf0
  apply hc_ne; ext a
  have hza : Z a.1.1 a.1.2 = 0 := by rw [hZ0]; rfl
  have hza' : Z a.1.1 a.1.2 = c a := by
    dsimp only [Z]
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · simp [skewBasis]
    · intro b _ hba
      simp only [Matrix.smul_apply, smul_eq_mul, skewBasis]
      by_cases h1 : a.1.1 = b.1.1 ∧ a.1.2 = b.1.2
      · exfalso; apply hba; exact Subtype.ext (Prod.ext h1.1.symm h1.2.symm)
      · by_cases h2 : a.1.1 = b.1.2 ∧ a.1.2 = b.1.1
        · exfalso; have ha := a.2; rw [h2.1, h2.2] at ha; exact absurd b.2 (not_lt.2 ha.le)
        · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ a) h
  change c a = 0
  linarith

private lemma exists_unique_verticalProj {n m : ℕ} (hm : m ≤ n) {α r : ℝ}
    (hα : 0 < α) (hr : 0 < r) {p : Ambient n} (hp : InM n p) (B : Ambient n) :
    ∃! V : Ambient n, IsVerticalProj n m hm α r p B V := by
  let rhs : SkewIdx m → ℝ := fun a => prodInner n α r B (killingVec n m hm (skewBasis m a) p)
  let c : SkewIdx m → ℝ := (gramMat n m hm α r p.2)⁻¹ *ᵥ rhs
  let Z₀ : Matrix (Fin m) (Fin m) ℝ := ∑ a : SkewIdx m, c a • skewBasis m a
  have hZ₀_skew : InSkew m Z₀ := by
    unfold InSkew Z₀
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Matrix.transpose_smul, skewBasis_skew m a, smul_neg]
  have hKsum : killingVec n m hm Z₀ p =
      ∑ a : SkewIdx m, c a • killingVec n m hm (skewBasis m a) p := by
    dsimp only [Z₀]
    induction (Finset.univ : Finset (SkewIdx m)) using Finset.induction_on with
    | empty => simp [killingVec_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, killingVec_add, killingVec_smul, ih, Finset.sum_insert ha]
  have horth_basis : ∀ b : SkewIdx m,
      prodInner n α r (B - killingVec n m hm Z₀ p) (killingVec n m hm (skewBasis m b) p) = 0 := by
    intro b
    rw [prodInner_sub_left, hKsum]
    have hsum : prodInner n α r (∑ a : SkewIdx m, c a • killingVec n m hm (skewBasis m a) p)
        (killingVec n m hm (skewBasis m b) p) = (gramMat n m hm α r p.2 *ᵥ c) b := by
      have hl : ∀ s : Finset (SkewIdx m),
          prodInner n α r (∑ a ∈ s, c a • killingVec n m hm (skewBasis m a) p)
            (killingVec n m hm (skewBasis m b) p) =
          ∑ a ∈ s, c a * prodInner n α r (killingVec n m hm (skewBasis m a) p)
            (killingVec n m hm (skewBasis m b) p) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [prodInner]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, prodInner_add_left, prodInner_smul_left, ih,
            Finset.sum_insert ha]
      rw [hl]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [gramMat_eq_prodInner hm α r hp.1, prodInner_symm]
      ring
    rw [hsum]
    have hgc : gramMat n m hm α r p.2 *ᵥ c = rhs := by
      dsimp only [c]
      rw [mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (gramMat_det_ne_zero hm hα p.2)),
        one_mulVec]
    rw [hgc]; exact sub_self _
  have horth : ∀ Z : Matrix (Fin m) (Fin m) ℝ, InSkew m Z →
      prodInner n α r (B - killingVec n m hm Z₀ p) (killingVec n m hm Z p) = 0 := by
    intro Z hZ
    rw [skew_eq_sum_basis hZ]
    have hKZ : killingVec n m hm (∑ k : SkewIdx m, Z k.1.1 k.1.2 • skewBasis m k) p =
        ∑ k : SkewIdx m, Z k.1.1 k.1.2 • killingVec n m hm (skewBasis m k) p := by
      induction (Finset.univ : Finset (SkewIdx m)) using Finset.induction_on with
      | empty => simp [killingVec_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, killingVec_add, killingVec_smul, ih, Finset.sum_insert ha]
    rw [hKZ, prodInner_symm]
    have hl : ∀ s : Finset (SkewIdx m),
        prodInner n α r (∑ k ∈ s, Z k.1.1 k.1.2 • killingVec n m hm (skewBasis m k) p)
          (B - killingVec n m hm Z₀ p) = 0 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [prodInner]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, prodInner_add_left, prodInner_smul_left,
          prodInner_symm _ _ (killingVec n m hm (skewBasis m a) p), horth_basis a,
          mul_zero, zero_add, ih]
    exact hl Finset.univ
  refine ⟨killingVec n m hm Z₀ p, ⟨⟨Z₀, hZ₀_skew, rfl⟩, horth⟩, ?_⟩
  rintro V ⟨⟨Z₁, hZ₁, rfl⟩, hV⟩
  have hdiff : prodInner n α r (killingVec n m hm Z₁ p - killingVec n m hm Z₀ p)
      (killingVec n m hm Z₁ p - killingVec n m hm Z₀ p) = 0 := by
    have heq : killingVec n m hm Z₁ p - killingVec n m hm Z₀ p =
        (B - killingVec n m hm Z₀ p) - (B - killingVec n m hm Z₁ p) := by abel
    have hZsub : InSkew m (Z₁ - Z₀) := by
      unfold InSkew; rw [Matrix.transpose_sub, hZ₁, hZ₀_skew]; abel
    calc prodInner n α r (killingVec n m hm Z₁ p - killingVec n m hm Z₀ p)
            (killingVec n m hm Z₁ p - killingVec n m hm Z₀ p)
        = prodInner n α r ((B - killingVec n m hm Z₀ p) - (B - killingVec n m hm Z₁ p))
            (killingVec n m hm (Z₁ - Z₀) p) :=
            congrArg₂ (prodInner n α r) heq (killingVec_sub hm Z₁ Z₀ p).symm
      _ = prodInner n α r (B - killingVec n m hm Z₀ p) (killingVec n m hm (Z₁ - Z₀) p) -
            prodInner n α r (B - killingVec n m hm Z₁ p) (killingVec n m hm (Z₁ - Z₀) p) :=
            prodInner_sub_left _ _ _ _ _
      _ = 0 := by rw [horth _ hZsub, hV _ hZsub, sub_self]
  exact sub_eq_zero.1 (prodInner_self_eq_zero hα hr hdiff)

private lemma exists_smooth_horiz_ext {n m : ℕ} (hm : m ≤ n) {α r : ℝ} (hα : 0 < α)
    {p U : Ambient n} (hp : InM n p) (hU : IsHorizontal n m hm α r p U) :
    ∃ F : Ambient n → Ambient n,
      ContDiff ℝ (⊤ : ℕ∞) F ∧ IsHorizField n m hm α r F ∧ F p = U := by
  let X := p.1ᵀ * U.1
  have hX : InSkew n X := hU.1.1
  let Utan : Ambient n → Ambient n := fun q =>
    (q.1 * X, (q.2 ⬝ᵥ q.2) • U.2 - (U.2 ⬝ᵥ q.2) • q.2)
  have hUtan_cd : ContDiff ℝ (⊤ : ℕ∞) Utan := by
    refine (contDiff_matrix_mul contDiff_fst contDiff_const).prodMk ?_
    have hdot1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => q.2 ⬝ᵥ q.2) :=
      ContDiff.sum fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
          contDiff_snd).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
          contDiff_snd)
    have hdot2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => U.2 ⬝ᵥ q.2) :=
      ContDiff.sum fun i _ => contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
          contDiff_snd)
    exact (hdot1.smul contDiff_const).sub (hdot2.smul contDiff_snd)
  have hK_cd : ∀ a : SkewIdx m,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => killingVec n m hm (skewBasis m a) q) := fun a => by
    refine (contDiff_matrix_mul contDiff_fst contDiff_const).neg.prodMk ?_
    rw [contDiff_pi]; intro i
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Ambient n => ∑ k : Fin n, embedAlg n m hm (skewBasis m a) i k * q.2 k)
    exact ContDiff.sum fun k _ => contDiff_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff.comp
        (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => q.2)))
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => gramMat n m hm α r q.2) := by
    rw [contDiff_matrix_iff]; intro a b
    refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
    have ha := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
      ((hK_cd a).snd)
    have hb := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
      ((hK_cd b).snd)
    exact ha.mul hb
  have hGinv_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Ambient n => (gramMat n m hm α r q.2)⁻¹) :=
    contDiff_matrix_inv hG_cd fun q => gramMat_det_ne_zero hm hα q.2
  let rhs : Ambient n → SkewIdx m → ℝ := fun q a =>
    prodInner n α r (Utan q) (killingVec n m hm (skewBasis m a) q)
  have hrhs_cd : ContDiff ℝ (⊤ : ℕ∞) rhs := by
    rw [contDiff_pi]; intro a
    have h1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : Ambient n => frob (Utan q).1 (killingVec n m hm (skewBasis m a) q).1) := by
      simp_rw [frob_eq_sum]
      refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
      have hu := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => Fin n → ℝ) i).contDiff.comp hUtan_cd.fst)
      have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n => Fin n → ℝ) i).contDiff.comp (hK_cd a).fst)
      exact hu.mul hk
    have h2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : Ambient n => (Utan q).2 ⬝ᵥ (killingVec n m hm (skewBasis m a) q).2) := by
      refine ContDiff.sum fun i _ => ?_
      have hu := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
        hUtan_cd.snd
      have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp
        (hK_cd a).snd
      exact hu.mul hk
    exact (contDiff_const.mul h1).add (contDiff_const.mul h2)
  let c : Ambient n → SkewIdx m → ℝ := fun q => (gramMat n m hm α r q.2)⁻¹ *ᵥ rhs q
  have hc_cd : ∀ a : SkewIdx m, ContDiff ℝ (⊤ : ℕ∞) (fun q => c q a) := fun a => by
    have : (fun q => c q a) = fun q => ∑ b : SkewIdx m, (gramMat n m hm α r q.2)⁻¹ a b * rhs q b :=
      funext fun q => rfl
    rw [this]
    refine ContDiff.sum fun b _ => ?_
    have hg := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SkewIdx m => ℝ) b).contDiff.comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : SkewIdx m => SkewIdx m → ℝ) a).contDiff.comp hGinv_cd)
    have hr := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SkewIdx m => ℝ) b).contDiff.comp
      hrhs_cd
    exact hg.mul hr
  let F : Ambient n → Ambient n := fun q =>
    Utan q - ∑ a : SkewIdx m, c q a • killingVec n m hm (skewBasis m a) q
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    hUtan_cd.sub (ContDiff.sum fun a _ => (hc_cd a).smul (hK_cd a))
  have hUtan_tan : ∀ q : Ambient n, InM n q → IsTangent n q (Utan q) := fun q hq => by
    refine ⟨?_, ?_⟩
    · show InSkew n (q.1ᵀ * (q.1 * X))
      rw [← Matrix.mul_assoc, hq.1.1, one_mul]; exact hX
    · show ((q.2 ⬝ᵥ q.2) • U.2 - (U.2 ⬝ᵥ q.2) • q.2) ⬝ᵥ q.2 = 0
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hq.2]; ring
  have hUtan_p : Utan p = U := by
    apply Prod.ext
    · have hxx : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
      show p.1 * (p.1ᵀ * U.1) = U.1
      rw [← Matrix.mul_assoc, hxx, one_mul]
    · show (p.2 ⬝ᵥ p.2) • U.2 - (U.2 ⬝ᵥ p.2) • p.2 = U.2
      rw [hp.2, hU.1.2, one_smul, zero_smul, sub_zero]
  have hF_horiz : IsHorizField n m hm α r F := fun q hq => by
    let Zq : Matrix (Fin m) (Fin m) ℝ := ∑ a : SkewIdx m, c q a • skewBasis m a
    have hZq_skew : InSkew m Zq := by
      unfold InSkew Zq
      rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.transpose_smul, skewBasis_skew m a, smul_neg]
    have hKq : killingVec n m hm Zq q =
        ∑ a : SkewIdx m, c q a • killingVec n m hm (skewBasis m a) q := by
      dsimp only [Zq]
      induction (Finset.univ : Finset (SkewIdx m)) using Finset.induction_on with
      | empty => simp [killingVec_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, killingVec_add, killingVec_smul, ih, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · have hkt := killingVec_tangent hm hq hZq_skew
      have hut := hUtan_tan q hq
      rw [hKq] at hkt
      refine ⟨?_, ?_⟩
      · show InSkew n (q.1ᵀ * ((Utan q).1 - _))
        rw [Matrix.mul_sub]
        unfold InSkew; rw [Matrix.transpose_sub, hut.1, hkt.1]; abel
      · show ((Utan q).2 - _) ⬝ᵥ q.2 = 0
        rw [sub_dotProduct, hut.2, hkt.2, sub_zero]
    · have horth_b : ∀ b : SkewIdx m,
          prodInner n α r (F q) (killingVec n m hm (skewBasis m b) q) = 0 := fun b => by
        dsimp only [F]
        rw [prodInner_sub_left]
        have hsum : prodInner n α r
            (∑ a : SkewIdx m, c q a • killingVec n m hm (skewBasis m a) q)
            (killingVec n m hm (skewBasis m b) q) = (gramMat n m hm α r q.2 *ᵥ c q) b := by
          have hl : ∀ s : Finset (SkewIdx m),
              prodInner n α r (∑ a ∈ s, c q a • killingVec n m hm (skewBasis m a) q)
                (killingVec n m hm (skewBasis m b) q) =
              ∑ a ∈ s, c q a * prodInner n α r (killingVec n m hm (skewBasis m a) q)
                (killingVec n m hm (skewBasis m b) q) := fun s => by
            induction s using Finset.induction_on with
            | empty => simp [prodInner]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, prodInner_add_left, prodInner_smul_left, ih,
                Finset.sum_insert ha]
          rw [hl]
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun a _ => by
            rw [gramMat_eq_prodInner hm α r hq.1, prodInner_symm]; ring
        rw [hsum]
        have hgc : gramMat n m hm α r q.2 *ᵥ c q = rhs q := by
          dsimp only [c]
          rw [mulVec_mulVec,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (gramMat_det_ne_zero hm hα q.2)),
            one_mulVec]
        rw [hgc]; exact sub_self _
      intro Z hZ
      rw [skew_eq_sum_basis hZ]
      have hKZ : killingVec n m hm (∑ k : SkewIdx m, Z k.1.1 k.1.2 • skewBasis m k) q =
          ∑ k : SkewIdx m, Z k.1.1 k.1.2 • killingVec n m hm (skewBasis m k) q := by
        induction (Finset.univ : Finset (SkewIdx m)) using Finset.induction_on with
        | empty => simp [killingVec_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, killingVec_add, killingVec_smul, ih, Finset.sum_insert ha]
      rw [hKZ, prodInner_symm]
      have hl : ∀ s : Finset (SkewIdx m),
          prodInner n α r (∑ k ∈ s, Z k.1.1 k.1.2 • killingVec n m hm (skewBasis m k) q)
            (F q) = 0 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [prodInner]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, prodInner_add_left, prodInner_smul_left,
            prodInner_symm _ _ (killingVec n m hm (skewBasis m a) q), horth_b a,
            mul_zero, zero_add, ih]
      exact hl Finset.univ
  have hFp : F p = U := by
    have hr0 : rhs p = 0 := by
      ext a; dsimp only [rhs]; rw [hUtan_p]; exact hU.2 _ (skewBasis_skew m a)
    have hc0 : c p = 0 := by dsimp only [c]; rw [hr0, mulVec_zero]
    dsimp only [F]
    rw [hUtan_p]
    have hsum0 : ∑ a : SkewIdx m, c p a • killingVec n m hm (skewBasis m a) p = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hc0]; simp
    rw [hsum0, sub_zero]
  exact ⟨F, hF_cd, hF_horiz, hFp⟩

-- 7. Upper bound, sharpness for 2 ≤ m < n, and exact boundary formulas

private lemma verticalProj_norm_sq_le {n m : ℕ} (hm : m ≤ n) {α r : ℝ} (hα : 0 < α)
    {p B V : Ambient n} (hp : InM n p) (hV : IsVerticalProj n m hm α r p B V)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hform : ∀ Z : Matrix (Fin m) (Fin m) ℝ, InSkew m Z →
      prodInner n α r B (killingVec n m hm Z p) = frob M (embedAlg n m hm Z)) :
    prodInner n α r V V ≤ (1 / α) * frob M M := by
  obtain ⟨⟨Z, hZ, rfl⟩, horth⟩ := hV
  have hself : prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) =
      frob M (embedAlg n m hm Z) := by
    have := horth Z hZ
    rw [prodInner_sub_left] at this
    linarith [hform Z hZ]
  have hlb : α * frob (embedAlg n m hm Z) (embedAlg n m hm Z) ≤
      prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) := by
    unfold prodInner killingVec
    dsimp only
    change α * _ ≤ α * frob (-(p.1 * embedAlg n m hm Z)) (-(p.1 * embedAlg n m hm Z)) +
      r ^ 2 * _
    rw [frob_neg_left, frob_neg_right, neg_neg, frob_mul_orth_left hp.1.1]
    linarith [mul_nonneg (sq_nonneg r) (dot_self_nonneg (embedAlg n m hm Z *ᵥ p.2))]
  have hcs := frob_cauchy_schwarz M (embedAlg n m hm Z)
  have hvv_nn := prodInner_self_nonneg (r := r) hα (killingVec n m hm Z p)
  have hM_nn := frob_self_nonneg M
  have hsq : (prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p)) ^ 2 ≤
      ((1 / α) * frob M M) *
        prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) := by
    calc (prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p)) ^ 2
        = (frob M (embedAlg n m hm Z)) ^ 2 := by rw [hself]
      _ ≤ frob M M * frob (embedAlg n m hm Z) (embedAlg n m hm Z) := hcs
      _ = ((1 / α) * frob M M) * (α * frob (embedAlg n m hm Z) (embedAlg n m hm Z)) := by
          field_simp [hα.ne']
      _ ≤ ((1 / α) * frob M M) *
          prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) :=
          mul_le_mul_of_nonneg_left hlb (by positivity)
  by_cases hv0 : prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) = 0
  · rw [hv0]; positivity
  · have hvpos : 0 < prodInner n α r (killingVec n m hm Z p) (killingVec n m hm Z p) :=
      lt_of_le_of_ne hvv_nn (Ne.symm hv0)
    nlinarith

private lemma real_curv_bound {α r x y : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 / (4 * α)) * x ^ 2 + (1 / r ^ 2) * y ^ 2 +
      (3 / 4) * ((1 / α) * (x + Real.sqrt 2 * y) ^ 2) ≤
      1 / r ^ 2 + 3 / (2 * α) := by
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩
  have hdiff : (1 / r ^ 2 + 3 / (2 * α)) * (x + y) ^ 2 -
      ((1 / (4 * α)) * x ^ 2 + (1 / r ^ 2) * y ^ 2 +
        (3 / 4) * ((1 / α) * (x + Real.sqrt 2 * y) ^ 2)) =
      (1 / r ^ 2 + 1 / (2 * α)) * x ^ 2 +
        (2 / r ^ 2 + (3 * (2 - Real.sqrt 2)) / (2 * α)) * (x * y) := by
    have hsq : (x + Real.sqrt 2 * y) ^ 2 = x ^ 2 + 2 * Real.sqrt 2 * (x * y) + 2 * y ^ 2 := by
      calc _ = x ^ 2 + 2 * Real.sqrt 2 * (x * y) + (Real.sqrt 2) ^ 2 * y ^ 2 := by ring
        _ = _ := by rw [hs2_sq]
    rw [hsq]; field_simp [hα.ne', hr.ne']; ring
  have hnn : 0 ≤ (1 / r ^ 2 + 1 / (2 * α)) * x ^ 2 +
      (2 / r ^ 2 + (3 * (2 - Real.sqrt 2)) / (2 * α)) * (x * y) :=
    add_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (mul_nonneg (add_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))
        (mul_nonneg hx hy))
  have hxy2 : (x + y) ^ 2 ≤ 1 := by nlinarith
  have hle1 : (1 / r ^ 2 + 3 / (2 * α)) * (x + y) ^ 2 ≤ 1 / r ^ 2 + 3 / (2 * α) := by
    nlinarith [show 0 ≤ 1 / r ^ 2 + 3 / (2 * α) by positivity]
  linarith

private lemma main_upper_bounds {n m : ℕ} (hm : m ≤ n) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {p U W V : Ambient n} (hp : InM n p) (hUW : IsOrthonormalHorizPair n m hm α r p U W)
    {Uf Wf : Ambient n → Ambient n}
    (hUh : IsHorizField n m hm α r Uf) (hWh : IsHorizField n m hm α r Wf)
    (hUd : DifferentiableAt ℝ Uf p) (hWd : DifferentiableAt ℝ Wf p)
    (hUp : Uf p = U) (hWp : Wf p = W)
    (hV : IsVerticalProj n m hm α r p (lieBracket n Uf Wf p) V) :
    prodInner n α r V V ≤ 2 / α ∧
      prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V ≤
        1 / r ^ 2 + 3 / (2 * α) := by
  set X₁ := p.1ᵀ * U.1
  set X₂ := p.1ᵀ * W.1
  set C := X₁ * X₂ - X₂ * X₁
  set M := -(α • C) + r ^ 2 • wedge U.2 W.2
  have hX₁ : InSkew n X₁ := hUW.1.1.1
  have hX₂ : InSkew n X₂ := hUW.2.1.1.1
  have hU_norm : α * frob X₁ X₁ + r ^ 2 * (U.2 ⬝ᵥ U.2) = 1 := by
    have := hUW.2.2.1
    unfold prodInner at this
    have hxx : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
    have h1 : frob U.1 U.1 = frob X₁ X₁ := by
      have : p.1 * X₁ = U.1 := by dsimp only [X₁]; rw [← Matrix.mul_assoc, hxx, one_mul]
      rw [← this, frob_mul_orth_left hp.1.1]
    change α * frob U.1 U.1 + r ^ 2 * (U.2 ⬝ᵥ U.2) = 1 at this
    rwa [h1] at this
  have hW_norm : α * frob X₂ X₂ + r ^ 2 * (W.2 ⬝ᵥ W.2) = 1 := by
    have := hUW.2.2.2.1
    unfold prodInner at this
    have hxx : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
    have h1 : frob W.1 W.1 = frob X₂ X₂ := by
      have : p.1 * X₂ = W.1 := by dsimp only [X₂]; rw [← Matrix.mul_assoc, hxx, one_mul]
      rw [← this, frob_mul_orth_left hp.1.1]
    change α * frob W.1 W.1 + r ^ 2 * (W.2 ⬝ᵥ W.2) = 1 at this
    rwa [h1] at this
  set a₁ := Real.sqrt (α * frob X₁ X₁)
  set a₂ := Real.sqrt (α * frob X₂ X₂)
  set b₁ := Real.sqrt (r ^ 2 * (U.2 ⬝ᵥ U.2))
  set b₂ := Real.sqrt (r ^ 2 * (W.2 ⬝ᵥ W.2))
  have ha₁_sq : a₁ ^ 2 = α * frob X₁ X₁ := Real.sq_sqrt (mul_nonneg hα.le (frob_self_nonneg _))
  have ha₂_sq : a₂ ^ 2 = α * frob X₂ X₂ := Real.sq_sqrt (mul_nonneg hα.le (frob_self_nonneg _))
  have hb₁_sq : b₁ ^ 2 = r ^ 2 * (U.2 ⬝ᵥ U.2) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (dot_self_nonneg _))
  have hb₂_sq : b₂ ^ 2 = r ^ 2 * (W.2 ⬝ᵥ W.2) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (dot_self_nonneg _))
  set x := a₁ * a₂
  set y := b₁ * b₂
  have hx_nn : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hy_nn : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hxy_le : x + y ≤ 1 := by
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂), ha₁_sq, ha₂_sq, hb₁_sq, hb₂_sq,
      hU_norm, hW_norm]
  have hC_le : α ^ 2 * frob C C ≤ x ^ 2 := by
    have hc := frob_comm_skew_le hX₁ hX₂
    have : x ^ 2 = (α * frob X₁ X₁) * (α * frob X₂ X₂) := by
      calc x ^ 2 = a₁ ^ 2 * a₂ ^ 2 := by ring
        _ = _ := by rw [ha₁_sq, ha₂_sq]
    nlinarith
  have hWedge_le : r ^ 4 * frob (wedge U.2 W.2) (wedge U.2 W.2) ≤ 2 * y ^ 2 := by
    have hw := frob_wedge_le U.2 W.2
    have hy2 : y ^ 2 = r ^ 4 * (U.2 ⬝ᵥ U.2 * (W.2 ⬝ᵥ W.2)) := by
      calc y ^ 2 = b₁ ^ 2 * b₂ ^ 2 := by ring
        _ = (r ^ 2 * (U.2 ⬝ᵥ U.2)) * (r ^ 2 * (W.2 ⬝ᵥ W.2)) := by rw [hb₁_sq, hb₂_sq]
        _ = _ := by ring
    rw [hy2]
    calc r ^ 4 * frob (wedge U.2 W.2) (wedge U.2 W.2)
        ≤ r ^ 4 * (2 * (U.2 ⬝ᵥ U.2 * (W.2 ⬝ᵥ W.2))) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hM_le : frob M M ≤ (x + Real.sqrt 2 * y) ^ 2 := by
    have htri := frob_triangle_sqrt (-(α • C)) (r ^ 2 • wedge U.2 W.2)
    have h1 : frob (-(α • C)) (-(α • C)) = α ^ 2 * frob C C := by
      rw [frob_neg_left, frob_neg_right, neg_neg, frob_smul_left, frob_smul_right]; ring
    have h2 : frob (r ^ 2 • wedge U.2 W.2) (r ^ 2 • wedge U.2 W.2) =
        r ^ 4 * frob (wedge U.2 W.2) (wedge U.2 W.2) := by
      rw [frob_smul_left, frob_smul_right]; ring
    have hs1 : Real.sqrt (frob (-(α • C)) (-(α • C))) ≤ x := by
      rw [h1]; exact Real.sqrt_le_iff.2 ⟨hx_nn, hC_le⟩
    have hs2 : Real.sqrt (frob (r ^ 2 • wedge U.2 W.2) (r ^ 2 • wedge U.2 W.2)) ≤
        Real.sqrt 2 * y := by
      rw [h2]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc r ^ 4 * frob (wedge U.2 W.2) (wedge U.2 W.2) ≤ 2 * y ^ 2 := hWedge_le
        _ = (Real.sqrt 2) ^ 2 * y ^ 2 := by rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        _ = (Real.sqrt 2 * y) ^ 2 := by ring
    have hsum : Real.sqrt (frob M M) ≤ x + Real.sqrt 2 * y := htri.trans (add_le_add hs1 hs2)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
    simpa [← sq, Real.sq_sqrt (frob_self_nonneg M)] using hsq
  have hV_le_M : prodInner n α r V V ≤ (1 / α) * frob M M :=
    verticalProj_norm_sq_le hm hα hp hV M fun Z hZ =>
      oneill_inner_formula hm α r hp hUW.1.1 hUW.2.1.1 hUh hWh hUd hWd hUp hWp hZ
  have hV_xy : prodInner n α r V V ≤ (1 / α) * (x + Real.sqrt 2 * y) ^ 2 :=
    hV_le_M.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))
  have hs2_gt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb_V : prodInner n α r V V ≤ 2 / α := by
    have hlin : x + Real.sqrt 2 * y ≤ Real.sqrt 2 * (x + y) := by nlinarith
    have hsq : (x + Real.sqrt 2 * y) ^ 2 ≤ 2 * (x + y) ^ 2 := by
      calc (x + Real.sqrt 2 * y) ^ 2 ≤ (Real.sqrt 2 * (x + y)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlin 2
        _ = 2 * (x + y) ^ 2 := by rw [mul_pow, hs2_sq]
    have hxy2 : (x + y) ^ 2 ≤ 1 := by nlinarith
    calc prodInner n α r V V ≤ (1 / α) * (x + Real.sqrt 2 * y) ^ 2 := hV_xy
      _ ≤ (1 / α) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / α := by ring
  refine ⟨hb_V, ?_⟩
  have hKM_le : prodSectCurv n α r p U W ≤ (1 / (4 * α)) * x ^ 2 + (1 / r ^ 2) * y ^ 2 := by
    unfold prodSectCurv
    change (α / 4) * frob C C + _ ≤ _
    have h1 : (α / 4) * frob C C ≤ (1 / (4 * α)) * x ^ 2 := by
      have : (α / 4) * frob C C = (1 / (4 * α)) * (α ^ 2 * frob C C) := by
        field_simp [hα.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hC_le (by positivity)
    have h2 : r ^ 2 * ((U.2 ⬝ᵥ U.2) * (W.2 ⬝ᵥ W.2) - (U.2 ⬝ᵥ W.2) ^ 2) ≤ (1 / r ^ 2) * y ^ 2 := by
      have hy2 : y ^ 2 = r ^ 4 * ((U.2 ⬝ᵥ U.2) * (W.2 ⬝ᵥ W.2)) := by
        calc y ^ 2 = b₁ ^ 2 * b₂ ^ 2 := by ring
          _ = (r ^ 2 * (U.2 ⬝ᵥ U.2)) * (r ^ 2 * (W.2 ⬝ᵥ W.2)) := by rw [hb₁_sq, hb₂_sq]
          _ = _ := by ring
      rw [hy2]
      have hsimp : (1 / r ^ 2) * (r ^ 4 * ((U.2 ⬝ᵥ U.2) * (W.2 ⬝ᵥ W.2))) =
          r ^ 2 * ((U.2 ⬝ᵥ U.2) * (W.2 ⬝ᵥ W.2)) := by field_simp [hr.ne']
      rw [hsimp]
      nlinarith [sq_nonneg (U.2 ⬝ᵥ W.2), sq_nonneg r]
    linarith
  linarith [hKM_le, hV_xy, real_curv_bound hα hr hx_nn hy_nn hxy_le]

-- 8. Extension-independence, sharpness (2 ≤ m < n), boundary cases (m ≤ 1, m = n), main theorem

private lemma verticalProj_ext_indep {n m : ℕ} (hm : m ≤ n) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {p U W V₁ V₂ : Ambient n} (hp : InM n p) (hU : IsTangent n p U) (hW : IsTangent n p W)
    {U₁ W₁ U₂ W₂ : Ambient n → Ambient n}
    (hU₁h : IsHorizField n m hm α r U₁) (hW₁h : IsHorizField n m hm α r W₁)
    (hU₂h : IsHorizField n m hm α r U₂) (hW₂h : IsHorizField n m hm α r W₂)
    (hU₁d : DifferentiableAt ℝ U₁ p) (hW₁d : DifferentiableAt ℝ W₁ p)
    (hU₂d : DifferentiableAt ℝ U₂ p) (hW₂d : DifferentiableAt ℝ W₂ p)
    (hU₁p : U₁ p = U) (hW₁p : W₁ p = W) (hU₂p : U₂ p = U) (hW₂p : W₂ p = W)
    (hV₁ : IsVerticalProj n m hm α r p (lieBracket n U₁ W₁ p) V₁)
    (hV₂ : IsVerticalProj n m hm α r p (lieBracket n U₂ W₂ p) V₂) :
    V₁ = V₂ := by
  have hV₂' : IsVerticalProj n m hm α r p (lieBracket n U₁ W₁ p) V₂ := by
    refine ⟨hV₂.1, fun Z hZ => ?_⟩
    have hf1 := oneill_inner_formula hm α r hp hU hW hU₁h hW₁h hU₁d hW₁d hU₁p hW₁p hZ
    have hf2 := oneill_inner_formula hm α r hp hU hW hU₂h hW₂h hU₂d hW₂d hU₂p hW₂p hZ
    have h2 := hV₂.2 Z hZ
    rw [prodInner_sub_left] at h2 ⊢
    linarith
  exact (exists_unique_verticalProj hm hα hr hp (lieBracket n U₁ W₁ p)).unique hV₁ hV₂'

private lemma sharpness_proper {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) {α r : ℝ}
    (hα : 0 < α) (hr : 0 < r) :
    ∃ (p U W : Ambient n) (Uf Wf : Ambient n → Ambient n) (V : Ambient n),
      InM n p ∧ IsOrthonormalHorizPair n m hmn.le α r p U W ∧
      ContDiff ℝ (⊤ : ℕ∞) Uf ∧ IsHorizField n m hmn.le α r Uf ∧ Uf p = U ∧
      ContDiff ℝ (⊤ : ℕ∞) Wf ∧ IsHorizField n m hmn.le α r Wf ∧ Wf p = W ∧
      IsVerticalProj n m hmn.le α r p (lieBracket n Uf Wf p) V ∧
      prodInner n α r V V = 2 / α ∧
      prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V =
        1 / r ^ 2 + 3 / (2 * α) := by
  have hm : m ≤ n := hmn.le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
  have h02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₀, i₂] at this; omega
  have h12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
  let y : Fin n → ℝ := Pi.single i₀ 1
  let v₁ : Fin n → ℝ := r⁻¹ • Pi.single i₁ 1
  let v₂ : Fin n → ℝ := r⁻¹ • Pi.single i₂ 1
  let p : Ambient n := (1, y)
  let U : Ambient n := (0, v₁)
  let W : Ambient n := (0, v₂)
  have hp : InM n p := by
    refine ⟨⟨by simp [p], by simp [p]⟩, ?_⟩
    simp [InSphere, p, y, dotProduct, Pi.single_apply]
  have hdot_single : ∀ a b : Fin n,
      (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single b 1 = if a = b then 1 else 0 := fun a b => by
    simp only [dotProduct, Pi.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
  have hZy : ∀ Z : Matrix (Fin m) (Fin m) ℝ, embedAlg n m hm Z *ᵥ y = 0 := fun Z => by
    ext i
    simp only [Matrix.mulVec, dotProduct, y, Pi.single_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single i₀]
    · have : ¬ (n - m ≤ i₀.1) := by simp [i₀]; omega
      simp [embedAlg, this]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hU_horiz : IsHorizontal n m hm α r p U := by
    refine ⟨⟨by simp [InSkew, U, p], ?_⟩, fun Z _ => ?_⟩
    · change v₁ ⬝ᵥ y = 0
      dsimp only [v₁, y]
      rw [smul_dotProduct, hdot_single i₁ i₀, if_neg h01.symm, smul_zero]
    · change α * frob 0 (-(p.1 * embedAlg n m hm Z)) +
          r ^ 2 * (v₁ ⬝ᵥ (embedAlg n m hm Z *ᵥ y)) = 0
      rw [hZy Z, dotProduct_zero, mul_zero, add_zero]; simp [frob]
  have hW_horiz : IsHorizontal n m hm α r p W := by
    refine ⟨⟨by simp [InSkew, W, p], ?_⟩, fun Z _ => ?_⟩
    · change v₂ ⬝ᵥ y = 0
      dsimp only [v₂, y]
      rw [smul_dotProduct, hdot_single i₂ i₀, if_neg h02.symm, smul_zero]
    · change α * frob 0 (-(p.1 * embedAlg n m hm Z)) +
          r ^ 2 * (v₂ ⬝ᵥ (embedAlg n m hm Z *ᵥ y)) = 0
      rw [hZy Z, dotProduct_zero, mul_zero, add_zero]; simp [frob]
  have hv1_sq : v₁ ⬝ᵥ v₁ = r⁻¹ ^ 2 := by
    dsimp only [v₁]
    rw [smul_dotProduct, dotProduct_smul, hdot_single i₁ i₁, if_pos rfl, smul_eq_mul,
      smul_eq_mul]; ring
  have hv2_sq : v₂ ⬝ᵥ v₂ = r⁻¹ ^ 2 := by
    dsimp only [v₂]
    rw [smul_dotProduct, dotProduct_smul, hdot_single i₂ i₂, if_pos rfl, smul_eq_mul,
      smul_eq_mul]; ring
  have hv12 : v₁ ⬝ᵥ v₂ = 0 := by
    dsimp only [v₁, v₂]
    rw [smul_dotProduct, dotProduct_smul, hdot_single i₁ i₂, if_neg h12, smul_zero, smul_zero]
  have hUW : IsOrthonormalHorizPair n m hm α r p U W := by
    refine ⟨hU_horiz, hW_horiz, ?_, ?_, ?_⟩
    · simp [prodInner, U, hv1_sq]; field_simp [hr.ne']
    · simp [prodInner, W, hv2_sq]; field_simp [hr.ne']
    · simp [prodInner, U, W, hv12]
  obtain ⟨Uf, hUf_cd, hUf_h, hUf_p⟩ := exists_smooth_horiz_ext hm hα hp hU_horiz
  obtain ⟨Wf, hWf_cd, hWf_h, hWf_p⟩ := exists_smooth_horiz_ext hm hα hp hW_horiz
  let a₁ : Fin m := ⟨m - 2, by omega⟩
  let a₂ : Fin m := ⟨m - 1, by omega⟩
  have ha_lt : a₁ < a₂ := by show m - 2 < m - 1; omega
  let k₀ : SkewIdx m := ⟨(a₁, a₂), ha_lt⟩
  let Z₀ : Matrix (Fin m) (Fin m) ℝ := α⁻¹ • skewBasis m k₀
  have hZ₀_skew : InSkew m Z₀ := by
    unfold InSkew Z₀; rw [Matrix.transpose_smul, skewBasis_skew, smul_neg]
  have hemb_k₀ : embedAlg n m hm (skewBasis m k₀) =
      r ^ 2 • wedge v₁ v₂ := by
    ext i j
    have hi₁ : n - m + a₁.1 = i₁.1 := by simp [a₁, i₁]; omega
    have hi₂ : n - m + a₂.1 = i₂.1 := by simp [a₂, i₂]; omega
    simp only [embedAlg, skewBasis, k₀, Matrix.smul_apply, smul_eq_mul, wedge, v₁, v₂,
      Pi.smul_apply, Pi.single_apply]
    by_cases h1 : i = i₁ ∧ j = i₂
    · rcases h1 with ⟨rfl, rfl⟩
      have hge1 : n - m ≤ i₁.1 := by simp [i₁]; omega
      have hge2 : n - m ≤ i₂.1 := by simp [i₂]; omega
      have he1 : (⟨i₁.1 - (n - m), by omega⟩ : Fin m) = a₁ := Fin.ext (by simp [i₁, a₁]; omega)
      have he2 : (⟨i₂.1 - (n - m), by omega⟩ : Fin m) = a₂ := Fin.ext (by simp [i₂, a₂]; omega)
      simp only [hge1, hge2, ↓reduceDIte, he1, he2, and_self, ↓reduceIte, h12, h12.symm]
      field_simp [hr.ne']; ring
    · by_cases h2 : i = i₂ ∧ j = i₁
      · rcases h2 with ⟨rfl, rfl⟩
        have hge1 : n - m ≤ i₁.1 := by simp [i₁]; omega
        have hge2 : n - m ≤ i₂.1 := by simp [i₂]; omega
        have he1 : (⟨i₁.1 - (n - m), by omega⟩ : Fin m) = a₁ := Fin.ext (by simp [i₁, a₁]; omega)
        have he2 : (⟨i₂.1 - (n - m), by omega⟩ : Fin m) = a₂ := Fin.ext (by simp [i₂, a₂]; omega)
        have hne_a : a₂ ≠ a₁ := ha_lt.ne'
        simp only [hge1, hge2, ↓reduceDIte, he1, he2, hne_a, false_and, and_self, ↓reduceIte,
          h12, h12.symm]
        field_simp [hr.ne']; ring
      · have hR : r ^ 2 * (r⁻¹ * (if i = i₁ then (1 : ℝ) else 0) *
              (r⁻¹ * if j = i₂ then 1 else 0) -
            r⁻¹ * (if i = i₂ then 1 else 0) * (r⁻¹ * if j = i₁ then 1 else 0)) = 0 := by
          by_cases hi1 : i = i₁ <;> by_cases hj2 : j = i₂ <;>
            by_cases hi2 : i = i₂ <;> by_cases hj1 : j = i₁ <;>
            simp_all
        rw [hR]
        by_cases hgi : n - m ≤ i.1
        · by_cases hgj : n - m ≤ j.1
          · simp only [hgi, hgj, ↓reduceDIte]
            have hn1 : ¬ ((⟨i.1 - (n - m), by omega⟩ : Fin m) = a₁ ∧
                (⟨j.1 - (n - m), by omega⟩ : Fin m) = a₂) := fun ⟨ea, eb⟩ => h1
              ⟨Fin.ext (by have := congrArg Fin.val ea; simp [a₁, i₁] at this ⊢; omega),
               Fin.ext (by have := congrArg Fin.val eb; simp [a₂, i₂] at this ⊢; omega)⟩
            have hn2 : ¬ ((⟨i.1 - (n - m), by omega⟩ : Fin m) = a₂ ∧
                (⟨j.1 - (n - m), by omega⟩ : Fin m) = a₁) := fun ⟨ea, eb⟩ => h2
              ⟨Fin.ext (by have := congrArg Fin.val ea; simp [a₂, i₂] at this ⊢; omega),
               Fin.ext (by have := congrArg Fin.val eb; simp [a₁, i₁] at this ⊢; omega)⟩
            simp [hn1, hn2]
          · simp [hgi, hgj]
        · simp [hgi]
  let V : Ambient n := killingVec n m hm Z₀ p
  have hV_proj : IsVerticalProj n m hm α r p (lieBracket n Uf Wf p) V := by
    refine ⟨⟨Z₀, hZ₀_skew, rfl⟩, fun Z hZ => ?_⟩
    rw [prodInner_sub_left,
      oneill_inner_formula hm α r hp hU_horiz.1 hW_horiz.1 hUf_h hWf_h
        (hUf_cd.differentiable (by simp) p) (hWf_cd.differentiable (by simp) p) hUf_p hWf_p hZ]
    have hV_ip : prodInner n α r V (killingVec n m hm Z p) =
        frob (r ^ 2 • wedge v₁ v₂) (embedAlg n m hm Z) := by
      simp only [V, prodInner, killingVec, p, one_mul, hZy, dotProduct_zero, mul_zero, add_zero]
      change α * frob (-(embedAlg n m hm Z₀)) (-(embedAlg n m hm Z)) = _
      rw [frob_neg_left, frob_neg_right, neg_neg, show Z₀ = α⁻¹ • skewBasis m k₀ from rfl,
        embedAlg_smul, hemb_k₀, frob_smul_left]
      field_simp [hα.ne']
    rw [hV_ip]
    have hM0 : -(α • ((p.1ᵀ * U.1) * (p.1ᵀ * W.1) - (p.1ᵀ * W.1) * (p.1ᵀ * U.1))) +
        r ^ 2 • wedge U.2 W.2 = r ^ 2 • wedge v₁ v₂ := by simp [U, W]
    rw [hM0, sub_self]
  have hV_sq : prodInner n α r V V = 2 / α := by
    simp only [V, prodInner, killingVec, p, one_mul, hZy, dotProduct_zero, mul_zero, add_zero]
    change α * frob (-(embedAlg n m hm Z₀)) (-(embedAlg n m hm Z₀)) = _
    rw [frob_neg_left, frob_neg_right, neg_neg, frob_embedAlg_self_eq]
    have hfk : frob (skewBasis m k₀) (skewBasis m k₀) = 2 := by
      rw [frob_skewBasis_of_skew k₀ (skewBasis_skew m k₀)]
      simp [skewBasis]
    dsimp only [Z₀]
    rw [frob_smul_left, frob_smul_right, hfk]
    field_simp [hα.ne']
  have hK_eq : prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V =
      1 / r ^ 2 + 3 / (2 * α) := by
    rw [hV_sq]
    simp only [prodSectCurv, U, W, sub_self, Matrix.transpose_zero,
      Matrix.trace_zero, mul_zero, zero_add, hv1_sq, hv2_sq, hv12]
    field_simp [hα.ne', hr.ne']
    ring
  exact ⟨p, U, W, Uf, Wf, V, hp, hUW, hUf_cd, hUf_h, hUf_p, hWf_cd, hWf_h, hWf_p,
    hV_proj, hV_sq, hK_eq⟩

private lemma boundary_small_m {n m : ℕ} (hm1 : m ≤ 1) (hm : m ≤ n) {α r : ℝ}
    {p B V : Ambient n} (hV : IsVerticalProj n m hm α r p B V) :
    prodInner n α r V V = 0 := by
  obtain ⟨⟨Z, hZ, rfl⟩, _⟩ := hV
  have hZ0 : Z = 0 := by
    ext i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    have := congrFun (congrFun hZ i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp only [Matrix.zero_apply]
    linarith
  rw [hZ0, killingVec_zero]
  simp [prodInner]

private lemma wedge_mul_wedge_perp {n : ℕ} {y v₁ v₂ : Fin n → ℝ}
    (hy : y ⬝ᵥ y = 1) (h1 : v₁ ⬝ᵥ y = 0) (h2 : v₂ ⬝ᵥ y = 0) (h12 : v₁ ⬝ᵥ v₂ = 0) :
    wedge v₁ y * wedge v₂ y - wedge v₂ y * wedge v₁ y = -(wedge v₁ v₂) := by
  have hy1 : y ⬝ᵥ v₁ = 0 := by rwa [dotProduct_comm]
  have hy2 : y ⬝ᵥ v₂ = 0 := by rwa [dotProduct_comm]
  have h21 : v₂ ⬝ᵥ v₁ = 0 := by rwa [dotProduct_comm]
  have hprod : ∀ a b : Fin n → ℝ, a ⬝ᵥ y = 0 → y ⬝ᵥ b = 0 → a ⬝ᵥ b = 0 →
      (wedge a y * wedge b y) = fun i j => -(a i * b j) := fun a b ha hb hab => by
    ext i j
    simp only [Matrix.mul_apply, wedge, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have t1 : ∑ k : Fin n, a i * y k * (b k * y j) = (a i * y j) * (y ⬝ᵥ b) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have t2 : ∑ k : Fin n, a i * y k * (y k * b j) = (a i * b j) * (y ⬝ᵥ y) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have t3 : ∑ k : Fin n, y i * a k * (b k * y j) = (y i * y j) * (a ⬝ᵥ b) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have t4 : ∑ k : Fin n, y i * a k * (y k * b j) = (y i * b j) * (a ⬝ᵥ y) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [t1, t2, t3, t4, hy, ha, hb, hab]; ring
  rw [hprod v₁ v₂ h1 hy2 h12, hprod v₂ v₁ h2 hy1 h21]
  ext i j; change -(v₁ i * v₂ j) - -(v₂ i * v₁ j) = -(v₁ i * v₂ j - v₂ i * v₁ j); ring

private lemma boundary_full_m {n : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {p U W V : Ambient n} (hp : InM n p) (hUW : IsOrthonormalHorizPair n n le_rfl α r p U W)
    {Uf Wf : Ambient n → Ambient n}
    (hUh : IsHorizField n n le_rfl α r Uf) (hWh : IsHorizField n n le_rfl α r Wf)
    (hUd : DifferentiableAt ℝ Uf p) (hWd : DifferentiableAt ℝ Wf p)
    (hUp : Uf p = U) (hWp : Wf p = W)
    (hV : IsVerticalProj n n le_rfl α r p (lieBracket n Uf Wf p) V) :
    prodInner n α r V V = (4 * α + r ^ 2) ^ 2 / (2 * α * (2 * α + r ^ 2) ^ 2) ∧
      prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V =
        1 / r ^ 2 + 1 / (2 * α) := by
  set X₁ := p.1ᵀ * U.1
  set X₂ := p.1ᵀ * W.1
  have hxx : p.1 * p.1ᵀ = 1 := mul_eq_one_comm.1 hp.1.1
  have hhoriz_X : ∀ {u : Ambient n}, IsHorizontal n n le_rfl α r p u →
      p.1ᵀ * u.1 = (r ^ 2 / (2 * α)) • wedge u.2 p.2 := fun {u} hu => by
    set X := p.1ᵀ * u.1
    set D := X - (r ^ 2 / (2 * α)) • wedge u.2 p.2
    have hD_skew : InSkew n D := by
      unfold InSkew D
      dsimp only [X]
      rw [Matrix.transpose_sub, Matrix.transpose_smul, hu.1.1, wedge_skew, smul_neg]; abel
    have horth := hu.2 D hD_skew
    have hpu : p.1 * X = u.1 := by dsimp only [X]; rw [← Matrix.mul_assoc, hxx, one_mul]
    have h1 : prodInner n α r u (killingVec n n le_rfl D p) =
        -(α * frob X D) + (r ^ 2 / 2) * frob (wedge u.2 p.2) D := by
      unfold prodInner killingVec
      dsimp only
      rw [embedAlg_eq_self_of_eq, frob_wedge_skew u.2 p.2 hD_skew]
      change α * frob u.1 (-(p.1 * D)) + _ = _
      rw [← hpu, ← Matrix.mul_neg, frob_mul_orth_left hp.1.1, frob_neg_right]; ring
    rw [h1] at horth
    have hf0 : frob D D = 0 := by
      have : α * frob D D = α * frob X D - (r ^ 2 / 2) * frob (wedge u.2 p.2) D := by
        dsimp only [D]
        rw [frob_sub_left, frob_smul_left]; field_simp [hα.ne']
      have : α * frob D D = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hα.ne'
    exact sub_eq_zero.1 (frob_self_eq_zero hf0)
  have hX₁ : X₁ = (r ^ 2 / (2 * α)) • wedge U.2 p.2 := hhoriz_X hUW.1
  have hX₂ : X₂ = (r ^ 2 / (2 * α)) • wedge W.2 p.2 := hhoriz_X hUW.2.1
  have hfw_ip : ∀ a b : Fin n → ℝ, a ⬝ᵥ p.2 = 0 → b ⬝ᵥ p.2 = 0 →
      frob (wedge a p.2) (wedge b p.2) = 2 * (a ⬝ᵥ b) := fun a b ha hb => by
    rw [frob_wedge_skew a p.2 (wedge_skew b p.2)]
    have hw : wedge b p.2 *ᵥ p.2 = b := by
      ext i
      simp only [Matrix.mulVec, dotProduct, wedge, sub_mul, Finset.sum_sub_distrib]
      have s1 : ∑ j : Fin n, b i * p.2 j * p.2 j = b i * (p.2 ⬝ᵥ p.2) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have s2 : ∑ j : Fin n, p.2 i * b j * p.2 j = p.2 i * (b ⬝ᵥ p.2) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [s1, s2, hp.2, hb]; ring
    rw [hw]
  have hpair_ip : ∀ {u w : Ambient n}, IsHorizontal n n le_rfl α r p u →
      IsHorizontal n n le_rfl α r p w →
      prodInner n α r u w = (r ^ 2 * (2 * α + r ^ 2) / (2 * α)) * (u.2 ⬝ᵥ w.2) :=
    fun {u w} hu hw => by
    have hpu : p.1 * (p.1ᵀ * u.1) = u.1 := by rw [← Matrix.mul_assoc, hxx, one_mul]
    have hpw : p.1 * (p.1ᵀ * w.1) = w.1 := by rw [← Matrix.mul_assoc, hxx, one_mul]
    unfold prodInner
    change α * frob u.1 w.1 + _ = _
    rw [← hpu, ← hpw, frob_mul_orth_left hp.1.1, hhoriz_X hu, hhoriz_X hw,
      frob_smul_left, frob_smul_right, hfw_ip u.2 w.2 hu.1.2 hw.1.2]
    field_simp [hα.ne']; ring
  have hpos_f : 0 < r ^ 2 * (2 * α + r ^ 2) / (2 * α) := by positivity
  have h2ar_ne : 2 * α + r ^ 2 ≠ 0 := by positivity
  have hv1_sq : U.2 ⬝ᵥ U.2 = 2 * α / (r ^ 2 * (2 * α + r ^ 2)) := by
    have := hUW.2.2.1; rw [hpair_ip hUW.1 hUW.1] at this
    field_simp [hα.ne', hr.ne', h2ar_ne] at this ⊢; linarith
  have hv2_sq : W.2 ⬝ᵥ W.2 = 2 * α / (r ^ 2 * (2 * α + r ^ 2)) := by
    have := hUW.2.2.2.1; rw [hpair_ip hUW.2.1 hUW.2.1] at this
    field_simp [hα.ne', hr.ne', h2ar_ne] at this ⊢; linarith
  have hv12 : U.2 ⬝ᵥ W.2 = 0 := by
    have := hUW.2.2.2.2; rw [hpair_ip hUW.1 hUW.2.1] at this
    exact (mul_eq_zero.1 this).resolve_left hpos_f.ne'
  have hC_eq : X₁ * X₂ - X₂ * X₁ = -((r ^ 2 / (2 * α)) ^ 2 • wedge U.2 W.2) := by
    rw [hX₁, hX₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, ← smul_sub,
      wedge_mul_wedge_perp hp.2 hUW.1.1.2 hUW.2.1.1.2 hv12, smul_neg, ← sq]
  set c₀ := r ^ 2 * (4 * α + r ^ 2) / (4 * α ^ 2)
  let Z₀ : Matrix (Fin n) (Fin n) ℝ := c₀ • wedge U.2 W.2
  have hZ₀_skew : InSkew n Z₀ := by
    unfold InSkew Z₀; rw [Matrix.transpose_smul, wedge_skew, smul_neg]
  have hZ₀_y : Z₀ *ᵥ p.2 = 0 := by
    change (c₀ • wedge U.2 W.2) *ᵥ p.2 = 0
    rw [smul_mulVec]
    have hwy : wedge U.2 W.2 *ᵥ p.2 = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, wedge, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      have s1 : ∑ j : Fin n, U.2 i * W.2 j * p.2 j = U.2 i * (W.2 ⬝ᵥ p.2) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have s2 : ∑ j : Fin n, W.2 i * U.2 j * p.2 j = W.2 i * (U.2 ⬝ᵥ p.2) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [s1, s2, hUW.1.1.2, hUW.2.1.1.2]; ring
    rw [hwy, smul_zero]
  have hV_eq : V = killingVec n n le_rfl Z₀ p := by
    have hV₀ : IsVerticalProj n n le_rfl α r p (lieBracket n Uf Wf p)
        (killingVec n n le_rfl Z₀ p) := by
      refine ⟨⟨Z₀, hZ₀_skew, rfl⟩, fun Z hZ => ?_⟩
      rw [prodInner_sub_left,
        oneill_inner_formula le_rfl α r hp hUW.1.1 hUW.2.1.1 hUh hWh hUd hWd hUp hWp hZ,
        embedAlg_eq_self_of_eq]
      have hL : -(α • (X₁ * X₂ - X₂ * X₁)) + r ^ 2 • wedge U.2 W.2 = α • Z₀ := by
        rw [hC_eq, smul_neg, neg_neg, smul_smul, ← add_smul]
        show _ • wedge U.2 W.2 = α • (c₀ • wedge U.2 W.2)
        rw [smul_smul]; congr 1; dsimp only [c₀]; field_simp [hα.ne']; ring
      rw [hL]
      have hR : prodInner n α r (killingVec n n le_rfl Z₀ p) (killingVec n n le_rfl Z p) =
          frob (α • Z₀) Z := by
        unfold prodInner killingVec; dsimp only
        rw [embedAlg_eq_self_of_eq, embedAlg_eq_self_of_eq, hZ₀_y, zero_dotProduct, mul_zero,
          add_zero]
        change α * frob (-(p.1 * Z₀)) (-(p.1 * Z)) = _
        rw [frob_neg_left, frob_neg_right, neg_neg, frob_mul_orth_left hp.1.1]
        exact (frob_smul_left α Z₀ Z).symm
      rw [hR, sub_self]
    exact (exists_unique_verticalProj le_rfl hα hr hp (lieBracket n Uf Wf p)).unique hV hV₀
  have hfw_self : frob (wedge U.2 W.2) (wedge U.2 W.2) =
      2 * (2 * α / (r ^ 2 * (2 * α + r ^ 2))) ^ 2 := by
    rw [frob_wedge_self, hv1_sq, hv2_sq, hv12]; ring
  have hV_sq : prodInner n α r V V = (4 * α + r ^ 2) ^ 2 / (2 * α * (2 * α + r ^ 2) ^ 2) := by
    rw [hV_eq]
    unfold prodInner killingVec; dsimp only
    rw [embedAlg_eq_self_of_eq, hZ₀_y, zero_dotProduct, mul_zero, add_zero]
    change α * frob (-(p.1 * Z₀)) (-(p.1 * Z₀)) = _
    rw [frob_neg_left, frob_neg_right, neg_neg, frob_mul_orth_left hp.1.1]
    dsimp only [Z₀]
    rw [frob_smul_left, frob_smul_right, hfw_self]
    dsimp only [c₀]
    field_simp [hα.ne', hr.ne', h2ar_ne]
    ring
  refine ⟨hV_sq, ?_⟩
  rw [hV_sq]
  unfold prodSectCurv
  change ((α / 4) * frob (X₁ * X₂ - X₂ * X₁) (X₁ * X₂ - X₂ * X₁) + _) + _ = _
  rw [hC_eq, frob_neg_left, frob_neg_right, neg_neg, frob_smul_left, frob_smul_right,
    hfw_self, hv1_sq, hv2_sq, hv12]
  field_simp [hα.ne', hr.ne', h2ar_ne]
  ring

private lemma solve_mo_474252 :
    ∀ (n m : ℕ) (hm : m ≤ n) (α r : ℝ), 0 < α → 0 < r →
      (∀ (p : Ambient n) (g : ℝ → Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ),
        g 0 = 1 → HasDerivAt g Z 0 → InSkew m Z →
        HasDerivAt (fun t => groupAction n m hm (g t) p) (killingVec n m hm Z p) 0) ∧
      (∀ (p U : Ambient n), InM n p → IsHorizontal n m hm α r p U →
        ∃ F : Ambient n → Ambient n,
          ContDiff ℝ (⊤ : ℕ∞) F ∧ IsHorizField n m hm α r F ∧ F p = U) ∧
      (∀ (p B : Ambient n), InM n p →
        ∃! V : Ambient n, IsVerticalProj n m hm α r p B V) ∧
      (∀ (p U W V₁ V₂ : Ambient n) (U₁ W₁ U₂ W₂ : Ambient n → Ambient n),
        InM n p → IsTangent n p U → IsTangent n p W →
        IsHorizField n m hm α r U₁ → IsHorizField n m hm α r W₁ →
        IsHorizField n m hm α r U₂ → IsHorizField n m hm α r W₂ →
        DifferentiableAt ℝ U₁ p → DifferentiableAt ℝ W₁ p →
        DifferentiableAt ℝ U₂ p → DifferentiableAt ℝ W₂ p →
        U₁ p = U → W₁ p = W → U₂ p = U → W₂ p = W →
        IsVerticalProj n m hm α r p (lieBracket n U₁ W₁ p) V₁ →
        IsVerticalProj n m hm α r p (lieBracket n U₂ W₂ p) V₂ →
        V₁ = V₂) ∧
      (∀ (p U W V : Ambient n) (Uf Wf : Ambient n → Ambient n),
        InM n p → IsOrthonormalHorizPair n m hm α r p U W →
        IsHorizField n m hm α r Uf → IsHorizField n m hm α r Wf →
        DifferentiableAt ℝ Uf p → DifferentiableAt ℝ Wf p →
        Uf p = U → Wf p = W →
        IsVerticalProj n m hm α r p (lieBracket n Uf Wf p) V →
        prodInner n α r V V ≤ 2 / α ∧
          prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V ≤
            1 / r ^ 2 + 3 / (2 * α)) ∧
      (2 ≤ m → m < n →
        ∃ (p U W : Ambient n) (Uf Wf : Ambient n → Ambient n) (V : Ambient n),
          InM n p ∧ IsOrthonormalHorizPair n m hm α r p U W ∧
          ContDiff ℝ (⊤ : ℕ∞) Uf ∧ IsHorizField n m hm α r Uf ∧ Uf p = U ∧
          ContDiff ℝ (⊤ : ℕ∞) Wf ∧ IsHorizField n m hm α r Wf ∧ Wf p = W ∧
          IsVerticalProj n m hm α r p (lieBracket n Uf Wf p) V ∧
          prodInner n α r V V = 2 / α ∧
          prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V =
            1 / r ^ 2 + 3 / (2 * α)) ∧
      (m ≤ 1 → ∀ (p B V : Ambient n),
        IsVerticalProj n m hm α r p B V → prodInner n α r V V = 0) ∧
      (m = n → ∀ (p U W V : Ambient n) (Uf Wf : Ambient n → Ambient n),
        InM n p → IsOrthonormalHorizPair n m hm α r p U W →
        IsHorizField n m hm α r Uf → IsHorizField n m hm α r Wf →
        DifferentiableAt ℝ Uf p → DifferentiableAt ℝ Wf p →
        Uf p = U → Wf p = W →
        IsVerticalProj n m hm α r p (lieBracket n Uf Wf p) V →
        prodInner n α r V V = (4 * α + r ^ 2) ^ 2 / (2 * α * (2 * α + r ^ 2) ^ 2) ∧
          prodSectCurv n α r p U W + (3 / 4) * prodInner n α r V V =
            1 / r ^ 2 + 1 / (2 * α)) := by
  intro n m hm α r hα hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p g Z hg0 hgd hZ
    exact hasDerivAt_groupAction hm hg0 hgd hZ p
  · intro p U hp hU
    exact exists_smooth_horiz_ext hm hα hp hU
  · intro p B hp
    exact exists_unique_verticalProj hm hα hr hp B
  · intro p U W V₁ V₂ U₁ W₁ U₂ W₂ hp hU hW hU₁h hW₁h hU₂h hW₂h hU₁d hW₁d hU₂d hW₂d
      hU₁p hW₁p hU₂p hW₂p hV₁ hV₂
    exact verticalProj_ext_indep hm hα hr hp hU hW hU₁h hW₁h hU₂h hW₂h hU₁d hW₁d hU₂d hW₂d
      hU₁p hW₁p hU₂p hW₂p hV₁ hV₂
  · intro p U W V Uf Wf hp hUW hUh hWh hUd hWd hUp hWp hV
    exact main_upper_bounds hm hα hr hp hUW hUh hWh hUd hWd hUp hWp hV
  · intro hm2 hmn
    exact sharpness_proper hm2 hmn hα hr
  · intro hm1 p B V hV
    exact boundary_small_m hm1 hm hV
  · rintro rfl p U W V Uf Wf hp hUW hUh hWh hUd hWd hUp hWp hV
    exact boundary_full_m hα hr hp hUW hUh hWh hUd hWd hUp hWp hV

end ProofHelpers

theorem OMA.solution : type_of% @OMA.S_mo_474252.main :=
  solve_mo_474252
