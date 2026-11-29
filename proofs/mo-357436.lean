import OMAStatements.S_mo_357436
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Solution to MathOverflow 357436

We prove that for a real `n × n` matrix `A`, there exists a convex differentiable function
`f : ℝ → ℝ` on `[0, ∞)` satisfying `‖A x‖² = f'(‖x‖²)` for all `x ∈ ℝⁿ` if and only if
`Aᵀ A = c I` for some `c ≥ 0`.
-/

open Matrix Set OMA.S_mo_357436

private lemma sqDot_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqDot x := by
  unfold sqDot dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma sqDot_smul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : sqDot (t • x) = t ^ 2 * sqDot x := by
  simp only [sqDot, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  ext i
  ring

private lemma eq_zero_of_sqDot_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx : sqDot x = 0) : x = 0 := by
  rw [sqDot, dotProduct] at hx
  ext i
  have h : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h

private lemma sqDot_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    sqDot (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  calc sqDot (A *ᵥ x)
      = (x ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ x) := by rw [sqDot, Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := (Matrix.dotProduct_mulVec x Aᵀ (A *ᵥ x)).symm
    _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_357436.main := by
  intro n A
  constructor
  · rintro ⟨f, -, -, hf⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, le_refl 0, Subsingleton.elim _ _⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let e₀ : Fin n → ℝ := Pi.single ⟨0, hpos⟩ 1
      have he₀ : sqDot e₀ = 1 := by
        simp [sqDot, e₀, dotProduct, Pi.single_apply]
      let c : ℝ := sqDot (A *ᵥ e₀)
      refine ⟨c, sqDot_nonneg _, ?_⟩
      have hquad : ∀ x : Fin n → ℝ, sqDot (A *ᵥ x) = c * sqDot x := fun x => by
        rcases eq_or_lt_of_le (sqDot_nonneg x) with hx0 | hxpos
        · have hx : x = 0 := eq_zero_of_sqDot_eq_zero hx0.symm
          simp [hx, sqDot]
        · set t : ℝ := Real.sqrt (sqDot x)
          have ht : t ^ 2 = sqDot x := Real.sq_sqrt (le_of_lt hxpos)
          have hsq : sqDot (t • e₀) = sqDot x := by
            rw [sqDot_smul, he₀, mul_one, ht]
          calc sqDot (A *ᵥ x)
              = derivWithin f (Ici 0) (sqDot x) := hf x
            _ = derivWithin f (Ici 0) (sqDot (t • e₀)) := by rw [hsq]
            _ = sqDot (A *ᵥ (t • e₀)) := (hf (t • e₀)).symm
            _ = sqDot (t • (A *ᵥ e₀)) := by rw [Matrix.mulVec_smul]
            _ = t ^ 2 * c := sqDot_smul t (A *ᵥ e₀)
            _ = c * sqDot x := by rw [ht, mul_comm]
      let M : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A - c • 1
      have hM_symm : Mᵀ = M := by
        simp [M, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_smul,
          Matrix.transpose_one]
      have hM_quad : ∀ x : Fin n → ℝ, x ⬝ᵥ (M *ᵥ x) = 0 := fun x => by
        have h1 : x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) - c * (x ⬝ᵥ x) := by
          simp [M, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul]
        rw [h1, ← sqDot_mulVec, hquad x, sqDot, sub_self]
      have hM_entry : ∀ i j : Fin n, (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
        intro i j
        simp [mulVec, dotProduct, Pi.single_apply]
      have hM_zero : M = 0 := by
        ext i j
        simp only [Matrix.zero_apply]
        have hii : M i i = 0 := by
          simpa [hM_entry] using hM_quad (Pi.single i 1)
        have hjj : M j j = 0 := by
          simpa [hM_entry] using hM_quad (Pi.single j 1)
        have hij : M j i + M i j = 0 := by
          have hsum := hM_quad (Pi.single i 1 + Pi.single j 1)
          simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hM_entry, hii, hjj,
            zero_add, add_zero] at hsum
          exact hsum
        have hji : M j i = M i j := by
          have := congr_fun (congr_fun hM_symm i) j
          simpa [Matrix.transpose_apply] using this
        linarith
      exact sub_eq_zero.mp hM_zero
  · rintro ⟨c, hc, hA⟩
    let f : ℝ → ℝ := fun s => (c / 2) * s ^ 2
    have hconv : ConvexOn ℝ (Ici 0) f := by
      refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [f, smul_eq_mul]
      have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hkey : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
        nlinarith [hab, hsq]
      nlinarith
    have hderiv : ∀ s : ℝ, HasDerivAt f (c * s) s := fun s => by
      have h2 := (hasDerivAt_pow 2 s).const_mul (c / 2)
      have hcs : c / 2 * ((2 : ℕ) * s ^ (2 - 1)) = c * s := by norm_num; ring
      rwa [hcs] at h2
    refine ⟨f, hconv, fun s _ => (hderiv s).differentiableAt.differentiableWithinAt, fun x => ?_⟩
    have hdw : derivWithin f (Ici 0) (sqDot x) = c * sqDot x :=
      (hderiv (sqDot x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 (sqDot x) (sqDot_nonneg x))
    rw [hdw, sqDot_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      sqDot]
