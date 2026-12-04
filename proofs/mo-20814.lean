import OMAStatements.S_mo_20814
import Mathlib

-- Problem: Calculating presentations for the normal subgroup of a semidirect product
-- Upstream: formal-conjectures statements/mo-20814.lean:0 (declaration OMA.S_mo_20814.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Let `a` be a 3-cycle and `b` a transposition in `S₃`, so `b a b⁻¹ = a⁻¹`. Lift `f a`, `f b` to
`A, B ∈ SL₂(ℤ)`. Then `A³ = ±1`, `A ≠ ±1` (injectivity), and `B A B⁻¹ A = ε' I` with `ε' = ±1`.
From Cayley–Hamilton, `A³ = (t² - 1) A - t I` with `t = tr A`, so `t² = 1`. If `ε' = -1`,
taking the trace of `B A adj B = -adj A` gives `t = 0`. If `ε' = 1`, `B A = adj(A) B` forces
`tr B = 0` (else `A` would be diagonal with `t² = 4`), and then
`(y r - q z)² = -3 - (p - s)² - 3 x² < 0` in the entries of `A = (p q; r s)`, `B = (x y; z -x)`.
-/

namespace OMA.MO20814
open Matrix

lemma center_val {M : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : M ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    ∃ ε : ℤ, ε ^ 2 = 1 ∧ (M : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.diagonal (fun _ => ε) := by
  obtain ⟨r, hr, hM⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
  refine ⟨r, by simpa using hr, ?_⟩
  rw [← hM, Matrix.scalar_apply]

lemma coord_contra (p q r s x y z k : ℤ) (hA : p * s - q * r = 1) (hB : x * k - y * z = 1)
    (ht : (p + s) ^ 2 = 1)
    (f00 : x * p + y * r = s * x - q * z) (f01 : x * q + y * s = s * y - q * k)
    (f10 : z * p + k * r = -r * x + p * z) : False := by
  have hq : q * (x + k) = 0 := by linear_combination f01
  have hr : r * (x + k) = 0 := by linear_combination f10
  by_cases hxk : x + k = 0
  · have hk : k = -x := by linear_combination hxk
    subst hk
    have key : (y * r - q * z) ^ 2 + 3 + (p - s) ^ 2 + 3 * x ^ 2 = 0 := by
      linear_combination (-p * x + q * z + r * y + s * x) * f00 + (-4 * (x ^ 2 + 1)) * hA +
        (4 * q * r) * hB + (x ^ 2 + 1) * ht
    nlinarith [sq_nonneg (y * r - q * z), sq_nonneg (p - s), sq_nonneg x]
  · have hq0 : q = 0 := (mul_eq_zero.1 hq).resolve_right hxk
    have hr0 : r = 0 := (mul_eq_zero.1 hr).resolve_right hxk
    subst hq0 hr0
    nlinarith [sq_nonneg p, sq_nonneg s]

theorem solution_main' : type_of% @OMA.S_mo_20814.main := by
  intro f hf
  set a : Equiv.Perm (Fin 3) := finRotate 3 with ha
  set b : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hb
  have ha3 : a ^ 3 = 1 := by rw [ha]; decide
  have ha1 : a ≠ 1 := by rw [ha]; decide
  have hbab : b * a * b⁻¹ * a = 1 := by rw [ha, hb]; decide
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f a)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (f b)
  have hAnc : A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    intro h
    apply ha1
    apply hf
    rw [map_one, ← hA]
    exact (QuotientGroup.eq_one_iff A).2 h
  have hA3 : A ^ 3 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hA, ← map_pow, ha3, map_one]
  have hBA : B * A * B⁻¹ * A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hB]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, hbab, map_one]
  -- raw facts in coordinates
  have hdetA : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have := A.2; rw [Matrix.det_fin_two] at this; exact this
  have hdetB : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have := B.2; rw [Matrix.det_fin_two] at this; exact this
  have hns : ¬ ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by
    rintro ⟨h1, h2, h3⟩
    apply hAnc
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) 0 0, ?_, ?_⟩
    · simp only [Fintype.card_fin]
      rw [h1, h2, ← h3] at hdetA
      linear_combination hdetA
    · rw [Matrix.scalar_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply] <;> simp [h1, h2, h3]
  obtain ⟨ε, hε, hε3⟩ := center_val hA3
  rw [Matrix.SpecialLinearGroup.coe_pow] at hε3
  have e01 := congrFun (congrFun hε3 0) 1
  have e10 := congrFun (congrFun hε3 1) 0
  have e00 := congrFun (congrFun hε3 0) 0
  have e11 := congrFun (congrFun hε3 1) 1
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e00 e11
  obtain ⟨ε', hε'sq, hε'⟩ := center_val hBA
  have hBA' : B * A = (B * A * B⁻¹ * A) * (A⁻¹ * B) := by group
  have hmat : (B : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.diagonal (fun _ => ε') *
        (adjugate (A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) := by
    have h1 : ((B * A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        ((B * A * B⁻¹ * A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((A⁻¹ * B : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← hBA']
    rw [hε'] at h1
    simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] using h1
  have f00 := congrFun (congrFun hmat 0) 0
  have f01 := congrFun (congrFun hmat 0) 1
  have f10 := congrFun (congrFun hmat 1) 0
  have f11 := congrFun (congrFun hmat 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.vecMul,
    dotProduct] at f00 f01 f10 f11
  -- pass to variables
  generalize (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = p at *
  generalize (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = q at *
  generalize (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = r at *
  generalize (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s at *
  generalize (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = x at *
  generalize (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = y at *
  generalize (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = z at *
  generalize (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = k at *
  -- t^2 = 1
  have ht : (p + s) ^ 2 = 1 := by
    have g1 : q * ((p + s) ^ 2 - 1) = 0 := by linear_combination e01 + q * hdetA
    have g2 : r * ((p + s) ^ 2 - 1) = 0 := by linear_combination e10 + r * hdetA
    have g3 : (p - s) * ((p + s) ^ 2 - 1) = 0 := by
      linear_combination e00 - e11 + (p - s) * hdetA
    by_contra hne
    have hne' : (p + s) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hne
    exact hns ⟨(mul_eq_zero.1 g1).resolve_right hne', (mul_eq_zero.1 g2).resolve_right hne',
      by linarith [(mul_eq_zero.1 g3).resolve_right hne']⟩
  have hε'1 : ε' = 1 ∨ ε' = -1 := by
    have : (ε' - 1) * (ε' + 1) = 0 := by linear_combination hε'sq
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hε'1 with rfl | rfl
  · exact coord_contra p q r s x y z k hdetA hdetB ht (by linear_combination f00)
      (by linear_combination f01) (by linear_combination f10)
  · have h2t : 2 * (p + s) = 0 := by
      linear_combination k * f00 - z * f01 - y * f10 + x * f11 - 2 * (p + s) * hdetB
    nlinarith
end OMA.MO20814

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := OMA.MO20814.solution_main'
