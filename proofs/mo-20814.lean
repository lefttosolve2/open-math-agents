import OMAStatements.S_mo_20814
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

-- Problem: Calculating presentations for the normal subgroup of a semidirect product
-- (MathOverflow 20814)
-- Credit: @yhay81
-- Lift the images of the transpositions (0 1), (1 2) to A, B in SL_2(Z). A^2 = ±1 and A ≠ ±1
-- force tr A = 0 (likewise B); (AB)^3 = ±1 and AB ≠ ±1 force tr(AB)^2 = 1. For traceless
-- A = [[a,b],[c,-a]], B = [[a',b'],[c',-a']] of determinant 1 one has
-- tr(AB) * b * b' = -(b^2 + b'^2 + (a b' - a' b)^2), which rules out tr(AB) = ±1.

namespace OMA.P20814

open Matrix

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem det2 (X : SL2) : X.1 0 0 * X.1 1 1 - X.1 0 1 * X.1 1 0 = 1 := by
  have h := X.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem memC (X : SL2) :
    X ∈ Subgroup.center SL2 ↔ X.1 0 1 = 0 ∧ X.1 1 0 = 0 ∧ X.1 0 0 = X.1 1 1 := by
  constructor
  · intro h
    have e := Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center h 0
    have e01 := congrFun (congrFun e 0) 1
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp at e01 e10 e11
    exact ⟨e01.symm, e10.symm, e11⟩
  · rintro ⟨h01, h10, h00⟩
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨X.1 0 0, ?_, ?_⟩
    · have := det2 X
      rw [h01, h10, ← h00] at this
      simp only [Fintype.card_fin]
      linarith
    · ext i j
      rw [Matrix.scalar_apply]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10, h00]

theorem trace0 (A : SL2) (h2 : A * A ∈ Subgroup.center SL2)
    (h1 : A ∉ Subgroup.center SL2) : A.1 0 0 + A.1 1 1 = 0 := by
  rw [memC] at h2 h1
  obtain ⟨e01, e10, e00⟩ := h2
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e00
  have hd := det2 A
  by_contra ht
  have hb : A.1 0 1 = 0 := by
    have : A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h ht
  have hc : A.1 1 0 = 0 := by
    have : A.1 1 0 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination e10
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h ht
  rw [hb, hc] at hd
  have hu : A.1 0 0 * A.1 1 1 = 1 := by linarith
  have : A.1 0 0 = A.1 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hu with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  exact h1 ⟨hb, hc, this⟩

theorem trace3 (M : SL2) (h3 : M * M * M ∈ Subgroup.center SL2)
    (h1 : M ∉ Subgroup.center SL2) : (M.1 0 0 + M.1 1 1) ^ 2 = 1 := by
  rw [memC] at h3 h1
  obtain ⟨e01, e10, e00⟩ := h3
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e00
  have hd := det2 M
  set t := M.1 0 0 + M.1 1 1 with ht
  by_contra hne
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hne
  have hb : M.1 0 1 = 0 := by
    have : (t ^ 2 - 1) * M.1 0 1 = 0 := by
      rw [ht]; linear_combination e01 + M.1 0 1 * hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne'
    · exact h
  have hc : M.1 1 0 = 0 := by
    have : (t ^ 2 - 1) * M.1 1 0 = 0 := by
      rw [ht]; linear_combination e10 + M.1 1 0 * hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne'
    · exact h
  have hdiag : M.1 0 0 = M.1 1 1 := by
    have : (t ^ 2 - 1) * (M.1 0 0 - M.1 1 1) = 0 := by
      rw [ht]; linear_combination e00 + (M.1 0 0 - M.1 1 1) * hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne'
    · linarith
  exact h1 ⟨hb, hc, hdiag⟩

theorem key (A B : SL2) (hA : A.1 0 0 + A.1 1 1 = 0) (hB : B.1 0 0 + B.1 1 1 = 0) :
    ((A * B).1 0 0 + (A * B).1 1 1) ^ 2 ≠ 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have dA := det2 A
  have dB := det2 B
  set a := A.1 0 0
  set b := A.1 0 1
  set c := A.1 1 0
  set a' := B.1 0 0
  set b' := B.1 0 1
  set c' := B.1 1 0
  have hd : A.1 1 1 = -a := by linarith
  have hd' : B.1 1 1 = -a' := by linarith
  rw [hd] at dA ⊢
  rw [hd'] at dB ⊢
  intro h
  set t := a * a' + b * c' + (c * b' + -a * -a') with htdef
  have hb : b ≠ 0 := by
    intro hb0; rw [hb0] at dA; nlinarith [sq_nonneg a]
  have hid : t * b * b' = -(b ^ 2 + b' ^ 2 + (a * b' - a' * b) ^ 2) := by
    rw [htdef]; linear_combination (-b ^ 2) * dB + (-b' ^ 2) * dA
  have hsq : (b * b') ^ 2 = (b ^ 2 + b' ^ 2 + (a * b' - a' * b) ^ 2) ^ 2 := by
    have : (t * b * b') ^ 2 = (b * b') ^ 2 := by
      rw [show (t * b * b') ^ 2 = t ^ 2 * (b * b') ^ 2 by ring, h, one_mul]
    rw [← this, hid]; ring
  have hb2 : 0 < b ^ 2 := by positivity
  nlinarith [sq_nonneg (b - b'), sq_nonneg (b + b'), sq_nonneg (a * b' - a' * b),
    sq_nonneg b', mul_pos hb2 hb2]

theorem sol :
    ∀ f : Equiv.Perm (Fin 3) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ,
      ¬ Function.Injective f := by
  intro f hf
  set τ1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set τ2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f τ1)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (f τ2)
  have hmk : ∀ X : SL2, ((X : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ) = 1) ↔
      X ∈ Subgroup.center SL2 := fun X => QuotientGroup.eq_one_iff X
  have hne : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → f σ ≠ 1 := by
    intro σ hσ h
    exact hσ (hf (h.trans f.map_one.symm))
  have hA2 : A * A ∈ Subgroup.center SL2 := by
    rw [← hmk, QuotientGroup.mk_mul, hA, ← map_mul]
    rw [show τ1 * τ1 = 1 by decide, map_one]
  have hB2 : B * B ∈ Subgroup.center SL2 := by
    rw [← hmk, QuotientGroup.mk_mul, hB, ← map_mul]
    rw [show τ2 * τ2 = 1 by decide, map_one]
  have hA1 : A ∉ Subgroup.center SL2 := by
    rw [← hmk, hA]; exact hne _ (by decide)
  have hB1 : B ∉ Subgroup.center SL2 := by
    rw [← hmk, hB]; exact hne _ (by decide)
  have hM3 : A * B * (A * B) * (A * B) ∈ Subgroup.center SL2 := by
    rw [← hmk, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA, hB,
      ← map_mul, ← map_mul, ← map_mul]
    rw [show τ1 * τ2 * (τ1 * τ2) * (τ1 * τ2) = 1 by decide, map_one]
  have hM1 : A * B ∉ Subgroup.center SL2 := by
    rw [← hmk, QuotientGroup.mk_mul, hA, hB, ← map_mul]; exact hne _ (by decide)
  exact key A B (trace0 A hA2 hA1) (trace0 B hB2 hB1) (trace3 (A * B) hM3 hM1)

end OMA.P20814

theorem OMA.solution : type_of% @OMA.S_mo_20814.main := OMA.P20814.sol
