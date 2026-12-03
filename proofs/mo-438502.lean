import OMAStatements.S_mo_438502
import Mathlib

namespace OMA.X_mo_438502

open OMA.S_mo_438502 Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

def S1 : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩
def S2 : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [det_fin_two]⟩

def gens : Fin 2 → SL(2, ℤ) := ![S1, S2]

lemma cS1 : ((S1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := rfl
lemma cS2 : ((S2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := rfl

lemma rel_ok : ∀ r ∈ rels, FreeGroup.lift gens r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  apply Subtype.ext
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, gens, Matrix.cons_val_zero,
    Matrix.cons_val_one, coe_mul, coe_inv, coe_one, cS1, cS2, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

def ρ : B3 →* SL(2, ℤ) := PresentedGroup.toGroup rel_ok

def egens : Fin 2 → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1

lemma erel_ok : ∀ r ∈ rels, FreeGroup.lift egens r = 1 := by
  intro r hr
  simp only [rels, Set.mem_singleton_iff] at hr
  subst hr
  simp [egens]

def e : B3 →* Multiplicative ℤ := PresentedGroup.toGroup erel_ok

lemma ρ1 : ρ s1 = S1 := by simp [ρ, s1, gens]
lemma ρ2 : ρ s2 = S2 := by simp [ρ, s2, gens]
lemma e1 : e s1 = Multiplicative.ofAdd 1 := by simp [e, s1, egens]
lemma e2 : e s2 = Multiplicative.ofAdd 1 := by simp [e, s2, egens]

lemma key8 (a b v : ℤ) (h : 3 * a ^ 2 - 8 * b ^ 2 = v) (hv : (v : ZMod 8) = 7) : False := by
  have h1 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h1
  rw [hv, show (8 : ZMod 8) = 0 from rfl, zero_mul, sub_zero] at h1
  generalize (a : ZMod 8) = x at h1
  revert x h1
  decide

lemma trConj (P X : SL(2, ℤ)) :
    trace ((P * X * P⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      trace (X : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_mul, coe_mul, trace_mul_comm, ← Matrix.mul_assoc, ← coe_mul, inv_mul_cancel, coe_one,
    Matrix.one_mul]

lemma conjS1 (Q : SL(2, ℤ)) :
    ((Q * S1 * Q⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - Q 0 0 * Q 1 0, Q 0 0 ^ 2; -(Q 1 0 ^ 2), 1 + Q 0 0 * Q 1 0] := by
  have hd := Q.2
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_inv, cS1, adjugate_fin_two, mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hd | linear_combination -hd | ring

lemma conjS1inv (Q : SL(2, ℤ)) :
    ((Q * S1⁻¹ * Q⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 + Q 0 0 * Q 1 0, -(Q 0 0 ^ 2); Q 1 0 ^ 2, 1 - Q 0 0 * Q 1 0] := by
  have hd := Q.2
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, coe_inv, cS1, adjugate_fin_two, mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination hd | linear_combination -hd | ring

def bb : B3 := s1 * s2⁻¹ * s1 * s2⁻¹ * s1

lemma ρbb : ((ρ bb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![5, 8; 3, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bb, ρ1, ρ2, coe_mul, coe_inv, cS1, cS2, adjugate_fin_two, mul_apply, Fin.sum_univ_two]

lemma ρbbinv : (((ρ bb)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![5, -8; -3, 5] := by
  rw [coe_inv, ρbb, adjugate_fin_two]
  simp

lemma eb : Multiplicative.toAdd (e bb) = 1 := by
  simp [bb, e1, e2]

end OMA.X_mo_438502

open OMA.X_mo_438502 OMA.S_mo_438502 Matrix Matrix.SpecialLinearGroup in
theorem OMA.solution : type_of% @OMA.S_mo_438502.main := by
  rintro ⟨c, ⟨g, a, ha, rfl⟩, ⟨g', a', ha', h'⟩⟩
  change g * a * g⁻¹ * bb = g' * a' * g'⁻¹ at h'
  have he : Multiplicative.toAdd (e a) + 1 = Multiplicative.toAdd (e a') := by
    have := congrArg (fun x => Multiplicative.toAdd (e x)) h'
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, eb] at this
    linarith
  have hc : g * a * g⁻¹ = g' * a' * g'⁻¹ * bb⁻¹ := eq_mul_inv_of_mul_eq h'
  have T1 := congrArg (fun x => trace ((ρ x : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) hc
  have T2 := congrArg (fun x => trace ((ρ x : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) h'.symm
  simp only [map_mul, map_inv] at T1 T2
  rw [trConj, coe_mul] at T1
  rw [trConj, coe_mul] at T2
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [map_one, map_mul, map_inv, e1, e2, toAdd_one, toAdd_mul, toAdd_inv,
      toAdd_ofAdd] at he) <;>
    (try omega)
  · -- a = 1, a' = s1
    simp only [map_one, mul_one, mul_inv_cancel, coe_one, Matrix.one_mul, ρ1, ρbb, cS1] at T2
    simp [trace_fin_two] at T2
  · -- a = s1, a' = s1 * s2
    simp only [map_mul, ρ1, ρ2] at T2
    rw [conjS1, ρbb] at T2
    simp [coe_mul, cS1, cS2, trace_fin_two, mul_apply, Fin.sum_univ_two] at T2
    exact key8 (((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) (((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (-9) (by linear_combination -T2) (by decide)
  · -- a = s1⁻¹, a' = 1
    simp only [map_one, mul_one, mul_inv_cancel, coe_one, Matrix.one_mul, map_inv, ρ1,
      ρbbinv] at T1
    simp [coe_inv, cS1, adjugate_fin_two, trace_fin_two] at T1
  · -- a = s1⁻¹, a' = s1 * s2⁻¹
    simp only [map_mul, map_inv, ρ1, ρ2] at T2
    rw [conjS1inv, ρbb] at T2
    simp [coe_mul, coe_inv, cS1, cS2, adjugate_fin_two, trace_fin_two, mul_apply,
      Fin.sum_univ_two] at T2
    exact key8 (((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) (((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) 7 (by linear_combination T2) (by decide)
  · -- a = s1⁻¹ * s2⁻¹, a' = s1⁻¹
    simp only [map_mul, map_inv, ρ1, ρ2] at T1
    rw [conjS1inv, ρbbinv] at T1
    simp [coe_mul, coe_inv, cS1, cS2, adjugate_fin_two, trace_fin_two, mul_apply,
      Fin.sum_univ_two] at T1
    exact key8 (((ρ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) (((ρ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) (-9) (by linear_combination -T1) (by decide)
  · -- a = s1 * s2⁻¹, a' = s1
    simp only [map_mul, map_inv, ρ1, ρ2] at T1
    rw [conjS1, ρbbinv] at T1
    simp [coe_mul, coe_inv, cS1, cS2, adjugate_fin_two, trace_fin_two, mul_apply,
      Fin.sum_univ_two] at T1
    exact key8 (((ρ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) (((ρ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) 7 (by linear_combination T1) (by decide)
