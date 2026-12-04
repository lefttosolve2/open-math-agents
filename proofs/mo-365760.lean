import OMAStatements.S_mo_365760
import Mathlib.GroupTheory.CoprodI

namespace OMA.X_mo_365760

open Matrix OMA.S_mo_365760

def An (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 2 * n; 0, 1], by simp [Matrix.det_fin_two]⟩

def Bn (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 2 * n, 1], by simp [Matrix.det_fin_two]⟩

theorem An_succ (k : ℤ) : An k * A = An (k + 1) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [An, A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem Bn_succ (k : ℤ) : Bn k * B = Bn (k + 1) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Bn, B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem A_zpow (n : ℤ) : A ^ n = An n := by
  induction n using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [An]
  | succ k ih => rw [zpow_add_one, ih, An_succ]
  | pred k ih =>
    rw [zpow_sub_one, ih]
    apply mul_inv_eq_of_eq_mul
    rw [An_succ]; ring_nf

theorem B_zpow (n : ℤ) : B ^ n = Bn n := by
  induction n using Int.induction_on with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Bn]
  | succ k ih => rw [zpow_add_one, ih, Bn_succ]
  | pred k ih =>
    rw [zpow_sub_one, ih]
    apply mul_inv_eq_of_eq_mul
    rw [Bn_succ]; ring_nf

def X : Fin 2 → Set (Fin 2 → ℤ) :=
  ![{v | |v 1| < |v 0|}, {v | |v 0| < |v 1|}]

theorem key (a b n : ℤ) (hn : n ≠ 0) (h : |a| < |b|) : |b| < |a + 2 * n * b| := by
  have h1 : 1 ≤ |n| := Int.one_le_abs hn
  have h2 : |2 * n * b| = 2 * |n| * |b| := by rw [abs_mul, abs_mul]; norm_num
  have h3 := abs_add_le (a + 2 * n * b) (-a)
  rw [show a + 2 * n * b + -a = 2 * n * b by ring, abs_neg] at h3
  have h4 : 0 ≤ |a| := abs_nonneg _
  nlinarith

theorem An_smul (n : ℤ) (v : Fin 2 → ℤ) : An n • v = ![v 0 + 2 * n * v 1, v 1] := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i
  fin_cases i <;>
    simp [An, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem Bn_smul (n : ℤ) (v : Fin 2 → ℤ) : Bn n • v = ![v 0, v 1 + 2 * n * v 0] := by
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  ext i
  fin_cases i <;>
    simp [Bn, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem An_maps (n : ℤ) (hn : n ≠ 0) (v : Fin 2 → ℤ) (hv : |v 0| < |v 1|) :
    |(An n • v) 1| < |(An n • v) 0| := by
  rw [An_smul]; simpa using key (v 0) (v 1) n hn hv

theorem Bn_maps (n : ℤ) (hn : n ≠ 0) (v : Fin 2 → ℤ) (hv : |v 1| < |v 0|) :
    |(Bn n • v) 0| < |(Bn n • v) 1| := by
  rw [Bn_smul]; simpa using key (v 1) (v 0) n hn hv

end OMA.X_mo_365760

open scoped Pointwise in
open OMA.S_mo_365760 OMA.X_mo_365760 Monoid.CoprodI in
theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  let H : Fin 2 → Type := fun _ => FreeGroup Unit
  let f : ∀ i, H i →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    fun i => FreeGroup.lift fun _ => ![A, B] i
  have hcomp : FreeGroup.lift ![A, B] =
      (Monoid.CoprodI.lift f).comp (@freeGroupEquivCoprodI (Fin 2)).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    simp [f, freeGroupEquivCoprodI_apply]
    exact (FreeGroup.lift_apply_of (f := fun _ : Unit => ![A, B] i)).symm
  rw [hcomp, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective _)
  apply Monoid.CoprodI.lift_injective_of_ping_pong f ?_ X
  · intro i
    fin_cases i
    · exact ⟨![1, 0], by simp [X]⟩
    · exact ⟨![0, 1], by simp [X]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Function.onFun, Set.disjoint_left]
      intro v h1 h2
      simp [X] at h1 h2
      linarith
    · rw [Function.onFun, Set.disjoint_left]
      intro v h1 h2
      simp [X] at h1 h2
      linarith
    · exact absurd rfl hij
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro n hne1
    have hn : n ≠ 0 := by
      rintro rfl
      apply hne1
      simp [H, FreeGroup.freeGroupUnitEquivInt]
    change FreeGroup.lift (fun _ => ![A, B] i) (FreeGroup.of () ^ n) • X j ⊆ X i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rintro _ ⟨v, hv, rfl⟩
      simp only [X, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_setOf_eq] at hv ⊢
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [A_zpow]
      exact An_maps n hn v hv
    · rintro _ ⟨v, hv, rfl⟩
      simp only [X, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_setOf_eq] at hv ⊢
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [B_zpow]
      exact Bn_maps n hn v hv
    · exact absurd rfl hij
  · right
    refine ⟨0, ?_⟩
    simp only [H]
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact Cardinal.natCast_le_aleph0
