import OMAStatements.S_mo_204401
import Mathlib.Tactic

namespace OMA.P_mo_204401

open Matrix

private abbrev F : Type := ZMod 2
private abbrev M3 : Type := Matrix (Fin 3) (Fin 3) F

private def S : Subalgebra F M3 where
  carrier := {M : M3 | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 1 1 ∧ M 1 1 = M 2 2}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA10, hA20, hA21, hA01, hA12⟩
    rcases hB with ⟨hB10, hB20, hB21, hB01, hB12⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hA10, hA20, hA21, hA01, hA12,
        hB10, hB20, hB21, hB01, hB12]
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA10, hA20, hA21, hA01, hA12⟩
    rcases hB with ⟨hB10, hB20, hB21, hB01, hB12⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hA10, hA20, hA21, hA01, hA12, hB10, hB20, hB21, hB01, hB12]
  algebraMap_mem' r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

private def U3 : Subgroup (GL (Fin 3) F) where
  carrier := {g | (g : M3) 1 0 = 0 ∧ (g : M3) 2 0 = 0 ∧ (g : M3) 2 1 = 0 ∧
      (g : M3) 0 0 = 1 ∧ (g : M3) 1 1 = 1 ∧ (g : M3) 2 2 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨a10, a20, a21, a00, a11, a22⟩
    rcases hb with ⟨b10, b20, b21, b00, b11, b22⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, a00, a11, a22,
        b10, b20, b21, b00, b11, b22]
  inv_mem' {a} ha := by
    rcases ha with ⟨a10, a20, a21, a00, a11, a22⟩
    have hmul : (a : M3) * ((a⁻¹ : GL (Fin 3) F) : M3) = 1 := by
      exact_mod_cast a.mul_inv
    set B : M3 := ((a⁻¹ : GL (Fin 3) F) : M3)
    have h20 : B 2 0 = 0 := by
      have h := congrFun (congrFun hmul 2) 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      exact h
    have h21 : B 2 1 = 0 := by
      have h := congrFun (congrFun hmul 2) 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      exact h
    have h22 : B 2 2 = 1 := by
      have h := congrFun (congrFun hmul 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, a20, a21, a22] at h
      exact h
    have h10 : B 1 0 = 0 := by
      have h := congrFun (congrFun hmul 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, h20] at h
      exact h
    have h11 : B 1 1 = 1 := by
      have h := congrFun (congrFun hmul 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a11, h21] at h
      exact h
    have h00 : B 0 0 = 1 := by
      have h := congrFun (congrFun hmul 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_three, a00, h10, h20] at h
      exact h
    exact ⟨h10, h20, h21, h00, h11, h22⟩

private def g01_mat : M3 := 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : F)
private def g12_mat : M3 := 1 + Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : F)
private def E11 : M3 := Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : F)

private def g01 : GL (Fin 3) F :=
  ⟨g01_mat, g01_mat, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private def g12 : GL (Fin 3) F :=
  ⟨g12_mat, g12_mat, by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private lemma g01_mem : g01 ∈ U3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private lemma g12_mem : g12 ∈ U3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma main_disproof : ¬ (type_of% @OMA.S_mo_204401.main) := by
  intro h
  have heq := h F 3 U3
  set A : Set M3 := (fun g : GL (Fin 3) F => (g : M3)) '' (U3 : Set _)
  have hAdjoin_le : Algebra.adjoin F A ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨h10, h20, h21, h00, h11, h22⟩
    exact ⟨h10, h20, h21, h00.trans h11.symm, h11.trans h22.symm⟩
  have hE11_mem : E11 ∈ Subalgebra.centralizer F (Subalgebra.centralizer F A : Set M3) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro M hM
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff] at hM
    have hM01 : g01_mat * M = M * g01_mat := hM g01_mat ⟨g01, g01_mem, rfl⟩
    have hM12 : g12_mat * M = M * g12_mat := hM g12_mat ⟨g12, g12_mem, rfl⟩
    have h10 : M 1 0 = 0 := by
      have h00 := congrFun (congrFun hM01 0) 0
      simp [g01_mat, Matrix.mul_apply, Fin.sum_univ_three] at h00
      exact h00
    have h12 : M 1 2 = 0 := by
      have h02 := congrFun (congrFun hM01 0) 2
      simp [g01_mat, Matrix.mul_apply, Fin.sum_univ_three] at h02
      exact h02
    have h01 : M 0 1 = 0 := by
      have h02 := congrFun (congrFun hM12 0) 2
      simp [g12_mat, Matrix.mul_apply, Fin.sum_univ_three] at h02
      exact h02
    have h21 : M 2 1 = 0 := by
      have h11 := congrFun (congrFun hM12 1) 1
      simp [g12_mat, Matrix.mul_apply, Fin.sum_univ_three] at h11
      exact h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E11, Matrix.mul_apply, Fin.sum_univ_three, h10, h12, h01, h21]
  have hE11_in_adj : E11 ∈ Algebra.adjoin F A := heq.symm ▸ hE11_mem
  have hE11_in_S : E11 ∈ S := hAdjoin_le hE11_in_adj
  have h01 : E11 0 0 = E11 1 1 := hE11_in_S.2.2.2.1
  exact absurd h01 (by decide)

end OMA.P_mo_204401

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204401.main) :=
  OMA.P_mo_204401.main_disproof
