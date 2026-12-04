import OMAStatements.S_mo_158066
import Mathlib

namespace OMA.MO158066

open OMA.S_mo_158066

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

/-- Grading of `M₂(ℚ)` with `deg e_{rc} = c - r`. -/
def gr (i : ℤ) : Submodule ℚ Mat where
  carrier := {M | ∀ r c : Fin 2, ((c : ℕ) : ℤ) - ((r : ℕ) : ℤ) ≠ i → M r c = 0}
  add_mem' := by
    intro a b ha hb r c h
    simp [ha r c h, hb r c h]
  zero_mem' := by
    intro r c _
    rfl
  smul_mem' := by
    intro s a ha r c h
    simp [ha r c h]

lemma mem_gr {i : ℤ} {M : Mat} :
    M ∈ gr i ↔ ∀ r c : Fin 2, ((c : ℕ) : ℤ) - ((r : ℕ) : ℤ) ≠ i → M r c = 0 := Iff.rfl

instance grMon : SetLike.GradedMonoid gr where
  one_mem := by
    intro r c h
    have : r ≠ c := by
      intro hrc; subst hrc; simp at h
    exact Matrix.one_apply_ne this
  mul_mem := by
    intro i j a b ha hb r c h
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have key : ∀ s : Fin 2, a r s * b s c = 0 := by
      intro s
      by_cases h1 : ((s : ℕ) : ℤ) - ((r : ℕ) : ℤ) = i
      · have h2 : ((c : ℕ) : ℤ) - ((s : ℕ) : ℤ) ≠ j := by omega
        rw [hb s c h2, mul_zero]
      · rw [ha r s h1, zero_mul]
    rw [key 0, key 1, add_zero]

def lowerM (M : Mat) : Mat := !![0, 0; M 1 0, 0]
def diagM (M : Mat) : Mat := !![M 0 0, 0; 0, M 1 1]
def upperM (M : Mat) : Mat := !![0, M 0 1; 0, 0]

lemma lowerM_mem (M : Mat) : lowerM M ∈ gr (-1) := by
  intro r c h; fin_cases r <;> fin_cases c <;> simp_all [lowerM]
lemma diagM_mem (M : Mat) : diagM M ∈ gr 0 := by
  intro r c h; fin_cases r <;> fin_cases c <;> simp_all [diagM]
lemma upperM_mem (M : Mat) : upperM M ∈ gr 1 := by
  intro r c h; fin_cases r <;> fin_cases c <;> simp_all [upperM]

def lowerL : Mat →ₗ[ℚ] gr (-1) where
  toFun M := ⟨lowerM M, lowerM_mem M⟩
  map_add' a b := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [lowerM]
  map_smul' s a := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [lowerM]

def diagL : Mat →ₗ[ℚ] gr 0 where
  toFun M := ⟨diagM M, diagM_mem M⟩
  map_add' a b := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [diagM]
  map_smul' s a := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [diagM]

def upperL : Mat →ₗ[ℚ] gr 1 where
  toFun M := ⟨upperM M, upperM_mem M⟩
  map_add' a b := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [upperM]
  map_smul' s a := by
    apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;> simp [upperM]

noncomputable def decompL : Mat →ₗ[ℚ] DirectSum ℤ (fun i => gr i) :=
  (DirectSum.lof ℚ ℤ (fun i => gr i) (-1)).comp lowerL +
  (DirectSum.lof ℚ ℤ (fun i => gr i) 0).comp diagL +
  (DirectSum.lof ℚ ℤ (fun i => gr i) 1).comp upperL

lemma decompL_apply (M : Mat) : decompL M =
    DirectSum.lof ℚ ℤ (fun i => gr i) (-1) (lowerL M) +
    DirectSum.lof ℚ ℤ (fun i => gr i) 0 (diagL M) +
    DirectSum.lof ℚ ℤ (fun i => gr i) 1 (upperL M) := rfl

lemma coe_decompL (M : Mat) : DirectSum.coeLinearMap gr (decompL M) = M := by
  rw [decompL_apply]
  simp only [map_add, DirectSum.coeLinearMap_lof]
  ext r c; fin_cases r <;> fin_cases c <;> simp [lowerL, diagL, upperL, lowerM, diagM, upperM]

lemma decompL_of (i : ℤ) (m : gr i) :
    decompL (m : Mat) = DirectSum.lof ℚ ℤ (fun i => gr i) i m := by
  obtain ⟨m, hm⟩ := m
  rw [decompL_apply]
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 ∨ (i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1) by omega) with
    rfl | rfl | rfl | ⟨h1, h2, h3⟩
  · have hd : diagL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [diagL, diagM, hm 0 0 (by norm_num), hm 1 1 (by norm_num)]
    have hu : upperL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [upperL, upperM, hm 0 1 (by norm_num)]
    have hl : lowerL m = ⟨m, hm⟩ := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [lowerL, lowerM, hm 0 0 (by norm_num), hm 1 1 (by norm_num), hm 0 1 (by norm_num)]
    simp only [hd, hu, hl, map_zero, add_zero]
  · have hl : lowerL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [lowerL, lowerM, hm 1 0 (by norm_num)]
    have hu : upperL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [upperL, upperM, hm 0 1 (by norm_num)]
    have hd : diagL m = ⟨m, hm⟩ := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [diagL, diagM, hm 1 0 (by norm_num), hm 0 1 (by norm_num)]
    simp only [hd, hu, hl, map_zero, add_zero, zero_add]
  · have hl : lowerL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [lowerL, lowerM, hm 1 0 (by norm_num)]
    have hd : diagL m = 0 := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [diagL, diagM, hm 0 0 (by norm_num), hm 1 1 (by norm_num)]
    have hu : upperL m = ⟨m, hm⟩ := by
      apply Subtype.ext; ext r c; fin_cases r <;> fin_cases c <;>
        simp [upperL, upperM, hm 0 0 (by norm_num), hm 1 1 (by norm_num), hm 1 0 (by norm_num)]
    simp only [hd, hu, hl, map_zero, add_zero, zero_add]
  · have hz : m = 0 := by
      ext r c
      fin_cases r <;> fin_cases c
      · exact hm 0 0 (by simpa using h2.symm)
      · exact hm 0 1 (by simpa using h3.symm)
      · exact hm 1 0 (by simpa using h1.symm)
      · exact hm 1 1 (by simpa using h2.symm)
    subst hz
    have : (⟨0, hm⟩ : gr i) = 0 := rfl
    rw [this]
    simp

noncomputable instance grDec : DirectSum.Decomposition gr :=
  DirectSum.Decomposition.ofLinearMap gr decompL
    (LinearMap.ext fun M => coe_decompL M)
    (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun m => by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_comp]
      exact decompL_of i m)

noncomputable instance grAlg : GradedAlgebra gr := { grMon, grDec with }

def e11 : Mat := !![1, 0; 0, 0]

lemma eulerDer_apply (M : Mat) : eulerDer gr M = !![0, M 0 1; -M 1 0, 0] := by
  have h : eulerDer gr M =
      DirectSum.toModule ℚ ℤ Mat (fun i => (i : ℚ) • (gr i).subtype) (decompL M) := rfl
  rw [h, decompL_apply]
  simp only [map_add, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]
  ext r c; fin_cases r <;> fin_cases c <;> simp [lowerL, diagL, upperL, lowerM, diagM, upperM]

end OMA.MO158066

open OMA.S_mo_158066 OMA.MO158066 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158066.main) := by
  intro h
  obtain ⟨-, -, h3⟩ := h ℚ Mat gr
  apply h3
  · intro h0
    have := LinearMap.congr_fun h0 !![0, 1; 0, 0]
    rw [eulerDer_apply] at this
    have := congrFun (congrFun this 0) 1
    simp at this
  · refine ⟨e11, ?_, fun x => ?_⟩
    · intro r c hrc
      fin_cases r <;> fin_cases c <;> simp_all [e11]
    · rw [eulerDer_apply]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [e11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
