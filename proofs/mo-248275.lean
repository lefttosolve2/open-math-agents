import OMAStatements.S_mo_248275
import Mathlib

namespace OMA

def LT (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := by
    intro r
    simp [Matrix.algebraMap_matrix_apply]

lemma LT_mem (K : Type) [Field K] (x : LT K) : x.1 0 1 = 0 := x.2

lemma LT_ext {K : Type} [Field K] {x y : LT K} (h00 : x.1 0 0 = y.1 0 0)
    (h10 : x.1 1 0 = y.1 1 0) (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact (LT_mem K x).trans (LT_mem K y).symm
  · exact h10
  · exact h11

lemma LT_mul_apply {K : Type} [Field K] (x y : LT K) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  show (x.1 * y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

def II (K : Type) [Field K] : Submodule K (LT K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp [hx]

def JJ (K : Type) [Field K] : Submodule K (LT K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    simp [hx]

def e11 (K : Type) [Field K] : LT K := ⟨!![1, 0; 0, 0], rfl⟩
def e22 (K : Type) [Field K] : LT K := ⟨!![0, 0; 0, 1], rfl⟩
def e21 (K : Type) [Field K] : LT K := ⟨!![0, 0; 1, 0], rfl⟩

lemma e22_mul {K : Type} [Field K] (x : LT K) (hx : x.1 0 0 = 0) : x = e22 K * x := by
  apply LT_ext
  · rw [LT_mul_apply, hx]; simp [e22]
  · rw [LT_mul_apply]; simp [e22]
  · rw [LT_mul_apply]; simp [e22]

lemma mul_e11 {K : Type} [Field K] (x : LT K) (hx : x.1 1 1 = 0) : x = x * e11 K := by
  apply LT_ext
  · rw [LT_mul_apply]; simp [e11]
  · rw [LT_mul_apply]; simp [e11]
  · rw [LT_mul_apply, hx]; simp [e11]

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  have hI : OMA.S_mo_248275.IsTwoSided (II K) := by
    intro a x hx
    have hx' : x.1 1 1 = 0 := hx
    constructor
    · show (a * x).1 1 1 = 0
      rw [LT_mul_apply, LT_mem K x, hx']; simp
    · show (x * a).1 1 1 = 0
      rw [LT_mul_apply, LT_mem K a, hx']; simp
  have hJ : OMA.S_mo_248275.IsTwoSided (JJ K) := by
    intro a x hx
    have hx' : x.1 0 0 = 0 := hx
    constructor
    · show (a * x).1 0 0 = 0
      rw [LT_mul_apply, LT_mem K a, hx']; simp
    · show (x * a).1 0 0 = 0
      rw [LT_mul_apply, LT_mem K x, hx']; simp
  have hIJ : II K * JJ K = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    have hx' : x.1 1 1 = 0 := hx
    have hy' : y.1 0 0 = 0 := hy
    rw [Submodule.mem_bot]
    apply LT_ext
    · rw [LT_mul_apply, hy', LT_mem K x]; simp
    · rw [LT_mul_apply, hy', hx']; simp
    · rw [LT_mul_apply, LT_mem K y, hx']; simp
  refine ⟨LT K, inferInstance, inferInstance, II K, JJ K, hI, hJ, ?_, ?_, hIJ, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      exact (hI m n hn).1
    · intro x hx
      rw [mul_e11 x hx]
      exact Submodule.mul_mem_mul hx (show (e11 K).1 1 1 = 0 by simp [e11])
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      exact (hJ m n hn).1
    · intro x hx
      rw [e22_mul x hx]
      exact Submodule.mul_mem_mul (show (e22 K).1 0 0 = 0 by simp [e22]) hx
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm n hn
      exact ⟨(hI m n hn).1, (hJ n m hm).2⟩
    · rintro x ⟨hxI, hxJ⟩
      rw [e22_mul x hxJ]
      exact Submodule.mul_mem_mul (show (e22 K).1 0 0 = 0 by simp [e22]) hxI
  · intro h
    have hmem : e21 K ∈ II K ⊓ JJ K :=
      ⟨show (e21 K).1 1 1 = 0 by simp [e21], show (e21 K).1 0 0 = 0 by simp [e21]⟩
    rw [h, Submodule.mem_bot] at hmem
    have h10 := congrArg (fun z : LT K => z.1 1 0) hmem
    simp [e21] at h10
  · rw [eq_bot_iff, Submodule.mul_le]
    intro m hm n hn
    rw [← hIJ]
    exact Submodule.mul_mem_mul hm.1 hn.2
