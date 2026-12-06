import OMAStatements.S_mo_248275
import Mathlib

namespace P248275

variable (K : Type) [Field K]

def TriAlg : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    ring
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' := by
    intro c
    simp [Matrix.algebraMap_matrix_apply]

variable {K}

theorem z01 (x : TriAlg K) : x.1 0 1 = 0 := x.2

theorem mul_val (x y : TriAlg K) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  show (x.1 * y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem ext' {x y : TriAlg K} (h00 : x.1 0 0 = y.1 0 0) (h10 : x.1 1 0 = y.1 1 0)
    (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [z01 x, z01 y]
  · exact h10
  · exact h11

theorem zero_val (i j : Fin 2) : (0 : TriAlg K).1 i j = 0 := rfl

variable (K)

def I : Submodule K (TriAlg K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    show a.1 1 1 + b.1 1 1 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    show c • x.1 1 1 = 0
    rw [hx, smul_zero]

def J : Submodule K (TriAlg K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    show a.1 0 0 + b.1 0 0 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    show c • x.1 0 0 = 0
    rw [hx, smul_zero]

def e00 : TriAlg K := ⟨Matrix.of ![![1, 0], ![0, 0]], by show Matrix.of ![![1, 0], ![0, 0]] 0 1 = (0 : K); simp⟩
def e11 : TriAlg K := ⟨Matrix.of ![![0, 0], ![0, 1]], by show Matrix.of ![![0, 0], ![0, 1]] 0 1 = (0 : K); simp⟩
def e10 : TriAlg K := ⟨Matrix.of ![![0, 0], ![1, 0]], by show Matrix.of ![![0, 0], ![1, 0]] 0 1 = (0 : K); simp⟩

variable {K}

theorem memI (x : TriAlg K) : x ∈ I K ↔ x.1 1 1 = 0 := Iff.rfl
theorem memJ (x : TriAlg K) : x ∈ J K ↔ x.1 0 0 = 0 := Iff.rfl

end P248275

open P248275 in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  have e00I : e00 K ∈ I K := by rw [memI]; simp [e00]
  have e11J : e11 K ∈ J K := by rw [memJ]; simp [e11]
  have e10I : e10 K ∈ I K := by rw [memI]; simp [e10]
  have e10J : e10 K ∈ J K := by rw [memJ]; simp [e10]
  have mulI : ∀ m n : TriAlg K, m ∈ I K → m * n ∈ I K := by
    intro m n hm
    rw [memI] at *
    rw [mul_val, hm]; simp [z01 n]
  have Imul : ∀ m n : TriAlg K, n ∈ I K → m * n ∈ I K := by
    intro m n hn
    rw [memI] at *
    rw [mul_val, hn, z01 n]; simp
  have mulJ : ∀ m n : TriAlg K, m ∈ J K → m * n ∈ J K := by
    intro m n hm
    rw [memJ] at *
    rw [mul_val, hm, z01 m]; simp
  have Jmul : ∀ m n : TriAlg K, n ∈ J K → m * n ∈ J K := by
    intro m n hn
    rw [memJ] at *
    rw [mul_val, hn, z01 m]; simp
  refine ⟨TriAlg K, inferInstance, inferInstance, I K, J K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x hx
    exact ⟨Imul a x hx, mulI x a hx⟩
  · intro a x hx
    exact ⟨Jmul a x hx, mulJ x a hx⟩
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun m hm n _ => mulI m n hm
    · intro x hx
      have hx' := (memI x).mp hx
      have : x = x * e00 K := by
        apply ext' <;> simp [mul_val, e00, hx', z01 x]
      rw [this]
      exact Submodule.mul_mem_mul hx e00I
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun m hm n _ => mulJ m n hm
    · intro x hx
      have hx' := (memJ x).mp hx
      have : x = e11 K * x := by
        apply ext' <;> simp [mul_val, e11, hx', z01 x]
      rw [this]
      exact Submodule.mul_mem_mul e11J hx
  · rw [eq_bot_iff]
    refine Submodule.mul_le.mpr fun m hm n hn => ?_
    rw [Submodule.mem_bot]
    have hm' := (memI m).mp hm
    have hn' := (memJ n).mp hn
    apply ext' <;> simp [mul_val, hm', hn', z01 m, z01 n, zero_val]
  · apply le_antisymm
    · exact Submodule.mul_le.mpr fun m hm n hn => ⟨Imul m n hn, mulJ m n hm⟩
    · rintro z ⟨hzI, hzJ⟩
      have h1 := (memI z).mp hzI
      have h2 := (memJ z).mp hzJ
      have : z = e11 K * z := by
        apply ext' <;> simp [mul_val, e11, h1, h2, z01 z]
      rw [this]
      exact Submodule.mul_mem_mul e11J hzI
  · intro h
    have hm : e10 K ∈ I K ⊓ J K := ⟨e10I, e10J⟩
    rw [h, Submodule.mem_bot] at hm
    have := congrArg (fun x : TriAlg K => x.1 1 0) hm
    simp [e10, zero_val] at this
  · rw [eq_bot_iff]
    refine Submodule.mul_le.mpr fun m hm n hn => ?_
    rw [Submodule.mem_bot]
    have h1 := (memI m).mp hm.1
    have h2 := (memJ m).mp hm.2
    have h3 := (memI n).mp hn.1
    have h4 := (memJ n).mp hn.2
    apply ext' <;> simp [mul_val, h1, h2, h3, h4, z01 m, z01 n, zero_val]
