import OMAStatements.S_mo_248275
import Mathlib

namespace MO248275

def T (K : Type) [Field K] : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    ring
  add_mem' := by
    intro a b ha hb
    have ha' : a 1 0 = 0 := ha
    have hb' : b 1 0 = 0 := hb
    show (a + b) 1 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  algebraMap_mem' := by
    intro r
    show (algebraMap K (Matrix (Fin 2) (Fin 2) K) r) 1 0 = 0
    rw [Matrix.algebraMap_matrix_apply]
    simp

def e11 (K : Type) [Field K] : T K := ⟨!![1, 0; 0, 0], rfl⟩

def e22 (K : Type) [Field K] : T K := ⟨!![0, 0; 0, 1], rfl⟩

def e12 (K : Type) [Field K] : T K := ⟨!![0, 1; 0, 0], rfl⟩

def I (K : Type) [Field K] : Submodule K (T K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 0 0 = 0 := ha
    have hb' : b.1 0 0 = 0 := hb
    show (a.1 + b.1) 0 0 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    have hx' : x.1 0 0 = 0 := hx
    show (c • x.1) 0 0 = 0
    rw [Matrix.smul_apply, hx', smul_zero]

def J (K : Type) [Field K] : Submodule K (T K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 1 1 = 0 := ha
    have hb' : b.1 1 1 = 0 := hb
    show (a.1 + b.1) 1 1 = 0
    rw [Matrix.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    have hx' : x.1 1 1 = 0 := hx
    show (c • x.1) 1 1 = 0
    rw [Matrix.smul_apply, hx', smul_zero]

theorem entry_mul (K : Type) [Field K] (x y : T K) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  show (x.1 * y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem ext2 (K : Type) [Field K] (x y : T K) (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1)
    (h11 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext
  ext i j
  have hx : x.1 1 0 = 0 := x.2
  have hy : y.1 1 0 = 0 := y.2
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact hx.trans hy.symm
  · exact h11

theorem twoI (K : Type) [Field K] : OMA.S_mo_248275.IsTwoSided (I K) := by
  intro a x hx
  have hx' : x.1 0 0 = 0 := hx
  have hx10 : x.1 1 0 = 0 := x.2
  have ha10 : a.1 1 0 = 0 := a.2
  constructor
  · show (a * x).1 0 0 = 0
    rw [entry_mul, hx', hx10]
    ring
  · show (x * a).1 0 0 = 0
    rw [entry_mul, hx', ha10]
    ring

theorem twoJ (K : Type) [Field K] : OMA.S_mo_248275.IsTwoSided (J K) := by
  intro a x hx
  have hx' : x.1 1 1 = 0 := hx
  have hx10 : x.1 1 0 = 0 := x.2
  have ha10 : a.1 1 0 = 0 := a.2
  constructor
  · show (a * x).1 1 1 = 0
    rw [entry_mul, hx', ha10]
    ring
  · show (x * a).1 1 1 = 0
    rw [entry_mul, hx', hx10]
    ring

theorem mul_e22 (K : Type) [Field K] (x : T K) (hx : x.1 0 0 = 0) : x * e22 K = x := by
  have h10 : x.1 1 0 = 0 := x.2
  apply ext2
  · rw [entry_mul, hx]
    show 0 * (0 : K) + x.1 0 1 * 0 = 0
    ring
  · rw [entry_mul]
    show x.1 0 0 * (0 : K) + x.1 0 1 * 1 = x.1 0 1
    ring
  · rw [entry_mul]
    show x.1 1 0 * (0 : K) + x.1 1 1 * 1 = x.1 1 1
    ring

theorem e11_mul (K : Type) [Field K] (x : T K) (hx : x.1 1 1 = 0) : e11 K * x = x := by
  have h10 : x.1 1 0 = 0 := x.2
  apply ext2
  · rw [entry_mul]
    show (1 : K) * x.1 0 0 + 0 * x.1 1 0 = x.1 0 0
    ring
  · rw [entry_mul]
    show (1 : K) * x.1 0 1 + 0 * x.1 1 1 = x.1 0 1
    ring
  · rw [entry_mul, hx]
    show (0 : K) * x.1 0 1 + 0 * 0 = 0
    ring

theorem IJ_zero (K : Type) [Field K] (x y : T K) (hx : x.1 0 0 = 0) (hy : y.1 1 1 = 0) :
    x * y = 0 := by
  have hx10 : x.1 1 0 = 0 := x.2
  have hy10 : y.1 1 0 = 0 := y.2
  apply ext2
  · rw [entry_mul, hx, hy10]
    show (0 : K) * y.1 0 0 + x.1 0 1 * 0 = 0
    ring
  · rw [entry_mul, hx, hy]
    show (0 : K) * y.1 0 1 + x.1 0 1 * 0 = 0
    ring
  · rw [entry_mul, hx10, hy]
    show (0 : K) * y.1 0 1 + x.1 1 1 * 0 = 0
    ring

theorem main (K : Type) [Field K] :
    OMA.S_mo_248275.IsTwoSided (I K) ∧ OMA.S_mo_248275.IsTwoSided (J K) ∧ I K * I K = I K ∧
      J K * J K = J K ∧ I K * J K = ⊥ ∧ J K * I K = I K ⊓ J K ∧ I K ⊓ J K ≠ ⊥ ∧
        (I K ⊓ J K) * (I K ⊓ J K) = ⊥ := by
  have he22 : e22 K ∈ I K := (rfl : (e22 K).1 0 0 = 0)
  have he11 : e11 K ∈ J K := (rfl : (e11 K).1 1 1 = 0)
  refine ⟨twoI K, twoJ K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact ((twoI K) x y hy).1
    · intro x hx
      have h := Submodule.mul_mem_mul hx he22
      rwa [mul_e22 K x hx] at h
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact ((twoJ K) x y hy).1
    · intro x hx
      have h := Submodule.mul_mem_mul he11 hx
      rwa [e11_mul K x hx] at h
  · rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [IJ_zero K x y hx hy]
    exact Submodule.zero_mem _
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro y hy x hx
      exact ⟨((twoI K) y x hx).1, ((twoJ K) x y hy).2⟩
    · intro w hw
      have h := Submodule.mul_mem_mul he11 hw.1
      rwa [e11_mul K w hw.2] at h
  · intro h
    have h12 : e12 K ∈ I K ⊓ J K := ⟨(rfl : (e12 K).1 0 0 = 0), (rfl : (e12 K).1 1 1 = 0)⟩
    rw [h, Submodule.mem_bot] at h12
    have h01 : (e12 K).1 0 1 = (0 : T K).1 0 1 := by rw [h12]
    exact one_ne_zero (h01 : (1 : K) = 0)
  · rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [IJ_zero K x y hx.1 hy.2]
    exact Submodule.zero_mem _

end MO248275

theorem OMA.solution : type_of% @OMA.S_mo_248275.main := fun K _ => ⟨MO248275.T K, inferInstance, inferInstance, MO248275.I K, MO248275.J K, MO248275.main K⟩
