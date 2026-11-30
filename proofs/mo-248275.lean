import OMAStatements.S_mo_248275
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

-- Problem: idempotent ideals whose product and intersection are nilpotent (MathOverflow 248275)
-- Proof: A = lower triangular 2x2 matrices (the contracted semigroup algebra of e, f with
-- ef = 0, via e ↦ E11 and f ↦ E21 + E22), I = ⟨e⟩ = {M | M 1 1 = 0}, J = ⟨f⟩ = {M | M 0 0 = 0}.
-- Then I * I = I (x = x E11), J * J = J (x = E22 x), I * J = 0, J * I = I ⊓ J = K E21, E21^2 = 0.

namespace OMA.P248275

variable (K : Type) [Field K]

/-- Lower triangular `2 × 2` matrices. -/
def T : Subalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 0 1 = 0}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  add_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    simp [hM, hN]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    simp [Algebra.algebraMap_eq_smul_one]

theorem T01 (x : T K) : x.1 0 1 = 0 := x.2

def I : Submodule K (T K) where
  carrier := {x | x.1 1 1 = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]

def J : Submodule K (T K) where
  carrier := {x | x.1 0 0 = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]

theorem mem_I (x : T K) : x ∈ I K ↔ x.1 1 1 = 0 := Iff.rfl

theorem mem_J (x : T K) : x ∈ J K ↔ x.1 0 0 = 0 := Iff.rfl

theorem mul_val (x y : T K) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  show (x.1 * y.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

def e11 : T K := ⟨!![1, 0; 0, 0], by show (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) 0 1 = 0; simp⟩

def e22 : T K := ⟨!![0, 0; 0, 1], by show (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) 0 1 = 0; simp⟩

def e21 : T K := ⟨!![0, 0; 1, 0], by show (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) 0 1 = 0; simp⟩

theorem ext' {x y : T K} (h : ∀ i j, x.1 i j = y.1 i j) : x = y :=
  Subtype.ext (Matrix.ext h)

theorem mul_e11 (x : T K) (hx : x ∈ I K) : x * e11 K = x := by
  rw [mem_I] at hx
  apply ext'
  intro i j
  rw [mul_val]
  have h1 := T01 K x
  fin_cases i <;> fin_cases j <;> simp [e11, h1, hx]

theorem e22_mul (x : T K) (hx : x.1 0 0 = 0) : e22 K * x = x := by
  apply ext'
  intro i j
  rw [mul_val]
  have h1 := T01 K x
  fin_cases i <;> fin_cases j <;> simp [e22, h1, hx]

theorem twoI : OMA.S_mo_248275.IsTwoSided (I K) := by
  intro a x hx
  rw [mem_I] at hx
  have h1 := T01 K x
  have h2 := T01 K a
  refine ⟨?_, ?_⟩ <;> rw [mem_I, mul_val] <;> simp [hx, h1, h2]

theorem twoJ : OMA.S_mo_248275.IsTwoSided (J K) := by
  intro a x hx
  rw [mem_J] at hx
  have h1 := T01 K x
  have h2 := T01 K a
  refine ⟨?_, ?_⟩ <;> rw [mem_J, mul_val] <;> simp [hx, h1, h2]

theorem e11_mem : e11 K ∈ I K := by rw [mem_I]; simp [e11]

theorem e22_mem : e22 K ∈ J K := by rw [mem_J]; simp [e22]

end OMA.P248275

open OMA.S_mo_248275 OMA.P248275 in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  refine ⟨T K, inferInstance, inferInstance, I K, J K, twoI K, twoJ K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Submodule.mul_le.2 fun m _ n hn => ((twoI K) m n hn).1
    · intro x hx
      rw [← mul_e11 K x hx]
      exact Submodule.mul_mem_mul hx (e11_mem K)
  · apply le_antisymm
    · exact Submodule.mul_le.2 fun m _ n hn => ((twoJ K) m n hn).1
    · intro x hx
      rw [← e22_mul K x hx]
      exact Submodule.mul_mem_mul (e22_mem K) hx
  · rw [eq_bot_iff]
    refine Submodule.mul_le.2 fun m hm n hn => ?_
    rw [mem_I] at hm
    rw [mem_J] at hn
    rw [Submodule.mem_bot]
    apply ext'
    intro i j
    rw [mul_val]
    have h1 := T01 K m
    have h2 := T01 K n
    fin_cases i <;> fin_cases j <;> simp [hm, hn, h1, h2]
  · apply le_antisymm
    · refine Submodule.mul_le.2 fun m hm n hn =>
      Submodule.mem_inf.2 ⟨((twoI K) m n hn).1, ((twoJ K) n m hm).2⟩
    · intro x hx
      rw [← e22_mul K x (Submodule.mem_inf.1 hx).2]
      exact Submodule.mul_mem_mul (e22_mem K) (Submodule.mem_inf.1 hx).1
  · intro h
    have hmem : e21 K ∈ I K ⊓ J K :=
      Submodule.mem_inf.2 ⟨by rw [mem_I]; simp [e21], by rw [mem_J]; simp [e21]⟩
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg (fun y : T K => y.1 1 0) hmem
    simp [e21] at this
  · rw [eq_bot_iff]
    refine Submodule.mul_le.2 fun m hm n hn => ?_
    rw [Submodule.mem_bot]
    obtain ⟨hm1, hm2⟩ := Submodule.mem_inf.1 hm
    obtain ⟨hn1, hn2⟩ := Submodule.mem_inf.1 hn
    rw [mem_I] at hm1 hn1
    rw [mem_J] at hm2 hn2
    apply ext'
    intro i j
    rw [mul_val]
    have h1 := T01 K m
    have h2 := T01 K n
    fin_cases i <;> fin_cases j <;> simp [hm1, hm2, hn1, hn2, h1, h2]
