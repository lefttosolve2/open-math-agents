import OMAStatements.S_mo_320840
import Mathlib
open OMA.S_mo_320840

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  classical
  intro n A diag O hO i j
  have mem (x : Fin n → ℚ) : x ∈ O i ↔ x ∈ orbit A i := by change x ∈ (O i : Set _) ↔ _; rw [hO]
  have closed (x) (hx : x ∈ O i) : simpleReflection A i x ∈ O i := (mem _).2 ((mem _).1 hx |>.tail ⟨i,rfl⟩)
  have inv (x : Fin n → ℚ) : simpleReflection A i (simpleReflection A i x) = x := by ext k; simp only [simpleReflection, diag]; ring
  have perm : (∑ x ∈ O i, x i * x j) = ∑ x ∈ O i, simpleReflection A i x i * simpleReflection A i x j := by
    symm
    apply Finset.sum_nbij' (simpleReflection A i) (simpleReflection A i) closed closed (fun a _ => inv a) (fun a _ => inv a)
    intros; rfl
  have ident (x : Fin n → ℚ) : simpleReflection A i x i * simpleReflection A i x j = (x i)^2 * A i j - x i * x j := by simp only [simpleReflection, diag]; ring
  simp_rw [ident] at perm
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at perm
  have he : Pi.single i (1:ℚ) ∈ O i := (mem _).2 Relation.ReflTransGen.refl
  have hpos := Finset.single_le_sum (f := fun x : Fin n → ℚ => (x i)^2) (fun x _ => sq_nonneg _) he
  simp at hpos
  apply (eq_div_iff (by linarith : (∑ x ∈ O i, (x i)^2) ≠ 0)).2
  linarith [mul_comm (A i j) (∑ x ∈ O i, (x i)^2)]
