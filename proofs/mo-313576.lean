import OMAStatements.S_mo_313576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  open Polynomial Set in
  intro d hd
  constructor
  · constructor
    · intro a b h
      simpa using h
    · exact fun y => ⟨y,by simp⟩
  · intro z hz
    let P (y : ℂ) : ℂ[X] := C z * X ^ d + (X - C y)
    have hdeg (y : ℂ) : (P y).natDegree = d := by
      simp only [P]
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hz,natDegree_X_pow]
      rw [natDegree_X_sub_C,natDegree_C_mul hz,natDegree_X_pow]
      omega
    have hP (y : ℂ) : P y ≠ 0 := by
      intro he
      have := hdeg y
      rw [he,natDegree_zero] at this
      omega
    have hfib (y : ℂ) : {x : ℂ | z * x ^ d + x = y} = (P y).rootSet ℂ := by
      ext x
      rw [mem_ofPred,mem_rootSet_of_ne (hP y)]
      simp [P, ← add_sub_assoc, sub_eq_zero]
    refine ⟨fun y => ?_,?_⟩
    · rw [hfib]
      exact ((P y).ncard_rootSet_le ℂ).trans_eq (hdeg y)
    · let a := -(1/z)
      let Q : ℂ[X] := X ^ (d-1) - C a
      have ha : a ≠ 0 := by simp [a,hz]
      have hd₁ : d-1 ≠ 0 := by omega
      have hQ : Q ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hd₁) a
      have hsep : Q.Separable :=
        separable_X_pow_sub_C a (by exact_mod_cast hd₁) ha
      have hcard : (Q.rootSet ℂ).ncard = d-1 := by
        rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
          card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _)]
        exact natDegree_X_pow_sub_C
      have hQ₀ : (0 : ℂ) ∉ Q.rootSet ℂ := by
        rw [mem_rootSet_of_ne hQ]
        simp [Q,zero_pow hd₁,ha]
      have hdecomp : {x : ℂ | z * x ^ d + x = 0} = insert 0 (Q.rootSet ℂ) := by
        ext x
        rw [mem_ofPred, mem_insert_iff, mem_rootSet_of_ne hQ]
        have ha' : z * a = -1 := by simp [a,hz]
        have he : z * x ^ d + x = x * (z * (x ^ (d-1) - a)) := by
          conv_lhs => rw [show d = d-1+1 by omega, pow_succ]
          linear_combination x * ha'
        rw [he,mul_eq_zero,mul_eq_zero]
        simp [Q,hz,sub_eq_zero]
      rw [hdecomp,ncard_insert_of_notMem hQ₀,hcard]
      omega
