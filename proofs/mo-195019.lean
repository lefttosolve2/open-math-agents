import OMAStatements.S_mo_195019
import Mathlib

/-!
Part 1: coordinate projections onto a complement, an intersection or a union are obtained from
the given projections by subtraction and composition, so the subgroup is stable under them.
Part 2: the diagonal kernels are not products (they contain (0,0) and (1,a) but not (0,a)); an
isomorphism of rank (1,1) kernels uses a 1 x 1 unimodular matrix, i.e. a sign, and signs cannot
turn 1 into 2 modulo 5; the matrix [[-12,5],[5,-2]] (inverse [[2,5],[5,12]]) is 3 modulo 5 and
2 * 3 = 1 modulo 5.  Part 3: for m = 2, 3, 4 a unit is 1 or -1 modulo m, handled by the identity
or by the sign change on the semisimple centre.
-/

open OMA.S_mo_195019 in
theorem OMA.solution : type_of% @OMA.S_mo_195019.main := by
  have hfold1 : ∀ f : ℤ → Fin 1 → ℤ, Fin.foldl 1 f 0 = f 0 0 := by
    intro f
    rw [Fin.foldl_succ, Fin.foldl_zero]
  have hfold2 : ∀ f : ℤ → Fin 2 → ℤ, Fin.foldl 2 f 0 = f (f 0 0) (Fin.succ 0) := by
    intro f
    rw [Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro r Z _ Γ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      have e : coordProj (fun _ => false) x = fun _ => 0 := by
        funext i
        rfl
      rw [e]
      exact Γ.zero_mem
    · intro x hx
      have e : coordProj (fun _ => true) x = x := by
        funext i
        rfl
      rw [e]
      exact hx
    · intro A hA x hx
      have h := Γ.add_mem hx (Γ.neg_mem (hA x hx))
      have e : coordProj (fun i => !A i) x = fun i => x i + -(coordProj A x i) := by
        funext i
        show (if (!A i) = true then x i else 0) = x i + -(if A i = true then x i else 0)
        cases A i <;> simp
      rw [e]
      exact h
    · intro A B hA hB x hx
      have h := hA _ (hB x hx)
      have e : coordProj (fun i => A i && B i) x = coordProj A (coordProj B x) := by
        funext i
        show (if (A i && B i) = true then x i else 0) =
          (if A i = true then (if B i = true then x i else 0) else 0)
        cases A i <;> cases B i <;> simp
      rw [e]
      exact h
    · intro A B hA hB x hx
      have h := Γ.add_mem (Γ.add_mem (hA x hx) (hB x hx)) (Γ.neg_mem (hA _ (hB x hx)))
      have e : coordProj (fun i => A i || B i) x =
          fun i => (coordProj A x i + coordProj B x i) + -(coordProj A (coordProj B x) i) := by
        funext i
        show (if (A i || B i) = true then x i else 0) =
          ((if A i = true then x i else 0) + (if B i = true then x i else 0)) +
            -(if A i = true then (if B i = true then x i else 0) else 0)
        cases A i <;> cases B i <;> simp
      rw [e]
      exact h
  · intro hm5 Γ₁ Γ₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨ΓT, ΓS, h⟩
      have h00 := (h (fun _ => 0) (fun _ => 0)).mp
        (show ((0 : Fin 5)).val = (1 * ((0 : Fin 5)).val) % 5 from rfl)
      have h11 := (h (fun _ => 1) (fun _ => 1)).mp
        (show ((1 : Fin 5)).val = (1 * ((1 : Fin 5)).val) % 5 from rfl)
      have bad : ((1 : Fin 5)).val = (1 * ((0 : Fin 5)).val) % 5 :=
        (h (fun _ => 0) (fun _ => 1)).mpr ⟨h00.1, h11.2⟩
      exact absurd bad (by decide)
    · rintro ⟨ΓT, ΓS, h⟩
      have h00 := (h (fun _ => 0) (fun _ => 0)).mp
        (show ((0 : Fin 5)).val = (2 * ((0 : Fin 5)).val) % 5 from rfl)
      have h12 := (h (fun _ => 1) (fun _ => 2)).mp
        (show ((2 : Fin 5)).val = (2 * ((1 : Fin 5)).val) % 5 from rfl)
      have bad : ((2 : Fin 5)).val = (2 * ((0 : Fin 5)).val) % 5 :=
        (h (fun _ => 0) (fun _ => 2)).mpr ⟨h00.1, h12.2⟩
      exact absurd bad (by decide)
    · rintro ⟨A, σ, h⟩
      have hmi : A.mat 0 0 * A.inv 0 0 = 1 := by
        have h1 := A.mul_inv 0 0
        rw [hfold1, if_pos rfl, zero_add] at h1
        exact h1
      have e : (matActMod hm5 A.mat (fun _ => 1) 0).val = ((A.mat 0 0 * 1) % 5).toNat := by
        show ((Fin.foldl 1 (fun acc t => acc + A.mat 0 t * (((1 : Fin 5)).val : ℤ)) 0) %
          ((5 : ℕ) : ℤ)).toNat = _
        rw [hfold1]
        show ((0 + A.mat 0 0 * 1) % 5).toNat = _
        rw [zero_add]
      have sv : (signedPermAct hm5 σ (fun _ => 1) 0).val = if σ.sign 0 then 4 else 1 := rfl
      have hk : (signedPermAct hm5 σ (fun _ => 1) 0).val =
          (2 * (matActMod hm5 A.mat (fun _ => 1) 0).val) % 5 :=
        (h _ _).mp (show ((1 : Fin 5)).val = (1 * ((1 : Fin 5)).val) % 5 from rfl)
      rw [sv, e] at hk
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hmi with e1 | e1 <;> rw [e1] at hk <;>
        split_ifs at hk <;> omega
    · let A0 : IntGL 2 :=
        { mat := fun i j =>
            if i.val = 0 then (if j.val = 0 then -12 else 5) else (if j.val = 0 then 5 else -2)
          inv := fun i j =>
            if i.val = 0 then (if j.val = 0 then 2 else 5) else (if j.val = 0 then 5 else 12)
          mul_inv := by
            intro i j
            rw [hfold2]
            fin_cases i <;> fin_cases j <;> decide
          inv_mul := by
            intro i j
            rw [hfold2]
            fin_cases i <;> fin_cases j <;> decide }
      let σ0 : SignedPerm 2 :=
        { perm := fun i => i
          invPerm := fun i => i
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          sign := fun _ => false }
      refine ⟨A0, σ0, fun v w => ?_⟩
      have e0 : (matActMod hm5 A0.mat v 0).val =
          ((-12 * ((v 0).val : ℤ) + 5 * ((v 1).val : ℤ)) % 5).toNat := by
        show ((Fin.foldl 2 (fun acc t => acc + A0.mat 0 t * ((v t).val : ℤ)) 0) %
          ((5 : ℕ) : ℤ)).toNat = _
        rw [hfold2]
        show ((0 + (-12 : ℤ) * ((v 0).val : ℤ) + 5 * ((v 1).val : ℤ)) % 5).toNat = _
        rw [zero_add]
      have e1 : (matActMod hm5 A0.mat v 1).val =
          ((5 * ((v 0).val : ℤ) + -2 * ((v 1).val : ℤ)) % 5).toNat := by
        show ((Fin.foldl 2 (fun acc t => acc + A0.mat 1 t * ((v t).val : ℤ)) 0) %
          ((5 : ℕ) : ℤ)).toNat = _
        rw [hfold2]
        show ((0 + (5 : ℤ) * ((v 0).val : ℤ) + -2 * ((v 1).val : ℤ)) % 5).toNat = _
        rw [zero_add]
      have hs : ∀ i, (signedPermAct hm5 σ0 w i).val = (w i).val := fun _ => rfl
      show ((w 0).val = (1 * (v 0).val) % 5 ∧ (w 1).val = (1 * (v 1).val) % 5) ↔
        ((signedPermAct hm5 σ0 w 0).val = (2 * (matActMod hm5 A0.mat v 0).val) % 5 ∧
          (signedPermAct hm5 σ0 w 1).val = (2 * (matActMod hm5 A0.mat v 1).val) % 5)
      rw [e0, e1, hs 0, hs 1]
      have hv0 := (v 0).isLt
      have hv1 := (v 1).isLt
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  · intro m hm hm234 a b hab
    let I1 : IntGL 1 :=
      { mat := fun _ _ => 1
        inv := fun _ _ => 1
        mul_inv := fun i j => (hfold1 (fun acc _ => acc + (1 : ℤ) * 1)).trans
          ((by norm_num : (0 : ℤ) + 1 * 1 = 1).trans (if_pos (Subsingleton.elim i j)).symm)
        inv_mul := fun i j => (hfold1 (fun acc _ => acc + (1 : ℤ) * 1)).trans
          ((by norm_num : (0 : ℤ) + 1 * 1 = 1).trans (if_pos (Subsingleton.elim i j)).symm) }
    have he : ∀ v : Fin 1 → Fin m, (matActMod hm I1.mat v 0).val = (v 0).val := by
      intro v
      show ((Fin.foldl 1 (fun acc t => acc + (1 : ℤ) * ((v t).val : ℤ)) 0) %
        (m : ℤ)).toNat = _
      rw [hfold1]
      show ((0 + 1 * ((v 0).val : ℤ)) % (m : ℤ)).toNat = (v 0).val
      have hlt := (v 0).isLt
      rw [zero_add, one_mul, Int.emod_eq_of_lt (show (0 : ℤ) ≤ ((v 0).val : ℤ) by omega)
        (show ((v 0).val : ℤ) < (m : ℤ) by omega)]
      omega
    have key : a % m = 1 ∨ a % m + 1 = m := by
      rw [Nat.mul_mod] at hab
      have ha := Nat.mod_lt a hm
      have hb := Nat.mod_lt b hm
      generalize a % m = x at *
      generalize b % m = y at *
      rcases hm234 with rfl | rfl | rfl <;> interval_cases x <;> interval_cases y <;> omega
    rcases key with hcase | hcase
    · let σ1 : SignedPerm 1 :=
        { perm := fun i => i
          invPerm := fun i => i
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          sign := fun _ => false }
      refine ⟨I1, σ1, fun v w => ?_⟩
      have hsv : (signedPermAct hm σ1 w 0).val = (w 0).val := rfl
      show (w 0).val = (1 * (v 0).val) % m ↔
        (signedPermAct hm σ1 w 0).val = (a * (matActMod hm I1.mat v 0).val) % m
      rw [he v, hsv, Nat.mul_mod a, hcase]
      simp only [one_mul, Nat.mod_mod]
    · let σ2 : SignedPerm 1 :=
        { perm := fun i => i
          invPerm := fun i => i
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          sign := fun _ => true }
      refine ⟨I1, σ2, fun v w => ?_⟩
      have hsv : (signedPermAct hm σ2 w 0).val = (m - (w 0).val) % m := rfl
      show (w 0).val = (1 * (v 0).val) % m ↔
        (signedPermAct hm σ2 w 0).val = (a * (matActMod hm I1.mat v 0).val) % m
      rw [he v, hsv, Nat.mul_mod a]
      have hv := (v 0).isLt
      have hw := (w 0).isLt
      generalize a % m = s at hcase ⊢
      rcases hm234 with rfl | rfl | rfl
      · obtain rfl : s = 1 := by omega
        omega
      · obtain rfl : s = 2 := by omega
        omega
      · obtain rfl : s = 3 := by omega
        omega
