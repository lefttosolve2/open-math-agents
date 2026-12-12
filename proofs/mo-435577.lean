import OMAStatements.S_mo_435577
import Mathlib

open OMA.S_mo_435577
theorem OMA.solution : type_of% @OMA.S_mo_435577.main := by
  intro n _ hn
  have nn : (n:ℤ) ≠ 0 := by omega
  have eq (a b : ZMod n) : (n:ℤ)*carry a b = a.val + (b.val:ℤ) - (a+b).val := by
    rw [ZMod.val_add]
    unfold carry
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]; simp
    · rename_i h
      have h1 := a.val_lt
      have h2 := b.val_lt
      rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.val+b.val),Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨eq,?_,?_⟩
  · intro a b c
    apply mul_left_cancel₀ nn
    rw [mul_add,mul_add,eq,eq,eq,eq,add_assoc a b c]
    ring
  · intro r
    constructor
    · rintro ⟨u,h⟩
      let f : ZMod n →+ ℤ := AddMonoidHom.mk' (fun a => (n:ℤ)*u a - r*a.val) (by
        intro a b
        linear_combination (n:ℤ)*(h a b) - r*(eq a b))
      have h0 := congrArg f (show n • (1:ZMod n) = 0 by simp [nsmul_eq_mul])
      rw [map_nsmul,map_zero,nsmul_eq_mul] at h0
      have hf : (n:ℤ)*u 1 - r*(↑(1:ZMod n).val) = 0 := (mul_eq_zero.mp h0).resolve_left nn
      have hv : (1:ZMod n).val = 1 := by
        simpa using (ZMod.val_natCast n 1).trans (Nat.mod_eq_of_lt hn)
      rw [hv,Nat.cast_one,mul_one,sub_eq_zero] at hf
      exact ⟨u 1,hf.symm⟩
    · rintro ⟨k,rfl⟩
      refine ⟨fun a => k * (a.val:ℤ), fun a b => ?_⟩
      linear_combination k * (eq a b)
