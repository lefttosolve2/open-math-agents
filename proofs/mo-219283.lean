import OMAStatements.S_mo_219283
import Mathlib
open OMA.S_mo_219283

theorem OMA.solution : type_of% @OMA.S_mo_219283.main := by
  intro f g hf ho hg H _ _ s t N hN hs ht hrel z hz hbasis k hk ν h
  obtain ⟨m,hm⟩ := ho
  have hf3 : 3 ≤ f := by omega
  have hp : 4 ≤ 2^(f-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ f-1)
  have he : 2^f = 2^(f-1)*2 := by conv_lhs => rw [show f = (f-1)+1 by omega, pow_succ]
  have hb : 2^(f-1) < 2^f-1 := by omega
  have hc : 2 < 2^f-1 := by omega
  let i : Fin (2^f-1) := ⟨0, by omega⟩
  let j : Fin f := ⟨1,hf⟩
  let l : Fin f := ⟨f-1,by omega⟩
  have hj : N (i,j) = s := by simp [hN, i, j]
  have hl : N (i,l) = s⁻¹ := by
    simp only [hN, i, l, pow_zero, one_mul]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show f-1+1 = f by omega, hs]
  have h1 := N.symm_apply_apply (i,j)
  have h2 := N.symm_apply_apply (i,l)
  rw [hj] at h1
  rw [hl] at h2
  have hh := congrArg (fun a : MonoidAlgebra K (G H) => a.coeff (1,s)) h

  simp [A, invStar, h1, h2, i, j, l] at hh
  have cp : Nat.Coprime 2 (2^f-1) := by
    rw [Nat.coprime_two_left, he]
    exact ⟨2^(f-1)-1, by omega⟩
  have hw := hz.pow_of_coprime (2^ν) (cp.pow_left ν)
  have := hw.pow_inj hb hc hh
  omega
