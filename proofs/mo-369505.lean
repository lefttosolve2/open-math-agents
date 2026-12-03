import OMAStatements.S_mo_369505
import Mathlib

open Polynomial OMA.S_mo_369505

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  let g : ℤ[X] → ℤ[X] := fun p => if p.natDegree = 0 then C (2^(p.coeff 0).toNat) else 0
  refine ⟨g,?_,by simp [g],?_⟩
  · intro p _
    by_cases h : p.natDegree = 0
    · right
      change 0 < (g p).leadingCoeff
      rw [show g p = C (2^(p.coeff 0).toNat) from if_pos h, leadingCoeff_C]
      positivity
    · left
      simp [g,h]
  · intro p hp
    by_cases h : p.natDegree = 0
    · have he := eq_C_of_natDegree_eq_zero h
      let c := p.coeff 0
      change p = C c at he
      have hc : 0 ≤ c := by
        change p = 0 ∨ 0 < p.leadingCoeff at hp
        rw [he, leadingCoeff_C] at hp
        rcases hp with hp | hp
        · have hh := congrArg (fun q : ℤ[X] => q.coeff 0) hp
          simpa using hh.ge
        · exact hp.le
      rw [he, ← map_one (C : ℤ →+* ℤ[X]), ← map_add]
      simp only [g, natDegree_C, if_true, coeff_C_zero]
      rw [← show C (2:ℤ) = (2:ℤ[X]) by norm_num, ← map_mul]
      rw [show (c+1).toNat = c.toNat+1 by omega, pow_succ, mul_comm]
    · have h' : (p+1).natDegree = p.natDegree :=
        natDegree_add_eq_left_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero h)
      simp [g,h,h']
