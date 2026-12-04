import OMAStatements.S_mo_369505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨fun p => if p.natDegree = 0 then Polynomial.C ((2:ℤ) ^ (p.coeff 0).toNat) else 0, ?_, ?_, ?_⟩
  · intro p _
    show (if p.natDegree = 0 then Polynomial.C ((2:ℤ) ^ (p.coeff 0).toNat) else 0)
      ∈ OMA.S_mo_369505.Rplus
    split_ifs with h
    · right
      rw [Polynomial.leadingCoeff_C]
      positivity
    · left
      rfl
  · simp
  · intro p hp
    show (if (p + 1).natDegree = 0 then Polynomial.C ((2:ℤ) ^ ((p + 1).coeff 0).toNat) else 0)
      = 2 * (if p.natDegree = 0 then Polynomial.C ((2:ℤ) ^ (p.coeff 0).toNat) else 0)
    have h1C : (1 : Polynomial ℤ) = Polynomial.C 1 := Polynomial.C_1.symm
    have h' : (p + 1).natDegree = p.natDegree := by
      rw [h1C, Polynomial.natDegree_add_C]
    by_cases h : p.natDegree = 0
    · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
      have hn : 0 ≤ p.coeff 0 := by
        rcases hp with hp | hp
        · rw [hp]
          simp
        · rw [hpC, Polynomial.leadingCoeff_C] at hp
          exact hp.le
      have hc : ((p + 1).coeff 0).toNat = (p.coeff 0).toNat + 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero]
        omega
      rw [if_pos (by rw [h']; exact h), if_pos h, hc, pow_succ, Polynomial.C_mul, mul_comm]
      simp
    · rw [if_neg (by rw [h']; exact h), if_neg h, mul_zero]
