import OMAStatements.S_mo_369505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  classical
  refine ⟨fun p => if p.natDegree = 0 ∧ 0 ≤ p.coeff 0 then Polynomial.C (2 ^ (p.coeff 0).toNat) else 0,
    ?_, ?_, ?_⟩
  · intro p _
    simp only [OMA.S_mo_369505.Rplus, Set.mem_setOf_eq]
    split_ifs
    · right; rw [Polynomial.leadingCoeff_C]; positivity
    · left; rfl
  · simp
  · intro p hp
    simp only [OMA.S_mo_369505.Rplus, Set.mem_setOf_eq] at hp
    have hdeg : (p + 1).natDegree = p.natDegree := by
      rw [← Polynomial.C_1, Polynomial.natDegree_add_C]
    have hc : (p + 1).coeff 0 = p.coeff 0 + 1 := by simp
    simp only [hdeg, hc]
    by_cases h0 : p.natDegree = 0
    · have hpc : 0 ≤ p.coeff 0 := by
        rcases hp with hp | hp
        · simp [hp]
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.leadingCoeff_C] at hp
          exact hp.le
      rw [if_pos ⟨h0, by linarith⟩, if_pos ⟨h0, hpc⟩]
      rw [show (p.coeff 0 + 1).toNat = (p.coeff 0).toNat + 1 by omega, pow_succ, map_mul]
      simp only [map_ofNat]
      ring
    · simp [h0]
