import OMAStatements.S_mo_369505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨fun p => if p.natDegree = 0 then Polynomial.C (2 ^ (p.coeff 0).toNat) else 0, ?_, ?_, ?_⟩
  · intro p _
    show (if p.natDegree = 0 then Polynomial.C (2 ^ (p.coeff 0).toNat) else (0 : Polynomial ℤ)) ∈
      OMA.S_mo_369505.Rplus
    split_ifs with h
    · right
      rw [Polynomial.leadingCoeff_C]
      positivity
    · left
      rfl
  · simp
  · intro p hp
    show (if (p + 1).natDegree = 0 then Polynomial.C (2 ^ ((p + 1).coeff 0).toNat) else
        (0 : Polynomial ℤ)) =
      2 * (if p.natDegree = 0 then Polynomial.C (2 ^ (p.coeff 0).toNat) else (0 : Polynomial ℤ))
    have hdeg : (p + 1).natDegree = p.natDegree := by
      rw [← Polynomial.C_1, Polynomial.natDegree_add_C]
    rw [hdeg]
    split_ifs with h
    · have hc : 0 ≤ p.coeff 0 := by
        rcases hp with h0 | hpos
        · rw [h0]
          simp
        · have h1 : p.leadingCoeff = p.coeff 0 := by rw [Polynomial.leadingCoeff, h]
          linarith
      have e : ((p + 1).coeff 0).toNat = (p.coeff 0).toNat + 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero]
        omega
      rw [e, pow_succ, mul_comm, Polynomial.C_mul]
      rfl
    · simp
