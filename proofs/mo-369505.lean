import OMAStatements.S_mo_369505
import Mathlib

open OMA.S_mo_369505 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  classical
  refine ⟨fun p => if p.natDegree = 0 ∧ 0 ≤ p.coeff 0 then C (2 ^ (p.coeff 0).toNat) else 0,
    ?_, ?_, ?_⟩
  · intro p _
    show (if p.natDegree = 0 ∧ 0 ≤ p.coeff 0 then (C (2 ^ (p.coeff 0).toNat) : ℤ[X]) else 0) ∈ Rplus
    split_ifs with h
    · right
      rw [leadingCoeff_C]
      positivity
    · left
      rfl
  · show (if (0 : ℤ[X]).natDegree = 0 ∧ 0 ≤ (0 : ℤ[X]).coeff 0
      then (C (2 ^ ((0 : ℤ[X]).coeff 0).toNat) : ℤ[X]) else 0) = 1
    simp
  · intro p hp
    show (if (p + 1).natDegree = 0 ∧ 0 ≤ (p + 1).coeff 0
        then (C (2 ^ ((p + 1).coeff 0).toNat) : ℤ[X]) else 0)
      = 2 * (if p.natDegree = 0 ∧ 0 ≤ p.coeff 0 then (C (2 ^ (p.coeff 0).toNat) : ℤ[X]) else 0)
    have hdeg : (p + 1).natDegree = p.natDegree := by
      have h := natDegree_add_C (p := p) (a := (1 : ℤ))
      rwa [map_one] at h
    have hc : (p + 1).coeff 0 = p.coeff 0 + 1 := by simp
    by_cases h0 : p.natDegree = 0
    · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hnn : 0 ≤ p.coeff 0 := by
        rcases hp with hp | hp
        · rw [hp]
          simp
        · rw [hpC, leadingCoeff_C] at hp
          exact hp.le
      rw [if_pos ⟨by rw [hdeg]; exact h0, by rw [hc]; linarith⟩, if_pos ⟨h0, hnn⟩, hc,
        Int.toNat_add hnn (by norm_num), pow_add]
      simp only [Int.toNat_one, pow_one, map_mul]
      rw [mul_comm]
      rfl
    · rw [if_neg (fun h => h0 (by rw [← hdeg]; exact h.1)), if_neg (fun h => h0 h.1), mul_zero]
