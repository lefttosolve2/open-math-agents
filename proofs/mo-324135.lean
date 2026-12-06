import OMAStatements.S_mo_324135
import Mathlib

/-!
# Proof of mo-324135: Two symplectic planes in R^4 with no common compatible J

We verify the elementary algebraic properties of `a, f, b, g`, `A, B`, and `volume`, and rule
out any `A, B`-invariant compatible `J` by showing `(J a) 1 > 0` forces `(J b) 0 = (J g) 0 = 0`,
so `J b = (J b) 3 • g` and `J (J b) = -b` cannot match at coordinate `0`.
-/

namespace OMA.P_mo_324135

open OMA.S_mo_324135

theorem main_proof : type_of% @OMA.S_mo_324135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [omega, a, f]
  · simp [omega, b, g]
  · intro x hA hB
    rcases hA with ⟨h2, h3⟩
    rcases hB with ⟨h02, h1⟩
    ext i
    fin_cases i <;> simp [h1, h2, h3, h02]
  · intro x
    refine ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩
    ext i
    fin_cases i <;> simp [a, f, b, g] <;> ring
  · simp [volume, omega, a, f, b, g]
  · rintro ⟨J, ⟨hJ2, hJomega, hJpos⟩, hJA, hJB⟩
    have haA : A a := by simp [A, a]
    have hbB : B b := by simp [B, b]
    have hgB : B g := by simp [B, g]
    have hJaA : A (J a) := hJA a haA
    have hJbB : B (J b) := hJB b hbB
    have hJgB : B (J g) := hJB g hgB
    have hpos_a : 0 < omega a (J a) := hJpos a (by intro h; have := congrFun h 0; norm_num [a] at this)
    have hJa1 : 0 < (J a) 1 := by
      simpa [omega, a, hJaA.1, hJaA.2] using hpos_a
    have h_ab : omega (J a) (J b) = 0 := by
      rw [hJomega]
      simp [omega, a, b]
    have h_ag : omega (J a) (J g) = 0 := by
      rw [hJomega]
      simp [omega, a, g]
    have hJb0 : (J b) 0 = 0 := by
      have hmul : -((J a) 1 * (J b) 0) = 0 := by
        simpa [omega, hJaA.1, hJaA.2, hJbB.1, hJbB.2] using h_ab
      rcases mul_eq_zero.mp (neg_eq_zero.mp hmul) with h | h
      · linarith
      · exact h
    have hJg0 : (J g) 0 = 0 := by
      have hmul : -((J a) 1 * (J g) 0) = 0 := by
        simpa [omega, hJaA.1, hJaA.2, hJgB.1, hJgB.2] using h_ag
      rcases mul_eq_zero.mp (neg_eq_zero.mp hmul) with h | h
      · linarith
      · exact h
    have hJb_eq : J b = ((J b) 3) • g := by
      ext i
      fin_cases i
      · simp [g, hJb0]
      · simp [g, hJbB.2]
      · simp [g, hJb0, hJbB.1.symm]
      · simp [g]
    have hJJb := congrFun (hJ2 b) 0
    rw [hJb_eq, map_smul] at hJJb
    simp [b, hJg0] at hJJb

end OMA.P_mo_324135

theorem OMA.solution : type_of% @OMA.S_mo_324135.main := OMA.P_mo_324135.main_proof
