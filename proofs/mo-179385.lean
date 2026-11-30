import OMAStatements.S_mo_179385

namespace MO179385

open Polynomial

theorem H2 : hermite 2 = X ^ 2 - 1 := by
  rw [hermite_succ 1, hermite_one]
  simp
  ring

theorem H3 : hermite 3 = X ^ 3 - 3 * X := by
  rw [hermite_succ 2, H2]
  simp
  ring

theorem H4 : hermite 4 = X ^ 4 - 6 * X ^ 2 + 3 := by
  rw [hermite_succ 3, H3]
  simp
  ring

theorem uniq (J J₀ : ℚ[X]) (h : derivative J = derivative J₀) (h0 : J.eval 0 = 0)
    (h0' : J₀.eval 0 = 0) : J = J₀ := by
  have hd : derivative (J - J₀) = 0 := by rw [derivative_sub, h, sub_self]
  have hn := Polynomial.derivative_eq_zero.mp hd
  have hC := eq_C_of_natDegree_eq_zero hn
  have he : (J - J₀).eval 0 = 0 := by rw [eval_sub, h0, h0', sub_self]
  rw [hC, eval_C] at he
  rw [he, C_0] at hC
  exact sub_eq_zero.mp hC

theorem q1 : (hermite 1).map (Int.castRingHom ℚ) = X := by
  rw [hermite_one]
  simp

theorem q2 : (hermite 2).map (Int.castRingHom ℚ) = X ^ 2 - 1 := by
  rw [H2]
  simp

theorem q3 : (hermite 3).map (Int.castRingHom ℚ) = X ^ 3 - 3 * X := by
  rw [H3]
  simp

theorem q4 : (hermite 4).map (Int.castRingHom ℚ) = X ^ 4 - 6 * X ^ 2 + 3 := by
  rw [H4]
  simp

end MO179385

open Polynomial MO179385 in
theorem OMA.solution : type_of% @OMA.S_mo_179385.main := by
  intro n h1 h4
  interval_cases n
  · have hP : (derivative ((hermite 1).map (Int.castRingHom ℚ))) ^ 2
        = derivative (X : ℚ[X]) := by
      rw [q1]
      apply Polynomial.funext
      intro x
      simp
    refine ⟨⟨X, hP.symm, by simp⟩, ?_⟩
    intro J hJ h0
    have hJ' : J = X := uniq J _ (hJ.trans hP) h0 (by simp)
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hJ', hIcc]
    apply Polynomial.funext
    intro x
    simp [Nat.choose]
    ring
  · have hP : (derivative ((hermite 2).map (Int.castRingHom ℚ))) ^ 2
        = derivative (C (4 / 3) * X ^ 3 : ℚ[X]) := by
      rw [q2]
      apply Polynomial.funext
      intro x
      simp
      ring
    refine ⟨⟨C (4 / 3) * X ^ 3, hP.symm, by simp⟩, ?_⟩
    intro J hJ h0
    have hJ' : J = C (4 / 3) * X ^ 3 := uniq J _ (hJ.trans hP) h0 (by simp)
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hJ', hIcc]
    apply Polynomial.funext
    intro x
    simp [Nat.choose]
    ring
  · have hP : (derivative ((hermite 3).map (Int.castRingHom ℚ))) ^ 2
        = derivative (C (9 / 5) * X ^ 5 - C 6 * X ^ 3 + C 9 * X : ℚ[X]) := by
      rw [q3]
      apply Polynomial.funext
      intro x
      simp
      ring
    refine ⟨⟨C (9 / 5) * X ^ 5 - C 6 * X ^ 3 + C 9 * X, hP.symm, by simp⟩, ?_⟩
    intro J hJ h0
    have hJ' : J = C (9 / 5) * X ^ 5 - C 6 * X ^ 3 + C 9 * X := uniq J _ (hJ.trans hP) h0 (by simp)
    have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hJ', hIcc]
    apply Polynomial.funext
    intro x
    simp [Nat.choose]
    ring
  · have hP : (derivative ((hermite 4).map (Int.castRingHom ℚ))) ^ 2
        = derivative (C (16 / 7) * X ^ 7 - C (96 / 5) * X ^ 5 + C 48 * X ^ 3 : ℚ[X]) := by
      rw [q4]
      apply Polynomial.funext
      intro x
      simp
      ring
    refine ⟨⟨C (16 / 7) * X ^ 7 - C (96 / 5) * X ^ 5 + C 48 * X ^ 3, hP.symm, by simp⟩, ?_⟩
    intro J hJ h0
    have hJ' : J = C (16 / 7) * X ^ 7 - C (96 / 5) * X ^ 5 + C 48 * X ^ 3 := uniq J _ (hJ.trans hP) h0 (by simp)
    have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hJ', hIcc]
    apply Polynomial.funext
    intro x
    simp [Nat.choose, Nat.factorial]
    ring
