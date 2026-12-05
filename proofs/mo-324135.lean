import OMAStatements.S_mo_324135
import Mathlib

/-!
The first five parts are direct computations. For the last: if J preserves both planes, then
omega a (J a) = (J a) 1 is positive, while omega (J a) (J (J b)) = omega (J a) (-b) = (J a) 1
must equal omega a (J b) = (J b) 1 = 0.
-/

open OMA.S_mo_324135 in
theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  have a0 : a 0 = 1 := by simp [a]
  have a1 : a 1 = 0 := by simp [a]
  have a2 : a 2 = 0 := by simp [a]
  have a3 : a 3 = 0 := by simp [a]
  have b0 : b 0 = 1 := by simp [b]
  have b1 : b 1 = 0 := by simp [b]
  have b2 : b 2 = 1 := by simp [b]
  have b3 : b 3 = 0 := by simp [b]
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f 1 = 1 := by simp [f]
  have f2 : f 2 = 0 := by simp [f]
  have f3 : f 3 = 0 := by simp [f]
  have g0 : g 0 = 0 := by simp [g]
  have g1 : g 1 = 0 := by simp [g]
  have g2 : g 2 = 0 := by simp [g]
  have g3 : g 3 = 1 := by simp [g]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [omega, a0, a1, a2, a3, f0, f1, f2, f3]
  · norm_num [omega, b0, b1, b2, b3, g0, g1, g2, g3]
  · rintro x ⟨h2, h3⟩ ⟨h02, h1⟩
    have e0 : x 0 = 0 := by rw [h02, h2]
    funext i
    fin_cases i
    exacts [e0, h1, h2, h3]
  · intro x
    refine ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩
    funext i
    fin_cases i <;> norm_num [a, f, b, g] <;> rfl
  · norm_num [volume, omega, a0, a1, a2, a3, f0, f1, f2, f3, b0, b1, b2, b3, g0, g1, g2, g3]
  · rintro ⟨J, ⟨hJ2, hJom, hJpos⟩, hA, hB⟩
    have hAa : A a := ⟨a2, a3⟩
    obtain ⟨ha2, ha3⟩ := hA _ hAa
    have hBb : B b := ⟨b0.trans b2.symm, b1⟩
    obtain ⟨-, hb1⟩ := hB _ hBb
    have ha0 : a ≠ 0 := by
      intro h
      have h' := congrFun h 0
      rw [a0] at h'
      norm_num at h'
    have hp := hJpos a ha0
    have h2 := hJom a (J b)
    rw [hJ2 b] at h2
    simp only [omega, Pi.neg_apply] at hp h2
    simp only [a0, a1, a2, a3, b0, b1, b2, b3, ha2, ha3, hb1] at hp h2
    linarith
