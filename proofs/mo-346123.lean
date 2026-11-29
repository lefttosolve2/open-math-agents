import OMAStatements.S_mo_346123
import Mathlib

namespace OMA.P346123

open OMA.S_mo_346123

theorem main : ∀ (p : ℕ), p.Prime → ∀ x : ℤ,
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * !![(p : ℤ), 0; x, (p : ℤ)] * V =
        Matrix.diagonal ![(Int.gcd x p : ℤ), ((p : ℤ) ^ 2) / (Int.gcd x p : ℤ)] := by
  intro p hp x
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hd : (p : ℤ) ∣ x
  · obtain ⟨k, hk⟩ := hd
    have hg : Int.gcd x p = p := by
      have h1 : p ∣ x.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
      unfold Int.gcd
      simpa using Nat.gcd_eq_right h1
    rw [hg]
    have h2 : (p : ℤ) ^ 2 / (p : ℤ) = p := by
      rw [pow_two]; exact Int.mul_ediv_cancel _ hp0
    rw [h2]
    refine ⟨!![1, 0; -k, 1], 1, ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp
    · subst hk
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hc : Nat.Coprime p x.natAbs := (Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => hd (Int.natCast_dvd.mpr h))
    have hg : Int.gcd x p = 1 := by
      have h5 : Nat.gcd x.natAbs p = 1 := hc.symm
      simpa [Int.gcd] using h5
    have hb := Int.gcd_eq_gcd_ab x p
    rw [hg] at hb
    set a := Int.gcdB x p
    set b := Int.gcdA x p
    rw [hg]
    refine ⟨!![a, b; -x, p], !![1, -(b * p); 0, 1], ?_, ?_, ?_⟩
    · have : a * p + b * x = 1 := by push_cast at hb; linarith
      simp [Matrix.det_fin_two]
      rw [this]; exact isUnit_one
    · simp [Matrix.det_fin_two]
    · have h3 : (p : ℤ) ^ 2 / ((1 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by simp
      rw [h3]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals (push_cast at hb; first | ring1 | linarith | linear_combination ((p : ℤ) * b) * hb)

end OMA.P346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := OMA.P346123.main
