import OMAStatements.S_mo_346123
import Mathlib

/-!
# Proof of mo-346123

Computes the Smith normal form of `!![(p : ℤ), 0; x, (p : ℤ)]` for a prime `p`:
- If `(p : ℤ) ∣ x`, writes `x = p * k` and takes `U = !![1, 0; -k, 1]`, `V = 1`.
- If `¬ (p : ℤ) ∣ x`, `Int.gcd x p = 1`; using Bézout's identity `u * x + v * p = 1`
  (`Int.gcd_eq_gcd_ab`), takes `U = !![v, u; -x, p]` and `V = !![1, -u * p; 0, 1]`.
-/

open OMA.S_mo_346123

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  by_cases hdvd : (p : ℤ) ∣ x
  · obtain ⟨k, rfl⟩ := hdvd
    have hgcd : Int.gcd ((p : ℤ) * k) (p : ℤ) = p := by
      have : Int.gcd ((p : ℤ) * k) (p : ℤ) = (p : ℕ).gcd (p * k.natAbs) := by
        rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_comm]
      rw [this]
      exact Nat.gcd_eq_left (dvd_mul_right p k.natAbs)
    have hgcd' : (Int.gcd ((p : ℤ) * k) p : ℤ) = p := by exact_mod_cast hgcd
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -k, 1]
    let V : Matrix (Fin 2) (Fin 2) ℤ := 1
    refine ⟨U, V, ?_, ?_, ?_⟩
    · have hdet : U.det = 1 := by simp [U, Matrix.det_fin_two]
      rw [hdet]; exact isUnit_one
    · simp [V]
    · rw [hgcd']
      have hdiv : (p : ℤ) ^ 2 / (p : ℤ) = (p : ℤ) := by
        rw [sq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)]
      rw [hdiv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
  · have hndvd_nat : ¬ p ∣ x.natAbs := fun h => hdvd (Int.natCast_dvd.mpr h)
    have hcop : Nat.Coprime x.natAbs p := (hp.coprime_iff_not_dvd.mpr hndvd_nat).symm
    have hgcd : Int.gcd x (p : ℤ) = 1 := by simpa [Int.gcd] using hcop
    have hgcd' : (Int.gcd x (p : ℤ) : ℤ) = 1 := by exact_mod_cast hgcd
    have hbez := Int.gcd_eq_gcd_ab x (p : ℤ)
    rw [hgcd'] at hbez
    let u : ℤ := Int.gcdA x (p : ℤ)
    let v : ℤ := Int.gcdB x (p : ℤ)
    have huv : x * u + (p : ℤ) * v = 1 := hbez.symm
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![v, u; -x, (p : ℤ)]
    let V : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u * (p : ℤ); 0, 1]
    refine ⟨U, V, ?_, ?_, ?_⟩
    · have hdet : U.det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      rw [hdet]; exact isUnit_one
    · have hdet : V.det = 1 := by
        rw [Matrix.det_fin_two]
        simp [V]
      rw [hdet]; exact isUnit_one
    · rw [hgcd', Int.ediv_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal] <;>
        simp [U, V]
      · linear_combination huv
      · linear_combination -(u * (p : ℤ)) * huv
      · ring
      · ring
