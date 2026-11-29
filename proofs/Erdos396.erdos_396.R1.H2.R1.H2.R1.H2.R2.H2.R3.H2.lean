import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R3.H2`

For every `i < 18`, every prime `q ≤ 17` divides `(2431 * 18!) / (i + 1)` (in particular `2`
divides it), so any prime `p` dividing `(2431 * 18!) / (i + 1) * (t + 1) - 1` satisfies
`19 ≤ p`, hence `i < p` and `Odd p`.
-/

private lemma fact18_val : Nat.factorial 18 = 6402373705728000 := by
  decide

private lemma dvd_lcm18 {i : ℕ} (hi : i < 18) : i + 1 ∣ 12252240 := by
  interval_cases i <;> decide

private lemma prime_le17_dvd_form_coeff {i p : ℕ} (hi : i < 18) (hp : p.Prime) (hp17 : p ≤ 17) :
    p ∣ (2431 * Nat.factorial 18) / (i + 1) := by
  apply Nat.dvd_div_of_mul_dvd
  rw [mul_comm]
  by_cases hp7 : p ≤ 7
  · have hp210 : p ∣ 210 := by
      interval_cases p <;> first | decide | (exfalso; revert hp; decide)
    have h1 : p * (i + 1) ∣ 210 * 12252240 := Nat.mul_dvd_mul hp210 (dvd_lcm18 hi)
    have h2 : 210 * 12252240 ∣ Nat.factorial 18 := by rw [fact18_val]; decide
    exact (h1.trans h2).trans (dvd_mul_left _ 2431)
  · have hp2431 : p ∣ 2431 := by
      interval_cases p <;> first | decide | (exfalso; revert hp; decide)
    exact Nat.mul_dvd_mul hp2431 (Nat.dvd_factorial (Nat.succ_pos i) (by omega))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  intro i t p hi hp hdvd
  have hpos : 1 ≤ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) := by
    have h1 : 1 ≤ (2431 * Nat.factorial 18) / (i + 1) := by
      apply Nat.div_pos
      · rw [fact18_val]; omega
      · omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero t))
  have hgt17 : 17 < p := by
    by_contra hle
    have hcoeff := prime_le17_dvd_form_coeff hi hp (by omega)
    have hprod := dvd_mul_of_dvd_left hcoeff (t + 1)
    have h1dvd : p ∣ 1 := by
      have hsub := Nat.dvd_sub hprod hdvd
      rwa [Nat.sub_sub_self hpos] at hsub
    exact hp.not_dvd_one h1dvd
  refine ⟨by omega, ?_⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

