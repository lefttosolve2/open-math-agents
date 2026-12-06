import OMAReductions.R_oeis_a171749_R1

/-! `4 X ^ 2 + 7 X + 2` is primitive (`gcd(7, 2) = 1`), so by Gauss's lemma it is irreducible over
`ℤ` iff it is over `ℚ`. There it has degree 2, so it is irreducible iff it has no root, and a
rational root `x` would give `(8 x + 7) ^ 2 = 17`, while `17` is not a square. -/

namespace OMA.R_oeis_a171749_R1_H2

open Polynomial

theorem main : OMA.R_oeis_a171749_R1.H2 := by
  show Irreducible (C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 : ℤ[X])
  set f : ℤ[X] := C (4 : ℤ) * X ^ 2 + C 7 * X + C 2 with hf
  have hdeg : f.natDegree = 2 := by
    rw [hf]; compute_degree!
  have hc0 : f.coeff 0 = 2 := by rw [hf]; simp
  have hc1 : f.coeff 1 = 7 := by rw [hf]; simp
  have hprim : f.IsPrimitive := by
    intro r hr
    have h1 : r ∣ f.coeff 1 := (Polynomial.C_dvd_iff_dvd_coeff r f).mp hr 1
    have h0 : r ∣ f.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r f).mp hr 0
    rw [hc1] at h1; rw [hc0] at h0
    have : r ∣ 1 := by
      have : (1:ℤ) = 7 - 3 * 2 := by norm_num
      rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right h0 3)
    exact isUnit_of_dvd_one this
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hdq : (f.map (Int.castRingHom ℚ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  rw [Polynomial.mem_roots (by intro h; rw [h] at hdq; simp at hdq)] at hx
  have hev : 4 * x ^ 2 + 7 * x + 2 = 0 := by
    simpa [hf, Polynomial.IsRoot] using hx
  have hsq : (8 * x + 7) ^ 2 = 17 := by linear_combination 16 * hev
  have : IsSquare (17 : ℚ) := ⟨8 * x + 7, by rw [← hsq]; ring⟩
  rw [show (17:ℚ) = ((17:ℕ):ℚ) by norm_num, Rat.isSquare_natCast_iff] at this
  obtain ⟨k, hk⟩ := this
  have hk5 : k ≤ 5 := by nlinarith
  interval_cases k <;> omega

end OMA.R_oeis_a171749_R1_H2

theorem OMA.solution : OMA.R_oeis_a171749_R1.H2 := OMA.R_oeis_a171749_R1_H2.main
