import OMAStatements.S_oeis_a003625

open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a003625.main := by
  intro p hp
  have hd : (X ^ 2 + X + 2 : (ZMod p)[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  have hne : (X ^ 2 + X + 2 : (ZMod p)[X]) ≠ 0 := fun h => by simp [h] at hd
  simp [mem_roots hne]
  obtain rfl | h2 := eq_or_ne p 2
  · exact iff_of_false (by decide) fun h => h 0 rfl
  obtain rfl | h7 := eq_or_ne p 7
  · exact iff_of_false (by decide) fun h => h 3 rfl
  have hc : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))
  have e : (∀ x : ZMod p, ¬ x ^ 2 + x + 2 = 0) ↔ legendreSym p (-7) = -1 := by
    rw [legendreSym.eq_neg_one_iff, ← not_exists, not_iff_not]
    push_cast
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨2 * x + 1, by linear_combination -4 * hx⟩
    · rintro ⟨y, hy⟩
      exact ⟨(y - 1) * 2⁻¹, by linear_combination (-(2 : ZMod p)⁻¹ ^ 2) * hy - (2⁻¹ * y + 3 * 2⁻¹ + 2) * hc⟩
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.2 h2
  rw [e, jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right _ (Nat.odd_iff.2 hodd),
    show 4 * (-7 : ℤ).natAbs = 28 from rfl, show p % 7 = p % 28 % 7 by omega]
  have : p % 28 % 2 = 1 := by omega
  have : p % 28 % 7 ≠ 0 := fun h =>
    h7 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 (Nat.dvd_of_mod_eq_zero (by omega))).symm
  have : p % 28 < 28 := by omega
  generalize p % 28 = r at *
  interval_cases r <;> norm_num at *
