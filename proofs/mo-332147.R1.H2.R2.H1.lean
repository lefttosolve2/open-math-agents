import OMAReductions.R_mo_332147_R1_H2_R2

private lemma square_symbol {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hlt : s < p) :
    jacobiSym ((s : ℤ)^2) p = 1 := by
  apply jacobiSym.sq_one'
  exact (hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hs h).not_gt hlt)).symm.gcd_eq_one

private lemma odd_factor_symbol {p u : ℕ} (hp : p % 8 = 7) (hu : Odd u)
    (hd : u ∣ p + 1) : jacobiSym (u : ℤ) p = 1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hmod : (-1 : ℤ) ≡ (p : ℤ) [ZMOD (u : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    simpa only [sub_neg_eq_add] using (show (u : ℤ) ∣ (p : ℤ) + 1 by exact_mod_cast hd)
  have hflip := jacobiSym.mod_left' hmod.symm
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu) with h | h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hodd, hflip,
      jacobiSym.at_neg_one hu, ZMod.χ₄_nat_one_mod_four h]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h (by omega), hflip,
      jacobiSym.at_neg_one hu, ZMod.χ₄_nat_three_mod_four h, neg_neg]

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R2.H1 := by
  rintro n p ⟨hp, hnp, hpn⟩ cases
  have signs (h8 : p % 8 = 5 ∨ p % 8 = 7) (h : jacobiSym (2*(n : ℤ)) p = 1) :
      jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2*(n : ℤ)) p = 1 := by
    refine ⟨?_, h⟩
    have hodd : Odd p := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.neg _ hodd]
    rw [jacobiSym.mul_left, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight] at h
    rcases h8 with h5 | h7
    · rw [ZMod.χ₄_nat_one_mod_four (by omega : p % 4 = 1)]
      simp [h5, show p % 2 ≠ 0 by omega] at h
      linarith
    · rw [ZMod.χ₄_nat_three_mod_four (by omega : p % 4 = 3)]
      simp [h7, show p % 2 ≠ 0 by omega] at h
      simp [h]
  rcases cases with ⟨h8, s, hs, he⟩ | ⟨u, hu, ⟨s, hs, he⟩, h7, hd⟩
  · apply signs h8
    have hsq : s ≤ s^2 := by nlinarith [Nat.mul_le_mul_right s hs]
    have hz : 2*(n : ℤ) = (p : ℤ) + (s : ℤ)^2 := by exact_mod_cast he
    rw [hz, jacobiSym.mod_left' (show ((p : ℤ) + (s : ℤ)^2) % p = (s : ℤ)^2 % p by simp)]
    exact square_symbol hp hs (by omega)
  · apply signs (Or.inr h7)
    have hu1 : 1 ≤ u := by obtain ⟨k, hk⟩ := hu; omega
    have hsq : s ≤ s^2 := by nlinarith [Nat.mul_le_mul_right s hs]
    have hle := Nat.mul_le_mul_right (s^2) hu1
    have h2 : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h7, show p % 2 ≠ 0 by omega]
    have hsp : s < p := by rcases he with h | h <;> nlinarith
    rcases he with he | he <;> rw [he] <;> push_cast <;>
      simp only [jacobiSym.mul_left, h2, odd_factor_symbol h7 hu hd,
        square_symbol hp hs hsp, one_mul]
