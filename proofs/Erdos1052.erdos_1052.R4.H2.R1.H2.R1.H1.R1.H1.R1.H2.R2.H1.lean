import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro q n r k hq hn hr hval hk hkn hdiv
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨e, m, hm, hfactor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r hr.ne_one
  letI : NeZero (m : ZMod r) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m r).mp h)⟩
  have hroot : (cyclotomic n (ZMod r)).IsRoot (q : ZMod r) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr (Int.natCast_dvd.mpr hval)
    have hev := eval_map_apply (p := cyclotomic n ℤ) (f := Int.castRingHom (ZMod r)) (q : ℤ)
    simpa [IsRoot.def, map_cyclotomic] using hev.trans hz
  rw [hfactor] at hroot
  have hprim := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot
  have hpow : (q : ZMod r) ^ k = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hdiv
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hmk := Nat.le_of_dvd hk (hprim.dvd_of_pow_eq_one k hpow)
  have he : e ≠ 0 := by
    rintro rfl
    simp at hfactor
    omega
  have hqr : (q : ZMod r) ≠ 0 := by
    rintro h
    simp [h, zero_pow hk.ne'] at hpow
  have hmr := hprim.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one hqr)
  rw [hfactor]
  refine ⟨dvd_mul_of_dvd_left (dvd_pow_self r he) _, ?_⟩
  intro s hs hsn
  rcases hs.dvd_mul.mp hsn with h | h
  · exact Nat.le_of_dvd hr.pos (hs.dvd_of_dvd_pow h)
  · have := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) (h.trans hmr)
    omega
