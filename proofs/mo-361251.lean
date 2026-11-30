import OMAStatements.S_mo_361251

open Polynomial

private theorem odd_square_mod_eight (x : ℤ) (hx : Odd x) : x ^ 2 ≡ 1 [ZMOD 8] := by
  obtain ⟨k, rfl⟩ := hx
  rw [Int.modEq_iff_dvd]
  by_cases h : Even k
  · obtain ⟨j, rfl⟩ := h
    exact ⟨-j * (2 * j + 1), by ring⟩
  · obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp h
    exact ⟨-(2 * j + 1) * (j + 1), by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hfc : f.coeff 2 = 1 := hfd ▸ hf
  have hgc : g.coeff 2 = 1 := hgd ▸ hg
  have hfdiscr : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
    rw [discr_of_degree_eq_two (by rw [degree_eq_natDegree hf.ne_zero, hfd]; rfl), hfc, mul_one]
  have hgdiscr : g.discr = g.coeff 1 ^ 2 - 4 * g.coeff 0 := by
    rw [discr_of_degree_eq_two (by rw [degree_eq_natDegree hg.ne_zero, hgd]; rfl), hgc, mul_one]
  have hcoeff (i : ℕ) : f.coeff i ≡ g.coeff i [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [coeff_map, Int.coe_castRingHom] using congrArg (fun p => coeff p i) hmap
  have ho : Odd (f.coeff 1) := by
    by_contra hn
    obtain ⟨j, hj⟩ := Int.not_odd_iff_even.mp hn
    obtain ⟨k, hk⟩ := hodd
    rw [hfdiscr, hj] at hk
    have hp : (j + j) ^ 2 - 4 * f.coeff 0 = 2 * (2 * j ^ 2 - 2 * f.coeff 0) := by ring
    omega
  have hsq := odd_square_mod_eight _ ho
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp (hcoeff 1)
  obtain ⟨k, hk⟩ := ho
  have ho' : Odd (g.coeff 1) := ⟨j + k, by omega⟩
  rw [hfdiscr, hgdiscr]
  refine (hsq.trans (odd_square_mod_eight _ ho').symm).sub ?_
  rw [Int.modEq_iff_dvd]
  obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp (hcoeff 0)
  exact ⟨l, by omega⟩
