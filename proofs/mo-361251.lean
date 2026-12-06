import OMAStatements.S_mo_361251

open Polynomial

private lemma odd_sq_mod8 (b : ℤ) (hb : Odd b) : b ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hb
  have hk : 2 ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  obtain ⟨m, hm⟩ := hk
  have h8 : (2 * k + 1) ^ 2 = 8 * m + 1 := by
    calc (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * m) + 1 := by rw [hm]
      _ = 8 * m + 1 := by ring
  omega

private lemma discr_deg2 (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree = 2) :
    f.discr = (f.coeff 1) ^ 2 - 4 * f.coeff 0 := by
  have hdeg : f.degree = 2 := by
    rw [← Nat.cast_two, degree_eq_iff_natDegree_eq_of_pos two_pos]
    exact hd
  rw [Polynomial.discr_of_degree_eq_two hdeg, show f.coeff 2 = 1 from hd ▸ hf.leadingCoeff, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmod hodd
  rw [discr_deg2 f hf hfd, discr_deg2 g hg hgd]
  have h1 : (f.coeff 1 : ZMod 2) = (g.coeff 1 : ZMod 2) := by
    have := congrArg (fun p => p.coeff 1) hmod
    simpa [coeff_map] using this
  have h0 : (f.coeff 0 : ZMod 2) = (g.coeff 0 : ZMod 2) := by
    have := congrArg (fun p => p.coeff 0) hmod
    simpa [coeff_map] using this
  have hdvd1 : (2 : ℤ) ∣ f.coeff 1 - g.coeff 1 := by
    have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
    rw [h2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h1
  have hdvd0 : (2 : ℤ) ∣ f.coeff 0 - g.coeff 0 := by
    have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
    rw [h2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h0
  rw [discr_deg2 f hf hfd] at hodd
  have hodd1 : Odd (f.coeff 1) := by
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    obtain ⟨m, hm⟩ := hev
    obtain ⟨k, hk⟩ := hodd
    have : (f.coeff 1) ^ 2 - 4 * f.coeff 0 = 2 * (2 * m ^ 2 - 2 * f.coeff 0) := by
      rw [hm]; ring
    omega
  have hodd2 : Odd (g.coeff 1) := by
    obtain ⟨k, hk⟩ := hdvd1
    obtain ⟨m, hm⟩ := hodd1
    refine ⟨m - k, ?_⟩
    omega
  have hs1 := odd_sq_mod8 (f.coeff 1) hodd1
  have hs2 := odd_sq_mod8 (g.coeff 1) hodd2
  obtain ⟨c, hc⟩ := hdvd0
  rw [Int.ModEq]
  have hdiff : ((f.coeff 1) ^ 2 - 4 * f.coeff 0) - ((g.coeff 1) ^ 2 - 4 * g.coeff 0) =
      ((f.coeff 1) ^ 2 - (g.coeff 1) ^ 2) - 8 * c := by
    linear_combination -4 * hc
  omega
