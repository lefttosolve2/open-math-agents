import OMAStatements.S_mo_361251

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hdiscr : ∀ p : ℤ[X], p.Monic → p.natDegree = 2 →
      p.discr = p.coeff 1 ^ 2 - 4 * p.coeff 0 := fun p hp hd => by
    have hdeg : p.degree = 2 := by rw [degree_eq_natDegree (by intro h; simp [h] at hd), hd]; rfl
    rw [discr_of_degree_eq_two hdeg, show p.coeff 2 = 1 from by simpa [← hd] using hp.leadingCoeff]
    ring
  rw [hdiscr f hf hfd] at hodd ⊢
  rw [hdiscr g hg hgd]
  have hcoeff : ∀ i : ℕ, (f.coeff i : ZMod 2) = (g.coeff i : ZMod 2) := fun i => by
    have := congrArg (fun p => p.coeff i) hmap
    simpa [coeff_map] using this
  have hmod2 : ∀ a b : ℤ, (a : ZMod 2) = (b : ZMod 2) → 2 ∣ (a - b) := fun a b h => by
    have : ((a - b : ℤ) : ZMod 2) = 0 := by push_cast; exact sub_eq_zero.mpr h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).mp this
  obtain ⟨k1, hk1⟩ := hmod2 (f.coeff 1) (g.coeff 1) (hcoeff 1)
  obtain ⟨k0, hk0⟩ := hmod2 (f.coeff 0) (g.coeff 0) (hcoeff 0)
  obtain ⟨m, hm⟩ := hodd
  have hfb_odd : f.coeff 1 % 2 = 1 := by
    rcases Int.even_or_odd (f.coeff 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : f.coeff 1 ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
      omega
    · omega
  have hgb_odd : g.coeff 1 % 2 = 1 := by omega
  rw [Int.ModEq]
  have hsq : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => by
    have hmod : x = 2 * (x / 2) + 1 := by omega
    have hq : x ^ 2 = 4 * ((x / 2) * (x / 2 + 1)) + 1 := by
      calc x ^ 2 = (2 * (x / 2) + 1) ^ 2 := by rw [← hmod]
        _ = 4 * ((x / 2) * (x / 2 + 1)) + 1 := by ring
    have heven : 2 ∣ (x / 2) * (x / 2 + 1) := by
      rcases Int.even_or_odd (x / 2) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (x / 2 + 1), by rw [ht]; ring⟩
      · exact ⟨(x / 2) * (t + 1), by rw [ht]; ring⟩
    obtain ⟨r, hr⟩ := heven; rw [hr] at hq; omega
  have h1 := hsq (f.coeff 1) hfb_odd
  have h2 := hsq (g.coeff 1) hgb_odd
  omega
