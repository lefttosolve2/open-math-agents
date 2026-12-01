import OMAStatements.S_mo_361251

-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- For monic quadratics, discr = a^2 - 4b with a = coeff 1, b = coeff 0. Equal reductions mod 2
-- give a = c and b = d mod 2; an odd discriminant forces a (hence c) odd, so a^2 = c^2 = 1 mod 8
-- and 4b = 4d mod 8.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hf2 : f.degree = 2 := by rw [degree_eq_natDegree hf.ne_zero, hfd]; rfl
  have hg2 : g.degree = 2 := by rw [degree_eq_natDegree hg.ne_zero, hgd]; rfl
  have hfc : f.coeff 2 = 1 := by rw [← hfd]; exact hf.coeff_natDegree
  have hgc : g.coeff 2 = 1 := by rw [← hgd]; exact hg.coeff_natDegree
  have hc : ∀ i, (f.coeff i : ZMod 2) = (g.coeff i : ZMod 2) := by
    intro i
    have := congrArg (fun q => q.coeff i) hmap
    simpa [coeff_map] using this
  have h0 : f.coeff 0 ≡ g.coeff 0 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hc 0)
  have h1 : f.coeff 1 ≡ g.coeff 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hc 1)
  rw [discr_of_degree_eq_two hf2, hfc] at hodd ⊢
  rw [discr_of_degree_eq_two hg2, hgc]
  set a := f.coeff 1
  set b := f.coeff 0
  set c := g.coeff 1
  set d := g.coeff 0
  have ha : Odd a := by
    by_contra hne
    rw [Int.not_odd_iff_even] at hne
    obtain ⟨k, hk⟩ := hne
    obtain ⟨m, hm⟩ := hodd
    have : a ^ 2 - 4 * b * 1 = 2 * (2 * k * k - 2 * b) := by rw [hk]; ring
    omega
  obtain ⟨k, hk⟩ := ha
  have hc' : Odd c := by
    have := Int.ModEq.dvd h1
    obtain ⟨j, hj⟩ := this
    exact ⟨k + j, by omega⟩
  obtain ⟨l, hl⟩ := hc'
  obtain ⟨m, hm⟩ := Int.ModEq.dvd h0
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self k
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self l
  rw [Int.modEq_iff_dvd]
  refine ⟨t - s - m, ?_⟩
  rw [hk, hl]
  linear_combination 4 * ht - 4 * hs - 4 * hm
