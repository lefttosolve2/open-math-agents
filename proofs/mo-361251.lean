import OMAStatements.S_mo_361251

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

private lemma discr_of_monic_deg2 (f : ℤ[X]) (hf : f.Monic) (hdeg : f.natDegree = 2) :
    f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
  have hdeg' : f.degree = 2 := by
    rw [degree_eq_natDegree hf.ne_zero, hdeg]
    rfl
  have h := Polynomial.discr_of_degree_eq_two hdeg'
  have hc2 : f.coeff 2 = 1 := by
    rw [← hdeg]
    exact hf.coeff_natDegree
  rw [h, hc2]
  ring

private lemma sq_mod_eight_of_odd {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have h2 : (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · have hq : x = 4 * (x / 2 / 2) + 1 := by omega
    rw [hq]; ring_nf; omega
  · have hq : x = 4 * (x / 2 / 2) + 3 := by omega
    rw [hq]; ring_nf; omega

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hdf : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := discr_of_monic_deg2 f hf hfd
  have hdg : g.discr = g.coeff 1 ^ 2 - 4 * g.coeff 0 := discr_of_monic_deg2 g hg hgd
  have hc0 : (f.coeff 0 : ZMod 2) = (g.coeff 0 : ZMod 2) := by
    have := congr_arg (fun p => p.coeff 0) hmap
    simpa [coeff_map] using this
  have hc1 : (f.coeff 1 : ZMod 2) = (g.coeff 1 : ZMod 2) := by
    have := congr_arg (fun p => p.coeff 1) hmap
    simpa [coeff_map] using this
  have h0 : f.coeff 0 % 2 = g.coeff 0 % 2 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hc0
  have h1 : f.coeff 1 % 2 = g.coeff 1 % 2 := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hc1
  have hb1 : f.coeff 1 % 2 = 1 := by
    by_contra hne
    have hev : f.coeff 1 = 2 * (f.coeff 1 / 2) := by omega
    rw [hdf, hev] at hodd
    rcases hodd with ⟨k, hk⟩
    ring_nf at hk
    omega
  have hb2 : g.coeff 1 % 2 = 1 := by omega
  have hsq1 : f.coeff 1 ^ 2 % 8 = 1 := sq_mod_eight_of_odd hb1
  have hsq2 : g.coeff 1 ^ 2 % 8 = 1 := sq_mod_eight_of_odd hb2
  rw [Int.ModEq, hdf, hdg]
  omega
