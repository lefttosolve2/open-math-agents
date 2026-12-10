import OMAStatements.S_mo_361251
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hf2 hg2 hmap hodd
  have hfd : f.degree = 2 := by rw [degree_eq_natDegree hf.ne_zero, hf2]; rfl
  have hgd : g.degree = 2 := by rw [degree_eq_natDegree hg.ne_zero, hg2]; rfl
  have c2f : f.coeff 2 = 1 := by have := hf.coeff_natDegree; rwa [hf2] at this
  have c2g : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [hg2] at this
  rw [discr_of_degree_eq_two hfd] at hodd
  rw [Int.modEq_iff_dvd, discr_of_degree_eq_two hfd, discr_of_degree_eq_two hgd]
  have hk : ∀ k, (f.coeff k : ZMod 2) = (g.coeff k : ZMod 2) := fun k => by
    have := congrArg (fun p => p.coeff k) hmap
    simpa [coeff_map] using this
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (hk 1)
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (hk 0)
  have hsq : Odd (f.coeff 1 ^ 2) := by
    rw [c2f] at hodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 2 * f.coeff 0, by linarith⟩
  obtain ⟨m, hm⟩ := (Int.odd_pow.1 hsq).resolve_right (by norm_num)
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self s
  refine ⟨k + m * s - t, ?_⟩
  have hb' : g.coeff 1 = f.coeff 1 + 2 * s := by push_cast at hs; linarith
  have hc' : g.coeff 0 = f.coeff 0 + 2 * t := by push_cast at ht; linarith
  rw [hb', hc', c2f, c2g, hm]
  linear_combination 4 * hk
