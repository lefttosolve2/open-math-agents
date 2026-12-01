import OMAStatements.S_mo_361251
import Mathlib

open Polynomial

namespace OMA.P361251

lemma key : ∀ t c m n : ZMod 8, ((2*t+1) + 2*m)^2 - 4*(c + 2*n) = (2*t+1)^2 - 4*c := by decide

lemma disc2 (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree = 2) :
    f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
  have h2 : f.coeff 2 = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  have hdeg : f.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]; rfl
  rw [Polynomial.discr_of_degree_eq_two hdeg, h2]; ring

lemma par (f g : ℤ[X]) (h : f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)))
    (i : ℕ) : ∃ m : ℤ, g.coeff i = f.coeff i + 2 * m := by
  have := congrArg (fun p => p.coeff i) h
  simp only [Polynomial.coeff_map] at this
  have h' : (f.coeff i : ZMod 2) = (g.coeff i : ZMod 2) := by simpa using this
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 h'
  obtain ⟨m, hm⟩ := this
  exact ⟨m, by push_cast at hm; linarith⟩

end OMA.P361251

open OMA.P361251 in
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hdf hdg hmap hodd
  rw [disc2 f hf hdf] at hodd
  rw [disc2 f hf hdf, disc2 g hg hdg]
  obtain ⟨m, hm1⟩ := par f g hmap 1
  obtain ⟨n, hn0⟩ := par f g hmap 0
  have hf1 : Odd (f.coeff 1) := by
    rcases Int.even_or_odd (f.coeff 1) with ⟨r, hr⟩ | h
    · exfalso
      apply (Int.not_even_iff_odd.2 hodd)
      exact ⟨2*r*r - 2*f.coeff 0, by rw [hr]; ring⟩
    · exact h
  obtain ⟨t, ht⟩ := hf1
  rw [hm1, hn0]
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).1
  have := key (t : ZMod 8) (f.coeff 0 : ZMod 8) (m : ZMod 8) (n : ZMod 8)
  push_cast
  rw [ht]
  push_cast
  linear_combination -this
