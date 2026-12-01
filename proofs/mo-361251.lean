import OMAStatements.S_mo_361251
import Mathlib
open Polynomial

private theorem odd_of_disc (b c : ℤ) (h : Odd (b^2 - 4*c)) : Odd b := by
  have hmod : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hmod with h0|h1
  · have he : Even b := (Int.even_iff).mpr h0
    obtain ⟨t, ht⟩ := he
    obtain ⟨s, hs⟩ := h
    rw [ht] at hs
    have heq : 4*(t^2-c) = 2*s+1 := by nlinarith [hs]
    omega
  · exact (Int.odd_iff).mpr h1

private theorem quadratic_discr_mod_eight (b B c C : ℤ)
    (hbodd : Odd b) (hb : b ≡ B [ZMOD 2]) (hc : c ≡ C [ZMOD 2]) :
    b ^ 2 - 4*c ≡ B^2 - 4*C [ZMOD 8] := by
  rcases hbodd with ⟨t, ht⟩
  obtain ⟨r, hr⟩ := (Int.modEq_iff_dvd).mp hb
  obtain ⟨s, hs⟩ := (Int.modEq_iff_dvd).mp hc
  obtain ⟨w, hw⟩ := Int.two_dvd_mul_add_one r
  apply (Int.modEq_iff_dvd).mpr
  refine ⟨r*t+w-s, ?_⟩
  have hbe : B = b + 2*r := by omega
  have hce : C = c + 2*s := by omega
  rw [hbe, hce, ht]
  nlinarith [hw]

private theorem full (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
   (hfn : f.natDegree = 2) (hgn : g.natDegree=2)
   (hmod : f.map (Int.castRingHom (ZMod 2)) = g.map (Int.castRingHom (ZMod 2)))
   (hodd : Odd f.discr) : f.discr ≡ g.discr [ZMOD 8] := by
  have hfd : f.degree = 2 := by rw [degree_eq_natDegree hf.ne_zero, hfn]; norm_num
  have hgd : g.degree = 2 := by rw [degree_eq_natDegree hg.ne_zero, hgn]; norm_num
  have hfc : f.coeff 2 = 1 := by simpa only [hfn] using hf.coeff_natDegree
  have hgc : g.coeff 2 = 1 := by simpa only [hgn] using hg.coeff_natDegree
  have hdiscF : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
    simpa [hfc] using discr_of_degree_eq_two hfd
  have hdiscG : g.discr = g.coeff 1 ^ 2 - 4 * g.coeff 0 := by
    simpa [hgc] using discr_of_degree_eq_two hgd
  have hmap1 : ((f.coeff 1 : ℤ) : ZMod 2) = ((g.coeff 1 : ℤ) : ZMod 2) := by
    have hm := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) hmod
    simp only [coeff_map] at hm
    change ((f.coeff 1 : ℤ) : ZMod 2) = ((g.coeff 1 : ℤ) : ZMod 2) at hm
    exact hm
  have hmap0 : ((f.coeff 0 : ℤ) : ZMod 2) = ((g.coeff 0 : ℤ) : ZMod 2) := by
    have hm := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hmod
    simp only [coeff_map] at hm
    change ((f.coeff 0 : ℤ) : ZMod 2) = ((g.coeff 0 : ℤ) : ZMod 2) at hm
    exact hm
  have hb : f.coeff 1 ≡ g.coeff 1 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp hmap1
  have hc : f.coeff 0 ≡ g.coeff 0 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp hmap0
  rw [hdiscF, hdiscG]
  exact quadratic_discr_mod_eight _ _ _ _ (odd_of_disc _ _ (by simpa [hdiscF] using hodd)) hb hc


theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfn hgn hmod hodd
  exact full f g hf hg hfn hgn hmod hodd
