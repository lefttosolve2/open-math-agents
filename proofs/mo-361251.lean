import OMAStatements.S_mo_361251

open OMA.S_mo_361251
open Polynomial

namespace OMA.S_mo_361251

lemma odd_sq_modEq_one (a : ℤ) (ha : Odd a) : a ^ 2 ≡ 1 [ZMOD 8] := by
  rcases ha with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm]
    rw [Int.modEq_iff_dvd]
    use -2 * m ^ 2 - m
    ring
  · rw [hm]
    rw [Int.modEq_iff_dvd]
    use -2 * m ^ 2 - 3 * m - 1
    ring

lemma coeff_one_odd {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hodd : Odd f.discr) : Odd (f.coeff 1) := by
  have hfdeg : f.degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by norm_num : 0 < 2)).mpr hfd
  have hfdisc : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 :=
    discr_of_degree_eq_two hfdeg
  have hodd' : Odd (f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2) := by
    simpa [hfdisc] using hodd
  have h4 : Even (4 * f.coeff 0 * f.coeff 2) := by
    rw [even_iff_exists_two_mul]
    use 2 * f.coeff 0 * f.coeff 2
    ring
  have hsqodd : Odd (f.coeff 1 ^ 2) :=
    (Int.odd_sub.mp hodd').mpr h4
  exact (Int.odd_pow' (by norm_num : (2 : ℕ) ≠ 0)).mp hsqodd

end OMA.S_mo_361251

theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hfd hgd hmap hodd
  have hfdeg : f.degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by norm_num : 0 < 2)).mpr hfd
  have hgdeg : g.degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by norm_num : 0 < 2)).mpr hgd
  have hfdisc : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 :=
    discr_of_degree_eq_two hfdeg
  have hgdisc : g.discr = g.coeff 1 ^ 2 - 4 * g.coeff 0 * g.coeff 2 :=
    discr_of_degree_eq_two hgdeg
  have h00 : f.coeff 0 ≡ g.coeff 0 [ZMOD 2] := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hmap
    have h' : (f.coeff 0 : ZMod 2) = (g.coeff 0 : ZMod 2) := by
      simpa [Polynomial.coeff_map] using h
    exact (ZMod.intCast_eq_intCast_iff (f.coeff 0) (g.coeff 0) 2).mp h'
  have h01 : f.coeff 1 ≡ g.coeff 1 [ZMOD 2] := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hmap
    have h' : (f.coeff 1 : ZMod 2) = (g.coeff 1 : ZMod 2) := by
      simpa [Polynomial.coeff_map] using h
    exact (ZMod.intCast_eq_intCast_iff (f.coeff 1) (g.coeff 1) 2).mp h'
  have haodd : Odd (f.coeff 1) := coeff_one_odd hfd hodd
  have hcodd : Odd (g.coeff 1) := by
    rw [Int.odd_iff]
    rw [← h01.eq]
    exact Int.odd_iff.mp haodd
  have hf2 : f.coeff 2 = 1 := by
    simpa [hfd] using hf.coeff_natDegree
  have hg2 : g.coeff 2 = 1 := by
    simpa [hgd] using hg.coeff_natDegree
  have hsq : f.coeff 1 ^ 2 ≡ g.coeff 1 ^ 2 [ZMOD 8] :=
    (odd_sq_modEq_one _ haodd).trans (odd_sq_modEq_one _ hcodd).symm
  have h4 : 4 * f.coeff 0 * f.coeff 2 ≡ 4 * g.coeff 0 * g.coeff 2 [ZMOD 8] := by
    have h := h00.mul_left' (c := 4)
    simpa [hf2, hg2] using h
  rw [hfdisc, hgdisc]
  exact hsq.sub h4
