import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open MvPolynomial UniqueFactorizationMonoid

private theorem degree_pos_of_irreducible {g : MvPolynomial (Fin 2) ℝ}
    (hg : Irreducible g) : 0 < g.totalDegree := by
  by_contra! h
  have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  apply hg.not_isUnit
  rw [heq]
  apply IsUnit.map
  exact isUnit_iff_ne_zero.mpr (fun hz => hg.ne_zero (heq.trans (by rw [hz, map_zero])))

private theorem card_le_degree_prod (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ g ∈ s, Irreducible g) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have hrest : ∀ f ∈ s, Irreducible f := fun f hf => hs f (Multiset.mem_cons_of_mem hf)
    have hne : s.prod ≠ 0 :=
      fun h => (hrest 0 (Multiset.prod_eq_zero_iff.mp h)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hg.ne_zero hne]
    have hgdeg := degree_pos_of_irreducible hg
    have hsdeg := ih hrest
    omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  intro d F hF hdeg
  have hprod := factors_prod hF
  have hirr (g) (hg : g ∈ factors F) : Irreducible g := (prime_of_factor g hg).irreducible
  refine ⟨(factors F).toFinset, ?_, ?_, ?_⟩
  · calc
      _ ≤ (factors F).card := Multiset.toFinset_card_le _
      _ ≤ (factors F).prod.totalDegree := card_le_degree_prod _ hirr
      _ ≤ F.totalDegree := totalDegree_le_of_dvd_of_isDomain hprod.dvd hF
      _ ≤ d := hdeg
  · intro g hg
    have hm := Multiset.mem_toFinset.mp hg
    have hd := dvd_of_mem_factors hm
    exact ⟨hirr g hm, (totalDegree_le_of_dvd_of_isDomain hd hF).trans hdeg, hd⟩
  · intro p hp
    let ev := eval (fun i => p i)
    obtain ⟨u, hu⟩ := hprod
    have he : ev (factors F).prod * ev u = 0 := by
      rw [← map_mul, hu]
      exact hp
    have hz : ev (factors F).prod = 0 :=
      (mul_eq_zero.mp he).resolve_right ((u.isUnit.map ev).ne_zero)
    rw [map_multiset_prod] at hz
    obtain ⟨g, hg, hgz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨g, Multiset.mem_toFinset.mpr hg, hgz⟩
