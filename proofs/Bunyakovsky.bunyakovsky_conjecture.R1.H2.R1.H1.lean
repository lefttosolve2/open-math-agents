import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1
import Mathlib

/-!
An irreducible polynomial of degree at least two has nonzero constant term (otherwise X would
divide it), a Schinzel witness may be reduced modulo p, and a positive leading coefficient makes
the values eventually positive. Prime values at arbitrarily large arguments give infinitely many.
-/

namespace BunyakovskyBridge

open Polynomial Filter

theorem coeff_zero_ne (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (hirr : Irreducible f) :
    f.coeff 0 ≠ 0 := by
  intro h0
  have hX : (X : ℤ[X]) ∣ f := X_dvd_iff.mpr h0
  obtain ⟨g, hg⟩ := hX
  rcases hirr.isUnit_or_isUnit hg with hu | hu
  · exact not_isUnit_X hu
  · have hg0 : g ≠ 0 := hu.ne_zero
    have hgd : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have : f.natDegree = 1 := by
      rw [hg, natDegree_mul X_ne_zero hg0, natDegree_X, hgd]
    omega

theorem residue (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : ¬ (p : ℤ) ∣ f.eval (n : ℤ)) :
    ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
  refine ⟨n % p, Nat.mod_lt _ hp.pos, fun hdiv => hn ?_⟩
  have h1 : ((n : ℤ) - ((n % p : ℕ) : ℤ)) ∣ f.eval (n : ℤ) - f.eval ((n % p : ℕ) : ℤ) :=
    sub_dvd_eval_sub _ _ f
  have h2 : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := by
    refine ⟨((n / p : ℕ) : ℤ), ?_⟩
    have := Nat.mod_add_div n p
    have h3 : ((n % p : ℕ) : ℤ) + (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast this
    linarith
  have h4 := (h2.trans h1)
  have h5 := dvd_add h4 hdiv
  simpa using h5

theorem eventually_pos (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (hlc : 0 < f.leadingCoeff) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
  set g : ℝ[X] := f.map (Int.castRingHom ℝ) with hg
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdeg : 0 < g.degree := by
    rw [hg, degree_map_eq_of_injective hinj]
    have hf0 : f ≠ 0 := by
      intro h
      rw [h] at hd
      simp at hd
    rw [degree_eq_natDegree hf0]
    exact_mod_cast (by omega : 0 < f.natDegree)
  have hlc' : 0 ≤ g.leadingCoeff := by
    rw [hg, leadingCoeff_map_of_injective hinj]
    have h0 : (0 : ℝ) ≤ ((f.leadingCoeff : ℤ) : ℝ) := by exact_mod_cast hlc.le
    simpa using h0
  have ht := g.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc'
  have ht2 := ht.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := (eventually_atTop.mp (ht2.eventually (eventually_gt_atTop (0 : ℝ))))
  refine ⟨M, fun n hn => ?_⟩
  have h1 := hM n hn
  have h2 : g.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    rw [hg]
    simp
  simp only [Function.comp] at h1
  rw [h2] at h1
  exact_mod_cast h1

end BunyakovskyBridge

open Polynomial in
theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1.H1 := by
  intro h f hd hB hS
  obtain ⟨_, hirr, hlc⟩ := hB
  have key := h f hd hirr hlc (BunyakovskyBridge.coeff_zero_ne f hd hirr)
    (fun p hp => by
      obtain ⟨n, hn⟩ := hS p hp
      exact BunyakovskyBridge.residue f p hp n (hn f (Finset.mem_singleton_self f)))
    (BunyakovskyBridge.eventually_pos f hd hlc)
  rw [Set.infinite_coe_iff]
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, p, hp, hpe⟩ := key (N + 1)
  refine ⟨n, ?_, by omega⟩
  show (f.eval (n : ℤ)).natAbs.Prime
  rw [hpe]
  simpa using hp
