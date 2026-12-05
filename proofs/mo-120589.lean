import OMAStatements.S_mo_120589
import Mathlib

/-!
# Proof for mo-120589: Common prime divisors of values of non-associated irreducibles

We prove `OMA.S_mo_120589.main`: for any two non-associated irreducible polynomials
`f, g : ℤ[X]`, there are only finitely many primes `p` such that `(p : ℤ)` divides both
`f.eval n` and `g.eval n` for some `n : ℤ`.

- If either `f` or `g` has `natDegree = 0`, it is a nonzero integer constant `C c`
  (`c ≠ 0`), so any prime dividing a value of that polynomial divides `c.natAbs`.
- Otherwise both `f` and `g` have positive degree, hence are primitive by Gauss's lemma
  and remain irreducible and non-associated in `ℚ[X]`, hence coprime in the PID `ℚ[X]`.
  Clearing denominators from a Bézout identity `u₀ * f_ℚ + v₀ * g_ℚ = 1` produces
  `u * f + v * g = C (D : ℤ)` in `ℤ[X]` with `D ≠ 0`, so every common prime divisor of
  `f.eval n` and `g.eval n` divides `D`.
-/

namespace OMA.P_mo_120589

open Polynomial

private noncomputable def polyDen (q : ℚ[X]) : ℕ :=
  ∏ i ∈ q.support, (q.coeff i).den

private lemma polyDen_pos (q : ℚ[X]) : 0 < polyDen q :=
  Finset.prod_pos fun i _ => (q.coeff i).pos

private lemma dvd_polyDen {q : ℚ[X]} {i : ℕ} (hi : i ∈ q.support) :
    (q.coeff i).den ∣ polyDen q :=
  Finset.dvd_prod_of_mem (fun j => (q.coeff j).den) hi

private noncomputable def scalePoly (D : ℕ) (q : ℚ[X]) : ℤ[X] :=
  ∑ i ∈ q.support, Polynomial.monomial i (((D / (q.coeff i).den : ℕ) : ℤ) * (q.coeff i).num)

private lemma map_scalePoly {D : ℕ} {q : ℚ[X]}
    (hD : ∀ i ∈ q.support, (q.coeff i).den ∣ D) :
    (scalePoly D q).map (Int.castRingHom ℚ) = C (D : ℚ) * q := by
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [scalePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [eq_intCast, Int.cast_sum]
  by_cases hn : n ∈ q.support
  · rw [Finset.sum_eq_single n]
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
      have hden_ne : ((q.coeff n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff n).den_nz
      have hmul : (D / (q.coeff n).den : ℕ) * (q.coeff n).den = D :=
        Nat.div_mul_cancel (hD n hn)
      calc (((D / (q.coeff n).den : ℕ) : ℚ) * ((q.coeff n).num : ℚ))
          = (((D / (q.coeff n).den : ℕ) : ℚ) * ((q.coeff n).den : ℚ)) *
              (((q.coeff n).num : ℚ) / ((q.coeff n).den : ℚ)) := by
            field_simp [hden_ne]
        _ = (D : ℚ) * q.coeff n := by
            rw [← Nat.cast_mul, hmul, Rat.num_div_den]
    · intro i _ hne
      simp [hne]
    · intro habs
      exact absurd hn habs
  · have hq0 : q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [hq0, mul_zero]
    exact Finset.sum_eq_zero fun i hi => by
      have hne : i ≠ n := fun heq => hn (heq ▸ hi)
      simp [hne]

private lemma finite_primes_of_dvd_const (S : Set ℕ) {c : ℤ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℤ) ∣ c) : S.Finite := by
  refine (Nat.divisors c.natAbs).finite_toSet.subset ?_
  intro p hp
  have hdvd : (p : ℤ) ∣ c := (hS p hp).2
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hc⟩

end OMA.P_mo_120589

open Polynomial OMA.S_mo_120589 OMA.P_mo_120589

/-- Full proof of `OMA.S_mo_120589.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hne
  by_cases hf0 : f.natDegree = 0
  · have hfeq : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hc : f.coeff 0 ≠ 0 := fun h0 => hf.ne_zero (by rw [hfeq, h0, C_0])
    refine finite_primes_of_dvd_const _ hc fun p hp => ?_
    refine ⟨hp.1, ?_⟩
    obtain ⟨n, hfn, _⟩ := hp.2
    rwa [hfeq, eval_C] at hfn
  · by_cases hg0 : g.natDegree = 0
    · have hgeq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hc : g.coeff 0 ≠ 0 := fun h0 => hg.ne_zero (by rw [hgeq, h0, C_0])
      refine finite_primes_of_dvd_const _ hc fun p hp => ?_
      refine ⟨hp.1, ?_⟩
      obtain ⟨n, _, hgn⟩ := hp.2
      rwa [hgeq, eval_C] at hgn
    · have hf_prim : f.IsPrimitive := hf.isPrimitive hf0
      have hfQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
        (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf
      have hndvd : ¬ f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
        intro hdvdQ
        have hdvdZ : f ∣ g :=
          (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g hf_prim).mpr hdvdQ
        rcases hdvdZ with ⟨w, hw⟩
        rcases hg.2 hw with hu | hu
        · exact hf.not_isUnit hu
        · exact hne (associated_mul_unit_right f w hu |> fun ha => hw ▸ ha)
      have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) :=
        hfQ.coprime_iff_not_dvd.mpr hndvd
      obtain ⟨u₀, v₀, huv⟩ := hcop
      let D : ℕ := polyDen u₀ * polyDen v₀
      have hD_pos : 0 < D := Nat.mul_pos (polyDen_pos u₀) (polyDen_pos v₀)
      have hD_u : ∀ i ∈ u₀.support, (u₀.coeff i).den ∣ D :=
        fun i hi => dvd_mul_of_dvd_left (dvd_polyDen hi) (polyDen v₀)
      have hD_v : ∀ i ∈ v₀.support, (v₀.coeff i).den ∣ D :=
        fun i hi => dvd_mul_of_dvd_right (dvd_polyDen hi) (polyDen u₀)
      have hmap_eq :
          (scalePoly D u₀ * f + scalePoly D v₀ * g).map (Int.castRingHom ℚ) =
            (C (D : ℤ)).map (Int.castRingHom ℚ) := by
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          map_scalePoly hD_u, map_scalePoly hD_v, Polynomial.map_C]
        calc C (D : ℚ) * u₀ * f.map (Int.castRingHom ℚ) +
              C (D : ℚ) * v₀ * g.map (Int.castRingHom ℚ)
            = C (D : ℚ) * (u₀ * f.map (Int.castRingHom ℚ) + v₀ * g.map (Int.castRingHom ℚ)) := by
              ring
          _ = C (D : ℚ) * 1 := by rw [huv]
          _ = C ((Int.castRingHom ℚ) (D : ℤ)) := by simp
      have hbezout : scalePoly D u₀ * f + scalePoly D v₀ * g = C (D : ℤ) :=
        Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq
      refine finite_primes_of_dvd_const _ (Int.natCast_ne_zero.mpr hD_pos.ne') fun p hp => ?_
      refine ⟨hp.1, ?_⟩
      obtain ⟨n, hfn, hgn⟩ := hp.2
      have hev := congrArg (Polynomial.eval n) hbezout
      rw [eval_add, eval_mul, eval_mul, eval_C] at hev
      rw [← hev]
      exact dvd_add (dvd_mul_of_dvd_right hfn _) (dvd_mul_of_dvd_right hgn _)
