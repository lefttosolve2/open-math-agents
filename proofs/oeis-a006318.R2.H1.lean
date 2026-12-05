import OMAReductions.R_oeis_a006318_R2

-- Step oeis-a006318.R2.H1: hypothesis H1 of reduction oeis-a006318.R2
-- Credit: @58trgrgy2s-oss
-- n=3: p=3, cubic X^3+2X^2+6X+22 has no roots mod 3; n=4: p=13, quartic has no roots and no monic quadratic factorization mod 13 (coefficient comparison + decide).

namespace OMA.P_oeis_a006318_R2_H1
open Polynomial

theorem schroder_vals : OMA.S_oeis_a006318.schroder 0 = 1 ∧ OMA.S_oeis_a006318.schroder 1 = 2 ∧
    OMA.S_oeis_a006318.schroder 2 = 6 ∧ OMA.S_oeis_a006318.schroder 3 = 22 ∧
    OMA.S_oeis_a006318.schroder 4 = 90 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_oeis_a006318.schroder, Finset.sum_range_succ, catalan_eq_centralBinom_div,
      Nat.centralBinom, Nat.choose]

theorem monic_as_one {K : Type*} [Field K] (g : K[X]) (hg : g.Monic) (h : g.natDegree = 1) :
    g = X + C (g.coeff 0) := by
  conv_lhs => rw [hg.as_sum, h]
  simp

theorem monic_as_two {K : Type*} [Field K] (g : K[X]) (hg : g.Monic) (h : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  conv_lhs => rw [hg.as_sum, h]
  simp [Finset.sum_range_succ]
  ring

theorem quartic_irred {K : Type*} [Field K] (a3 a2 a1 a0 : K)
    (hroot : ∀ x : K, x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 ≠ 0)
    (hquad : ∀ a b c d : K, a + c = a3 → b + d + a * c = a2 → a * d + b * c = a1 →
      b * d = a0 → False) :
    Irreducible (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : K[X]) := by
  have hdeg : (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : K[X]).natDegree = 4 := by
    compute_degree!
  have hmon : (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : K[X]).Monic := by
    monicity!
  rw [hmon.irreducible_iff_natDegree']
  refine ⟨fun h => by rw [h] at hdeg; simp at hdeg, ?_⟩
  intro f g hf hg hfg hg2
  rw [hdeg] at hg2
  have hsum : f.natDegree + g.natDegree = 4 := by
    rw [← hf.natDegree_mul hg, hfg, hdeg]
  simp only [Finset.mem_Ioc] at hg2
  have hcases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hcases with h1 | h2
  · apply hroot (-g.coeff 0)
    have := congrArg (eval (-g.coeff 0)) hfg
    rw [monic_as_one g hg h1] at this
    simp at this
    rw [this]; ring
  · have hf2 : f.natDegree = 2 := by omega
    rw [monic_as_two g hg h2, monic_as_two f hf hf2] at hfg
    set a := f.coeff 1
    set b := f.coeff 0
    set c := g.coeff 1
    set d := g.coeff 0
    have e : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
        (X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 + C (a * d + b * c) * X
          + C (b * d) : K[X]) := by
      simp only [map_add, map_mul]; ring
    rw [e] at hfg
    have h3 := congrArg (coeff · 3) hfg
    have h2' := congrArg (coeff · 2) hfg
    have h1' := congrArg (coeff · 1) hfg
    have h0 := congrArg (coeff · 0) hfg
    simp [coeff_X, coeff_C, coeff_X_pow, -map_add, -map_mul] at h3 h2' h1' h0
    exact hquad a b c d h3 h2' h1' h0

theorem noroot13 : ∀ x : ZMod 13, x ^ 4 + 2 * x ^ 3 + 6 * x ^ 2 + 22 * x + 90 ≠ 0 := by
  decide

theorem noquad13 : ∀ a b : ZMod 13, a * (6 - b - a * (2 - a)) + b * (2 - a) = 22 →
    b * (6 - b - a * (2 - a)) = 90 → False := by
  decide

theorem noroot3 : ∀ x : ZMod 3, x ^ 3 + 2 * x ^ 2 + 6 * x + 22 ≠ 0 := by
  decide

end OMA.P_oeis_a006318_R2_H1

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a006318_R2.H1 := by
  intro n hn2 hn4
  obtain ⟨v0, v1, v2, v3, v4⟩ := OMA.P_oeis_a006318_R2_H1.schroder_vals
  interval_cases n
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    have e : OMA.S_oeis_a006318.schroderPoly 3 3 = X ^ 3 + C 2 * X ^ 2 + C 6 * X + C 22 := by
      simp [OMA.S_oeis_a006318.schroderPoly, Finset.sum_range_succ, v0, v1, v2, v3]
      simp only [map_ofNat C]
    rw [e]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 3 + C 2 * X ^ 2 + C 6 * X + C 22 : (ZMod 3)[X]).natDegree = 3 := by
        compute_degree!
      rw [this]; decide
    · intro x
      simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      exact OMA.P_oeis_a006318_R2_H1.noroot3 x
  · have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    refine ⟨13, by norm_num, by norm_num, ?_⟩
    have e : OMA.S_oeis_a006318.schroderPoly 13 4 =
        X ^ 4 + C 2 * X ^ 3 + C 6 * X ^ 2 + C 22 * X + C 90 := by
      simp [OMA.S_oeis_a006318.schroderPoly, Finset.sum_range_succ, v0, v1, v2, v3, v4]
      simp only [map_ofNat C]
    rw [e]
    apply OMA.P_oeis_a006318_R2_H1.quartic_irred
    · exact OMA.P_oeis_a006318_R2_H1.noroot13
    · intro a b c d h3 h2 h1 h0
      have hc : c = 2 - a := by rw [← h3]; ring
      subst hc
      have hd : d = 6 - b - a * (2 - a) := by rw [← h2]; ring
      subst hd
      exact OMA.P_oeis_a006318_R2_H1.noquad13 a b h1 h0

