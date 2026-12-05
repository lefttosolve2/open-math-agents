import OMAStatements.S_mo_330578
import Mathlib

/-!
The orbit is explicit, so (1)-(5) are direct computations with `exp (-t)`.
(6): on a compact invariant set the second coordinate of every point is bounded by
`exp (-t) * C` for all `t ≥ 0`, hence is zero. (7): the orbit of `(1, 0)` leaves the line
`y = 0` at time `1`, since `exp (-1) * (exp (-1) - 1) ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [OMA.S_mo_330578.orbit, neg_zero, Real.exp_zero]
    refine Prod.ext ?_ ?_
    · show 1 * p.1 = p.1
      ring
    · show 1 * (p.2 - p.1 ^ 2) + (1 * p.1) ^ 2 = p.2
      ring
  · intro p t
    have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (hasDerivAt_neg' t).exp
      convert h using 1
      ring
    have h1 := hE.mul_const p.1
    have h4 : HasDerivAt (fun s : ℝ => (Real.exp (-s) * p.1) ^ 2)
        (2 * (Real.exp (-t) * p.1) * (-Real.exp (-t) * p.1)) t := by
      have h := h1.mul h1
      have hf : ((fun y : ℝ => Real.exp (-y) * p.1) * fun y : ℝ => Real.exp (-y) * p.1)
          = fun s : ℝ => (Real.exp (-s) * p.1) ^ 2 := by
        funext s
        show (Real.exp (-s) * p.1) * (Real.exp (-s) * p.1) = (Real.exp (-s) * p.1) ^ 2
        ring
      rw [hf] at h
      exact h.congr_deriv (by ring)
    refine (h1.prodMk ((hE.mul_const (p.2 - p.1 ^ 2)).add h4)).congr_deriv ?_
    show ((-Real.exp (-t) * p.1, -Real.exp (-t) * (p.2 - p.1 ^ 2)
        + 2 * (Real.exp (-t) * p.1) * (-Real.exp (-t) * p.1)) : ℝ × ℝ)
      = (-(Real.exp (-t) * p.1), -(Real.exp (-t) * (p.2 - p.1 ^ 2) + (Real.exp (-t) * p.1) ^ 2)
          - (Real.exp (-t) * p.1) ^ 2)
    rw [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  · intro p
    have hE0 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * p.1) Filter.atTop (nhds 0) := by
      have := hE0.mul_const p.1
      rwa [zero_mul] at this
    have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * (p.2 - p.1 ^ 2)
        + (Real.exp (-t) * p.1) ^ 2) Filter.atTop (nhds 0) := by
      have := (hE0.mul_const (p.2 - p.1 ^ 2)).add (h1.pow 2)
      rwa [zero_mul, zero_add, zero_pow two_ne_zero] at this
    exact h1.prodMk_nhds h2
  · rfl
  · intro p hp
    have h1 : -p.1 = 0 := congrArg Prod.fst hp
    have h2 : -p.2 - p.1 ^ 2 = 0 := congrArg Prod.snd hp
    show p.2 = 0
    have h3 : p.1 = 0 := by linarith
    rw [h3] at h2
    nlinarith
  · intro K hK hinv k hk
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    have hR0 : 0 ≤ R := (norm_nonneg k).trans (hR k hk)
    have hk2 : |k.2| ≤ 0 := by
      have hlim : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * (R + 2 * R ^ 2))
          Filter.atTop (nhds 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (R + 2 * R ^ 2)
        rwa [zero_mul] at this
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Filter.eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
      have hk' : k ∈ OMA.S_mo_330578.orbit t '' K := by
        rw [hinv t ht]
        exact hk
      obtain ⟨q, hq, hqk⟩ := hk'
      subst hqk
      have hn := hR q hq
      have hq1 : ‖q.1‖ ≤ R := (norm_fst_le q).trans hn
      have hq2 : ‖q.2‖ ≤ R := (norm_snd_le q).trans hn
      rw [Real.norm_eq_abs] at hq1 hq2
      obtain ⟨hq1l, hq1u⟩ := abs_le.mp hq1
      obtain ⟨hq2l, hq2u⟩ := abs_le.mp hq2
      have hE0 := Real.exp_pos (-t)
      have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq : q.1 ^ 2 ≤ R ^ 2 := by nlinarith
      have hq1sq : 0 ≤ q.1 ^ 2 := sq_nonneg _
      have hEE : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by nlinarith
      have a1 := mul_le_mul_of_nonneg_left hq2u hE0.le
      have a2 := mul_le_mul_of_nonneg_left hq2l hE0.le
      have a3 := mul_le_mul_of_nonneg_left hsq hE0.le
      have a4 := mul_le_mul_of_nonneg_right hEE hq1sq
      have a5 := mul_nonneg hE0.le hq1sq
      have a6 := mul_nonneg hE0.le (sq_nonneg R)
      have a7 := mul_nonneg (sq_nonneg (Real.exp (-t))) hq1sq
      show |Real.exp (-t) * (q.2 - q.1 ^ 2) + (Real.exp (-t) * q.1) ^ 2|
        ≤ Real.exp (-t) * (R + 2 * R ^ 2)
      rw [abs_le]
      constructor <;> nlinarith
    show k.2 = 0
    exact abs_eq_zero.mp (le_antisymm hk2 (abs_nonneg _))
  · rintro ⟨decode, init, evolve, hdec, hev⟩
    have h := hev (1, 0) rfl 1 zero_le_one
    have h2 : (decode (evolve 1 (init (1, 0)))).2 = 0 := hdec _
    rw [h] at h2
    have h3 : Real.exp (-1) * (0 - 1 ^ 2) + (Real.exp (-1) * 1) ^ 2 = 0 := h2
    nlinarith [Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
