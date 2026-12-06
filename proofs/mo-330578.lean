import OMAStatements.S_mo_330578
import Mathlib

namespace OMA.Aux330578

theorem aux (a R : ℝ) (h : ∀ t : ℝ, 0 ≤ t → |a| * Real.exp t ≤ R) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have h0 := h 0 le_rfl
  rw [Real.exp_zero, mul_one] at h0
  have hR : 0 < R := lt_of_lt_of_le hpos h0
  have ht : 0 ≤ R / |a| := by positivity
  have h1 := h (R / |a|) ht
  have h2 : R / |a| + 1 ≤ Real.exp (R / |a|) := Real.add_one_le_exp _
  have h3 : |a| * (R / |a| + 1) ≤ |a| * Real.exp (R / |a|) :=
    mul_le_mul_of_nonneg_left h2 hpos.le
  have h4 : |a| * (R / |a| + 1) = R + |a| := by field_simp
  linarith

theorem expmul (t a b : ℝ) (h : Real.exp (-t) * a = b) : b * Real.exp t = a := by
  rw [← h, mul_comm (Real.exp (-t)) a, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one]

end OMA.Aux330578

open OMA.S_mo_330578 OMA.Aux330578 in
theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine Prod.ext ?_ ?_
    · show Real.exp (-0) * p.1 = p.1
      simp
    · show Real.exp (-0) * (p.2 - p.1 ^ 2) + (Real.exp (-0) * p.1) ^ 2 = p.2
      simp
  · intro p t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (hasDerivAt_id t).neg.exp
      simpa using this
    have h1 := he.mul_const p.1
    have h2 := (he.mul_const (p.2 - p.1 ^ 2)).add (h1.pow 2)
    have h3 := h1.prodMk h2
    refine h3.congr_deriv ?_
    refine Prod.ext ?_ ?_
    · show -Real.exp (-t) * p.1 = -(Real.exp (-t) * p.1)
      ring
    · show -Real.exp (-t) * (p.2 - p.1 ^ 2) +
          ((2 : ℕ) : ℝ) * (Real.exp (-t) * p.1) ^ (2 - 1) * (-Real.exp (-t) * p.1) =
        -(Real.exp (-t) * (p.2 - p.1 ^ 2) + (Real.exp (-t) * p.1) ^ 2) - (Real.exp (-t) * p.1) ^ 2
      norm_num
      ring
  · intro p
    have he := Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * p.1) Filter.atTop (nhds 0) := by
      simpa using he.mul_const p.1
    have h2 : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * (p.2 - p.1 ^ 2) +
        (Real.exp (-t) * p.1) ^ 2) Filter.atTop (nhds 0) := by
      simpa using (he.mul_const (p.2 - p.1 ^ 2)).add (h1.pow 2)
    exact h1.prodMk_nhds h2
  · show ((0 : ℝ), (0 : ℝ)).2 = 0
    rfl
  · intro p hp
    have h1 : -p.1 = 0 := congrArg Prod.fst hp
    have h2 : -p.2 - p.1 ^ 2 = 0 := congrArg Prod.snd hp
    have h3 : p.1 = 0 := by linarith
    rw [h3] at h2
    show p.2 = 0
    linarith
  · intro K hK hinv p hp
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hx1 : ∀ x ∈ K, |x.1| ≤ R := fun x hx =>
      le_trans (by rw [Prod.norm_def]; exact le_max_left _ _) (hR x hx)
    have hx2 : ∀ x ∈ K, |x.2| ≤ R := fun x hx =>
      le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) (hR x hx)
    have hpre : ∀ t : ℝ, 0 ≤ t → ∃ x ∈ K, orbit t x = p := by
      intro t ht
      have : p ∈ orbit t '' K := by rw [hinv t ht]; exact hp
      exact this
    have hp1 : p.1 = 0 := by
      apply aux p.1 R
      intro t ht
      obtain ⟨x, hx, hxp⟩ := hpre t ht
      have e1 : Real.exp (-t) * x.1 = p.1 := congrArg Prod.fst hxp
      have e2 := expmul t x.1 p.1 e1
      have e3 : |p.1| * Real.exp t = |x.1| := by
        rw [← e2, abs_mul, abs_of_pos (Real.exp_pos t)]
      rw [e3]
      exact hx1 x hx
    have hp2 : p.2 = 0 := by
      apply aux p.2 R
      intro t ht
      obtain ⟨x, hx, hxp⟩ := hpre t ht
      have e1 : Real.exp (-t) * x.1 = p.1 := congrArg Prod.fst hxp
      have e0 : x.1 = 0 := by
        rw [hp1] at e1
        exact (mul_eq_zero.mp e1).resolve_left (Real.exp_pos _).ne'
      have e4 : Real.exp (-t) * (x.2 - x.1 ^ 2) + (Real.exp (-t) * x.1) ^ 2 = p.2 :=
        congrArg Prod.snd hxp
      have e5 : Real.exp (-t) * x.2 = p.2 := by
        rw [e0] at e4
        simpa using e4
      have e2 := expmul t x.2 p.2 e5
      have e3 : |p.2| * Real.exp t = |x.2| := by
        rw [← e2, abs_mul, abs_of_pos (Real.exp_pos t)]
      rw [e3]
      exact hx2 x hx
    exact hp2
  · rintro ⟨decode, init, evolve, hM, hev⟩
    have h1 := hev ((1 : ℝ), (0 : ℝ)) (show ((1 : ℝ), (0 : ℝ)).2 = 0 from rfl) 1 zero_le_one
    have h2 : (decode (evolve 1 (init ((1 : ℝ), (0 : ℝ))))).2 = 0 := hM _
    rw [h1] at h2
    have h3 : Real.exp (-1) * ((0 : ℝ) - (1 : ℝ) ^ 2) + (Real.exp (-1) * 1) ^ 2 = 0 := h2
    have hx : 0 < Real.exp (-1) := Real.exp_pos _
    have hx1 : Real.exp (-1) < 1 := by
      have h5 := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at h5
    nlinarith [mul_pos hx (sub_pos.mpr hx1)]
