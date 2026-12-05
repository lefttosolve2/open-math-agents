import OMAStatements.S_mo_330578
import Mathlib

open OMA.S_mo_330578

lemma OMA.aux330578 (a C : ℝ) (h : ∀ t : ℝ, 0 ≤ t → |a| * (t + 1) ≤ C) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have h0 := h 0 le_rfl
  have hC : 0 < C := by nlinarith
  have h1 := h (C / |a|) (by positivity)
  have h2 : |a| * (C / |a| + 1) = C + |a| := by
    field_simp
  linarith

lemma OMA.expaux330578 (t : ℝ) : Real.exp (-t) * (t + 1) ≤ 1 := by
  have h1 := Real.add_one_le_exp t
  have h2 : 0 < Real.exp t := Real.exp_pos t
  have h3 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  have h4 : 0 < Real.exp (-t) := Real.exp_pos _
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_330578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    apply Prod.ext
    · simp [orbit]
    · simp [orbit]
  · intro p t
    have h0 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      refine this.congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s) * p.1) (-Real.exp (-t) * p.1) t :=
      h0.mul_const p.1
    have h2 : HasDerivAt
        (fun s : ℝ => Real.exp (-s) * (p.2 - p.1 ^ 2) + (Real.exp (-s) * p.1) ^ 2)
        (-Real.exp (-t) * (p.2 - p.1 ^ 2)
          + 2 * (Real.exp (-t) * p.1) * (-Real.exp (-t) * p.1)) t := by
      have := (h0.mul_const (p.2 - p.1 ^ 2)).add (h1.pow 2)
      refine this.congr_deriv ?_
      norm_num
    have h3 := h1.prodMk h2
    refine h3.congr_deriv ?_
    apply Prod.ext
    · show -Real.exp (-t) * p.1 = -(Real.exp (-t) * p.1)
      ring
    · show -Real.exp (-t) * (p.2 - p.1 ^ 2)
          + 2 * (Real.exp (-t) * p.1) * (-Real.exp (-t) * p.1)
        = -(Real.exp (-t) * (p.2 - p.1 ^ 2) + (Real.exp (-t) * p.1) ^ 2)
          - (Real.exp (-t) * p.1) ^ 2
      ring
  · intro p
    have h := Real.tendsto_exp_neg_atTop_nhds_zero
    have ha : Filter.Tendsto (fun t : ℝ => Real.exp (-t) * p.1) Filter.atTop (nhds 0) := by
      simpa using h.mul_const p.1
    have hb : Filter.Tendsto
        (fun t : ℝ => Real.exp (-t) * (p.2 - p.1 ^ 2) + (Real.exp (-t) * p.1) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (h.mul_const (p.2 - p.1 ^ 2)).add (ha.pow 2)
    exact ha.prodMk_nhds hb
  · show ((0 : ℝ), (0 : ℝ)).2 = 0
    rfl
  · intro p hp
    have h1 : -p.1 = 0 := congrArg Prod.fst hp
    have h2 : -p.2 - p.1 ^ 2 = 0 := congrArg Prod.snd hp
    have h3 : p.1 = 0 := by linarith
    have h4 : p.1 ^ 2 = 0 := by rw [h3]; ring
    show p.2 = 0
    linarith
  · intro K hK hinv p hp
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    have key : ∀ t : ℝ, 0 ≤ t → ∃ q ∈ K, p.1 = Real.exp (-t) * q.1 ∧
        p.2 - p.1 ^ 2 = Real.exp (-t) * (q.2 - q.1 ^ 2) := by
      intro t ht
      have hp' : p ∈ orbit t '' K := by
        rw [hinv t ht]
        exact hp
      obtain ⟨q, hq, hqp⟩ := hp'
      refine ⟨q, hq, ?_, ?_⟩
      · rw [← hqp]
        simp [orbit]
      · rw [← hqp]
        simp [orbit]
    have hp1 : p.1 = 0 := by
      apply OMA.aux330578 p.1 C
      intro t ht
      obtain ⟨q, hq, e1, e2⟩ := key t ht
      have hq1 : |q.1| ≤ C := by
        have := norm_fst_le q
        rw [Real.norm_eq_abs] at this
        exact le_trans this (hC q hq)
      rw [e1, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp := OMA.expaux330578 t
      have hnn : 0 ≤ |q.1| := abs_nonneg _
      calc Real.exp (-t) * |q.1| * (t + 1) = (Real.exp (-t) * (t + 1)) * |q.1| := by ring
        _ ≤ 1 * |q.1| := mul_le_mul_of_nonneg_right hexp hnn
        _ ≤ C := by linarith
    have hp2 : p.2 - p.1 ^ 2 = 0 := by
      apply OMA.aux330578 (p.2 - p.1 ^ 2) (C + C ^ 2)
      intro t ht
      obtain ⟨q, hq, e1, e2⟩ := key t ht
      have hq1 : |q.1| ≤ C := by
        have := norm_fst_le q
        rw [Real.norm_eq_abs] at this
        exact le_trans this (hC q hq)
      have hq2 : |q.2| ≤ C := by
        have := norm_snd_le q
        rw [Real.norm_eq_abs] at this
        exact le_trans this (hC q hq)
      have hsq : q.1 ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.mp hq1).1 (abs_le.mp hq1).2
      have hqq : |q.2 - q.1 ^ 2| ≤ C + C ^ 2 := by
        rw [abs_le]
        constructor
        · linarith [(abs_le.mp hq2).1, (abs_le.mp hq2).2, sq_nonneg q.1, sq_nonneg C]
        · linarith [(abs_le.mp hq2).1, (abs_le.mp hq2).2, sq_nonneg q.1, sq_nonneg C]
      rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp := OMA.expaux330578 t
      have hnn : 0 ≤ |q.2 - q.1 ^ 2| := abs_nonneg _
      calc Real.exp (-t) * |q.2 - q.1 ^ 2| * (t + 1)
          = (Real.exp (-t) * (t + 1)) * |q.2 - q.1 ^ 2| := by ring
        _ ≤ 1 * |q.2 - q.1 ^ 2| := mul_le_mul_of_nonneg_right hexp hnn
        _ ≤ C + C ^ 2 := by linarith
    have h4 : p.1 ^ 2 = 0 := by rw [hp1]; ring
    show p.2 = 0
    linarith
  · rintro ⟨decode, init, evolve, hdec, h⟩
    have h1 := h (1, 0) (by simp [M]) 1 (by norm_num)
    have hm := hdec (evolve 1 (init (1, 0)))
    rw [h1] at hm
    have hm' : Real.exp (-1) * ((0 : ℝ) - (1 : ℝ) ^ 2) + (Real.exp (-1) * (1 : ℝ)) ^ 2 = 0 := hm
    have he : 0 < Real.exp (-1) := Real.exp_pos _
    have he1 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    nlinarith
