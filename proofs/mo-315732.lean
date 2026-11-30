import OMAStatements.S_mo_315732

/-!
Disproof: take ε = 1, k = 1 and n(d) = d (so n/√d = √d → ∞). The bound then reads
moment ≤ exp C. But the single term z = w = (all signs +) gives
moment ≥ exp(D²) / 4^d with D = exp(d · erf(1/√d)) - 1, and erf(x) ≥ x/3 on (0, 1], so
D ≥ d/18 and exp((d/18)²) / 4^d → ∞.
-/

namespace OMA.P_mo_315732

open OMA.S_mo_315732 Filter

lemma erf_lb (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : x / 3 ≤ erf x := by
  have hint : x * Real.exp (-1) ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by
    have hc : ∫ _ in (0 : ℝ)..x, Real.exp (-1) = x * Real.exp (-1) := by simp
    rw [← hc]
    apply intervalIntegral.integral_mono_on hx0.le
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-(u ^ 2))).intervalIntegrable _ _
    · intro u hu
      apply Real.exp_le_exp.2
      nlinarith [hu.1, hu.2]
  have hsq : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
  have hsqpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hexp : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have := Real.exp_one_lt_d9
    rw [div_le_iff₀ (by norm_num)]
    rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) :=
    le_trans (by positivity) hint
  have h2 : 1 ≤ 2 / Real.sqrt Real.pi := by rw [le_div_iff₀ hsqpos]; linarith
  unfold erf
  calc x / 3 ≤ x * Real.exp (-1) := by nlinarith
    _ ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := hint
    _ ≤ 2 / Real.sqrt Real.pi * ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by nlinarith

lemma lower (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (((d : ℝ) / 18) ^ 2) / 4 ^ d ≤ moment d d 1 1 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdpos
  have hs2 : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hdpos.le
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  let z0 : Fin d → Bool := fun _ => true
  have hS : ∑ j : Fin d, erf ((if z0 j then (1 : ℝ) else -1) / Real.sqrt d) =
      d * erf (1 / Real.sqrt d) := by simp [z0]
  have hx1 : 1 / Real.sqrt (d : ℝ) ≤ 1 := by rw [div_le_one hs]; exact hs1
  have herf := erf_lb (1 / Real.sqrt d) (by positivity) hx1
  have hSlb : Real.sqrt d / 3 ≤ d * erf (1 / Real.sqrt d) := by
    have : (d : ℝ) * (1 / Real.sqrt d / 3) = Real.sqrt d / 3 := by
      calc (d : ℝ) * (1 / Real.sqrt d / 3) = Real.sqrt d ^ 2 / Real.sqrt d / 3 := by
            rw [hs2]; ring
        _ = Real.sqrt d / 3 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left herf hdpos.le
  set S := (d : ℝ) * erf (1 / Real.sqrt d) with hSdef
  have hSnn : 0 ≤ S := le_trans (by positivity) hSlb
  have hD : (d : ℝ) / 18 ≤ deviation d 1 z0 := by
    unfold deviation
    rw [hS]
    have := Real.quadratic_le_exp_of_nonneg hSnn
    have h3 : (Real.sqrt d / 3) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hSlb 2
    have h4 : (Real.sqrt d / 3) ^ 2 = d / 9 := by rw [div_pow, hs2]; norm_num
    nlinarith
  have hDD : ((d : ℝ) / 18) ^ 2 ≤ (1 : ℕ) * deviation d 1 z0 * deviation d 1 z0 := by
    have h0 : (0 : ℝ) ≤ d / 18 := by positivity
    push_cast
    nlinarith
  unfold moment
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc Real.exp (((d : ℝ) / 18) ^ 2)
      ≤ Real.exp ((1 : ℕ) * deviation d 1 z0 * deviation d 1 z0) := Real.exp_le_exp.2 hDD
    _ ≤ ∑ w : Fin d → Bool, Real.exp ((1 : ℕ) * deviation d 1 z0 * deviation d 1 w) :=
        Finset.single_le_sum (f := fun w => Real.exp ((1 : ℕ) * deviation d 1 z0 *
          deviation d 1 w)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ z0)
    _ ≤ ∑ z : Fin d → Bool, ∑ w : Fin d → Bool,
          Real.exp ((1 : ℕ) * deviation d 1 z * deviation d 1 w) :=
        Finset.single_le_sum (f := fun z => ∑ w : Fin d → Bool,
          Real.exp ((1 : ℕ) * deviation d 1 z * deviation d 1 w))
          (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ z0)

end OMA.P_mo_315732

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315732.main) := by
  rintro ⟨C, hC, h⟩
  have ht : Filter.Tendsto (fun d : ℕ => (((fun d : ℕ => d) d : ℕ) : ℝ) / Real.sqrt (d : ℝ))
      Filter.atTop Filter.atTop := by
    simp only [Real.div_sqrt]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev := h 1 1 one_pos le_rfl le_rfl (fun d => d) (fun d hd => ⟨hd, le_rfl⟩) ht
  obtain ⟨N, hN⟩ := exists_nat_gt (1300 + 324 * C)
  obtain ⟨d, hd1, hd2⟩ := (hev.and (Filter.eventually_ge_atTop (N + 1))).exists
  have hd : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdN : (N : ℝ) + 1 ≤ d := by exact_mod_cast hd2
  have hlow := OMA.P_mo_315732.lower d hd
  have hb : C * 1 ^ 4 * ((1 : ℕ) : ℝ) ^ 2 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = C := by
    push_cast
    field_simp
  rw [hb] at hd1
  have h4 : (4 : ℝ) ^ d = Real.exp (d * Real.log 4) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hlog : Real.log 4 < 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    have he : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have : 4 / Real.exp 1 < 2 := by rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  rw [h4, ← Real.exp_sub] at hlow
  have key : C < ((d : ℝ) / 18) ^ 2 - d * Real.log 4 := by
    have hl0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hd' : 1300 + 324 * C < d := by linarith [hN]
    nlinarith [mul_lt_mul_of_pos_left hlog hdpos, mul_lt_mul_of_pos_left hd' hdpos]
  have := Real.exp_lt_exp.2 key
  linarith
