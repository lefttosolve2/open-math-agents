import OMAStatements.S_mo_361945

namespace FactorialTangent
open OMA.S_mo_361945 Real Filter

theorem key (t : ℝ) (m : ℕ) (ht : 0 < t) (hm : (2*m:ℝ) ≤ t) (h : t < tan t) :
    tan (2*m*t) ≤ 0 := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  set k := ⌊t/π⌋ with hk
  have hk1 : (k:ℝ) ≤ t/π := Int.floor_le _
  have hk2 : t/π < k + 1 := Int.lt_floor_add_one _
  have hk1' : (k:ℝ)*π ≤ t := by rwa [le_div_iff₀ hpi0] at hk1
  have hk2' : t < ((k:ℝ)+1)*π := by rwa [div_lt_iff₀ hpi0] at hk2
  set s := t - k*π with hs
  have hts : tan s = tan t := tan_sub_int_mul_pi t k
  have hs0 : 0 ≤ s := by linarith
  have hsπ : s < π := by nlinarith
  have hs2 : s < π/2 := by
    by_contra hc
    push Not at hc
    have h1 : tan (s - ((1:ℤ):ℝ)*π) ≤ 0 :=
      tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by push_cast; linarith) (by push_cast; linarith)
    rw [tan_sub_int_mul_pi, hts] at h1
    linarith
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, tan_zero] at hts
    linarith
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
  set u := π/2 - s with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u < π/2 := by linarith
  have htu : tan s = (tan u)⁻¹ := by
    rw [← tan_pi_div_two_sub]; congr 1; ring
  have htu0 : 0 < tan u := tan_pos_of_pos_of_lt_pi_div_two hu0 hu1
  have hlt : u < tan u := lt_tan hu0 hu1
  have h2 : t * tan u < 1 := by
    rw [← hts, htu] at h
    have := mul_lt_mul_of_pos_right h htu0
    rwa [inv_mul_cancel₀ htu0.ne'] at this
  have h3 : (2*m:ℝ) * u < π/2 := by
    have : (2*m:ℝ) * u ≤ t * u := mul_le_mul_of_nonneg_right hm hu0.le
    nlinarith
  have heq : (2*m:ℝ)*t = (((2*m*k + m : ℤ)) : ℝ) * π - (2*m:ℝ)*u := by
    push_cast; rw [hu, hs]; ring
  rw [heq, tan_int_mul_pi_sub]
  have hnn : 0 ≤ (2*m:ℝ)*u := by positivity
  rcases hnn.eq_or_lt with h0 | h0
  · rw [← h0, tan_zero]; simp
  · have := tan_pos_of_pos_of_lt_pi_div_two h0 h3
    linarith


theorem late_nonpos (N : ℕ) : ∃ n, N ≤ n ∧ exponent n ≤ 0 := by
  by_cases h : exponent (2*N+3) ≤ 0
  · exact ⟨2*N+3, by omega, h⟩
  · refine ⟨2*N+4, by omega, ?_⟩
    push Not at h
    unfold exponent at h ⊢
    have hlt := Nat.lt_factorial_self (n := 2*N+3) (by omega)
    have hf : ((2*N+4).factorial : ℝ) = 2*((N+2 : ℕ):ℝ) * ((2*N+3).factorial : ℝ) := by
      rw [show 2*N+4 = (2*N+3)+1 by omega, Nat.factorial_succ]; push_cast; ring
    have hpos : (0:ℝ) < ((2*N+3).factorial : ℝ) := by positivity
    have hm : (2*((N+2 : ℕ):ℝ)) ≤ ((2*N+3).factorial : ℝ) := by
      have : (2*N+4 : ℕ) ≤ (2*N+3).factorial := by omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this ⊢; linarith
    have := key _ (N+2) hpos hm (by linarith)
    rw [hf]
    have : (0:ℝ) ≤ 2*((N+2 : ℕ):ℝ) * ((2*N+3).factorial : ℝ) := by positivity
    linarith

theorem eventually_small {x : ℝ} (hx : conv x) :
    ∀ᶠ n in atTop, x ^ exponent n < 1 := by
  change Summable (fun n : ℕ => x ^ exponent n) at hx
  exact (tendsto_order.mp hx.tendsto_atTop_zero).2 1 zero_lt_one

theorem no_small_base (x : ℝ) (hx : 0 < x) (hx₁ : x ≤ 1) : ¬ conv x := by
  intro hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_small hc)
  obtain ⟨n, hNn, hn⟩ := late_nonpos N
  have h : x ^ (0 : ℝ) ≤ x ^ exponent n :=
    rpow_le_rpow_of_exponent_ge hx hx₁ hn
  rw [rpow_zero] at h
  exact (not_lt_of_ge h) (hN n hNn)

theorem upward (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y) (hc : conv x) : conv y := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hy₀ : 0 < y := hx₀.trans_le hxy
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_small hc)
  change Summable (fun n : ℕ => y ^ exponent n)
  apply (summable_nat_add_iff N).mp
  have hs := (summable_nat_add_iff N).mpr hc
  apply hs.of_nonneg_of_le (fun n => rpow_nonneg hy₀.le _) ?_
  intro n
  have h : exponent (n+N) < 0 :=
    ((rpow_lt_one_iff_of_pos hx₀).mp (hN (n+N) (by omega))).elim And.right
      (fun hh => (not_lt_of_ge hx.le hh.1).elim)
  exact (rpow_le_rpow_iff_of_neg hy₀ hx₀ h).mpr hxy

theorem gap (hg : ∀ᶠ n : ℕ in atTop, exponent n ≤ -(n : ℝ))
    (x : ℝ) (hx : 1 < x) : conv x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hgeo := summable_geometric_of_lt_one (inv_nonneg.mpr hx₀.le) (inv_lt_one_of_one_lt₀ hx)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hg
  change Summable (fun n : ℕ => x ^ exponent n)
  apply (summable_nat_add_iff N).mp
  apply ((summable_nat_add_iff N).mpr hgeo).of_nonneg_of_le (fun n => rpow_nonneg hx₀.le _) ?_
  intro n
  calc
    x ^ exponent (n+N) ≤ x ^ (-(↑(n+N) : ℝ)) := rpow_le_rpow_of_exponent_le hx.le (hN _ (by omega))
    _ = x⁻¹ ^ (n+N) := by rw [rpow_neg_eq_inv_rpow, rpow_natCast]



end FactorialTangent

theorem OMA.solution : type_of% @OMA.S_mo_361945.main := ⟨FactorialTangent.no_small_base, FactorialTangent.upward, FactorialTangent.gap⟩
