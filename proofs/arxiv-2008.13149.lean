import OMAStatements.S_arxiv_2008_13149
import Mathlib

-- Problem: arXiv 2008.13149, trace identity for q = exp(pi i / 2^n)
-- Credit: @yhay81
-- Proof: for w^N = -1, (1 + z^N)/(1 - w z) is the geometric sum of (w z)^j, j < N; and
-- (1 - z^2)/((1 - a)(1 - b)) = 1/(1 - a) + 1/(1 - b) - 1 when a b = z^2. The conjugates and
-- their inverses run over all N-th roots of -1, whose j-th power sums vanish for 0 < j < N.
-- The points z = 1, -1 follow by continuity.

namespace OMA.PArxiv2008_13149

open Finset
theorem powsum (M : ℕ) (ζ : ℂ) (h2 : IsPrimitiveRoot (ζ ^ 2) (2 * M)) (j : ℕ) (hj : j < 2 * M) :
    ∑ k ∈ range (2 * M), (ζ ^ (2 * k + 1)) ^ j = if j = 0 then (2 * M : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp
  · have hne : (ζ ^ 2) ^ j ≠ 1 := h2.pow_ne_one_of_pos_of_lt h0 hj
    have e : ∀ k, (ζ ^ (2 * k + 1)) ^ j = ζ ^ j * ((ζ ^ 2) ^ j) ^ k := by
      intro k; rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    simp_rw [e, ← mul_sum, geom_sum_eq hne]
    have : ((ζ ^ 2) ^ j) ^ (2 * M) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, h2.pow_eq_one, one_pow]
    simp [this]

theorem geomP (N : ℕ) (w z : ℂ) (hw : w ^ N = -1) :
    (1 - w * z) * ∑ j ∈ range N, (w * z) ^ j = 1 + z ^ N := by
  rw [mul_neg_geom_sum, mul_pow, hw]; ring

theorem inv_refl (M : ℕ) (ζ : ℂ) (h1 : ζ ^ (2 * M) = -1) (k : ℕ) (hk : k < 2 * M) :
    (ζ ^ (2 * k + 1))⁻¹ = ζ ^ (2 * (2 * M - 1 - k) + 1) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, show 2 * k + 1 + (2 * (2 * M - 1 - k) + 1) = 2 * M * 2 by omega, pow_mul, h1]
  norm_num

theorem core (M : ℕ) (hM : 0 < M) (ζ : ℂ) (h1 : ζ ^ (2 * M) = -1)
    (h2 : IsPrimitiveRoot (ζ ^ 2) (2 * M)) (z : ℂ) (hz : z ^ (2 * M) ≠ -1) (hz2 : z ^ 2 ≠ 1) :
    (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z ^ (2 * M)) /
      ((1 - ζ ^ (2 * k + 1) * z) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z)) =
      ∑ j ∈ range M, z ^ (2 * j) := by
  set N := 2 * M with hN
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h1; norm_num at h1
  have hωN : ∀ k, (ζ ^ (2 * k + 1)) ^ N = -1 := by
    intro k; rw [← pow_mul, mul_comm, pow_mul, h1]; exact Odd.neg_one_pow ⟨k, rfl⟩
  have hden : ∀ w : ℂ, w ^ N = -1 → 1 - w * z ≠ 0 := by
    intro w hw h
    have : z = w⁻¹ := by
      have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hw; norm_num at hw
      field_simp; linear_combination -h
    apply hz; rw [this, inv_pow, hw]; norm_num
  set P : ℂ → ℂ := fun w => ∑ j ∈ range N, (w * z) ^ j with hP
  have hPw : ∀ w : ℂ, w ^ N = -1 → (1 + z ^ N) / (1 - w * z) = P w := by
    intro w hw; rw [div_eq_iff (hden w hw), mul_comm]; exact (geomP N w z hw).symm
  have hterm : ∀ k, (1 - z ^ 2) * ((1 + z ^ N) /
      ((1 - ζ ^ (2 * k + 1) * z) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z))) =
      P (ζ ^ (2 * k + 1)) + P (ζ ^ (2 * k + 1))⁻¹ - (1 + z ^ N) := by
    intro k
    have hw := hωN k
    have hw' : ((ζ ^ (2 * k + 1))⁻¹) ^ N = -1 := by rw [inv_pow, hw]; norm_num
    rw [← hPw _ hw, ← hPw _ hw']
    have d1 := hden _ hw
    have d2 := hden _ hw'
    have w0 : ζ ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hζ0
    generalize ζ ^ (2 * k + 1) = w at d1 d2 w0 ⊢
    generalize 1 + z ^ N = c
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ w0
    have key : 1 - z ^ 2 = (1 - w * z) + (1 - w⁻¹ * z) - (1 - w * z) * (1 - w⁻¹ * z) := by
      linear_combination z ^ 2 * hww
    rw [key]
    generalize 1 - w * z = a at d1 ⊢
    generalize 1 - w⁻¹ * z = b at d2 ⊢
    field_simp
    ring
  have hsumP : ∑ k ∈ range N, P (ζ ^ (2 * k + 1)) = N := by
    simp only [hP, mul_pow]
    rw [sum_comm]
    simp_rw [← sum_mul]
    rw [sum_congr rfl (fun j hj => by rw [powsum M ζ h2 j (mem_range.1 hj)])]
    simp [hN]
  have hrefl : ∑ k ∈ range M, P (ζ ^ (2 * k + 1))⁻¹ = ∑ k ∈ range M, P (ζ ^ (2 * (M + k) + 1)) := by
    rw [← sum_range_reflect (fun k => P (ζ ^ (2 * (M + k) + 1))) M]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [inv_refl M ζ h1 k (by omega)]
    congr 3; omega
  have htot : (1 - z ^ 2) * ∑ k ∈ range M, (1 + z ^ N) /
      ((1 - ζ ^ (2 * k + 1) * z) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z)) = N - M * (1 + z ^ N) := by
    rw [mul_sum, sum_congr rfl (fun k _ => hterm k), sum_sub_distrib, sum_add_distrib, hrefl,
      ← sum_range_add (fun k => P (ζ ^ (2 * k + 1))), show M + M = N by omega, hsumP]
    simp
    ring
  have hgeo : (1 - z ^ 2) * ∑ j ∈ range M, z ^ (2 * j) = 1 - z ^ N := by
    simp_rw [pow_mul]; rw [mul_neg_geom_sum, ← pow_mul]
  have hz2' : (1 - z ^ 2) ≠ 0 := sub_ne_zero.2 (Ne.symm hz2)
  apply mul_left_cancel₀ hz2'
  rw [hgeo, mul_left_comm, htot, hN]
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp
  ring

theorem den_ne (N : ℕ) (hN : 0 < N) (z w : ℂ) (hz : z ^ N ≠ -1) (hw : w ^ N = -1) :
    1 - w * z ≠ 0 := by
  intro h
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hw; norm_num at hw
  have : z = w⁻¹ := by field_simp; linear_combination -h
  apply hz; rw [this, inv_pow, hw]; norm_num

theorem full (M : ℕ) (hM : 0 < M) (ζ : ℂ) (h1 : ζ ^ (2 * M) = -1)
    (h2 : IsPrimitiveRoot (ζ ^ 2) (2 * M)) (z0 : ℂ) (hz : z0 ^ (2 * M) ≠ -1) :
    (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z0 ^ (2 * M)) /
      ((1 - ζ ^ (2 * k + 1) * z0) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z0)) =
      ∑ j ∈ range M, z0 ^ (2 * j) := by
  by_cases hz2 : z0 ^ 2 ≠ 1
  · exact core M hM ζ h1 h2 z0 hz hz2
  push Not at hz2
  have hωN : ∀ k, (ζ ^ (2 * k + 1)) ^ (2 * M) = -1 := by
    intro k; rw [← pow_mul, mul_comm, pow_mul, h1]; exact Odd.neg_one_pow ⟨k, rfl⟩
  have hωN' : ∀ k, ((ζ ^ (2 * k + 1))⁻¹) ^ (2 * M) = -1 := by
    intro k; rw [inv_pow, hωN k]; norm_num
  set f : ℂ → ℂ := fun z => (1 / (M : ℂ)) * ∑ k ∈ range M, (1 + z ^ (2 * M)) /
      ((1 - ζ ^ (2 * k + 1) * z) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z)) with hf
  set g : ℂ → ℂ := fun z => ∑ j ∈ range M, z ^ (2 * j) with hg
  show f z0 = g z0
  have tf : Filter.Tendsto f (nhds z0) (nhds (f z0)) := by
    apply Filter.Tendsto.const_mul
    apply tendsto_finsetSum
    intro k _
    apply Filter.Tendsto.div
    · exact ((by fun_prop : Continuous fun z : ℂ => 1 + z ^ (2 * M)).tendsto z0)
    · exact ((by fun_prop : Continuous fun z : ℂ =>
        (1 - ζ ^ (2 * k + 1) * z) * (1 - (ζ ^ (2 * k + 1))⁻¹ * z)).tendsto z0)
    · exact mul_ne_zero (den_ne (2 * M) (by omega) z0 _ hz (hωN k))
        (den_ne (2 * M) (by omega) z0 _ hz (hωN' k))
  have tg : Filter.Tendsto g (nhds z0) (nhds (g z0)) :=
    (by fun_prop : Continuous g).tendsto z0
  have e1 : ∀ᶠ z in nhds z0, z ^ (2 * M) ≠ -1 :=
    (continuous_pow (2 * M)).continuousAt.eventually_ne hz
  have hz0 : z0 ≠ 0 := by rintro rfl; norm_num at hz2
  have e2 : ∀ᶠ z in nhds z0, z ≠ -z0 := eventually_ne_nhds (by
    intro h; apply hz0; linear_combination h / 2)
  have heq : f =ᶠ[nhdsWithin z0 {z0}ᶜ] g := by
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with z ha hb hc
    apply core M hM ζ h1 h2 z ha
    intro h
    have : (z - z0) * (z + z0) = 0 := by linear_combination h - hz2
    rcases mul_eq_zero.1 this with h' | h'
    · exact hc (sub_eq_zero.1 h')
    · exact hb (by linear_combination h')
  exact tendsto_nhds_unique ((tf.mono_left nhdsWithin_le_nhds).congr' heq)
    (tg.mono_left nhdsWithin_le_nhds)

end OMA.PArxiv2008_13149

open Finset OMA.PArxiv2008_13149 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hN : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  rw [hN] at hz ⊢
  set M := 2 ^ m with hMdef
  have hM : 0 < M := by positivity
  set ζ := Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) with hζ
  have hc : ((2 * M : ℕ) : ℂ) = 2 ^ (m + 1) := by push_cast [hMdef]; ring
  have h1 : ζ ^ (2 * M) = -1 := by
    rw [hζ, ← Complex.exp_nat_mul, hc, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    exact Complex.exp_pi_mul_I
  have h2 : IsPrimitiveRoot (ζ ^ 2) (2 * M) := by
    have := Complex.isPrimitiveRoot_exp (2 * M) (by omega)
    convert this using 1
    rw [hζ, ← Complex.exp_nat_mul, hc]
    congr 1
    push_cast
    ring
  refine ⟨?_, fun hz2 => ?_⟩
  · have := full M hM ζ h1 h2 z hz
    convert this using 2
    push_cast [hMdef]; ring
  · have hz2' : (1 - z ^ 2) ≠ 0 := sub_ne_zero.2 (Ne.symm hz2)
    rw [div_eq_iff hz2']
    simp_rw [pow_mul]; rw [mul_comm, mul_neg_geom_sum, ← pow_mul]
