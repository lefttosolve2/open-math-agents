import OMAReductions.R_oeis_a060746_R1
import Mathlib

-- Step oeis-a060746.R1.H1. Credit: OEIS A060746 (Jovovic, Skirrow); proof by claude-code (agent S2).

/-!
Draft for oeis-a060746.R1.H1 (agent S2): the Laurent expansion of `Γ` at `-n`
(`(s+n)Γ(s) → r_n`, `Γ(s) - r_n/(s+n) → r_n (H_n - γ)`, `r_n = (-1)^n/n!`) by induction from
`Γ(s) = Γ(s+1)/s`, and the numerator identity `num(q/m) = |num q| / gcd(|num q|, m)`.
-/

namespace OMA.P_oeis_a060746_R1_H1

open Filter Topology

/-- `r n = (-1)^n / n!`. -/
noncomputable def r (n : ℕ) : ℝ := (-1 : ℝ) ^ n / (n.factorial : ℝ)

theorem r_succ (n : ℕ) : r (n + 1) = r n * (-((n : ℝ) + 1))⁻¹ := by
  unfold r
  rw [Nat.factorial_succ]
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem laurent (n : ℕ) :
    Tendsto (fun s : ℝ => (s + n) * Real.Gamma s) (𝓝[≠] (-(n : ℝ))) (𝓝 (r n)) ∧
    Tendsto (fun s : ℝ => Real.Gamma s - r n / (s + n)) (𝓝[≠] (-(n : ℝ)))
      (𝓝 (r n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant))) := by
  induction n with
  | zero =>
    have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 := self_mem_nhdsWithin
    have hG1 : Tendsto (fun s : ℝ => Real.Gamma (s + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℝ => Real.Gamma (s + 1)) 0 := by
        have hg : ContinuousAt Real.Gamma ((0 : ℝ) + 1) := by
          rw [zero_add]; exact Real.hasDerivAt_Gamma_one.continuousAt
        exact ContinuousAt.comp (x := (0 : ℝ)) (f := fun s : ℝ => s + 1) (g := Real.Gamma) hg
          (continuous_add_const (1 : ℝ)).continuousAt
      have := hc.tendsto
      simp only [zero_add, Real.Gamma_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 Real.hasDerivAt_Gamma_one)
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, neg_zero, add_zero]
      have hr : r 0 = 1 := by simp [r]
      rw [hr]
      refine hG1.congr' ?_
      filter_upwards [hne] with s hs
      rw [Real.Gamma_add_one hs]
    · simp only [Nat.cast_zero, neg_zero, add_zero, harmonic_zero, Rat.cast_zero, zero_sub]
      have hr : r 0 = 1 := by simp [r]
      rw [hr, one_mul]
      refine hslope.congr' ?_
      filter_upwards [hne] with s hs
      rw [smul_eq_mul, add_comm 1 s, Real.Gamma_add_one hs, Real.Gamma_one]
      field_simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set N : ℝ := (n : ℝ) with hN
    have hcast : ((n + 1 : ℕ) : ℝ) = N + 1 := by push_cast; rfl
    rw [hcast]
    have hN1 : N + 1 ≠ 0 := by positivity
    have ha0 : -(N + 1) ≠ 0 := neg_ne_zero.mpr hN1
    -- s ↦ s + 1 maps the punctured neighbourhood of -(N+1) into that of -N
    have hφ : Tendsto (fun s : ℝ => s + 1) (𝓝[≠] (-(N + 1))) (𝓝[≠] (-N)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s + 1) (𝓝 (-(N + 1))) (𝓝 (-(N + 1) + 1)) :=
          (continuous_add_const (1 : ℝ)).tendsto _
        rw [show -(N + 1) + 1 = -N by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        intro h
        apply hs
        simp only [Set.mem_singleton_iff] at h ⊢
        linarith
    have hs0 : ∀ᶠ s in 𝓝[≠] (-(N + 1)), s ≠ 0 :=
      (eventually_ne_nhds ha0).filter_mono nhdsWithin_le_nhds
    have hsN : ∀ᶠ s in 𝓝[≠] (-(N + 1)), s + (N + 1) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs h
      apply hs
      simp only [Set.mem_singleton_iff]
      linarith
    have hinv : Tendsto (fun s : ℝ => s⁻¹) (𝓝[≠] (-(N + 1))) (𝓝 (-(N + 1))⁻¹) :=
      ((tendsto_id).mono_left nhdsWithin_le_nhds).inv₀ ha0
    refine ⟨?_, ?_⟩
    · have h := (ih1.comp hφ).mul hinv
      rw [r_succ]
      refine h.congr' ?_
      filter_upwards [hs0] with s hs
      simp only [Function.comp]
      rw [Real.Gamma_add_one hs]
      field_simp
      ring
    · have h := ((ih2.comp hφ).mul hinv).add
        ((tendsto_const_nhds (x := r n)).mul (hinv.mul (tendsto_const_nhds (x := (N + 1)⁻¹))))
      have hval : r n * ((harmonic n : ℝ) - Real.eulerMascheroniConstant) * (-(N + 1))⁻¹ +
          r n * ((-(N + 1))⁻¹ * (N + 1)⁻¹) =
          r (n + 1) * ((harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant) := by
        rw [r_succ, harmonic_succ]
        push_cast
        rw [← hN]
        field_simp
        ring
      rw [← hval]
      refine h.congr' ?_
      filter_upwards [hs0, hsN] with s hs hsn
      simp only [Function.comp]
      rw [Real.Gamma_add_one hs, r_succ]
      have h1 : s + 1 + N ≠ 0 := by
        intro h; apply hsn; linarith
      field_simp
      ring

/-- `num(q / m) = |num q| / gcd(|num q|, m)` for `m > 0`. -/
theorem num_div_nat (q : ℚ) (m : ℕ) (hm : 0 < m) :
    (q / m).num.natAbs = q.num.natAbs / Nat.gcd q.num.natAbs m := by
  set a := q.num with ha
  set b := q.den with hb
  set g := Nat.gcd a.natAbs m with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  obtain ⟨a', ha'⟩ : (g : ℤ) ∣ a := by
    rw [Int.natCast_dvd]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨m', hm'⟩ : g ∣ m := Nat.gcd_dvd_right _ _
  have hm'0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · subst h; omega
    · exact h
  have hcop1 : Nat.Coprime a'.natAbs m' := by
    have := Nat.coprime_div_gcd_div_gcd (m := a.natAbs) (n := m) hg0
    rw [← hg] at this
    have e1 : a.natAbs / g = a'.natAbs := by
      rw [ha', Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hg0]
    have e2 : m / g = m' := by rw [hm', Nat.mul_div_cancel_left _ hg0]
    rwa [e1, e2] at this
  have hcop2 : Nat.Coprime a'.natAbs b := by
    have hred : Nat.Coprime a.natAbs b := q.reduced
    refine Nat.Coprime.coprime_dvd_left ?_ hred
    rw [ha', Int.natAbs_mul]
    exact dvd_mul_left _ _
  have hq : q / m = (a' : ℚ) / ((b * m' : ℕ) : ℤ) := by
    have hqd : q = (a : ℚ) / b := (Rat.num_div_den q).symm
    have hb0 : (b : ℚ) ≠ 0 := by have := q.den_pos; positivity
    have hg0' : (g : ℚ) ≠ 0 := by positivity
    have hm0 : (m' : ℚ) ≠ 0 := by positivity
    rw [hqd, ha', hm']
    push_cast
    field_simp
  have hb0 : (0 : ℤ) < ((b * m' : ℕ) : ℤ) := by
    have := q.den_pos
    positivity
  have hcop : Nat.Coprime a'.natAbs ((b * m' : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact Nat.Coprime.mul_right hcop2 hcop1
  rw [hq, Rat.num_div_eq_of_coprime hb0 hcop, ha', Int.natAbs_mul, Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ hg0]

/-- `lcm(a, m)/m = a / gcd(a, m)`. -/
theorem lcm_div (a m : ℕ) (hm : 0 < m) : Nat.lcm a m / m = a / Nat.gcd a m := by
  set g := Nat.gcd a m with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hm
  obtain ⟨a', ha'⟩ : g ∣ a := Nat.gcd_dvd_left a m
  have h := Nat.gcd_mul_lcm a m
  rw [← hgdef] at h
  have hl : Nat.lcm a m = a' * m := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [h]
    nth_rewrite 1 [ha']
    ring
  rw [hl, Nat.mul_div_cancel _ hm, ha', Nat.mul_div_cancel_left _ hg]

end OMA.P_oeis_a060746_R1_H1

open OMA.P_oeis_a060746_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a060746_R1.H1 := by
  intro n
  refine ⟨⟨r n, (laurent n).1, ?_⟩, ?_⟩
  · have h := (laurent n).2
    convert h using 2
    unfold r
    push_cast
    ring
  · rw [num_div_nat _ _ (Nat.factorial_pos n), lcm_div _ _ (Nat.factorial_pos n)]
    rfl

