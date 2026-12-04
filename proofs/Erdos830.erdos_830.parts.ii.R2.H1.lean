import OMAReductions.R_Erdos830_erdos_830_parts_ii_R2

-- Step Erdos830.erdos_830.parts.ii.R2.H1: hypothesis H1 (the bridge) of the merged reduction
-- Erdos830.erdos_830.parts.ii.R2
-- Credit: @MBimrose
-- Reduction and statement reused from the merged reduction Erdos830.erdos_830.parts.ii.R2 by @dogaozden.

/-!
# Erdős Problem 830, Part 2 — step R2.H1: the bridge from the integer core to `A(x) > x^{1-o(1)}`

Proves `OMA.R_Erdos830_erdos_830_parts_ii_R2.H1`.  Write `o(x) = 1 - log A(x)/log x + 1/x` for real
`x > 0`.  Then `x^(1-o(x)) = A(x)·exp(-log x / x) < A(x)` for `x > 1`, and `o = o(1)`: the integer
core gives `1 - log A/log x ≤ 1/j + log 2/log x` (because `⌊x⌋ ≥ x/2` and `A(x)^j ≥ ⌊x⌋^(j-1)`), while
`A(x) ≤ ⌊x⌋` (an amicable `b` is determined by `a`) gives `o(x) ≥ 1/x`.  The integer core (`H2`) is NOT
proved here.
-/

open Filter Asymptotics
open scoped ArithmeticFunction.sigma Classical Topology

private lemma A_eq_card (x : ℝ) :
    Erdos830.A x = (((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card : ℝ) := rfl

/-- An amicable `b` is determined by `a`, so there are at most `⌊x⌋₊` pairs. -/
private lemma A_le (x : ℝ) (hx : 0 ≤ x) : Erdos830.A x ≤ (⌊x⌋₊ : ℝ) := by
  rw [A_eq_card]
  have hcard : ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card ≤ ⌊x⌋₊ := by
    have hinj : ∀ p ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
        (fun (a, b) ↦ a ≤ b ∧ IsAmicable a b),
        ∀ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
          (fun (a, b) ↦ a ≤ b ∧ IsAmicable a b),
        p.1 = q.1 → p = q := by
      intro p hp q hq hpq
      obtain ⟨hpm, -, hamp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqm, -, hamq⟩ := Finset.mem_filter.mp hq
      have hb : p.2 = q.2 := by
        have h1 := hamp.left
        have h2 := hamq.left
        rw [hpq] at h1
        omega
      exact Prod.ext hpq hb
    have := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
      (s := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
        (fun (a, b) ↦ a ≤ b ∧ IsAmicable a b))
      (t := Finset.Icc 1 ⌊x⌋₊)
      (fun p hp => by
        obtain ⟨hpm, hpp, -⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpm
        exact hp1)
      (fun p hp q hq hpq => hinj p hp q hq hpq)
    simpa using this
  calc (((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
      fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hcard


theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_ii_R2.H1 := by
  rintro hcore
  have hcore' : ∀ j : ℕ, 1 ≤ j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      (x : ℝ) ^ (j - 1) ≤ (((Finset.Icc 1 x ×ˢ Finset.Icc 1 x).filter
        fun (a, b) ↦ a ≤ b ∧ IsAmicable a b).card : ℝ) ^ j := by
    intro j hj
    obtain ⟨X, hX⟩ := hcore j hj
    exact ⟨X, fun x hx => by exact_mod_cast hX x hx⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨fun x => 1 - Real.log (Erdos830.A x) / Real.log x + 1 / x, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj1, hjε⟩ : ∃ j : ℕ, 1 ≤ j ∧ ((j : ℝ))⁻¹ < c / 3 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (c / 3)⁻¹
      have hn0 : 0 < n := by
        have h1 : (0 : ℝ) < (c / 3)⁻¹ := inv_pos.mpr (by linarith)
        have h2 : (0 : ℝ) < (n : ℝ) := lt_trans h1 hn
        exact_mod_cast h2
      refine ⟨n, by omega, ?_⟩
      rw [inv_lt_comm₀ (by exact_mod_cast hn0) (by linarith)]
      exact hn
    obtain ⟨X, hX⟩ := hcore' j hj1
    obtain ⟨X1, hX1⟩ := hcore' 1 le_rfl
    have hXev : ∀ᶠ x : ℝ in atTop, (X : ℝ) ≤ x := eventually_ge_atTop _
    have hX1ev : ∀ᶠ x : ℝ in atTop, ((max X1 2 : ℕ) : ℝ) ≤ x := eventually_ge_atTop _
    have h3ev : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ x := eventually_ge_atTop _
    have hinv : ∀ᶠ x : ℝ in atTop, 1 / x ≤ c / 3 := by
      have h : Tendsto (fun x : ℝ => 1 / x) atTop (nhds 0) := by
        simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0))
      exact h.eventually (Iic_mem_nhds (by linarith))
    have hlog : ∀ᶠ x : ℝ in atTop, Real.log 2 / Real.log x ≤ c / 3 := by
      have h2 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 * Real.log 2 / c))
      filter_upwards [h2] with x hx
      have hpos : 0 < 3 * Real.log 2 / c := div_pos (by linarith) hc
      have hlogx : 0 < Real.log x := lt_of_lt_of_le hpos hx
      have hfac : c / 3 * (3 * Real.log 2 / c) = Real.log 2 := by
        field_simp
      rw [div_le_iff₀ hlogx]
      calc Real.log 2 = c / 3 * (3 * Real.log 2 / c) := hfac.symm
        _ ≤ c / 3 * Real.log x := mul_le_mul_of_nonneg_left hx (by positivity)
    filter_upwards [hXev, hX1ev, h3ev, hinv, hlog] with x hXx hX1x h3x hinvx hlogx
    have hx3 : (0 : ℝ) < x := by linarith
    have hx1 : (1 : ℝ) < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hle_floor : X ≤ ⌊x⌋₊ := Nat.le_floor hXx
    have hA1 : (1 : ℝ) ≤ Erdos830.A x := by
      have h := hX1 ⌊x⌋₊ (le_trans (le_max_left X1 2) (Nat.le_floor hX1x))
      rw [Nat.sub_self, pow_one] at h
      simpa [Nat.cast_pow] using h
    have hApos : 0 < Erdos830.A x := by linarith
    have hAle : Erdos830.A x ≤ (⌊x⌋₊ : ℝ) := A_le x hx3.le
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx3.le
    have hlogAle : Real.log (Erdos830.A x) ≤ Real.log x :=
      Real.log_le_log hApos (le_trans hAle hfloor_le)
    have hnonneg : 0 ≤ 1 - Real.log (Erdos830.A x) / Real.log x + 1 / x := by
      have h1 : Real.log (Erdos830.A x) / Real.log x ≤ 1 := by
        rw [div_le_one hlogx]; exact hlogAle
      have h2 : 0 ≤ 1 / x := by positivity
      linarith
    have hcorej : (⌊x⌋₊ : ℝ) ^ (j - 1) ≤ (Erdos830.A x) ^ j := by
      have h := hX ⌊x⌋₊ hle_floor
      rwa [← A_eq_card] at h
    have hfloorgt : (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      have h : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have hpow : (x / 2 : ℝ) ^ (j - 1) ≤ (Erdos830.A x) ^ j := by
      rcases Nat.eq_or_lt_of_le hj1 with h | h
      · subst h
        simp only [Nat.sub_self, pow_zero, pow_one]
        exact hA1
      · exact le_trans (pow_le_pow_left₀ (by positivity) hfloorgt (j - 1)) hcorej
    have hlogcore : ((j : ℝ) - 1) * Real.log (x / 2) ≤ (j : ℝ) * Real.log (Erdos830.A x) := by
      have h1 : Real.log ((x / 2 : ℝ) ^ (j - 1)) ≤ Real.log ((Erdos830.A x) ^ j) := by
        refine Real.log_le_log ?_ hpow
        positivity
      rw [Real.log_pow, Real.log_pow] at h1
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        have : 0 < j := hj1
        push_cast [this]
        ring
      rw [hcast] at h1
      exact h1
    have hloghalf : Real.log (x / 2) = Real.log x - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    rw [hloghalf] at hlogcore
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hbound : 1 - Real.log (Erdos830.A x) / Real.log x ≤ 1 / (j : ℝ) + Real.log 2 / Real.log x := by
      have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hstep : ((j : ℝ) - 1) / (j : ℝ) * (Real.log x - Real.log 2) ≤ Real.log (Erdos830.A x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hjpos]
        linarith
      have hkey : 1 - ((j : ℝ) - 1) / (j : ℝ) * (Real.log x - Real.log 2) / Real.log x
          ≤ 1 / (j : ℝ) + Real.log 2 / Real.log x := by
        have h1 : ((j : ℝ) - 1) / (j : ℝ) = 1 - 1 / (j : ℝ) := by field_simp
        rw [h1]
        field_simp
        linarith [hlog2]
      have h2' : ((j : ℝ) - 1) / (j : ℝ) * (Real.log x - Real.log 2) / Real.log x
          ≤ Real.log (Erdos830.A x) / Real.log x :=
        div_le_div_of_nonneg_right hstep hlogx.le
      linarith
    have hfin : 1 - Real.log (Erdos830.A x) / Real.log x + 1 / x
        ≤ ((j : ℝ))⁻¹ + Real.log 2 / Real.log x + 1 / x := by
      have h1 : (1:ℝ) / (j:ℝ) = ((j:ℝ))⁻¹ := by ring
      linarith [hbound]
    simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one]
    rw [abs_of_nonneg hnonneg]
    linarith [hjε, hinvx, hfin]
  · obtain ⟨X1, hX1⟩ := hcore' 1 le_rfl
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop ((max X1 3 : ℕ) : ℝ)] with x hx1 hXx
    have hxpos : (0 : ℝ) < x := by linarith
    have hA1 : (1 : ℝ) ≤ Erdos830.A x := by
      have h := hX1 ⌊x⌋₊ (le_trans (le_max_left X1 3) (Nat.le_floor hXx))
      rw [Nat.sub_self, pow_one] at h
      simpa [Nat.cast_pow] using h
    have hApos : 0 < Erdos830.A x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    rw [Real.rpow_def_of_pos hxpos]
    have hmul : Real.log x * (1 - (1 - Real.log (Erdos830.A x) / Real.log x + 1 / x))
        = Real.log (Erdos830.A x) - Real.log x / x := by
      field_simp
      ring
    rw [hmul, Real.exp_sub, Real.exp_log hApos]
    have hexp : 1 < Real.exp (Real.log x / x) := by
      rw [← Real.exp_zero]
      refine Real.exp_lt_exp.mpr ?_
      have : 0 < Real.log x / x := div_pos hlogx hxpos
      linarith
    rw [div_lt_iff₀ (Real.exp_pos _)]
    nlinarith [hexp, hApos]

