import OMAStatements.S_mo_470136

open OMA.S_mo_470136 MeasureTheory Set Filter Topology
open scoped Real ENNReal Pointwise

namespace OMA_mo_470136

/-! ### Part 1: Complex powers, triangle inequality, and the strict-gap open ball -/

private lemma chord_nonneg (s t : ℝ) : 0 ≤ chord s t := by
  unfold chord
  positivity

private lemma chord_comm (s t : ℝ) : chord s t = chord t s := by
  unfold chord
  rw [show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg]

private lemma chord_add_right (s t d : ℝ) : chord (s + d) (t + d) = chord s t := by
  unfold chord
  congr 2
  ring

private lemma chord_add_two_pi_left (s t : ℝ) : chord (s + 2 * π) t = chord s t := by
  unfold chord
  rw [show (s + 2 * π - t) / 2 = (s - t) / 2 + π by ring, Real.sin_add_pi, abs_neg]

private lemma chord_add_two_pi_right (s t : ℝ) : chord s (t + 2 * π) = chord s t := by
  rw [chord_comm, chord_add_two_pi_left, chord_comm]

private lemma norm_cpow_of_nonneg {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ = x ^ a := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hc : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow hc, norm_zero, Real.zero_rpow ha.ne']
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp

private lemma holds_real_iff {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) :
    Holds (a : ℂ) x y z ↔ z ^ a ≤ x ^ a + y ^ a := by
  unfold Holds
  have hz' : ‖(z : ℂ) ^ (a : ℂ)‖ = z ^ a := by
    simpa using norm_cpow_of_nonneg (b := 0) hz ha
  have hx' : (x : ℂ) ^ (a : ℂ) = ((x ^ a : ℝ) : ℂ) := (Complex.ofReal_cpow hx a).symm
  have hy' : (y : ℂ) ^ (a : ℂ) = ((y ^ a : ℝ) : ℂ) := (Complex.ofReal_cpow hy a).symm
  rw [hz', hx', hy', ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg hx a) (Real.rpow_nonneg hy a))]

private lemma holds_mono {x y z a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) :
    Holds ((a : ℂ) + (b : ℂ) * Complex.I) x y z → Holds (a : ℂ) x y z := by
  intro h
  rw [holds_real_iff hx hy hz ha]
  unfold Holds at h
  rw [norm_cpow_of_nonneg hz ha] at h
  calc
    z ^ a ≤ ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I) + (y : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ := h
    _ ≤ ‖(x : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ + ‖(y : ℂ) ^ ((a : ℂ) + (b : ℂ) * Complex.I)‖ :=
      norm_add_le _ _
    _ = x ^ a + y ^ a := by
      rw [norm_cpow_of_nonneg hx ha, norm_cpow_of_nonneg hy ha]

private lemma event_mono {a b : ℝ} (ha : 0 < a) (θ : Fin 3 → ℝ) :
    Event ((a : ℂ) + (b : ℂ) * Complex.I) θ → Event (a : ℂ) θ := by
  unfold Event
  dsimp only
  split_ifs
  · exact holds_mono (chord_nonneg _ _) (chord_nonneg _ _) (chord_nonneg _ _) ha
  · exact holds_mono (chord_nonneg _ _) (chord_nonneg _ _) (chord_nonneg _ _) ha
  · exact holds_mono (chord_nonneg _ _) (chord_nonneg _ _) (chord_nonneg _ _) ha

private lemma event_real_iff_symm {a : ℝ} (ha : 0 < a) (θ : Fin 3 → ℝ) :
    Event (a : ℂ) θ ↔
      chord (θ 1) (θ 2) ^ a ≤ chord (θ 0) (θ 1) ^ a + chord (θ 0) (θ 2) ^ a ∧
      chord (θ 0) (θ 2) ^ a ≤ chord (θ 0) (θ 1) ^ a + chord (θ 1) (θ 2) ^ a ∧
      chord (θ 0) (θ 1) ^ a ≤ chord (θ 0) (θ 2) ^ a + chord (θ 1) (θ 2) ^ a := by
  set A := chord (θ 0) (θ 1)
  set B := chord (θ 0) (θ 2)
  set C := chord (θ 1) (θ 2)
  have hA : 0 ≤ A := chord_nonneg _ _
  have hB : 0 ≤ B := chord_nonneg _ _
  have hC : 0 ≤ C := chord_nonneg _ _
  have hAa : 0 ≤ A ^ a := Real.rpow_nonneg hA a
  have hBa : 0 ≤ B ^ a := Real.rpow_nonneg hB a
  have hCa : 0 ≤ C ^ a := Real.rpow_nonneg hC a
  unfold Event
  dsimp only
  split_ifs with h1 h2
  · rw [holds_real_iff hA hB hC ha]
    refine ⟨fun h => ⟨h, ?_, ?_⟩, fun h => h.1⟩
    · linarith [Real.rpow_le_rpow hB h1.2 ha.le]
    · linarith [Real.rpow_le_rpow hA h1.1 ha.le]
  · rw [holds_real_iff hA hC hB ha]
    have hCB : C ≤ B := by
      by_contra hlt
      push Not at hlt
      exact h1 ⟨h2.trans hlt.le, hlt.le⟩
    refine ⟨fun h => ⟨?_, h, ?_⟩, fun h => h.2.1⟩
    · linarith [Real.rpow_le_rpow hC hCB ha.le]
    · linarith [Real.rpow_le_rpow hA h2 ha.le]
  · rw [holds_real_iff hB hC hA ha]
    have hBA : B ≤ A := le_of_not_ge h2
    have hCA : C ≤ A := by
      by_contra hlt
      push Not at hlt
      exact h1 ⟨hlt.le, hBA.trans hlt.le⟩
    refine ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
    · linarith [Real.rpow_le_rpow hC hCA ha.le]
    · linarith [Real.rpow_le_rpow hB hBA ha.le]

private lemma exists_strict_gap_open {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ θ ∈ U, (∀ i, θ i ∈ Set.Ico 0 (2 * π)) ∧
        Event (a : ℂ) θ ∧ ¬ Event ((a : ℂ) + (b : ℂ) * Complex.I) θ := by
  have ha0 : 0 < a := by linarith
  set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  obtain ⟨k, hk⟩ := exists_nat_gt (b / π)
  have hpi : 0 < π := Real.pi_pos
  have hk_bound : (2 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * π / b := by
    rw [lt_div_iff₀ hb]
    have hk' : b < (k : ℝ) * π := (div_lt_iff₀ hpi).mp hk
    push_cast
    nlinarith
  set r : ℝ := Real.exp (-(((2 * k + 1 : ℕ) : ℝ) * π / b))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 4 := by
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    have hle : r < Real.exp (-2) := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg] at hle
    calc
      r < (Real.exp 2)⁻¹ := hle
      _ < 4⁻¹ := inv_strictAnti₀ (by norm_num) hexp2
      _ = 1 / 4 := by norm_num
  set α : ℝ := 2 * Real.arcsin (r / 2)
  have hα_pos : 0 < α := by
    have : 0 < Real.arcsin (r / 2) := Real.arcsin_pos.mpr (by linarith)
    linarith
  have hα_lt : α < π / 4 := by
    have hsin_pi8 : (1 / 4 : ℝ) ≤ Real.sin (π / 8) := by
      have h := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ π / 8) (by linarith)
      have heq : 2 / π * (π / 8) = 1 / 4 := by field_simp [hpi.ne']; ring
      linarith
    have hlt : Real.arcsin (r / 2) < π / 8 := by
      have h1 : Real.arcsin (r / 2) < Real.arcsin (Real.sin (π / 8)) :=
        Real.arcsin_lt_arcsin (by linarith) (by linarith) (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1
    linarith
  let θ0 : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => π / 2
    | ⟨1, _⟩ => π / 2 - 2 * α
    | ⟨2, _⟩ => 3 * π / 2 - α
  have hA0 : chord (θ0 0) (θ0 1) = 2 * r * Real.cos (α / 2) := by
    simp only [θ0, chord]
    have harg : (π / 2 - (π / 2 - 2 * α)) / 2 = α := by ring
    rw [harg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith))]
    have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      simpa [show 2 * (α / 2) = α by ring] using Real.sin_two_mul (α / 2)
    have hsin_half : Real.sin (α / 2) = r / 2 := by
      simp only [α, show 2 * Real.arcsin (r / 2) / 2 = Real.arcsin (r / 2) by ring]
      exact Real.sin_arcsin (by linarith) (by linarith)
    rw [h2, hsin_half]
    ring
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hB0 : chord (θ0 0) (θ0 2) = 2 * Real.cos (α / 2) := by
    simp only [θ0, chord]
    have harg : (π / 2 - (3 * π / 2 - α)) / 2 = -(π / 2 - α / 2) := by ring
    rw [harg, Real.sin_neg, abs_neg, Real.sin_pi_div_two_sub, abs_of_pos hcos_pos]
  have hC0 : chord (θ0 1) (θ0 2) = 2 * Real.cos (α / 2) := by
    simp only [θ0, chord]
    have harg : (π / 2 - 2 * α - (3 * π / 2 - α)) / 2 = -(α / 2 + π / 2) := by ring
    rw [harg, Real.sin_neg, abs_neg, Real.sin_add_pi_div_two, abs_of_pos hcos_pos]
  have hrc : (r : ℂ) ^ c = -((r ^ a : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    rw [← Complex.ofReal_log hr_pos.le]
    have hlogr : Real.log r = -(((2 * k + 1 : ℕ) : ℝ) * π / b) := Real.log_exp _
    have hexp_arg : ((Real.log r : ℝ) : ℂ) * c =
        ((a * Real.log r : ℝ) : ℂ) - ((2 * k + 1 : ℕ) : ℂ) * (π : ℂ) * Complex.I := by
      simp only [c, hlogr]
      have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      push_cast
      field_simp [hbC]
      ring
    rw [hexp_arg, Complex.exp_sub, ← Complex.ofReal_exp,
      show Real.exp (a * Real.log r) = r ^ a by rw [Real.rpow_def_of_pos hr_pos, mul_comm]]
    have hodd_exp : Complex.exp (((2 * k + 1 : ℕ) : ℂ) * (π : ℂ) * Complex.I) = -1 := by
      rw [show ((2 * k + 1 : ℕ) : ℂ) * (π : ℂ) * Complex.I = ((2 * k + 1 : ℕ) : ℂ) * ((π : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simp [pow_add, pow_mul]
    rw [hodd_exp, div_neg, div_one]
  have hnorm_sum0 : ‖((2 * r * Real.cos (α / 2) : ℝ) : ℂ) ^ c + ((2 * Real.cos (α / 2) : ℝ) : ℂ) ^ c‖ <
      (2 * Real.cos (α / 2)) ^ a := by
    have hmul : ((2 * r * Real.cos (α / 2) : ℝ) : ℂ) ^ c =
        (r : ℂ) ^ c * ((2 * Real.cos (α / 2) : ℝ) : ℂ) ^ c := by
      rw [show (2 * r * Real.cos (α / 2) : ℝ) = r * (2 * Real.cos (α / 2)) by ring,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr_pos.le (by positivity)]
    rw [hmul, hrc]
    have hfact : -((r ^ a : ℝ) : ℂ) * ((2 * Real.cos (α / 2) : ℝ) : ℂ) ^ c +
        ((2 * Real.cos (α / 2) : ℝ) : ℂ) ^ c =
        (((1 - r ^ a : ℝ) : ℂ)) * ((2 * Real.cos (α / 2) : ℝ) : ℂ) ^ c := by
      push_cast; ring
    rw [hfact, norm_mul, Complex.norm_real, norm_cpow_of_nonneg (by positivity) ha0]
    have hra_pos : 0 < r ^ a := Real.rpow_pos_of_pos hr_pos a
    have hra_lt1 : r ^ a < 1 := Real.rpow_lt_one hr_pos.le (by linarith) ha0
    rw [Real.norm_of_nonneg (by linarith)]
    have hba_pos : 0 < (2 * Real.cos (α / 2)) ^ a := Real.rpow_pos_of_pos (by positivity) a
    nlinarith
  let Afun : (Fin 3 → ℝ) → ℝ := fun θ => chord (θ 0) (θ 1)
  let Bfun : (Fin 3 → ℝ) → ℝ := fun θ => chord (θ 0) (θ 2)
  let Cfun : (Fin 3 → ℝ) → ℝ := fun θ => chord (θ 1) (θ 2)
  have hAcont : Continuous Afun := by unfold Afun chord; fun_prop
  have hBcont : Continuous Bfun := by unfold Bfun chord; fun_prop
  have hCcont : Continuous Cfun := by unfold Cfun chord; fun_prop
  let U : Set (Fin 3 → ℝ) :=
    {θ | (∀ i : Fin 3, 0 < θ i ∧ θ i < 2 * π) ∧
      0 < Afun θ ∧ 0 < Bfun θ ∧ 0 < Cfun θ ∧
      Afun θ < Bfun θ ∧ Afun θ < Cfun θ ∧
      Cfun θ ^ a < Afun θ ^ a + Bfun θ ^ a ∧
      Bfun θ ^ a < Afun θ ^ a + Cfun θ ^ a ∧
      ‖(Afun θ : ℂ) ^ c + (Bfun θ : ℂ) ^ c‖ < Cfun θ ^ a ∧
      ‖(Afun θ : ℂ) ^ c + (Cfun θ : ℂ) ^ c‖ < Bfun θ ^ a}
  refine ⟨U, ?_, ⟨θ0, ?_⟩, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro θ hθ
    rcases hθ with ⟨hdom, hAp, hBp, hCp, hAB, hAC, hE1, hE2, hN1, hN2⟩
    have hcont_rpow : ∀ {f : (Fin 3 → ℝ) → ℝ}, Continuous f → 0 < f θ →
        ContinuousAt (fun x => f x ^ a) θ := fun hf hp =>
      hf.continuousAt.rpow continuousAt_const (Or.inl hp.ne')
    have hcont_cpow : ∀ {f : (Fin 3 → ℝ) → ℝ}, Continuous f → 0 < f θ →
        ContinuousAt (fun x => (f x : ℂ) ^ c) θ := fun hf hp =>
      (Complex.continuous_ofReal.comp hf).continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hp)
    have hdom_open : ∀ i : Fin 3, {x : Fin 3 → ℝ | 0 < x i ∧ x i < 2 * π} ∈ 𝓝 θ := by
      intro i
      exact ((isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)).mem_nhds (hdom i)
    have h1 : ∀ᶠ x in 𝓝 θ, ∀ i : Fin 3, 0 < x i ∧ x i < 2 * π := by
      rw [eventually_all]
      exact hdom_open
    have h2 : ∀ᶠ x in 𝓝 θ, 0 < Afun x := (isOpen_lt continuous_const hAcont).mem_nhds hAp
    have h3 : ∀ᶠ x in 𝓝 θ, 0 < Bfun x := (isOpen_lt continuous_const hBcont).mem_nhds hBp
    have h4 : ∀ᶠ x in 𝓝 θ, 0 < Cfun x := (isOpen_lt continuous_const hCcont).mem_nhds hCp
    have h5 : ∀ᶠ x in 𝓝 θ, Afun x < Bfun x := (isOpen_lt hAcont hBcont).mem_nhds hAB
    have h6 : ∀ᶠ x in 𝓝 θ, Afun x < Cfun x := (isOpen_lt hAcont hCcont).mem_nhds hAC
    have h7 : ∀ᶠ x in 𝓝 θ, Cfun x ^ a < Afun x ^ a + Bfun x ^ a :=
      (hcont_rpow hCcont hCp).eventually_lt
        ((hcont_rpow hAcont hAp).add (hcont_rpow hBcont hBp)) hE1
    have h8 : ∀ᶠ x in 𝓝 θ, Bfun x ^ a < Afun x ^ a + Cfun x ^ a :=
      (hcont_rpow hBcont hBp).eventually_lt
        ((hcont_rpow hAcont hAp).add (hcont_rpow hCcont hCp)) hE2
    have h9 : ∀ᶠ x in 𝓝 θ, ‖(Afun x : ℂ) ^ c + (Bfun x : ℂ) ^ c‖ < Cfun x ^ a :=
      (((hcont_cpow hAcont hAp).add (hcont_cpow hBcont hBp)).norm).eventually_lt
        (hcont_rpow hCcont hCp) hN1
    have h10 : ∀ᶠ x in 𝓝 θ, ‖(Afun x : ℂ) ^ c + (Cfun x : ℂ) ^ c‖ < Bfun x ^ a :=
      (((hcont_cpow hAcont hAp).add (hcont_cpow hCcont hCp)).norm).eventually_lt
        (hcont_rpow hBcont hBp) hN2
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10
    exact ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [θ0]; constructor <;> linarith
      · simp only [θ0]; constructor <;> linarith
      · simp only [θ0]; constructor <;> linarith
    · change 0 < chord (θ0 0) (θ0 1); rw [hA0]; positivity
    · change 0 < chord (θ0 0) (θ0 2); rw [hB0]; positivity
    · change 0 < chord (θ0 1) (θ0 2); rw [hC0]; positivity
    · change chord (θ0 0) (θ0 1) < chord (θ0 0) (θ0 2); rw [hA0, hB0]; nlinarith
    · change chord (θ0 0) (θ0 1) < chord (θ0 1) (θ0 2); rw [hA0, hC0]; nlinarith
    · change chord (θ0 1) (θ0 2) ^ a < chord (θ0 0) (θ0 1) ^ a + chord (θ0 0) (θ0 2) ^ a
      rw [hA0, hB0, hC0]
      have : 0 < (2 * r * Real.cos (α / 2)) ^ a := Real.rpow_pos_of_pos (by positivity) a
      linarith
    · change chord (θ0 0) (θ0 2) ^ a < chord (θ0 0) (θ0 1) ^ a + chord (θ0 1) (θ0 2) ^ a
      rw [hA0, hB0, hC0]
      have : 0 < (2 * r * Real.cos (α / 2)) ^ a := Real.rpow_pos_of_pos (by positivity) a
      linarith
    · change ‖(chord (θ0 0) (θ0 1) : ℂ) ^ c + (chord (θ0 0) (θ0 2) : ℂ) ^ c‖ < chord (θ0 1) (θ0 2) ^ a
      rw [hA0, hB0, hC0]; exact hnorm_sum0
    · change ‖(chord (θ0 0) (θ0 1) : ℂ) ^ c + (chord (θ0 1) (θ0 2) : ℂ) ^ c‖ < chord (θ0 0) (θ0 2) ^ a
      rw [hA0, hB0, hC0]; exact hnorm_sum0
  · intro θ hθ
    rcases hθ with ⟨hdom, hAp, hBp, hCp, hAB, hAC, hE1, hE2, hN1, hN2⟩
    refine ⟨fun i => ⟨(hdom i).1.le, (hdom i).2⟩, ?_, ?_⟩
    · rw [event_real_iff_symm ha0]
      refine ⟨hE1.le, hE2.le, ?_⟩
      have h1 : Afun θ ^ a ≤ Bfun θ ^ a := Real.rpow_le_rpow hAp.le hAB.le ha0.le
      have h2 : 0 ≤ Cfun θ ^ a := Real.rpow_nonneg hCp.le a
      linarith
    · unfold Event Holds
      dsimp only
      split_ifs with h1 h2
      · rw [norm_cpow_of_nonneg hCp.le ha0]
        exact not_le.mpr hN1
      · rw [norm_cpow_of_nonneg hBp.le ha0]
        exact not_le.mpr hN2
      · exact (h2 hAB.le).elim

/-! ### Part 2: Measure-theoretic tools on `ℝ × ℝ` -/

private lemma det_prod_clm (p q r s : ℝ) :
    LinearMap.det ((ContinuousLinearMap.prod
      (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).toLinearMap) = p * s - q * r := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun x => ![x.1, x.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (ContinuousLinearMap.prod
    (p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
  have hconj : LinearMap.det L = LinearMap.det (e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap) := by
    exact (LinearMap.det_conj L e.symm).symm
  rw [hconj]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![p, q], ![r, s]]
  have hmat : e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap = Matrix.toLin' M := by
    apply LinearMap.ext
    intro v
    ext i
    fin_cases i
    · change p * v 0 + q * v 1 = (M.mulVec v) 0
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change r * v 0 + s * v 1 = (M.mulVec v) 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmat, LinearMap.det_toLin', Matrix.det_fin_two]
  rfl

private lemma volume_image_eq_of_det_eq {f : ℝ × ℝ → ℝ × ℝ}
    {f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)} {s : Set (ℝ × ℝ)} {c : ℝ}
    (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x)
    (hdet : ∀ x ∈ s, |(LinearMap.det (f' x).toLinearMap)| = c)
    (hinj : InjOn f s) :
    volume (f '' s) = ENNReal.ofReal c * volume s := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure (ℝ × ℝ))) hs
    (fun x hx => (hf' x hx).hasFDerivWithinAt) hinj (fun _ => 1)
  simp only [setLIntegral_one, mul_one] at h
  rw [h]
  have hcongr : ∫⁻ x in s, ENNReal.ofReal |(f' x).det| ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ _ in s, ENNReal.ofReal c ∂(volume : Measure (ℝ × ℝ)) := by
    refine setLIntegral_congr_fun hs (fun x hx => ?_)
    rw [ContinuousLinearMap.det, hdet x hx]
  rw [hcongr, setLIntegral_const]

private lemma volume_line_zero {α β γ : ℝ} (hβ : β ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} :=
    isClosed_eq (by fun_prop) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | α * p.1 + β * p.2 = γ}) = 0 := by
    intro x
    have hsub : Prod.mk x ⁻¹' {p : ℝ × ℝ | α * p.1 + β * p.2 = γ} = {(γ - α * x) / β} := by
      ext y
      simp only [mem_preimage, mem_setOf_eq, mem_singleton_iff]
      constructor
      · intro h
        field_simp [hβ]
        linarith
      · intro h
        rw [h]
        field_simp [hβ]
        ring
    rw [hsub, Real.volume_singleton]
  simp_rw [hslice]
  exact lintegral_zero

private lemma volume_vertical_line_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = c} :=
    isClosed_eq continuous_fst continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  have hslice : ∀ y : ℝ, volume ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c}) = 0 := by
    intro y
    have hsub : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c} = {c} := by
      ext x; simp
    rw [hsub, Real.volume_singleton]
  simp_rw [hslice]
  exact lintegral_zero

private lemma volume_exp_curve_zero :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Real.exp (-p.1) + Real.exp (-p.2) = 1} = 0 := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ Real.exp (-p.1) + Real.exp (-p.2) = 1}
  have hmeas : MeasurableSet S := by
    refine (isOpen_lt continuous_const continuous_fst).measurableSet.inter ?_
    refine (isOpen_lt continuous_const continuous_snd).measurableSet.inter ?_
    exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    have hsub : (Prod.mk x ⁻¹' S).Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      have h1 : Real.exp (-y₁) = Real.exp (-y₂) := by linarith [hy₁.2.2, hy₂.2.2]
      linarith [Real.exp_injective h1]
    exact hsub.measure_zero volume
  simp_rw [hslice]
  exact lintegral_zero

/-! ### Part 3: Reduction from `[0, 2π)^3` to the angle simplex `T` -/

private def Tset : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < π}

private def D1set : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 2 * p.1 + p.2 < π ∧ p.1 + 2 * p.2 < π}

private def Daset (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ D1set | Real.sin (p.1 + p.2) ^ a ≤ Real.sin p.1 ^ a + Real.sin p.2 ^ a}

private def Raset (a : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Tset |
    Real.sin (p.1 + p.2) ^ a ≤ Real.sin p.1 ^ a + Real.sin p.2 ^ a ∧
    Real.sin p.2 ^ a ≤ Real.sin p.1 ^ a + Real.sin (p.1 + p.2) ^ a ∧
    Real.sin p.1 ^ a ≤ Real.sin p.2 ^ a + Real.sin (p.1 + p.2) ^ a}

private lemma measurableSet_Tset : MeasurableSet Tset := by
  unfold Tset
  exact ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private lemma measurableSet_D1set : MeasurableSet D1set := by
  unfold D1set
  exact ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const)))).measurableSet

private lemma measurableSet_Daset (a : ℝ) : MeasurableSet (Daset a) := by
  unfold Daset
  have hm1 : Measurable (fun p : ℝ × ℝ => Real.sin (p.1 + p.2) ^ a) := by fun_prop
  have hm2 : Measurable (fun p : ℝ × ℝ => Real.sin p.1 ^ a + Real.sin p.2 ^ a) := by fun_prop
  exact measurableSet_D1set.inter (measurableSet_le hm1 hm2)

private lemma measurableSet_Raset (a : ℝ) : MeasurableSet (Raset a) := by
  unfold Raset
  have hm12 : Measurable (fun p : ℝ × ℝ => Real.sin (p.1 + p.2) ^ a) := by fun_prop
  have hm1 : Measurable (fun p : ℝ × ℝ => Real.sin p.1 ^ a) := by fun_prop
  have hm2 : Measurable (fun p : ℝ × ℝ => Real.sin p.2 ^ a) := by fun_prop
  exact measurableSet_Tset.inter
    ((measurableSet_le hm12 (hm1.add hm2)).inter
      ((measurableSet_le hm2 (hm1.add hm12)).inter
        (measurableSet_le hm1 (hm2.add hm12))))

private lemma volume_Tset : (volume : Measure (ℝ × ℝ)) Tset = ENNReal.ofReal (π ^ 2 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_Tset]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' Tset) =
      Set.indicator (Ioo 0 π) (fun t => ENNReal.ofReal (π - t)) x := by
    intro x
    by_cases hx : x ∈ Ioo 0 π
    · rw [Set.indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' Tset = Ioo 0 (π - x) := by
        ext y
        simp only [mem_preimage, Tset, mem_setOf_eq, mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      rw [heq, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have heq : Prod.mk x ⁻¹' Tset = ∅ := by
        ext y
        simp only [mem_preimage, Tset, mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      rw [heq, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun t : ℝ => π - t) (Ioo 0 π) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have h1 : IntervalIntegrable (fun _ : ℝ => π) volume 0 π := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 π := continuous_id.intervalIntegrable 0 π
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul, integral_id]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact sub_nonneg.mpr ht.2.le

private lemma ennreal_le_of_mul_le_mul_left {c x y : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : c * x ≤ c * y) : x ≤ y := by
  calc
    x = c⁻¹ * (c * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * y) := by gcongr
    _ = y := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma volume_D1set_le : (volume : Measure (ℝ × ℝ)) D1set ≤ ENNReal.ofReal (π ^ 2 / 6) := by
  let σ₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, π - p.1 - p.2)
  let σ₂ : ℝ × ℝ → ℝ × ℝ := fun p => (π - p.1 - p.2, p.1)
  have hσ₁_vol : ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (σ₁ '' s) = volume s := by
    intro s hs
    let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ s, HasFDerivAt σ₁ L₁ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2)
          ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using hasFDerivAt_snd (𝕜 := ℝ) (p := x)
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => π - p.1 - p.2)
          ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        have ha := ((hasFDerivAt_const π x).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).sub
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
        have hd : (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
        exact hd ▸ ha
      exact h1.prodMk h2
    have hdet : ∀ x ∈ s, |LinearMap.det L₁.toLinearMap| = 1 := by
      intro _ _
      dsimp only [L₁]
      rw [det_prod_clm]
      norm_num
    have hinj : InjOn σ₁ s := fun x _ y _ h => by
      simp only [σ₁, Prod.mk.injEq] at h
      ext <;> linarith
    simpa using volume_image_eq_of_det_eq hs hderiv hdet hinj
  have hσ₂_vol : ∀ s : Set (ℝ × ℝ), MeasurableSet s → volume (σ₂ '' s) = volume s := by
    intro s hs
    let L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ s, HasFDerivAt σ₂ L₂ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => π - p.1 - p.2)
          ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        have ha := ((hasFDerivAt_const π x).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).sub
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
        have hd : (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
        exact hd ▸ ha
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1)
          ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using hasFDerivAt_fst (𝕜 := ℝ) (p := x)
      exact h1.prodMk h2
    have hdet : ∀ x ∈ s, |LinearMap.det L₂.toLinearMap| = 1 := by
      intro _ _
      dsimp only [L₂]
      rw [det_prod_clm]
      norm_num
    have hinj : InjOn σ₂ s := fun x _ y _ h => by
      simp only [σ₂, Prod.mk.injEq] at h
      ext <;> linarith
    simpa using volume_image_eq_of_det_eq hs hderiv hdet hinj
  have hsub0 : D1set ⊆ Tset := fun p hp => ⟨hp.1, hp.2.1, by linarith [hp.1, hp.2.2.1]⟩
  have hsub1 : σ₁ '' D1set ⊆ Tset := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp.2.1, by linarith [hp.1, hp.2.2.1], by linarith [hp.1]⟩
  have hsub2 : σ₂ '' D1set ⊆ Tset := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨by linarith [hp.1, hp.2.2.1], hp.1, by linarith [hp.2.1]⟩
  have hdisj01 : Disjoint D1set (σ₁ '' D1set) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨q, hq, rfl⟩
    linarith [hp.2.2.2, hq.2.2.1]
  have hdisj02 : Disjoint D1set (σ₂ '' D1set) := by
    rw [Set.disjoint_left]
    rintro p hp ⟨q, hq, rfl⟩
    linarith [hp.2.2.1, hq.2.2.2]
  have hdisj12 : Disjoint (σ₁ '' D1set) (σ₂ '' D1set) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    simp only [σ₁, σ₂, Prod.mk.injEq] at heq
    linarith [hp.2.2.2, hq.2.2.1, heq.1, heq.2]
  have hmeas1 : MeasurableSet (σ₁ '' D1set) := by
    have : σ₁ '' D1set = σ₂ ⁻¹' D1set := by
      ext p
      simp only [mem_image, mem_preimage, σ₁, σ₂]
      constructor
      · rintro ⟨q, hq, rfl⟩; convert hq using 1; ext <;> ring
      · intro hp; exact ⟨σ₂ p, hp, by ext <;> simp [σ₂] <;> ring⟩
    rw [this]
    exact measurableSet_D1set.preimage (by fun_prop)
  have hmeas2 : MeasurableSet (σ₂ '' D1set) := by
    have : σ₂ '' D1set = σ₁ ⁻¹' D1set := by
      ext p
      simp only [mem_image, mem_preimage, σ₁, σ₂]
      constructor
      · rintro ⟨q, hq, rfl⟩; convert hq using 1; ext <;> ring
      · intro hp; exact ⟨σ₁ p, hp, by ext <;> simp [σ₁] <;> ring⟩
    rw [this]
    exact measurableSet_D1set.preimage (by fun_prop)
  have hunion : volume (D1set ∪ σ₁ '' D1set ∪ σ₂ '' D1set) ≤ volume Tset :=
    measure_mono (union_subset (union_subset hsub0 hsub1) hsub2)
  rw [measure_union (hdisj02.union_left hdisj12) hmeas2,
    measure_union hdisj01 hmeas1, hσ₁_vol D1set measurableSet_D1set,
    hσ₂_vol D1set measurableSet_D1set, volume_Tset] at hunion
  have h3 : (3 : ℝ≥0∞) * volume D1set ≤ (3 : ℝ≥0∞) * ENNReal.ofReal (π ^ 2 / 6) := by
    calc
      (3 : ℝ≥0∞) * volume D1set = volume D1set + volume D1set + volume D1set := by ring
      _ ≤ ENNReal.ofReal (π ^ 2 / 2) := hunion
      _ = (3 : ℝ≥0∞) * ENNReal.ofReal (π ^ 2 / 6) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  exact ennreal_le_of_mul_le_mul_left (by norm_num) (by norm_num) h3

private lemma volume_Raset_le (a : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Raset a) ≤ 3 * (volume : Measure (ℝ × ℝ)) (Daset a) := by
  let σ₁ : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, π - p.1 - p.2)
  let σ₂ : ℝ × ℝ → ℝ × ℝ := fun p => (π - p.1 - p.2, p.1)
  have hσ₁_vol : volume (σ₁ '' Daset a) = volume (Daset a) := by
    let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ Daset a, HasFDerivAt σ₁ L₁ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2)
          ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using hasFDerivAt_snd (𝕜 := ℝ) (p := x)
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => π - p.1 - p.2)
          ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        have ha := ((hasFDerivAt_const π x).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).sub
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
        have hd : (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
        exact hd ▸ ha
      exact h1.prodMk h2
    have hdet : ∀ x ∈ Daset a, |LinearMap.det L₁.toLinearMap| = 1 := fun _ _ => by
      dsimp only [L₁]; rw [det_prod_clm]; norm_num
    have hinj : InjOn σ₁ (Daset a) := fun x _ y _ h => by
      simp only [σ₁, Prod.mk.injEq] at h; ext <;> linarith
    simpa using volume_image_eq_of_det_eq (measurableSet_Daset a) hderiv hdet hinj
  have hσ₂_vol : volume (σ₂ '' Daset a) = volume (Daset a) := by
    let L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ Daset a, HasFDerivAt σ₂ L₂ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => π - p.1 - p.2)
          ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        have ha := ((hasFDerivAt_const π x).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).sub
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
        have hd : (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp; ring
        exact hd ▸ ha
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1)
          ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using hasFDerivAt_fst (𝕜 := ℝ) (p := x)
      exact h1.prodMk h2
    have hdet : ∀ x ∈ Daset a, |LinearMap.det L₂.toLinearMap| = 1 := fun _ _ => by
      dsimp only [L₂]; rw [det_prod_clm]; norm_num
    have hinj : InjOn σ₂ (Daset a) := fun x _ y _ h => by
      simp only [σ₂, Prod.mk.injEq] at h; ext <;> linarith
    simpa using volume_image_eq_of_det_eq (measurableSet_Daset a) hderiv hdet hinj
  let N1 : Set (ℝ × ℝ) := {p | 2 * p.1 + 1 * p.2 = π}
  let N2 : Set (ℝ × ℝ) := {p | 1 * p.1 + 2 * p.2 = π}
  let N3 : Set (ℝ × ℝ) := {p | 1 * p.1 + (-1 : ℝ) * p.2 = 0}
  have hcov : Raset a ⊆ Daset a ∪ σ₁ '' Daset a ∪ σ₂ '' Daset a ∪ N1 ∪ N2 ∪ N3 := by
    intro p hp
    rcases hp with ⟨⟨hp1, hp2, hp12⟩, hsinC, hsinB, hsinA⟩
    by_cases hN1 : 2 * p.1 + 1 * p.2 = π
    · left; left; right; exact hN1
    by_cases hN2 : 1 * p.1 + 2 * p.2 = π
    · left; right; exact hN2
    by_cases hN3 : 1 * p.1 + (-1 : ℝ) * p.2 = 0
    · right; exact hN3
    left; left; left
    by_cases hC1 : 2 * p.1 + p.2 < π
    · by_cases hC2 : p.1 + 2 * p.2 < π
      · left; left; exact ⟨⟨hp1, hp2, hC1, hC2⟩, hsinC⟩
      · have hgt2 : π < p.1 + 2 * p.2 := lt_of_le_of_ne (not_lt.mp hC2) (Ne.symm (fun h => hN2 (by linarith)))
        left; right
        refine ⟨σ₂ p, ⟨⟨by linarith, hp1, by linarith, by linarith⟩, ?_⟩, ?_⟩
        · have hs1 : Real.sin ((π - p.1 - p.2) + p.1) = Real.sin p.2 := by
            rw [show π - p.1 - p.2 + p.1 = π - p.2 by ring, Real.sin_pi_sub]
          have hs2 : Real.sin (π - p.1 - p.2) = Real.sin (p.1 + p.2) := by
            rw [show π - p.1 - p.2 = π - (p.1 + p.2) by ring, Real.sin_pi_sub]
          simp only [σ₂, hs1, hs2]
          linarith
        · ext <;> simp [σ₁, σ₂] <;> ring
    · have hgt1 : π < 2 * p.1 + p.2 := lt_of_le_of_ne (not_lt.mp hC1) (Ne.symm (fun h => hN1 (by linarith)))
      by_cases hAB : p.1 < p.2
      · left; right
        refine ⟨σ₂ p, ⟨⟨by linarith, hp1, by linarith, by linarith⟩, ?_⟩, ?_⟩
        · have hs1 : Real.sin ((π - p.1 - p.2) + p.1) = Real.sin p.2 := by
            rw [show π - p.1 - p.2 + p.1 = π - p.2 by ring, Real.sin_pi_sub]
          have hs2 : Real.sin (π - p.1 - p.2) = Real.sin (p.1 + p.2) := by
            rw [show π - p.1 - p.2 = π - (p.1 + p.2) by ring, Real.sin_pi_sub]
          simp only [σ₂, hs1, hs2]
          linarith
        · ext <;> simp [σ₁, σ₂] <;> ring
      · have hgt3 : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hAB) (Ne.symm (fun h => hN3 (by linarith)))
        right
        refine ⟨σ₁ p, ⟨⟨hp2, by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
        · have hs1 : Real.sin (p.2 + (π - p.1 - p.2)) = Real.sin p.1 := by
            rw [show p.2 + (π - p.1 - p.2) = π - p.1 by ring, Real.sin_pi_sub]
          have hs2 : Real.sin (π - p.1 - p.2) = Real.sin (p.1 + p.2) := by
            rw [show π - p.1 - p.2 = π - (p.1 + p.2) by ring, Real.sin_pi_sub]
          simp only [σ₁, hs1, hs2]
          linarith
        · ext <;> simp [σ₁, σ₂] <;> ring
  have h1 := measure_mono (μ := (volume : Measure (ℝ × ℝ))) hcov
  have hN1z : volume N1 = 0 := volume_line_zero (by norm_num)
  have hN2z : volume N2 = 0 := volume_line_zero (by norm_num)
  have hN3z : volume N3 = 0 := volume_line_zero (by norm_num)
  calc
    volume (Raset a)
      ≤ volume (Daset a ∪ σ₁ '' Daset a ∪ σ₂ '' Daset a ∪ N1 ∪ N2 ∪ N3) := h1
    _ ≤ volume (Daset a ∪ σ₁ '' Daset a ∪ σ₂ '' Daset a ∪ N1 ∪ N2) + volume N3 := measure_union_le _ _
    _ ≤ volume (Daset a ∪ σ₁ '' Daset a ∪ σ₂ '' Daset a ∪ N1) + volume N2 + volume N3 := by
        gcongr; exact measure_union_le _ _
    _ ≤ volume (Daset a ∪ σ₁ '' Daset a ∪ σ₂ '' Daset a) + volume N1 + volume N2 + volume N3 := by
        gcongr; exact measure_union_le _ _
    _ ≤ volume (Daset a ∪ σ₁ '' Daset a) + volume (σ₂ '' Daset a) + volume N1 + volume N2 + volume N3 := by
        gcongr; exact measure_union_le _ _
    _ ≤ volume (Daset a) + volume (σ₁ '' Daset a) + volume (σ₂ '' Daset a) + volume N1 + volume N2 + volume N3 := by
        gcongr; exact measure_union_le _ _
    _ = 3 * volume (Daset a) := by
        rw [hσ₁_vol, hσ₂_vol, hN1z, hN2z, hN3z]
        ring

/-! ### Part 4: The Jacobian-1 diffeomorphism `Φ : D₁ → S₁` -/

private noncomputable def Φ (p : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.log (Real.sin p.1 / Real.sin (p.1 + p.2)),
   -Real.log (Real.sin p.2 / Real.sin (p.1 + p.2)))

private def S1set : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 < Real.exp (-p.1) + Real.exp (-p.2)}

private def S1closed : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ Real.exp (-p.1) + Real.exp (-p.2)}

private def Saclosed (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 ≤ Real.exp (-(a * p.1)) + Real.exp (-(a * p.2))}

private lemma sin_lt_sin_add_of_mem_D1 {p : ℝ × ℝ} (hp : p ∈ D1set) :
    Real.sin p.1 < Real.sin (p.1 + p.2) ∧ Real.sin p.2 < Real.sin (p.1 + p.2) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  have h12 : p.1 + p.2 < π := by linarith
  constructor
  · have hsub : Real.sin (π - (p.1 + p.2)) - Real.sin p.1 =
        2 * Real.sin ((π - 2 * p.1 - p.2) / 2) * Real.sin (p.2 / 2) := by
      rw [Real.sin_sub_sin]
      have harg1 : (π - (p.1 + p.2) - p.1) / 2 = (π - 2 * p.1 - p.2) / 2 := by ring
      have harg2 : (π - (p.1 + p.2) + p.1) / 2 = π / 2 - p.2 / 2 := by ring
      rw [harg1, harg2, Real.cos_pi_div_two_sub]
    rw [Real.sin_pi_sub] at hsub
    have hs1 : 0 < Real.sin ((π - 2 * p.1 - p.2) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (p.2 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith
  · have hsub : Real.sin (π - (p.1 + p.2)) - Real.sin p.2 =
        2 * Real.sin ((π - p.1 - 2 * p.2) / 2) * Real.sin (p.1 / 2) := by
      rw [Real.sin_sub_sin]
      have harg1 : (π - (p.1 + p.2) - p.2) / 2 = (π - p.1 - 2 * p.2) / 2 := by ring
      have harg2 : (π - (p.1 + p.2) + p.2) / 2 = π / 2 - p.1 / 2 := by ring
      rw [harg1, harg2, Real.cos_pi_div_two_sub]
    rw [Real.sin_pi_sub] at hsub
    have hs1 : 0 < Real.sin ((π - p.1 - 2 * p.2) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (p.1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith

private lemma Φ_image_D1set : Φ '' D1set = S1set := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hsin1 : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.1, hp.2.1, hp.2.2.1])
    have hsin2 : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1, hp.2.1, hp.2.2.2])
    have hsin12 : 0 < Real.sin (p.1 + p.2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.2.1])
    have ⟨hlt1, hlt2⟩ := sin_lt_sin_add_of_mem_D1 hp
    have hu_lt1 : Real.sin p.1 / Real.sin (p.1 + p.2) < 1 := (div_lt_one hsin12).mpr hlt1
    have hv_lt1 : Real.sin p.2 / Real.sin (p.1 + p.2) < 1 := (div_lt_one hsin12).mpr hlt2
    have hu_pos : 0 < Real.sin p.1 / Real.sin (p.1 + p.2) := div_pos hsin1 hsin12
    have hv_pos : 0 < Real.sin p.2 / Real.sin (p.1 + p.2) := div_pos hsin2 hsin12
    refine ⟨?_, ?_, ?_⟩
    · simp only [Φ, neg_pos]; exact Real.log_neg hu_pos hu_lt1
    · simp only [Φ, neg_pos]; exact Real.log_neg hv_pos hv_lt1
    · simp only [Φ, neg_neg, Real.exp_log hu_pos, Real.exp_log hv_pos]
      rw [← add_div, one_lt_div hsin12, Real.sin_add]
      have hcos1 : Real.cos p.1 < 1 := by
        have hne : Real.cos p.1 ≠ 1 := by
          intro h
          have := Real.sin_sq_add_cos_sq p.1
          rw [h] at this
          nlinarith
        exact lt_of_le_of_ne (Real.cos_le_one _) hne
      have hcos2 : Real.cos p.2 < 1 := by
        have hne : Real.cos p.2 ≠ 1 := by
          intro h
          have := Real.sin_sq_add_cos_sq p.2
          rw [h] at this
          nlinarith
        exact lt_of_le_of_ne (Real.cos_le_one _) hne
      nlinarith
  · intro hq
    rcases hq with ⟨hq1, hq2, hqsum⟩
    set u : ℝ := Real.exp (-q.1)
    set v : ℝ := Real.exp (-q.2)
    have hu0 : 0 < u := Real.exp_pos _
    have hv0 : 0 < v := Real.exp_pos _
    have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hv1 : v < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have huv : 1 < u + v := hqsum
    set cA : ℝ := (v ^ 2 + 1 - u ^ 2) / (2 * v)
    set cB : ℝ := (u ^ 2 + 1 - v ^ 2) / (2 * u)
    have hcA_pos : 0 < cA := div_pos (by nlinarith) (by positivity)
    have hcB_pos : 0 < cB := div_pos (by nlinarith) (by positivity)
    have hcA_lt1 : cA < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    have hcB_lt1 : cB < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    set A : ℝ := Real.arccos cA
    set B : ℝ := Real.arccos cB
    have hA_pos : 0 < A := Real.arccos_pos.mpr hcA_lt1
    have hB_pos : 0 < B := Real.arccos_pos.mpr hcB_lt1
    have hA_lt : A < π / 2 := Real.arccos_lt_pi_div_two.mpr hcA_pos
    have hB_lt : B < π / 2 := Real.arccos_lt_pi_div_two.mpr hcB_pos
    have hcosA : Real.cos A = cA := Real.cos_arccos (by linarith) hcA_lt1.le
    have hcosB : Real.cos B = cB := Real.cos_arccos (by linarith) hcB_lt1.le
    set Δ : ℝ := 4 * u ^ 2 * v ^ 2 - (u ^ 2 + v ^ 2 - 1) ^ 2
    have hΔ_pos : 0 < Δ := by
      have hfac : Δ = (u + v + 1) * (u + v - 1) * (1 + u - v) * (1 + v - u) := by ring
      rw [hfac]
      have h1 : 0 < u + v + 1 := by linarith
      have h2 : 0 < u + v - 1 := by linarith
      have h3 : 0 < 1 + u - v := by linarith
      have h4 : 0 < 1 + v - u := by linarith
      positivity
    have hsinA : Real.sin A = Real.sqrt Δ / (2 * v) := by
      rw [Real.sin_arccos]
      have hsq : 1 - cA ^ 2 = Δ / (2 * v) ^ 2 := by
        simp only [cA, Δ]
        field_simp [hv0.ne']
        ring
      rw [hsq, Real.sqrt_div hΔ_pos.le, Real.sqrt_sq (by positivity)]
    have hsinB : Real.sin B = Real.sqrt Δ / (2 * u) := by
      rw [Real.sin_arccos]
      have hsq : 1 - cB ^ 2 = Δ / (2 * u) ^ 2 := by
        simp only [cB, Δ]
        field_simp [hu0.ne']
        ring
      rw [hsq, Real.sqrt_div hΔ_pos.le, Real.sqrt_sq (by positivity)]
    have hsinAB : Real.sin (A + B) = Real.sqrt Δ / (2 * u * v) := by
      rw [Real.sin_add, hsinA, hsinB, hcosA, hcosB]
      simp only [cA, cB]
      field_simp [hu0.ne', hv0.ne']
      ring
    have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    have hratA : Real.sin A / Real.sin (A + B) = u := by
      rw [hsinA, hsinAB]
      field_simp [hu0.ne', hv0.ne', hsqrt_pos.ne']
    have hratB : Real.sin B / Real.sin (A + B) = v := by
      rw [hsinB, hsinAB]
      field_simp [hu0.ne', hv0.ne', hsqrt_pos.ne']
    have hAB_D1 : (A, B) ∈ D1set := by
      refine ⟨hA_pos, hB_pos, ?_, ?_⟩
      · have hlt : Real.sin A < Real.sin (π - (A + B)) := by
          rw [Real.sin_pi_sub, hsinA, hsinAB]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hsqrt_pos hv0]
        have hsub : Real.sin (π - (A + B)) - Real.sin A =
            2 * Real.sin ((π - 2 * A - B) / 2) * Real.sin (B / 2) := by
          rw [Real.sin_sub_sin]
          have harg1 : (π - (A + B) - A) / 2 = (π - 2 * A - B) / 2 := by ring
          have harg2 : (π - (A + B) + A) / 2 = π / 2 - B / 2 := by ring
          rw [harg1, harg2, Real.cos_pi_div_two_sub]
        have hsinB2 : 0 < Real.sin (B / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hpos_sin : 0 < Real.sin ((π - 2 * A - B) / 2) := by nlinarith
        by_contra hge
        push Not at hge
        have hle0 : Real.sin ((π - 2 * A - B) / 2) ≤ 0 := by
          have : -Real.sin (-(π - 2 * A - B) / 2) ≤ 0 := by
            have hnn : 0 ≤ Real.sin (-(π - 2 * A - B) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hge]) (by linarith [hA_lt, hB_lt, hA_pos, hB_pos])
            linarith
          rwa [show -(π - 2 * A - B) / 2 = -((π - 2 * A - B) / 2) by ring, Real.sin_neg, neg_neg] at this
        linarith
      · have hlt : Real.sin B < Real.sin (π - (A + B)) := by
          rw [Real.sin_pi_sub, hsinB, hsinAB]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hsqrt_pos hu0]
        have hsub : Real.sin (π - (A + B)) - Real.sin B =
            2 * Real.sin ((π - A - 2 * B) / 2) * Real.sin (A / 2) := by
          rw [Real.sin_sub_sin]
          have harg1 : (π - (A + B) - B) / 2 = (π - A - 2 * B) / 2 := by ring
          have harg2 : (π - (A + B) + B) / 2 = π / 2 - A / 2 := by ring
          rw [harg1, harg2, Real.cos_pi_div_two_sub]
        have hsinA2 : 0 < Real.sin (A / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hpos_sin : 0 < Real.sin ((π - A - 2 * B) / 2) := by nlinarith
        by_contra hge
        push Not at hge
        have hle0 : Real.sin ((π - A - 2 * B) / 2) ≤ 0 := by
          have : -Real.sin (-(π - A - 2 * B) / 2) ≤ 0 := by
            have hnn : 0 ≤ Real.sin (-(π - A - 2 * B) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hge]) (by linarith [hA_lt, hB_lt, hA_pos, hB_pos])
            linarith
          rwa [show -(π - A - 2 * B) / 2 = -((π - A - 2 * B) / 2) by ring, Real.sin_neg, neg_neg] at this
        linarith
    refine ⟨(A, B), hAB_D1, ?_⟩
    ext
    · simp only [Φ, hratA, u, Real.log_exp, neg_neg]
    · simp only [Φ, hratB, v, Real.log_exp, neg_neg]

private lemma injOn_Φ_D1set : InjOn Φ D1set := by
  intro p hp q hq heq
  have hcos_formula : ∀ x ∈ D1set,
      Real.cos x.1 = ((Real.sin x.2 / Real.sin (x.1 + x.2)) ^ 2 + 1 -
        (Real.sin x.1 / Real.sin (x.1 + x.2)) ^ 2) / (2 * (Real.sin x.2 / Real.sin (x.1 + x.2))) ∧
      Real.cos x.2 = ((Real.sin x.1 / Real.sin (x.1 + x.2)) ^ 2 + 1 -
        (Real.sin x.2 / Real.sin (x.1 + x.2)) ^ 2) / (2 * (Real.sin x.1 / Real.sin (x.1 + x.2))) := by
    intro x hx
    have hs1 : 0 < Real.sin x.1 := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.1, hx.2.1, hx.2.2.1])
    have hs2 : 0 < Real.sin x.2 := Real.sin_pos_of_pos_of_lt_pi hx.2.1 (by linarith [hx.1, hx.2.1, hx.2.2.2])
    have hs12 : 0 < Real.sin (x.1 + x.2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1, hx.2.1]) (by linarith [hx.1, hx.2.2.1])
    have htrig1 : Real.sin x.2 ^ 2 + Real.sin (x.1 + x.2) ^ 2 - Real.sin x.1 ^ 2 =
        2 * Real.sin x.2 * Real.sin (x.1 + x.2) * Real.cos x.1 := by
      rw [Real.sin_add]
      have hc1 := Real.sin_sq_add_cos_sq x.1
      have hc2 := Real.sin_sq_add_cos_sq x.2
      nlinarith
    have htrig2 : Real.sin x.1 ^ 2 + Real.sin (x.1 + x.2) ^ 2 - Real.sin x.2 ^ 2 =
        2 * Real.sin x.1 * Real.sin (x.1 + x.2) * Real.cos x.2 := by
      rw [Real.sin_add]
      have hc1 := Real.sin_sq_add_cos_sq x.1
      have hc2 := Real.sin_sq_add_cos_sq x.2
      nlinarith
    constructor
    · field_simp [hs2.ne', hs12.ne']
      linarith
    · field_simp [hs1.ne', hs12.ne']
      linarith
  have hp1 : 0 < Real.sin p.1 / Real.sin (p.1 + p.2) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.1, hp.2.1, hp.2.2.1]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.2.1]))
  have hp2 : 0 < Real.sin p.2 / Real.sin (p.1 + p.2) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1, hp.2.1, hp.2.2.2]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.2.1]))
  have hq1 : 0 < Real.sin q.1 / Real.sin (q.1 + q.2) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.1, hq.2.1, hq.2.2.1]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1, hq.2.1]) (by linarith [hq.1, hq.2.2.1]))
  have hq2 : 0 < Real.sin q.2 / Real.sin (q.1 + q.2) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi hq.2.1 (by linarith [hq.1, hq.2.1, hq.2.2.2]))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.1, hq.2.1]) (by linarith [hq.1, hq.2.2.1]))
  simp only [Φ, Prod.mk.injEq, neg_inj] at heq
  have hu : Real.sin p.1 / Real.sin (p.1 + p.2) = Real.sin q.1 / Real.sin (q.1 + q.2) := by
    have := congrArg Real.exp heq.1
    rwa [Real.exp_log hp1, Real.exp_log hq1] at this
  have hv : Real.sin p.2 / Real.sin (p.1 + p.2) = Real.sin q.2 / Real.sin (q.1 + q.2) := by
    have := congrArg Real.exp heq.2
    rwa [Real.exp_log hp2, Real.exp_log hq2] at this
  have hcp := hcos_formula p hp
  have hcq := hcos_formula q hq
  have hc1 : Real.cos p.1 = Real.cos q.1 := by rw [hcp.1, hcq.1, hu, hv]
  have hc2 : Real.cos p.2 = Real.cos q.2 := by rw [hcp.2, hcq.2, hu, hv]
  ext
  · exact Real.injOn_cos ⟨hp.1.le, by linarith [hp.1, hp.2.1, hp.2.2.1]⟩
      ⟨hq.1.le, by linarith [hq.1, hq.2.1, hq.2.2.1]⟩ hc1
  · exact Real.injOn_cos ⟨hp.2.1.le, by linarith [hp.1, hp.2.1, hp.2.2.2]⟩
      ⟨hq.2.1.le, by linarith [hq.1, hq.2.1, hq.2.2.2]⟩ hc2

private lemma volume_Φ_image {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ D1set) :
    (volume : Measure (ℝ × ℝ)) (Φ '' s) = (volume : Measure (ℝ × ℝ)) s := by
  let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p =>
    let c1 := Real.cos p.1 / Real.sin p.1
    let c2 := Real.cos p.2 / Real.sin p.2
    let c12 := Real.cos (p.1 + p.2) / Real.sin (p.1 + p.2)
    ContinuousLinearMap.prod
      ((c12 - c1) • ContinuousLinearMap.fst ℝ ℝ ℝ + c12 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (c12 • ContinuousLinearMap.fst ℝ ℝ ℝ + (c12 - c2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : ∀ x ∈ s, HasFDerivAt Φ (f' x) x := by
    intro x hx
    have hxD := hsub hx
    have hs1 : 0 < Real.sin x.1 := Real.sin_pos_of_pos_of_lt_pi hxD.1 (by linarith [hxD.1, hxD.2.1, hxD.2.2.1])
    have hs2 : 0 < Real.sin x.2 := Real.sin_pos_of_pos_of_lt_pi hxD.2.1 (by linarith [hxD.1, hxD.2.1, hxD.2.2.2])
    have hs12 : 0 < Real.sin (x.1 + x.2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hxD.1, hxD.2.1]) (by linarith [hxD.1, hxD.2.2.1])
    have hlog1 : HasFDerivAt (fun p : ℝ × ℝ => Real.log (Real.sin p.1))
        ((Real.cos x.1 / Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      have hsin := (Real.hasDerivAt_sin x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
      have hlg := (Real.hasDerivAt_log hs1.ne').comp_hasFDerivAt x hsin
      have hd : (Real.sin x.1)⁻¹ • (Real.cos x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (Real.cos x.1 / Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [div_eq_mul_inv]; ring
      exact hd ▸ hlg
    have hlog2 : HasFDerivAt (fun p : ℝ × ℝ => Real.log (Real.sin p.2))
        ((Real.cos x.2 / Real.sin x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
      have hsin := (Real.hasDerivAt_sin x.2).comp_hasFDerivAt x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
      have hlg := (Real.hasDerivAt_log hs2.ne').comp_hasFDerivAt x hsin
      have hd : (Real.sin x.2)⁻¹ • (Real.cos x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (Real.cos x.2 / Real.sin x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [div_eq_mul_inv]; ring
      exact hd ▸ hlg
    have hlog12 : HasFDerivAt (fun p : ℝ × ℝ => Real.log (Real.sin (p.1 + p.2)))
        ((Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
      have hadd := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).add (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
      have hsin := (Real.hasDerivAt_sin (x.1 + x.2)).comp_hasFDerivAt x hadd
      have hlg := (Real.hasDerivAt_log hs12.ne').comp_hasFDerivAt x hsin
      have hd : (Real.sin (x.1 + x.2))⁻¹ • (Real.cos (x.1 + x.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) =
          (Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; simp [div_eq_mul_inv]; ring
      exact hd ▸ hlg
    have hΦ_eq : ∀ᶠ p in 𝓝 x, Φ p =
        (Real.log (Real.sin (p.1 + p.2)) - Real.log (Real.sin p.1),
         Real.log (Real.sin (p.1 + p.2)) - Real.log (Real.sin p.2)) := by
      have ho1 : ∀ᶠ p : ℝ × ℝ in 𝓝 x, 0 < Real.sin p.1 :=
        (isOpen_lt continuous_const (Real.continuous_sin.comp continuous_fst)).mem_nhds hs1
      have ho2 : ∀ᶠ p : ℝ × ℝ in 𝓝 x, 0 < Real.sin p.2 :=
        (isOpen_lt continuous_const (Real.continuous_sin.comp continuous_snd)).mem_nhds hs2
      have ho12 : ∀ᶠ p : ℝ × ℝ in 𝓝 x, 0 < Real.sin (p.1 + p.2) :=
        (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_fst.add continuous_snd))).mem_nhds hs12
      filter_upwards [ho1, ho2, ho12] with p hp1 hp2 hp12
      ext
      · simp only [Φ, Real.log_div hp1.ne' hp12.ne']; ring
      · simp only [Φ, Real.log_div hp2.ne' hp12.ne']; ring
    have hd_loc : HasFDerivAt (fun p : ℝ × ℝ =>
        (Real.log (Real.sin (p.1 + p.2)) - Real.log (Real.sin p.1),
         Real.log (Real.sin (p.1 + p.2)) - Real.log (Real.sin p.2))) (f' x) x := by
      have hd1 := hlog12.sub hlog1
      have hd2 := hlog12.sub hlog2
      have hd : (((Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
            (Real.cos x.1 / Real.sin x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) -
            (Real.cos x.2 / Real.sin x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) = f' x := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; ext <;> simp [f'] <;> ring
      exact hd ▸ (hd1.prodMk hd2)
    exact hd_loc.congr_of_eventuallyEq hΦ_eq
  have hdet : ∀ x ∈ s, |LinearMap.det (f' x).toLinearMap| = 1 := by
    intro x hx
    have hxD := hsub hx
    have hs1 : 0 < Real.sin x.1 := Real.sin_pos_of_pos_of_lt_pi hxD.1 (by linarith [hxD.1, hxD.2.1, hxD.2.2.1])
    have hs2 : 0 < Real.sin x.2 := Real.sin_pos_of_pos_of_lt_pi hxD.2.1 (by linarith [hxD.1, hxD.2.1, hxD.2.2.2])
    have hs12 : 0 < Real.sin (x.1 + x.2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hxD.1, hxD.2.1]) (by linarith [hxD.1, hxD.2.2.1])
    dsimp only [f']
    rw [det_prod_clm]
    have hval : (Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2) - Real.cos x.1 / Real.sin x.1) *
        (Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2) - Real.cos x.2 / Real.sin x.2) -
        (Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) *
        (Real.cos (x.1 + x.2) / Real.sin (x.1 + x.2)) = 1 := by
      field_simp [hs1.ne', hs2.ne', hs12.ne']
      rw [Real.sin_add, Real.cos_add]
      ring
    rw [hval, abs_one]
  simpa using volume_image_eq_of_det_eq hs hderiv hdet (injOn_Φ_D1set.mono hsub)

private lemma volume_Daset_le {a : ℝ} (ha : 1 ≤ a) :
    (volume : Measure (ℝ × ℝ)) (Daset a) ≤ ENNReal.ofReal (π ^ 2 / (6 * a ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have hΦ_sub : Φ '' Daset a ⊆ Saclosed a := by
    rintro _ ⟨p, ⟨hpD, hpI⟩, rfl⟩
    have hmemS1 : Φ p ∈ S1set := Φ_image_D1set ▸ ⟨p, hpD, rfl⟩
    refine ⟨hmemS1.1, hmemS1.2.1, ?_⟩
    have hs1 : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hpD.1 (by linarith [hpD.1, hpD.2.1, hpD.2.2.1])
    have hs2 : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hpD.2.1 (by linarith [hpD.1, hpD.2.1, hpD.2.2.2])
    have hs12 : 0 < Real.sin (p.1 + p.2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hpD.1, hpD.2.1]) (by linarith [hpD.1, hpD.2.2.1])
    have he1 : Real.exp (-(a * (Φ p).1)) = (Real.sin p.1 / Real.sin (p.1 + p.2)) ^ a := by
      simp only [Φ, mul_neg, neg_neg]
      rw [Real.rpow_def_of_pos (div_pos hs1 hs12), mul_comm]
    have he2 : Real.exp (-(a * (Φ p).2)) = (Real.sin p.2 / Real.sin (p.1 + p.2)) ^ a := by
      simp only [Φ, mul_neg, neg_neg]
      rw [Real.rpow_def_of_pos (div_pos hs2 hs12), mul_comm]
    rw [he1, he2, Real.div_rpow hs1.le hs12.le, Real.div_rpow hs2.le hs12.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hs12 a)]
    exact hpI
  have hsmul : a • Saclosed a = S1closed := by
    ext q
    simp only [mem_smul_set, Saclosed, S1closed, mem_setOf_eq]
    constructor
    · rintro ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
      exact ⟨mul_pos ha0 hp1, mul_pos ha0 hp2, hp3⟩
    · intro ⟨hq1, hq2, hq3⟩
      refine ⟨(a⁻¹ * q.1, a⁻¹ * q.2), ⟨mul_pos (inv_pos.mpr ha0) hq1,
        mul_pos (inv_pos.mpr ha0) hq2, ?_⟩, ?_⟩
      · simp only [mul_inv_cancel_left₀ ha0.ne']; exact hq3
      · ext <;> simp [mul_inv_cancel_left₀ ha0.ne']
  have hvol_smul : ENNReal.ofReal (a ^ 2) * volume (Saclosed a) = volume S1closed := by
    rw [← hsmul, Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (ℝ × ℝ))) ha0.le]
    have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hrank]
  have hvol_S1cl : volume S1closed ≤ volume S1set := by
    have hsub : S1closed ⊆ S1set ∪ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Real.exp (-p.1) + Real.exp (-p.2) = 1} := by
      intro p ⟨hp1, hp2, hp3⟩
      rcases lt_or_eq_of_le hp3 with hlt | heq
      · exact Or.inl ⟨hp1, hp2, hlt⟩
      · exact Or.inr ⟨hp1, hp2, heq.symm⟩
    calc
      volume S1closed ≤ volume S1set + volume {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Real.exp (-p.1) + Real.exp (-p.2) = 1} :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = volume S1set := by rw [volume_exp_curve_zero, add_zero]
  have hvol_D : volume (Daset a) ≤ volume (Saclosed a) := by
    rw [← volume_Φ_image (measurableSet_Daset a) (fun p hp => hp.1)]
    exact measure_mono hΦ_sub
  have hvol_S1 : volume S1set = volume D1set := by
    rw [← Φ_image_D1set, volume_Φ_image measurableSet_D1set Subset.rfl]
  have hmul_le : ENNReal.ofReal (a ^ 2) * volume (Daset a) ≤
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (π ^ 2 / (6 * a ^ 2)) := by
    calc
      ENNReal.ofReal (a ^ 2) * volume (Daset a)
        ≤ ENNReal.ofReal (a ^ 2) * volume (Saclosed a) := by gcongr
      _ = volume S1closed := hvol_smul
      _ ≤ volume S1set := hvol_S1cl
      _ = volume D1set := hvol_S1
      _ ≤ ENNReal.ofReal (π ^ 2 / 6) := volume_D1set_le
      _ = ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (π ^ 2 / (6 * a ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [ha0.ne']
  have ha2_ne0 : ENNReal.ofReal (a ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith [sq_pos_of_pos ha0]
  exact ennreal_le_of_mul_le_mul_left ha2_ne0 ENNReal.ofReal_ne_top hmul_le

/-! ### Part 5: Connecting `[0, 2π)^3` to `Raset a` -/

private lemma chord_shift_zero {t x d : ℝ} (hd : d = t ∨ d = t - 2 * π) :
    chord t (x + d) = chord 0 x := by
  rcases hd with hd | hd
  · rw [hd]; simpa using chord_add_right 0 x t
  · rw [hd, ← chord_add_two_pi_right t (x + (t - 2 * π)),
      show x + (t - 2 * π) + 2 * π = x + t by ring]
    simpa using chord_add_right 0 x t

private lemma chord_shift_pair {t x y d1 d2 : ℝ}
    (hd1 : d1 = t ∨ d1 = t - 2 * π) (hd2 : d2 = t ∨ d2 = t - 2 * π) :
    chord (x + d1) (y + d2) = chord x y := by
  rcases hd1 with hd1 | hd1 <;> rcases hd2 with hd2 | hd2
  · rw [hd1, hd2]; exact chord_add_right x y t
  · rw [hd1, hd2, ← chord_add_two_pi_right (x + t) (y + (t - 2 * π)),
      show y + (t - 2 * π) + 2 * π = y + t by ring]
    exact chord_add_right x y t
  · rw [hd1, hd2, ← chord_add_two_pi_left (x + (t - 2 * π)) (y + t),
      show x + (t - 2 * π) + 2 * π = x + t by ring]
    exact chord_add_right x y t
  · rw [hd1, hd2]; exact chord_add_right x y (t - 2 * π)

private lemma event_shift {c : ℂ} {t x y d1 d2 : ℝ}
    (hd1 : d1 = t ∨ d1 = t - 2 * π) (hd2 : d2 = t ∨ d2 = t - 2 * π) :
    Event c ![t, x + d1, y + d2] ↔ Event c ![0, x, y] := by
  unfold Event
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [chord_shift_zero hd1, chord_shift_zero hd2, chord_shift_pair hd1 hd2]

private lemma volume_shift_slice {t a : ℝ} (ht : t ∈ Ico 0 (2 * π)) :
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![t, p.1, p.2]} =
    (volume : Measure (ℝ × ℝ))
      {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![0, p.1, p.2]} := by
  let S_t : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![t, p.1, p.2]}
  let S_0 : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![0, p.1, p.2]}
  let I1 : Set ℝ := Ico 0 (2 * π - t)
  let I2 : Set ℝ := Ico (2 * π - t) (2 * π)
  let J1 : Set ℝ := Ico t (2 * π)
  let J2 : Set ℝ := Ico 0 t
  have hI_part : Ico 0 (2 * π) = I1 ∪ I2 := (Ico_union_Ico_eq_Ico (by linarith [ht.2]) (by linarith [ht.1])).symm
  have hJ_part : Ico 0 (2 * π) = J1 ∪ J2 := by
    rw [union_comm]; exact (Ico_union_Ico_eq_Ico ht.1 ht.2.le).symm
  have hI_disj : Disjoint I1 I2 :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hJ_disj : Disjoint J1 J2 :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.1, h2.2]
  have hI1_sub : I1 ⊆ Ico 0 (2 * π) := fun x hx => ⟨hx.1, by linarith [hx.2, ht.1]⟩
  have hI2_sub : I2 ⊆ Ico 0 (2 * π) := fun x hx => ⟨by linarith [hx.1, ht.2], hx.2⟩
  have hJ1_sub : J1 ⊆ Ico 0 (2 * π) := fun x hx => ⟨by linarith [hx.1, ht.1], hx.2⟩
  have hJ2_sub : J2 ⊆ Ico 0 (2 * π) := fun x hx => ⟨hx.1, by linarith [hx.2, ht.2]⟩
  have hIJ1 : ∀ x, x ∈ I1 ↔ x + t ∈ J1 := fun x => by
    simp only [I1, J1, mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have hIJ2 : ∀ x, x ∈ I2 ↔ x + (t - 2 * π) ∈ J2 := fun x => by
    simp only [I2, J2, mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have hpiece : ∀ (A B C D : Set ℝ) (d1 d2 : ℝ),
      A ⊆ Ico 0 (2 * π) → B ⊆ Ico 0 (2 * π) → C ⊆ Ico 0 (2 * π) → D ⊆ Ico 0 (2 * π) →
      (∀ x, x ∈ A ↔ x + d1 ∈ C) → (∀ y, y ∈ B ↔ y + d2 ∈ D) →
      (d1 = t ∨ d1 = t - 2 * π) → (d2 = t ∨ d2 = t - 2 * π) →
      volume (S_t ∩ (C ×ˢ D)) = volume (S_0 ∩ (A ×ˢ B)) := by
    intro A B C D d1 d2 hAs hBs hCs hDs hAC hBD hd1 hd2
    have hpre : (fun p : ℝ × ℝ => p + (d1, d2)) ⁻¹' (S_t ∩ (C ×ˢ D)) = S_0 ∩ (A ×ˢ B) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_inter_iff, mem_prod, Prod.mk_add_mk, S_t, S_0, mem_setOf_eq]
      rw [event_shift hd1 hd2, ← hAC x, ← hBD y]
      constructor
      · rintro ⟨⟨_, _, hev⟩, hxA, hyB⟩
        exact ⟨⟨hAs hxA, hBs hyB, hev⟩, hxA, hyB⟩
      · rintro ⟨⟨_, _, hev⟩, hxA, hyB⟩
        exact ⟨⟨hCs ((hAC x).mp hxA), hDs ((hBD y).mp hyB), hev⟩, hxA, hyB⟩
    rw [← hpre, measure_preimage_add_right]
  have hsplit : ∀ (S : Set (ℝ × ℝ)) (U V : Set ℝ),
      S ⊆ (U ∪ V) ×ˢ (U ∪ V) → Disjoint U V → MeasurableSet U → MeasurableSet V →
      volume S = volume (S ∩ (U ×ˢ U)) + volume (S ∩ (U ×ˢ V)) +
        volume (S ∩ (V ×ˢ U)) + volume (S ∩ (V ×ˢ V)) := by
    intro S U V hS hUV hUm hVm
    have h1 : S = (S ∩ (U ×ˢ U) ∪ S ∩ (U ×ˢ V)) ∪ (S ∩ (V ×ˢ U) ∪ S ∩ (V ×ˢ V)) := by
      ext ⟨x, y⟩
      constructor
      · intro hx
        have hmem := hS hx
        rcases hmem.1 with hxU | hxV <;> rcases hmem.2 with hyU | hyV
        · exact Or.inl (Or.inl ⟨hx, hxU, hyU⟩)
        · exact Or.inl (Or.inr ⟨hx, hxU, hyV⟩)
        · exact Or.inr (Or.inl ⟨hx, hxV, hyU⟩)
        · exact Or.inr (Or.inr ⟨hx, hxV, hyV⟩)
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    have hdisj_row : Disjoint (S ∩ (U ×ˢ U) ∪ S ∩ (U ×ˢ V)) (S ∩ (V ×ˢ U) ∪ S ∩ (V ×ˢ V)) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ (⟨_, hxU, _⟩ | ⟨_, hxU, _⟩) (⟨_, hxV, _⟩ | ⟨_, hxV, _⟩) <;>
        exact Set.disjoint_left.mp hUV hxU hxV
    have hdisj_1 : Disjoint (S ∩ (U ×ˢ U)) (S ∩ (U ×ˢ V)) := by
      rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, _, hyU⟩ ⟨_, _, hyV⟩
      exact Set.disjoint_left.mp hUV hyU hyV
    have hdisj_2 : Disjoint (S ∩ (V ×ˢ U)) (S ∩ (V ×ˢ V)) := by
      rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, _, hyU⟩ ⟨_, _, hyV⟩
      exact Set.disjoint_left.mp hUV hyU hyV
    have hS_meas_union : ∀ (A B : Set (ℝ × ℝ)), Disjoint A B →
        (∃ M : Set (ℝ × ℝ), MeasurableSet M ∧ A ⊆ M ∧ Disjoint M B) →
        volume (A ∪ B) = volume A + volume B := by
      intro A B _ ⟨M, hMm, hAM, hMB⟩
      have h1 : (A ∪ B) ∩ M = A := by
        ext p; simp only [mem_inter_iff, mem_union]
        constructor
        · rintro ⟨hA | hB, hM⟩
          · exact hA
          · exact (Set.disjoint_left.mp hMB hM hB).elim
        · intro hA; exact ⟨Or.inl hA, hAM hA⟩
      have h2 : (A ∪ B) \ M = B := by
        ext p; simp only [mem_diff, mem_union]
        constructor
        · rintro ⟨hA | hB, hnM⟩
          · exact (hnM (hAM hA)).elim
          · exact hB
        · intro hB; exact ⟨Or.inr hB, fun hM => Set.disjoint_left.mp hMB hM hB⟩
      rw [← measure_inter_add_diff (A ∪ B) hMm, h1, h2]
    conv_lhs => rw [h1]
    rw [hS_meas_union _ _ hdisj_row ⟨U ×ˢ univ, hUm.prod MeasurableSet.univ,
        union_subset (fun _ h => ⟨h.2.1, trivial⟩) (fun _ h => ⟨h.2.1, trivial⟩),
        Set.disjoint_left.mpr fun _ hM hR => by
          rcases hR with ⟨_, hxV, _⟩ | ⟨_, hxV, _⟩ <;> exact Set.disjoint_left.mp hUV hM.1 hxV⟩]
    rw [hS_meas_union _ _ hdisj_1 ⟨univ ×ˢ U, MeasurableSet.univ.prod hUm,
        fun _ h => ⟨trivial, h.2.2⟩,
        Set.disjoint_left.mpr fun _ hM hR => Set.disjoint_left.mp hUV hM.2 hR.2.2⟩]
    rw [hS_meas_union _ _ hdisj_2 ⟨univ ×ˢ U, MeasurableSet.univ.prod hUm,
        fun _ h => ⟨trivial, h.2.2⟩,
        Set.disjoint_left.mpr fun _ hM hR => Set.disjoint_left.mp hUV hM.2 hR.2.2⟩]
    ring
  have hSt_sub : S_t ⊆ (J1 ∪ J2) ×ˢ (J1 ∪ J2) := fun p hp => by
    rw [← hJ_part]; exact ⟨hp.1, hp.2.1⟩
  have hS0_sub : S_0 ⊆ (I1 ∪ I2) ×ˢ (I1 ∪ I2) := fun p hp => by
    rw [← hI_part]; exact ⟨hp.1, hp.2.1⟩
  rw [hsplit S_t J1 J2 hSt_sub hJ_disj measurableSet_Ico measurableSet_Ico,
    hsplit S_0 I1 I2 hS0_sub hI_disj measurableSet_Ico measurableSet_Ico,
    hpiece I1 I1 J1 J1 t t hI1_sub hI1_sub hJ1_sub hJ1_sub hIJ1 hIJ1 (Or.inl rfl) (Or.inl rfl),
    hpiece I1 I2 J1 J2 t (t - 2 * π) hI1_sub hI2_sub hJ1_sub hJ2_sub hIJ1 hIJ2 (Or.inl rfl) (Or.inr rfl),
    hpiece I2 I1 J2 J1 (t - 2 * π) t hI2_sub hI1_sub hJ2_sub hJ1_sub hIJ2 hIJ1 (Or.inr rfl) (Or.inl rfl),
    hpiece I2 I2 J2 J2 (t - 2 * π) (t - 2 * π) hI2_sub hI2_sub hJ2_sub hJ2_sub hIJ2 hIJ2 (Or.inr rfl) (Or.inr rfl)]

private lemma measurableSet_event_real {a : ℝ} (ha : 0 < a) :
    MeasurableSet {θ : Fin 3 → ℝ | Event (a : ℂ) θ} := by
  have heq : {θ : Fin 3 → ℝ | Event (a : ℂ) θ} =
      {θ : Fin 3 → ℝ | chord (θ 1) (θ 2) ^ a ≤ chord (θ 0) (θ 1) ^ a + chord (θ 0) (θ 2) ^ a} ∩
      ({θ : Fin 3 → ℝ | chord (θ 0) (θ 2) ^ a ≤ chord (θ 0) (θ 1) ^ a + chord (θ 1) (θ 2) ^ a} ∩
       {θ : Fin 3 → ℝ | chord (θ 0) (θ 1) ^ a ≤ chord (θ 0) (θ 2) ^ a + chord (θ 1) (θ 2) ^ a}) := by
    ext θ; exact event_real_iff_symm ha θ
  rw [heq]
  have hm : ∀ i j : Fin 3, Measurable (fun θ : Fin 3 → ℝ => chord (θ i) (θ j) ^ a) := fun i j => by
    unfold chord; fun_prop
  exact (measurableSet_le (hm 1 2) ((hm 0 1).add (hm 0 2))).inter
    ((measurableSet_le (hm 0 2) ((hm 0 1).add (hm 1 2))).inter
      (measurableSet_le (hm 0 1) ((hm 0 2).add (hm 1 2))))

private lemma volume_E_real_le {a : ℝ} (ha : 1 ≤ a) :
    (volume : Measure (Fin 3 → ℝ))
      {θ : Fin 3 → ℝ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event (a : ℂ) θ} ≤
    ENNReal.ofReal ((2 * π) ^ 3 / a ^ 2) := by
  have ha0 : 0 < a := by linarith
  let E : Set (Fin 3 → ℝ) := {θ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event (a : ℂ) θ}
  let E2 : Set (ℝ × ℝ) := {p | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![0, p.1, p.2]}
  let W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * π ∧ Event (a : ℂ) ![0, p.1, p.2]}
  have hE_meas : MeasurableSet E := by
    have hbox : MeasurableSet {θ : Fin 3 → ℝ | ∀ i, θ i ∈ Ico 0 (2 * π)} := by
      have : {θ : Fin 3 → ℝ | ∀ i, θ i ∈ Ico 0 (2 * π)} = ⋂ i : Fin 3, (fun θ : Fin 3 → ℝ => θ i) ⁻¹' Ico 0 (2 * π) := by
        ext θ; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)
    exact hbox.inter (measurableSet_event_real ha0)
  -- Step A: volume E = ENNReal.ofReal (2 * π) * volume E2
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
  have he3_mp : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
        ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
      (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
    exact h2.comp h1
  have hE_eq : volume E = ENNReal.ofReal (2 * π) * volume E2 := by
    have hmeas_img : MeasurableSet (e3 '' E) := e3.measurableSet_image.mpr hE_meas
    rw [← e3.preimage_image E, he3_mp.measure_preimage_equiv, Measure.prod_apply hmeas_img]
    have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' (e3 '' E)) =
        Set.indicator (Ico 0 (2 * π)) (fun _ => volume E2) t := by
      intro t
      have hpre_eq : Prod.mk t ⁻¹' (e3 '' E) =
          if t ∈ Ico 0 (2 * π) then
            {p : ℝ × ℝ | p.1 ∈ Ico 0 (2 * π) ∧ p.2 ∈ Ico 0 (2 * π) ∧ Event (a : ℂ) ![t, p.1, p.2]}
          else ∅ := by
        ext ⟨u, v⟩
        have hmem_e3 : (t, (u, v)) ∈ e3 '' E ↔ ![t, u, v] ∈ E := by
          have hsym : e3.symm (t, (u, v)) = ![t, u, v] := by
            ext i
            fin_cases i <;> rfl
          constructor
          · rintro ⟨θ, hθ, hEq⟩
            have hθeq : θ = ![t, u, v] := by
              calc θ = e3.symm (e3 θ) := (e3.symm_apply_apply θ).symm
                _ = e3.symm (t, (u, v)) := by rw [hEq]
                _ = ![t, u, v] := hsym
            rwa [← hθeq]
          · intro hmem
            refine ⟨![t, u, v], hmem, ?_⟩
            rw [← hsym, e3.apply_symm_apply]
        simp only [mem_preimage, hmem_e3, E, mem_setOf_eq]
        by_cases ht : t ∈ Ico 0 (2 * π)
        · rw [if_pos ht]
          simp only [mem_setOf_eq]
          constructor
          · rintro ⟨hall, hev⟩
            exact ⟨by simpa using hall 1, by simpa using hall 2, hev⟩
          · rintro ⟨hu, hv, hev⟩
            refine ⟨fun i => ?_, hev⟩
            fin_cases i
            · simpa using ht
            · simpa using hu
            · simpa using hv
        · rw [if_neg ht]
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨hall, _⟩
          exact ht (by simpa using hall 0)
      rw [hpre_eq]
      by_cases ht : t ∈ Ico 0 (2 * π)
      · rw [if_pos ht, Set.indicator_of_mem ht]
        exact volume_shift_slice ht
      · rw [if_neg ht, Set.indicator_of_notMem ht, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
  -- Step B: volume E2 ≤ 2 * volume W
  have hE2_le : volume E2 ≤ 2 * volume W := by
    let L1 : Set (ℝ × ℝ) := {p | p.1 = 0}
    let L2 : Set (ℝ × ℝ) := {p | 0 * p.1 + 1 * p.2 = 0}
    let L3 : Set (ℝ × ℝ) := {p | 1 * p.1 + (-1 : ℝ) * p.2 = 0}
    have hcov : E2 ⊆ W ∪ Prod.swap '' W ∪ L1 ∪ L2 ∪ L3 := by
      rintro ⟨u, v⟩ ⟨hu, hv, hev⟩
      by_cases hu0 : u = 0
      · left; left; right; exact hu0
      by_cases hv0 : v = 0
      · left; right; simp [L2, hv0]
      by_cases huv : u = v
      · right; simp [L3, huv]
      left; left; left
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · left
        exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), hlt, hv.2, hev⟩
      · right
        refine ⟨(v, u), ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hgt, hu.2, ?_⟩, rfl⟩
        rw [event_real_iff_symm ha0] at hev ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hev ⊢
        rw [chord_comm v u]
        exact ⟨by linarith [hev.1], hev.2.2, hev.2.1⟩
    have hswap : volume (Prod.swap '' W) = volume W := by
      have hpre : Prod.swap '' W = (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' W := by
        ext ⟨u, v⟩; simp [Prod.swap]; rfl
      rw [hpre, Measure.volume_eq_prod]
      have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
        Measure.measurePreserving_swap
      exact hmp.measure_preimage_equiv W
    have hL1 : volume L1 = 0 := volume_vertical_line_zero 0
    have hL2 : volume L2 = 0 := volume_line_zero (by norm_num)
    have hL3 : volume L3 = 0 := volume_line_zero (by norm_num)
    calc
      volume E2 ≤ volume (W ∪ Prod.swap '' W ∪ L1 ∪ L2 ∪ L3) := measure_mono hcov
      _ ≤ volume (W ∪ Prod.swap '' W ∪ L1 ∪ L2) + volume L3 := measure_union_le _ _
      _ ≤ volume (W ∪ Prod.swap '' W ∪ L1) + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ ≤ volume (W ∪ Prod.swap '' W) + volume L1 + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ ≤ volume W + volume (Prod.swap '' W) + volume L1 + volume L2 + volume L3 := by gcongr; exact measure_union_le _ _
      _ = 2 * volume W := by rw [hswap, hL1, hL2, hL3]; ring
  -- Step C: W = ψ '' Raset a with ψ(A, B) = (2A, 2A + 2B), det = 4
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1, 2 * p.1 + 2 * p.2)
  have hW_eq_img : W = ψ '' Raset a := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨hu, huv, hv, hev⟩
      refine ⟨(u / 2, (v - u) / 2), ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩, ?_⟩
      · rw [event_real_iff_symm ha0] at hev
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, chord] at hev
        have hs1 : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hs2 : 0 < Real.sin ((v - u) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hs12 : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hc1 : 2 * |Real.sin ((0 - u) / 2)| = 2 * Real.sin (u / 2) := by
          rw [show (0 - u) / 2 = -(u / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs1]
        have hc2 : 2 * |Real.sin ((0 - v) / 2)| = 2 * Real.sin (v / 2) := by
          rw [show (0 - v) / 2 = -(v / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs12]
        have hc3 : 2 * |Real.sin ((u - v) / 2)| = 2 * Real.sin ((v - u) / 2) := by
          rw [show (u - v) / 2 = -((v - u) / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hs2]
        rw [hc1, hc2, hc3, Real.mul_rpow (by norm_num) hs1.le, Real.mul_rpow (by norm_num) hs12.le,
          Real.mul_rpow (by norm_num) hs2.le] at hev
        have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
        have hsum : u / 2 + (v - u) / 2 = v / 2 := by ring
        rw [hsum]
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hev.1, hev.2.1, hev.2.2]
      · ext <;> simp [ψ] <;> ring
    · rintro ⟨⟨A, B⟩, ⟨⟨hA, hB, hAB⟩, hsinC, hsinB, hsinA⟩, hEq⟩
      simp only [ψ, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [event_real_iff_symm ha0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, chord]
      have hs1 : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
      have hs2 : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
      have hs12 : 0 < Real.sin (A + B) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB
      have hc1 : 2 * |Real.sin ((0 - 2 * A) / 2)| = 2 * Real.sin A := by
        rw [show (0 - 2 * A) / 2 = -A by ring, Real.sin_neg, abs_neg, abs_of_pos hs1]
      have hc2 : 2 * |Real.sin ((0 - (2 * A + 2 * B)) / 2)| = 2 * Real.sin (A + B) := by
        rw [show (0 - (2 * A + 2 * B)) / 2 = -(A + B) by ring, Real.sin_neg, abs_neg, abs_of_pos hs12]
      have hc3 : 2 * |Real.sin ((2 * A - (2 * A + 2 * B)) / 2)| = 2 * Real.sin B := by
        rw [show (2 * A - (2 * A + 2 * B)) / 2 = -B by ring, Real.sin_neg, abs_neg, abs_of_pos hs2]
      rw [hc1, hc2, hc3, Real.mul_rpow (by norm_num) hs1.le, Real.mul_rpow (by norm_num) hs12.le,
        Real.mul_rpow (by norm_num) hs2.le]
      have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hW_vol : volume W = ENNReal.ofReal 4 * volume (Raset a) := by
    rw [hW_eq_img]
    let Lψ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hderiv : ∀ x ∈ Raset a, HasFDerivAt ψ Lψ x := by
      intro x _
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => 2 * p.1)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => 2 * p.1 + 2 * p.2)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2).add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul 2)
      exact h1.prodMk h2
    have hdet : ∀ x ∈ Raset a, |LinearMap.det Lψ.toLinearMap| = 4 := fun _ _ => by
      dsimp only [Lψ]; rw [det_prod_clm]; norm_num
    have hinj : InjOn ψ (Raset a) := fun x _ y _ h => by
      simp only [ψ, Prod.mk.injEq] at h; ext <;> linarith
    exact volume_image_eq_of_det_eq (measurableSet_Raset a) hderiv hdet hinj
  -- Combine all bounds
  calc
    volume E = ENNReal.ofReal (2 * π) * volume E2 := hE_eq
    _ ≤ ENNReal.ofReal (2 * π) * (2 * volume W) := by gcongr
    _ = ENNReal.ofReal (2 * π) * (2 * (ENNReal.ofReal 4 * volume (Raset a))) := by rw [hW_vol]
    _ ≤ ENNReal.ofReal (2 * π) * (2 * (ENNReal.ofReal 4 * (3 * volume (Daset a)))) := by
        gcongr; exact volume_Raset_le a
    _ ≤ ENNReal.ofReal (2 * π) * (2 * (ENNReal.ofReal 4 * (3 * ENNReal.ofReal (π ^ 2 / (6 * a ^ 2))))) := by
        gcongr; exact volume_Daset_le ha
    _ = ENNReal.ofReal ((2 * π) ^ 3 / a ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
        repeat rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [ha0.ne']
        ring

end OMA_mo_470136

theorem OMA.solution : type_of% @OMA.S_mo_470136.main := by
  intro a b ha hb
  have ha0 : 0 < a := by linarith
  have hpi : 0 < π := Real.pi_pos
  let Ec : Set (Fin 3 → ℝ) :=
    {θ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event ((a : ℂ) + (b : ℂ) * Complex.I) θ}
  let Ea : Set (Fin 3 → ℝ) :=
    {θ | (∀ i, θ i ∈ Ico 0 (2 * π)) ∧ Event (a : ℂ) θ}
  obtain ⟨U, hU_open, hU_ne, hU_prop⟩ := OMA_mo_470136.exists_strict_gap_open ha hb
  have hEc_sub : Ec ⊆ Ea := fun θ ⟨h1, h2⟩ => ⟨h1, OMA_mo_470136.event_mono ha0 θ h2⟩
  have hU_sub : U ⊆ Ea := fun θ hθ => ⟨(hU_prop θ hθ).1, (hU_prop θ hθ).2.1⟩
  have hU_disj : Disjoint Ec U := by
    rw [Set.disjoint_left]
    intro θ hθc hθU
    exact (hU_prop θ hθU).2.2 hθc.2
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hEa_le : volume Ea ≤ ENNReal.ofReal ((2 * π) ^ 3 / a ^ 2) :=
    OMA_mo_470136.volume_E_real_le ha
  have hEa_fin : volume Ea ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEa_le
  have hsum_le : volume Ec + volume U ≤ volume Ea := by
    have hdisj : volume (Ec ∪ U) = volume Ec + volume U := by
      have h1 : (Ec ∪ U) ∩ U = U := by
        ext θ; simp only [mem_inter_iff, mem_union, and_iff_right_iff_imp]; exact Or.inr
      have h2 : (Ec ∪ U) \ U = Ec := by
        ext θ; simp only [mem_diff, mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact h
          · exact (hn h).elim
        · intro h; exact ⟨Or.inl h, fun hU => Set.disjoint_left.mp hU_disj h hU⟩
      rw [← measure_inter_add_diff (Ec ∪ U) hU_open.measurableSet, h1, h2, add_comm]
    rw [← hdisj]
    exact measure_mono (union_subset hEc_sub hU_sub)
  have hlt_vol : volume Ec < volume Ea := by
    have hlt_add : volume Ec < volume Ec + volume U :=
      ENNReal.lt_add_right (ne_top_of_le_ne_top hEa_fin (measure_mono hEc_sub)) hU_pos.ne'
    exact lt_of_lt_of_le hlt_add hsum_le
  have hlt_real : (volume Ec).toReal < (volume Ea).toReal :=
    ENNReal.toReal_strict_mono hEa_fin hlt_vol
  have hle_real : (volume Ea).toReal ≤ (2 * π) ^ 3 / a ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEa_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  unfold prob
  change (volume Ec).toReal / (2 * π) ^ 3 < 1 / a ^ 2
  rw [div_lt_iff₀ (by positivity : 0 < (2 * π) ^ 3)]
  calc
    (volume Ec).toReal < (volume Ea).toReal := hlt_real
    _ ≤ (2 * π) ^ 3 / a ^ 2 := hle_real
    _ = 1 / a ^ 2 * (2 * π) ^ 3 := by ring

