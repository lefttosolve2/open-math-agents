import OMAStatements.S_mo_450169
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set OMA.S_mo_450169

theorem OMA.solution : type_of% @OMA.S_mo_450169.main := by
  intro Ω _ P _ X V G w a hw hv hlow hg Y hc _ hd
  let C := ∫ ω, Y ω 0 ∂P
  have hc0 : 0 ≤ C := integral_nonneg fun ω => hv _ _
  have bound (r : ℝ) (hr : 0 < r) :
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t} ≤ C / r := by
    let E := fun N : ℕ => {ω | ∃ t ∈ Icc (0 : ℝ) N, r ≤ Y ω t}
    have mono : Monotone E := by
      rintro n m h ω ⟨t, ht, he⟩
      exact ⟨t, ⟨ht.1, ht.2.trans (Nat.cast_le.mpr h)⟩, he⟩
    have eq : {ω | ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t} = ⋃ n, E n := by
      ext ω
      rw [mem_iUnion]
      constructor
      · rintro ⟨t,ht,he⟩
        obtain ⟨n,hn⟩ := exists_nat_gt t
        exact ⟨n,t,⟨ht,hn.le⟩,he⟩
      · rintro ⟨_,t,ht,he⟩
        exact ⟨t,ht.1,he⟩
    rw [eq]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [mono.measure_iUnion]
    refine iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top P _) (by positivity)).mpr ?_
    let τ := fun ω => hit (Y ω) n r
    have sub : E n ⊆ {ω | r ≤ Y ω (τ ω)} := by
      rintro ω ⟨t,ht,he⟩
      have ne : (Icc 0 (n : ℝ) ∩ {s | r ≤ Y ω s}).Nonempty := ⟨t,ht,he⟩
      have compact : IsCompact (Icc 0 (n : ℝ) ∩ {s | r ≤ Y ω s}) :=
        isCompact_Icc.inter_right (isClosed_le continuous_const (hc ω))
      change r ≤ Y ω (hit (Y ω) n r)
      rw [hit, if_pos ne]
      exact (compact.sInf_mem ne).2
    have neg : (∫ ω, (∫ s in Ioc 0 (τ ω), G s (X s ω)) ∂P) ≤ 0 := by
      apply integral_nonpos
      intro ω
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := τ ω))]
        with s hs
      exact hg s _ hs.1.le
    have h := mul_meas_ge_le_integral_of_nonneg
      (f := fun ω => Y ω (τ ω)) (ae_of_all _ fun ω => hv _ _) (hd n r hr).1 r
    rw [(hd n r hr).2] at h
    apply (le_div_iff₀ hr).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) hr.le).trans
      (h.trans (add_le_of_nonpos_right neg))
  refine ⟨bound, ?_⟩
  let B := {ω | ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t}
  have null : P B = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top P B)).mp
    by_contra hn
    have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    let r := C / P.real B + 1
    have hr : 0 < r := by unfold r; positivity
    have sub : B ⊆ {ω | ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t} := fun _ h => h r hr
    have le := (le_div_iff₀ hr).mp ((measureReal_mono sub).trans (bound r hr))
    unfold r at le
    rw [mul_add, mul_div_cancel₀ _ pos.ne', mul_one] at le
    linarith
  have good : ∀ᵐ ω ∂P, ω ∉ B := by simpa [ae_iff] using null
  filter_upwards [good] with ω hω
  change ¬ ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t at hω
  push Not at hω
  obtain ⟨r, hr, h⟩ := hω
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hw.eventually (eventually_ge_atTop (r/ε^2))]
    with t ht ht'
  rw [Real.dist_eq]
  by_contra! hbad
  have hp := (div_le_iff₀ (by positivity : 0 < ε^2)).mp ht'
  have hs : ε^2 ≤ (X t ω - a)^2 := by nlinarith [sq_abs (X t ω - a)]
  exact (h t ht).not_ge ((hp.trans (mul_le_mul_of_nonneg_left hs
    ((by positivity : 0 ≤ r/ε^2).trans ht'))).trans (hlow t _ ht))
