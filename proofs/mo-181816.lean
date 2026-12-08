import OMAStatements.S_mo_181816
import Mathlib.Tactic

open MeasureTheory Set
open OMA.S_mo_181816

private theorem radius_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by
  positivity

private theorem radius_le_one (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem union_arcs : (⋃ n, arc n) = punctured := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    change 1 / ((n : ℝ) + 3) < x ∧ x < 1 - 1 / ((n : ℝ) + 3) at hn
    change 0 < x ∧ x < 1
    have hpos := radius_pos n
    constructor <;> linarith [hn.1, hn.2]
  · intro hx
    change 0 < x ∧ x < 1 at hx
    have hmin : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hmin
    have hsmall : (1 : ℝ) / ((n : ℝ) + 3) < min x (1 - x) := by
      refine lt_of_le_of_lt ?_ hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mem_iUnion.mpr ⟨n, (lt_min_iff.mp hsmall).1, by linarith [(lt_min_iff.mp hsmall).2]⟩

private theorem off_punctured_null : volume (Icc (0 : ℝ) 1 \ punctured) = 0 := by
  apply measure_mono_null (t := ({0} : Set ℝ) ∪ {1})
  · rintro x ⟨hx, hnot⟩
    change ¬ (0 < x ∧ x < 1) at hnot
    rcases not_and_or.mp hnot with hleft | hright
    · exact Or.inl (le_antisymm (le_of_not_gt hleft) hx.1)
    · exact Or.inr (le_antisymm hx.2 (le_of_not_gt hright))
  · exact measure_union_null (measure_singleton _) (measure_singleton _)

private theorem trace_zero (u : CircleH1) (n : ℕ) (h : u.SupportedAE (arc n)) :
    u.value 0 = 0 := by
  let a : ℝ := 1 / ((n : ℝ) + 3)
  have ha : 0 < a := radius_pos n
  have ha1 : a ≤ 1 := radius_le_one n
  have hs : Icc 0 a ⊆ Icc (0 : ℝ) 1 \ arc n := by
    intro x hx
    exact ⟨⟨hx.1, hx.2.trans ha1⟩, fun ht => (not_lt_of_ge hx.2) ht.1⟩
  have hz : u.value =ᵐ[volume.restrict (Icc 0 a)] fun _ => 0 :=
    ae_mono (Measure.restrict_mono hs le_rfl) h
  have heq := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt ha) hz
    (u.continuousValue.mono (Icc_subset_Icc_right ha1)) continuousOn_const
  exact heq ⟨le_rfl, ha.le⟩

private theorem energy_lower (u : CircleH1) (hz : u.value 0 = 0) : 1 / 2 ≤ u.sqDistOne := by
  let e : ℝ := ∫ t in (0 : ℝ)..1, u.slope t ^ 2
  have hbound (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : u.value x ^ 2 ≤ e := by
    have hIx : uIcc (0 : ℝ) x ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2
    have hg := u.integrableSlope.mono_set hIx
    have hg2 := u.integrableSlopeSq.mono_set hIx
    have hc : IntervalIntegrable (fun _ : ℝ => u.value x ^ 2) volume 0 x :=
      intervalIntegrable_const
    have hcompare := intervalIntegral.integral_mono_on hx.1
      (hg.const_mul (2 * u.value x)) (hg2.add hc)
      (fun t _ => by nlinarith [sq_nonneg (u.slope t - u.value x)])
    change (∫ t in (0 : ℝ)..x, (2 * u.value x) * u.slope t) ≤
      ∫ t in (0 : ℝ)..x, u.slope t ^ 2 + u.value x ^ 2 at hcompare
    have hprim := u.primitive x hx
    rw [hz, sub_zero] at hprim
    rw [intervalIntegral.integral_const_mul, ← hprim, intervalIntegral.integral_add hg2 hc,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hcompare
    have hsub : (∫ t in (0 : ℝ)..x, u.slope t ^ 2) ≤ e :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => sq_nonneg (u.slope t)) u.integrableSlopeSq
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (u.value x))]
  have hf : IntervalIntegrable (fun x => (u.value x - 1) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (u.continuousValue.sub continuousOn_const).pow 2
  have hcompare := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := 1 / 2 - e)) hf (fun x hx => by
      nlinarith [hbound x hx, sq_nonneg (u.value x - 1 / 2)])
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hcompare
  unfold CircleH1.sqDistOne
  change 1 / 2 ≤ (∫ x in (0 : ℝ)..1, (u.value x - 1) ^ 2) + e
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_181816.main := by
  refine ⟨?_, fun _ => isOpen_Ioo, union_arcs, off_punctured_null, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hr : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / ((m : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    change 1 / ((m : ℝ) + 3) < x ∧ x < 1 - 1 / ((m : ℝ) + 3) at hx
    exact ⟨hr.trans_lt hx.1, hx.2.trans_le (sub_le_sub_left hr _)⟩
  · intro u
    unfold CircleH1.SupportedAE
    rw [Measure.restrict_eq_zero.mpr off_punctured_null]
    change ∀ᵐ x ∂(0 : Measure ℝ), u.value x = 0
    rw [ae_zero]
    exact Filter.eventually_bot
  · let one : CircleH1 :=
      ⟨fun _ => 1, fun _ => 0, continuousOn_const, rfl, intervalIntegrable_const,
        intervalIntegrable_const, by simp⟩
    exact ⟨one, rfl, by simp [CircleH1.sqDistOne, one]⟩
  · intro u n h
    exact energy_lower u (trace_zero u n h)
