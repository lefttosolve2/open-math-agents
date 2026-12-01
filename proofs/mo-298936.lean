import OMAStatements.S_mo_298936
import Mathlib

open MeasureTheory OMA.S_mo_298936

namespace OMA.Aux_mo_298936

theorem kernel_zero (ε : ℝ) : kernel ε 0 = (0, 1) := by
  simp [kernel]

theorem kernel_deriv (ε t : ℝ) : HasDerivAt (kernel ε)
    (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have h0 : HasDerivAt (fun t : ℝ => -ε * t) (-ε) t := by
    simpa using (hasDerivAt_id t).const_mul (-ε)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-ε * t)) (Real.exp (-ε * t) * (-ε)) t := h0.exp
  have h1 : HasDerivAt (fun t : ℝ => t * Real.exp (-ε * t))
      (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε))) t := (hasDerivAt_id t).mul he
  have h2 := h1.prodMk he
  have h3 : HasDerivAt (kernel ε)
      (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε)), Real.exp (-ε * t) * (-ε)) t := h2
  refine h3.congr_deriv ?_
  show (_, _) = (-ε * (t * Real.exp (-ε * t)) + Real.exp (-ε * t), -ε * Real.exp (-ε * t))
  rw [Prod.mk.injEq]
  constructor <;> ring

theorem bound_comp (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (g : ℝ → ℝ)
    (hg : ∀ u, 0 ≤ u → u ≤ 1 → |g u| ≤ 1) :
    |∫ s in (0:ℝ)..t, f s * g (t - s)| ≤ ∫ s in (0:ℝ)..t, |f s| := by
  have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := t)
    (f := fun s => f s * g (t - s)) (g := fun s => |f s|) ht.1
    (Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      have := hg (t - s) (by linarith [hs.2]) (by linarith [hs.1, ht.2])
      calc |f s| * |g (t - s)| ≤ |f s| * 1 := by gcongr
        _ = |f s| := mul_one _)
    (hf.abs.intervalIntegrable)
  simpa using this

theorem g1 (ε : ℝ) (hε : 0 < ε) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    |u * Real.exp (-ε * u)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  have : Real.exp (-ε * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-ε * u)]

theorem g2 (ε : ℝ) (hε : 0 < ε) (u : ℝ) (h0 : 0 ≤ u) :
    |Real.exp (-ε * u)| ≤ 1 := by
  rw [abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem part_a (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖response ε f t‖ ≤ ∫ s in (0:ℝ)..t, |f s| := by
  have h1 := bound_comp ε hε f hf t ht (fun u => u * Real.exp (-ε * u)) (g1 ε hε)
  have h2 := bound_comp ε hε f hf t ht (fun u => Real.exp (-ε * u))
    (fun u h0 _ => g2 ε hε u h0)
  rw [Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]; exact h1
  · rw [Real.norm_eq_abs]; exact h2

theorem input_int : Integrable input := by
  unfold input
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

theorem input_abs : (∫ s in Set.Ioi (0:ℝ), |input s|) = 1 := by
  have : ∀ s, |input s| = Set.indicator (Set.Ioc (0:ℝ) 1) (fun _ => (1:ℝ)) s := by
    intro s; unfold input; by_cases h : s ∈ Set.Ioc (0:ℝ) 1 <;> simp [h]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioc]
  have : Set.Ioi (0:ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]; tauto
  rw [this]
  simp

theorem first_comp (ε t : ℝ) (ht : 1 ≤ t) :
    (response ε input t).1 = ∫ s in (0:ℝ)..1, (t - s) * Real.exp (-ε * (t - s)) := by
  have h0 : 0 ≤ t := by linarith
  have : ∀ s, input s * (kernel ε (t - s)).1 =
      Set.indicator (Set.Ioc (0:ℝ) 1) (fun s => (t - s) * Real.exp (-ε * (t - s))) s := by
    intro s; unfold input kernel
    by_cases h : s ∈ Set.Ioc (0:ℝ) 1 <;> simp [h]
  show ∫ s in (0:ℝ)..t, input s * (kernel ε (t - s)).1 = _
  simp_rw [this]
  rw [intervalIntegral.integral_of_le h0, setIntegral_indicator measurableSet_Ioc]
  have : Set.Ioc (0:ℝ) t ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · tauto
    · intro h; exact ⟨⟨h.1, by linarith [h.2]⟩, h⟩
  rw [this, intervalIntegral.integral_of_le zero_le_one]

theorem unbounded (K : ℝ) : ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖ := by
  set t : ℝ := 1 + 3 * (|K| + 1) with ht
  have hK : 0 ≤ |K| := abs_nonneg K
  have t1 : 1 < t := by rw [ht]; linarith
  have t0 : 0 < t := by linarith
  refine ⟨1 / t, t, by positivity, t1, ?_⟩
  have hf := first_comp (1 / t) t t1.le
  have hmono : ∫ s in (0:ℝ)..1, (t - 1) * Real.exp (-1) ≤
      ∫ s in (0:ℝ)..1, (t - s) * Real.exp (-(1 / t) * (t - s)) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun s : ℝ => (t - s) * Real.exp (-(1 / t) * (t - s))).intervalIntegrable _ _
    · intro s hs
      have h1 : t - 1 ≤ t - s := by linarith [hs.2]
      have h2 : Real.exp (-1) ≤ Real.exp (-(1 / t) * (t - s)) := by
        apply Real.exp_le_exp.mpr
        have : (1 / t) * (t - s) ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ t0]; linarith [hs.1]
        linarith
      apply mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith [hs.2])
  have hc : ∫ s in (0:ℝ)..1, (t - 1) * Real.exp (-1) = (t - 1) * Real.exp (-1) := by simp
  have he : (1:ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    apply inv_strictAnti₀ (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have hlow : |K| + 1 < (response (1 / t) input t).1 := by
    rw [hf]
    refine lt_of_lt_of_le ?_ hmono
    rw [hc]
    have : t - 1 = 3 * (|K| + 1) := by rw [ht]; ring
    rw [this]
    nlinarith
  calc K ≤ |K| := le_abs_self K
    _ < (response (1 / t) input t).1 := by linarith
    _ ≤ |(response (1 / t) input t).1| := le_abs_self _
    _ = ‖(response (1 / t) input t).1‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖response (1 / t) input t‖ := norm_fst_le _

end OMA.Aux_mo_298936

theorem OMA.solution : type_of% @OMA.S_mo_298936.main :=
  ⟨fun ε hε => ⟨OMA.Aux_mo_298936.kernel_zero ε, OMA.Aux_mo_298936.kernel_deriv ε,
    fun f hf t ht => OMA.Aux_mo_298936.part_a ε hε f hf t ht⟩,
   OMA.Aux_mo_298936.input_int, OMA.Aux_mo_298936.input_abs, OMA.Aux_mo_298936.unbounded⟩
