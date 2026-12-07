import OMAStatements.S_mo_35343
import Mathlib
/-! # Ideal of compact operators giving the sigma-strong-star topology
https://mathoverflow.net/questions/35343

Test the proposed description in the commutative W*-algebra L∞([0,1]).
We use measurable essentially bounded representatives; all convergence tests
are invariant under a.e. equality. Positive normal functionals are the integrals
against positive L¹ densities. We use squared sigma-strong seminorms; the two
star tests coincide in this commutative algebra. We allow even an arbitrary
family of multipliers, testing equality of the zero-convergence filters. -/

namespace X353
open MeasureTheory Filter Set OMA.S_mo_35343
open scoped ENNReal Topology

theorem cover (n : ℕ) : Icc (0 : ℝ) 1 ⊆ ⋃ j ∈ Finset.range (n + 1),
    Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1)) := by
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have hn : (0 : ℝ) < n + 1 := by positivity
  simp only [mem_iUnion, Finset.mem_range, mem_Icc, exists_prop]
  by_cases hf : ⌊t * (n + 1)⌋₊ ≤ n
  · refine ⟨⌊t * (n + 1)⌋₊, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hn]; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hn]; exact (Nat.lt_floor_add_one _).le
  · push Not at hf
    refine ⟨n, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hn]
      have := Nat.floor_le (show 0 ≤ t * (n + 1) by positivity)
      have h2 : (n : ℝ) + 1 ≤ ⌊t * (n + 1)⌋₊ := by exact_mod_cast hf
      nlinarith
    · rw [le_div_iff₀ hn]; nlinarith

theorem small (S : Set ℝ) (hS : MeasurableSet S) (hpos : μ S ≠ 0) (n : ℕ) :
    ∃ B ⊆ S, MeasurableSet B ∧ μ B ≠ 0 ∧ μ B ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have hc : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]; simp
  have hex : ∃ j ∈ Finset.range (n + 1),
      μ (S ∩ Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1))) ≠ 0 := by
    by_contra h
    push Not at h
    apply hpos
    apply measure_mono_null (t := (⋃ j ∈ Finset.range (n + 1),
      S ∩ Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1))) ∪ (Icc (0 : ℝ) 1)ᶜ)
    · intro t ht
      by_cases h01 : t ∈ Icc (0 : ℝ) 1
      · left
        have := cover n h01
        simp only [mem_iUnion, exists_prop] at this ⊢
        obtain ⟨j, hj, htj⟩ := this
        exact ⟨j, hj, ht, htj⟩
      · right; exact h01
    · apply measure_union_null _ hc
      exact (measure_biUnion_null_iff (Finset.range (n + 1)).countable_toSet).mpr h
  obtain ⟨j, -, hj⟩ := hex
  refine ⟨_, inter_subset_left, hS.inter measurableSet_Icc, hj, ?_⟩
  calc μ (S ∩ Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1)))
      ≤ μ (Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1))) := measure_mono inter_subset_right
    _ ≤ volume (Icc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1))) := Measure.restrict_apply_le _ _
    _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [Real.volume_Icc]; congr 1; ring

end X353

open MeasureTheory Filter Set Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35343.main) := by
  rintro ⟨F, hF⟩
  let one : OMA.S_mo_35343.Mult := ⟨fun _ => 1, measurable_const, ⟨1, ae_of_all _ (by simp)⟩⟩
  have hns : ¬ OMA.S_mo_35343.Strong (pure one) := by
    intro h
    have h1 := h (fun _ => 1) (integrable_const 1) (ae_of_all _ (fun _ => zero_le_one))
    have h2 := tendsto_nhds_unique (tendsto_pure_nhds _ one) h1
    simp only [one, norm_one, one_pow, mul_one, integral_const, smul_eq_mul] at h2
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc] at h2
    norm_num at h2
  have hnstr : ¬ OMA.S_mo_35343.Strict F (pure one) := fun h => hns ((hF _).mpr h)
  simp only [OMA.S_mo_35343.Strict, not_forall, eventually_pure] at hnstr
  obtain ⟨a, haF, ε, hε, hbad⟩ := hnstr
  set S : Set ℝ := {t | ε < ‖a.val t‖} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_const a.2.1.norm
  have hSpos : OMA.S_mo_35343.μ S ≠ 0 := by
    intro h0
    apply hbad
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro t ht
    simp only [mem_ofPred_eq, not_le, one, mul_one] at ht
    exact ht
  choose B hBS hBm hBpos hBle using X353.small S hSm hSpos
  let f : ℕ → OMA.S_mo_35343.Mult := fun n =>
    ⟨(B n).indicator (fun _ => (1 : ℂ)), measurable_const.indicator (hBm n),
      ⟨1, ae_of_all _ (fun t => by
        by_cases ht : t ∈ B n <;> simp [Set.indicator, ht])⟩⟩
  have hstrong : OMA.S_mo_35343.Strong (map f atTop) := by
    intro w hw _
    have hB0 : Tendsto (OMA.S_mo_35343.μ ∘ B) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun n => zero_le) (fun n => hBle n)
    have := hw.tendsto_setIntegral_nhds_zero hB0
    rw [tendsto_map'_iff]
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply, f]
    rw [← integral_indicator (hBm n)]
    congr 1
    funext t
    by_cases ht : t ∈ B n <;> simp [Set.indicator, ht]
  have hstrict := (hF _).mp hstrong a haF ε hε
  rw [eventually_map] at hstrict
  obtain ⟨n, hn⟩ := hstrict.exists
  apply hBpos n
  rw [ae_iff] at hn
  refine measure_mono_null ?_ hn
  intro t ht
  have := hBS n ht
  simp only [hSdef, mem_ofPred_eq] at this
  simp only [mem_ofPred_eq, not_le, f, Set.indicator, ht, if_true, mul_one]
  exact this
