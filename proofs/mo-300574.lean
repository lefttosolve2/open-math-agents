import OMAStatements.S_mo_300574
import Mathlib
open MeasureTheory Filter Topology ProbabilityTheory
open OMA.S_mo_300574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) := by
  intro h
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i x => x i
  have hi : iIndepFun X cubeMeasure := by
    exact iIndepFun_infinitePi (fun _ => measurable_id)
  have hid : ∀ i, IdentDistrib (X i) (X 0) cubeMeasure cubeMeasure := by
    intro i
    constructor
    · exact (measurable_pi_apply i).aemeasurable
    · exact (measurable_pi_apply 0).aemeasurable
    · simp [X, cubeMeasure, Measure.infinitePi_map_eval]
  have hint : Integrable (X 0) cubeMeasure := by
    have ht : Integrable (fun x : ℝ => x) unif := continuous_id.continuousOn.integrableOn_Icc
    have hm : Measure.map (X 0) cubeMeasure = unif := Measure.infinitePi_map_eval _ _
    rw [← hm] at ht
    exact (integrable_map_measure (g := fun x : ℝ => x) (f := X 0) (μ := cubeMeasure)
      measurable_id.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp ht
  let m := ∫ x, X 0 x ∂cubeMeasure
  let avg : (ℕ → ℝ) → ℕ → ℝ := fun x n => (∑ i ∈ Finset.range n, x i) / n
  let A : Set (ℕ → ℝ) := {x | x ∈ cube (1/2) ∧ Tendsto (avg x) atTop (𝓝 m)}
  have hs : ∀ᵐ x ∂cubeMeasure, Tendsto (avg x) atTop (𝓝 m) :=
    strong_law_ae_real X hint (fun i j hij => hi.indepFun hij) hid
  have hcube : ∀ᵐ x ∂cubeMeasure, x ∈ cube (1/2) := by
    have hn : ∀ n : ℕ, ∀ᵐ x ∂cubeMeasure, |x n| ≤ (1/2 : ℝ) := by
      intro n
      have ht : ∀ᵐ y ∂unif, |y| ≤ (1/2 : ℝ) := by
        filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc (-1/2 : ℝ) (1/2)))] with y hy
        exact abs_le.mpr (by constructor <;> linarith [hy.1, hy.2])
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ => unif) n] at ht
      exact (ae_map_iff (measurable_pi_apply n).aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mp ht
    exact ae_all_iff.mpr hn
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · unfold cube
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun n => measurableSet_le (measurable_pi_apply n).abs measurable_const)
    · exact measurableSet_tendsto (𝓝 m) (fun n => by fun_prop)
  have hp : 0 < cubeMeasure A := by
    have he : A =ᵐ[cubeMeasure] Set.univ := by
      filter_upwards [hcube, hs] with x hx hy
      change (x ∈ A) = (x ∈ Set.univ)
      exact propext (iff_of_true (show x ∈ A from ⟨hx, hy⟩) (Set.mem_univ x))
    rw [measure_congr he]
    change 0 < (Measure.infinitePi (fun _ : ℕ => unif)) Set.univ
    simp
  obtain ⟨s, _, e, he, hh⟩ := h A A hA hA (fun _ hx => hx.1) (fun _ hx => hx.1) hp hp
  obtain ⟨a, ha, b, hb, hab⟩ := hh (fun _ => 1) (by intro n; norm_num)
  obtain ⟨c, hc, d, hd, hcd⟩ := hh 0 (by intro n; norm_num)
  have ht : Tendsto (fun n => avg a n + avg b n - (avg c n + avg d n)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (ha.2.add hb.2).sub (hc.2.add hd.2)
  have heq : (fun n => avg a n + avg b n - (avg c n + avg d n)) =ᶠ[atTop] (fun _ => e) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpoint : ∀ i, a i + b i - (c i + d i) = e := by
      intro i
      have h1 := congrFun hab i
      have h0 := congrFun hcd i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, mul_zero, add_zero] at h1 h0
      linarith
    dsimp [avg]
    rw [← add_div, ← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [hpoint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    field_simp
  have ht' : Tendsto (fun _ : ℕ => e) atTop (𝓝 (0 : ℝ)) := ht.congr' heq
  have : e = 0 := tendsto_nhds_unique tendsto_const_nhds ht'
  linarith
