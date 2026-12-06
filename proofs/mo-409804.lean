import OMAStatements.S_mo_409804
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

private lemma gaussianReal_Iic_toReal_eq (t : ℝ) :
    (gaussianReal (0 : ℝ) 1 (Set.Iic t)).toReal =
      (gaussianReal (0 : ℝ) 1 (Set.Iic (0 : ℝ))).toReal +
        ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
  set μ : Measure ℝ := gaussianReal (0 : ℝ) 1
  have hμ : μ = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hreal : ∀ S : Set ℝ, MeasurableSet S →
      (μ S).toReal = ∫ x in S, gaussianPDFReal 0 1 x := by
    intro S hS
    rw [hμ, withDensity_apply _ hS]
    symm
    refine integral_eq_lintegral_of_nonneg_ae ?_ ?_
    · exact Eventually.of_forall (fun x => gaussianPDFReal_nonneg 0 1 x)
    · exact (measurable_gaussianPDFReal 0 1).aestronglyMeasurable
  by_cases ht : 0 ≤ t
  · rw [intervalIntegral.integral_of_le ht, ← hreal (Set.Ioc 0 t) measurableSet_Ioc]
    have hunion : Set.Iic t = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 t := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases h0 : x ≤ 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_not_ge h0, hx⟩
      · rintro (h0 | ⟨_, h1⟩)
        · exact le_trans h0 ht
        · exact h1
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1 hx2.1
    rw [hunion, measure_union hdisj measurableSet_Ioc,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht',
      ← hreal (Set.Ioc t 0) measurableSet_Ioc]
    have hunion : Set.Iic (0 : ℝ) = Set.Iic t ∪ Set.Ioc t 0 := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases h1 : x ≤ t
        · exact Or.inl h1
        · exact Or.inr ⟨lt_of_not_ge h1, hx⟩
      · rintro (h1 | ⟨_, h0⟩)
        · exact le_trans h1 ht'
        · exact h0
    have hdisj : Disjoint (Set.Iic t) (Set.Ioc t 0) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1 hx2.1
    have hadd : (μ (Set.Iic (0 : ℝ))).toReal =
        (μ (Set.Iic t)).toReal + (μ (Set.Ioc t 0)).toReal := by
      rw [hunion, measure_union hdisj measurableSet_Ioc,
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    linarith

private lemma exists_gaussianReal_Iic_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t : ℝ, gaussianReal (0 : ℝ) 1 (Set.Iic t) = ENNReal.ofReal p := by
  set μ : Measure ℝ := gaussianReal (0 : ℝ) 1
  set F : ℝ → ℝ := fun t => (μ (Set.Iic t)).toReal
  have hcont : Continuous F := by
    have hEq : F = fun t => F 0 + ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
      funext t
      exact gaussianReal_Iic_toReal_eq t
    rw [hEq]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive
        (fun a b => (integrable_gaussianPDFReal 0 1).intervalIntegrable) 0)
  have hbot : ∃ n : ℕ, F (-(n : ℝ)) < p := by
    have hInter : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    have hanti : Antitone (fun n : ℕ => Set.Iic (-(n : ℝ))) := by
      intro m n hmn x hx
      have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      exact le_trans hx (neg_le_neg hmn')
    have htend : Tendsto (fun n : ℕ => μ (Set.Iic (-(n : ℝ)))) atTop (𝓝 (μ ∅)) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop (fun n => measurableSet_Iic.nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
    rw [measure_empty] at htend
    have htendR : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (𝓝 0) := by
      simpa [F, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
    have hev : ∀ᶠ n : ℕ in atTop, F (-(n : ℝ)) < p :=
      htendR.eventually (Iio_mem_nhds hp0)
    exact hev.exists
  have htop : ∃ n : ℕ, p < F (n : ℝ) := by
    have hUnion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    have hmono : Monotone (fun n : ℕ => Set.Iic (n : ℝ)) := by
      intro m n hmn x hx
      exact le_trans (Set.mem_Iic.mp hx) (Nat.cast_le.mpr hmn)
    have htend : Tendsto (fun n : ℕ => μ (Set.Iic (n : ℝ))) atTop (𝓝 (μ Set.univ)) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at htend
    have htendR : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (𝓝 1) := by
      simpa [F, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
    have hev : ∀ᶠ n : ℕ in atTop, p < F (n : ℝ) :=
      htendR.eventually (Ioi_mem_nhds hp1)
    exact hev.exists
  obtain ⟨n₁, hn₁⟩ := hbot
  obtain ⟨n₂, hn₂⟩ := htop
  have hab : -(n₁ : ℝ) ≤ (n₂ : ℝ) := by
    have h1 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    have h2 : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg n₂
    linarith
  have hmem : p ∈ Set.Icc (F (-(n₁ : ℝ))) (F (n₂ : ℝ)) := ⟨le_of_lt hn₁, le_of_lt hn₂⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont.continuousOn hmem
  refine ⟨t, ?_⟩
  rw [← ht]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm

theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hk ε hε
  constructor
  · intro V A
    apply measure_mono
    intro x hx
    exact ⟨x, hx, 0, V.zero_mem, by simp [hε], by simp⟩
  · intro p hp0 hp1
    let f : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun u i => if h : i.val < k then u ⟨i.val, h⟩ else 0
        map_add' := fun u v => by
          ext i; by_cases h : i.val < k <;> simp [h]
        map_smul' := fun c u => by
          ext i; by_cases h : i.val < k <;> simp [h] }
    have hf_inj : Function.Injective f := by
      intro u v huv
      ext j
      have hj : j.val < n := lt_trans j.isLt hk
      have h := congr_fun huv ⟨j.val, hj⟩
      simpa [f, j.isLt] using h
    let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range f
    have hV_dim : Module.finrank ℝ V = k := by
      rw [← (LinearEquiv.ofInjective f hf_inj).finrank_eq, Module.finrank_fin_fun]
    let i₀ : Fin n := ⟨k, hk⟩
    have hV_zero : ∀ v ∈ V, v i₀ = 0 := by
      rintro v ⟨u, rfl⟩
      simp [f, i₀]
    obtain ⟨t, ht⟩ := exists_gaussianReal_Iic_eq p hp0 hp1
    let A : Set (Fin n → ℝ) := {x | x i₀ ≤ t}
    have hA_meas : MeasurableSet A :=
      measurableSet_Iic.preimage (measurable_pi_apply i₀)
    have hA_eq : A = Set.univ.pi (fun i : Fin n => if i = i₀ then Set.Iic t else Set.univ) := by
      ext x
      simp only [A, Set.mem_setOf_eq, Set.mem_univ_pi]
      constructor
      · intro hx i
        by_cases hi : i = i₀
        · subst hi; simpa using hx
        · simp [hi]
      · intro hx
        simpa using hx i₀
    have hA_gauss : OMA.S_mo_409804.gauss n A = ENNReal.ofReal p := by
      rw [OMA.S_mo_409804.gauss, hA_eq, Measure.pi_pi]
      rw [Finset.prod_eq_single i₀]
      · simpa using ht
      · intro b _ hb
        simp [hb, measure_univ]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    have hexpand_eq : OMA.S_mo_409804.expand V A ε = A := by
      apply Set.Subset.antisymm
      · rintro x ⟨a, ha, v, hv, _, rfl⟩
        change (v + a) i₀ ≤ t
        rw [Pi.add_apply, hV_zero v hv, zero_add]
        exact ha
      · intro x hx
        exact ⟨x, hx, 0, V.zero_mem, by simp [hε], by simp⟩
    refine ⟨V, hV_dim, A, hA_meas, hA_gauss, ?_⟩
    rw [hexpand_eq, hA_gauss]
