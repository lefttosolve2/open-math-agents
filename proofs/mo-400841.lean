import OMAStatements.S_mo_400841
open OMA.S_mo_400841
open MeasureTheory Set
namespace OMAAux_S_mo_400841
open Set MeasureTheory Filter Topology
theorem main_aux :
    ∀ (A : Set I), AnalyticSet A →
      ∃ B : Set (I × I),
        MeasurableSet B ∧
          Prod.fst '' B = A ∧
            ∀ (μ : Measure I) [IsProbabilityMeasure μ] [μ.Regular],
              μ A = 1 →
                ∃ y : I, 0 < ∫ x, B.indicator (fun _ => (1 : ℝ)) (x, y) ∂μ  := by
  intro A hA
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨g, hg, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  have hunc : ¬ Countable (ℕ → ℕ) := by
    intro h
    have h3 : Countable (Set ℕ) := by
      classical
      have : Function.Injective (fun (s : Set ℕ) (n : ℕ) => if n ∈ s then 1 else 0) := by
        intro s t hst
        ext n
        have h1 : (if n ∈ s then 1 else 0 : ℕ) = if n ∈ t then 1 else 0 := congrFun hst n
        by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
      exact this.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  have huncI : ¬ Countable I := by
    intro h
    have : (Icc (0:ℝ) 1).Countable := Set.countable_coe_iff.mp h
    exact (Cardinal.Real.Icc_countable_iff.mp this).not_gt zero_lt_one
  let e : (ℕ → ℕ) ≃ᵐ I := PolishSpace.measurableEquivOfNotCountable hunc huncI
  let C : Set (I × (ℕ → ℕ)) := {p | ∃ z : ℕ → ℕ, (∀ i, z i ≤ p.2 i) ∧ g z = p.1}
  have hC : IsClosed C := by
    apply IsSeqClosed.isClosed
    intro u p hu hup
    choose z hz hgz using hu
    have h2 : ∀ i, ∀ᶠ n in atTop, (u n).2 i = p.2 i := by
      intro i
      have : Tendsto (fun n => (u n).2 i) atTop (𝓝 (p.2 i)) :=
        ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hup
      rw [nhds_discrete, tendsto_pure] at this
      exact this
    have h3 : ∀ i, ∃ M, ∀ n, (u n).2 i ≤ M := by
      intro i
      have : Tendsto (fun n => (u n).2 i) atTop (𝓝 (p.2 i)) :=
        ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hup
      obtain ⟨M, hM⟩ := this.bddAbove_range
      exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
    choose M hM using h3
    have hcpt : IsCompact (Set.pi univ (fun i => Iic (M i))) :=
      isCompact_univ_pi (fun i => (finite_Iic (M i)).isCompact)
    obtain ⟨w, -, φ, hφ, hw⟩ := hcpt.tendsto_subseq (x := z)
      (fun n i _ => le_trans (hz n i) (hM i n))
    refine ⟨w, ?_, ?_⟩
    · intro i
      have h4 : Tendsto (fun n => z (φ n) i) atTop (𝓝 (w i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hw
      rw [nhds_discrete, tendsto_pure] at h4
      obtain ⟨n, h5, h6⟩ := (h4.and (hφ.tendsto_atTop.eventually (h2 i))).exists
      rw [← h5, ← h6]
      exact hz _ i
    · have h4 : Tendsto (fun n => g (z (φ n))) atTop (𝓝 (g w)) := hg.continuousAt.tendsto.comp hw
      have h5 : Tendsto (fun n => g (z (φ n))) atTop (𝓝 p.1) := by
        have : Tendsto (fun n => (u (φ n)).1) atTop (𝓝 p.1) :=
          (continuous_fst.continuousAt.tendsto.comp hup).comp hφ.tendsto_atTop
        exact this.congr (fun n => (hgz (φ n)).symm)
      exact tendsto_nhds_unique h4 h5
  let B : Set (I × I) := (fun p : I × I => (p.1, e.symm p.2)) ⁻¹' C
  have hB : MeasurableSet B :=
    (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)) hC.measurableSet
  refine ⟨B, hB, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨p, ⟨z, -, hz⟩, rfl⟩
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(g z, e z), ?_, rfl⟩
      show ∃ w : ℕ → ℕ, (∀ i, w i ≤ e.symm (e z) i) ∧ g w = g z
      exact ⟨z, by simp, rfl⟩
  intro μ _ _ hμ
  let T : ℕ → (ℕ → ℕ) → Set (ℕ → ℕ) := fun k y => {z | ∀ i < k, z i ≤ y i}
  have step : ∀ k (y : ℕ → ℕ), (2⁻¹ : ENNReal) < μ (g '' T k y) →
      ∃ m, (2⁻¹ : ENNReal) < μ (g '' T (k+1) (Function.update y k m)) := by
    intro k y h
    have hmono : Monotone (fun m => g '' T (k+1) (Function.update y k m)) := by
      intro a b hab
      apply image_mono
      intro z hz i hi
      have := hz i hi
      by_cases hik : i = k
      · subst hik
        simp only [Function.update_self] at this ⊢
        omega
      · simp only [Function.update_of_ne hik] at this ⊢
        exact this
    have hU : (⋃ m, g '' T (k+1) (Function.update y k m)) = g '' T k y := by
      rw [← image_iUnion]
      congr 1
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩ i hi
        have := hm i (by omega)
        rwa [Function.update_of_ne (by omega : i ≠ k)] at this
      · intro hz
        refine ⟨z k, fun i hi => ?_⟩
        by_cases hik : i = k
        · subst hik; simp
        · rw [Function.update_of_ne hik]
          exact hz i (by omega)
    rw [← hU, hmono.measure_iUnion] at h
    exact lt_iSup_iff.mp h
  have step' : ∀ k (y : ℕ → ℕ), ∃ m, (2⁻¹ : ENNReal) < μ (g '' T k y) →
      (2⁻¹ : ENNReal) < μ (g '' T (k+1) (Function.update y k m)) := by
    intro k y
    by_cases h : (2⁻¹ : ENNReal) < μ (g '' T k y)
    · obtain ⟨m, hm⟩ := step k y h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using step'
  let Y : ℕ → (ℕ → ℕ) := fun k => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun k y => Function.update y k (m k y)) k
  have hYs : ∀ k, Y (k+1) = Function.update (Y k) k (m k (Y k)) := fun k => rfl
  have hY : ∀ k, (2⁻¹ : ENNReal) < μ (g '' T k (Y k)) := by
    intro k
    induction k with
    | zero =>
      have : g '' T 0 (Y 0) = range g := by
        have : T 0 (Y 0) = univ := by
          ext z
          simp [T]
        rw [this, image_univ]
      rw [this, hμ]
      exact ENNReal.inv_lt_one.mpr (by norm_num)
    | succ k ih =>
      rw [hYs]
      exact hm k (Y k) ih
  let y : ℕ → ℕ := fun i => Y (i+1) i
  have hstab : ∀ k i, i < k → Y k i = y i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i = k
      · subst hik; rfl
      · rw [hYs, Function.update_of_ne hik]
        exact ih i (by omega)
  have hTy : ∀ k, T k (Y k) = T k y := by
    intro k
    ext z
    constructor
    · intro h i hi
      rw [← hstab k i hi]
      exact h i hi
    · intro h i hi
      rw [hstab k i hi]
      exact h i hi
  let F : ℕ → Set I := fun k => closure (g '' T k y)
  have hFanti : Antitone F := by
    intro a b hab
    apply closure_mono
    apply image_mono
    intro z hz i hi
    exact hz i (by omega)
  let S : Set I := g '' {z | ∀ i, z i ≤ y i}
  have hScpt : IsCompact S := by
    have : {z : ℕ → ℕ | ∀ i, z i ≤ y i} = Set.pi univ (fun i => Iic (y i)) := by
      ext z
      simp [Pi.le_def]
    apply IsCompact.image _ hg
    rw [this]
    exact isCompact_univ_pi (fun i => (finite_Iic (y i)).isCompact)
  have hKS : (⋂ k, F k) ⊆ S := by
    intro x hx
    rw [mem_iInter] at hx
    have : ∀ k : ℕ, ∃ z ∈ T k y, dist x (g z) < 1 / ((k:ℝ) + 1) := by
      intro k
      obtain ⟨b, ⟨z, hz, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hx k) (1 / ((k:ℝ) + 1)) (by positivity)
      exact ⟨z, hz, hd⟩
    choose z hz hd using this
    let w : ℕ → (ℕ → ℕ) := fun k i => min (z k i) (y i)
    have hcpt : IsCompact (Set.pi univ (fun i => Iic (y i))) :=
      isCompact_univ_pi (fun i => (finite_Iic (y i)).isCompact)
    obtain ⟨v, hv, φ, hφ, hw⟩ := hcpt.tendsto_subseq (x := w) (fun n i _ => show w n i ≤ y i from min_le_right _ _)
    have hzv : Tendsto (fun n => z (φ n)) atTop (𝓝 v) := by
      rw [tendsto_pi_nhds]
      intro i
      have h4 : Tendsto (fun n => w (φ n) i) atTop (𝓝 (v i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hw
      apply h4.congr'
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
      exact min_eq_left (hz _ i hn)
    refine ⟨v, fun i => hv i (mem_univ _), ?_⟩
    have h5 : Tendsto (fun n => g (z (φ n))) atTop (𝓝 (g v)) := hg.continuousAt.tendsto.comp hzv
    have h6 : Tendsto (fun n => g (z (φ n))) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [dist_comm]
      exact (hd (φ n)).le
    exact tendsto_nhds_unique h5 h6
  have hK : (2⁻¹ : ENNReal) ≤ μ (⋂ k, F k) := by
    rw [hFanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    apply le_iInf
    intro k
    have := hY k
    rw [hTy] at this
    exact le_trans this.le (measure_mono subset_closure)
  have hSpos : 0 < μ S :=
    lt_of_lt_of_le (ENNReal.inv_pos.mpr (by norm_num)) (le_trans hK (measure_mono hKS))
  refine ⟨e y, ?_⟩
  have hsec : (fun x => B.indicator (fun _ => (1:ℝ)) (x, e y)) = S.indicator (fun _ => 1) := by
    funext x
    have : (x, e y) ∈ B ↔ x ∈ S := by
      show (∃ w : ℕ → ℕ, (∀ i, w i ≤ e.symm (e y) i) ∧ g w = x) ↔ x ∈ S
      rw [e.symm_apply_apply]
      exact Iff.rfl
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.mp h)]
  rw [hsec, integral_indicator_const _ hScpt.isClosed.measurableSet]
  simp only [smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos hSpos.ne' (measure_ne_top _ _)
end OMAAux_S_mo_400841

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by exact @OMAAux_S_mo_400841.main_aux
