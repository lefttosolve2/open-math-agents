import OMAStatements.S_mo_350468

open MeasureTheory Set Filter Topology
open OMA.S_mo_350468

namespace Mo350468Proof

private def I (x₀ t : ℝ) : Set ℝ := Icc (x₀ - t) (x₀ + t)

private noncomputable def defect (A : Set ℝ) (x₀ t : ℝ) : ℝ := (volume (I x₀ t \ A)).toReal / (2 * t)

private lemma volume_I (x₀ t : ℝ) : volume (I x₀ t) = ENNReal.ofReal (2 * t) := by
  simp only [I, Real.volume_Icc]; congr 1; ring

private lemma volume_I_ne_top (x₀ t : ℝ) : volume (I x₀ t) ≠ ⊤ := by
  rw [volume_I]; exact ENNReal.ofReal_ne_top

private lemma toReal_volume_I (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) : (volume (I x₀ t)).toReal = 2 * t := by
  rw [volume_I, ENNReal.toReal_ofReal (by linarith)]

private lemma toReal_measure_le_add {s u v : Set ℝ} (hsub : s ⊆ u ∪ v)
    (hu : volume u ≠ ⊤) (hv : volume v ≠ ⊤) :
    (volume s).toReal ≤ (volume u).toReal + (volume v).toReal :=
  calc (volume s).toReal
      ≤ (volume (u ∪ v)).toReal :=
        ENNReal.toReal_mono (measure_union_lt_top hu.lt_top hv.lt_top).ne (measure_mono hsub)
    _ ≤ (volume u + volume v).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu, hv⟩) (measure_union_le u v)
    _ = (volume u).toReal + (volume v).toReal := ENNReal.toReal_add hu hv

private lemma density_eq_one_sub_defect {A : Set ℝ} {x₀ t : ℝ}
    (hA : NullMeasurableSet A volume) (ht : 0 < t) :
    (volume (A ∩ I x₀ t)).toReal / (2 * t) = 1 - defect A x₀ t := by
  have hIt := volume_I_ne_top x₀ t
  have h1 := ne_top_of_le_ne_top hIt (measure_mono (inter_subset_left (s := I x₀ t) (t := A)))
  have h2 := ne_top_of_le_ne_top hIt (measure_mono (sdiff_subset (s := I x₀ t) (t := A)))
  have hsum : (volume (I x₀ t ∩ A)).toReal + (volume (I x₀ t \ A)).toReal = 2 * t := by
    rw [← ENNReal.toReal_add h1 h2, measure_inter_add_sdiff₀ (I x₀ t) hA, toReal_volume_I x₀ ht.le]
  have h2t : (2 * t : ℝ) ≠ 0 := by positivity
  rw [inter_comm A (I x₀ t), defect]; field_simp; linarith

private lemma isDensityPoint_iff_tendsto_defect {A : Set ℝ} {x₀ : ℝ}
    (hA : NullMeasurableSet A volume) :
    IsDensityPoint A x₀ ↔ Tendsto (defect A x₀) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have h1 : Tendsto (fun t => 1 - (volume (A ∩ I x₀ t)).toReal / (2 * t)) (𝓝[>] 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h
    rw [sub_self] at h1
    refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    rw [density_eq_one_sub_defect hA ht]; ring
  · intro h
    have h1 : Tendsto (fun t => 1 - defect A x₀ t) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h
    rw [sub_zero] at h1
    refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
    exact (density_eq_one_sub_defect hA ht).symm

private lemma isDensityPoint_inter_Ioo {A : Set ℝ} {x₀ δ : ℝ}
    (hδ : 0 < δ) (hA : IsDensityPoint A x₀) :
    IsDensityPoint (Ioo (x₀ - δ) (x₀ + δ) ∩ A) x₀ := by
  refine hA.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun t ht => ?_)
  have heq : (Ioo (x₀ - δ) (x₀ + δ) ∩ A) ∩ Icc (x₀ - t) (x₀ + t) = A ∩ Icc (x₀ - t) (x₀ + t) := by
    ext x
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩,
      fun ⟨h2, h3⟩ => ⟨⟨⟨by linarith [h3.1, ht.2], by linarith [h3.2, ht.2]⟩, h2⟩, h3⟩⟩
  dsimp only; rw [heq]

private lemma isDensityPoint_inter {A B : Set ℝ} {x₀ : ℝ}
    (hAm : NullMeasurableSet A volume) (hBm : NullMeasurableSet B volume)
    (hAd : IsDensityPoint A x₀) (hBd : IsDensityPoint B x₀) :
    IsDensityPoint (A ∩ B) x₀ := by
  rw [isDensityPoint_iff_tendsto_defect (hAm.inter hBm)]
  have hsum : Tendsto (fun t => defect A x₀ t + defect B x₀ t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((isDensityPoint_iff_tendsto_defect hAm).mp hAd).add
      ((isDensityPoint_iff_tendsto_defect hBm).mp hBd)
  refine squeeze_zero' ?_ ?_ hsum
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => by
      have : 0 < t := ht; unfold defect; positivity
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
    have : 0 < t := ht
    have hIt := volume_I_ne_top x₀ t
    have hle : (volume (I x₀ t \ (A ∩ B))).toReal ≤
        (volume (I x₀ t \ A)).toReal + (volume (I x₀ t \ B)).toReal :=
      toReal_measure_le_add (by rw [sdiff_inter])
        (ne_top_of_le_ne_top hIt (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top hIt (measure_mono sdiff_subset))
    unfold defect; rw [← add_div]
    exact div_le_div_of_nonneg_right hle (by positivity)

private lemma forward (f : ℝ → ℝ) (x₀ : ℝ) :
    ApproxContAt f x₀ → ApproxContAtEpsDelta f x₀ := by
  rintro ⟨A, hAm, hAd, hAt⟩ ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hAt ε hε
  refine ⟨δ, hδ, A, hAm, hAd, fun x hx => ?_⟩
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  simpa [Real.dist_eq] using hδ_spec hx.2 hdist

private lemma backward (f : ℝ → ℝ) (x₀ : ℝ) :
    ApproxContAtEpsDelta f x₀ → ApproxContAt f x₀ := by
  intro hED
  have hstep : ∀ k : ℕ, ∃ E : Set ℝ, NullMeasurableSet E volume ∧ IsDensityPoint E x₀ ∧
      ∀ x ∈ E, |f x - f x₀| < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨δ, hδ, B, hBm, hBd, hBf⟩ := hED (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨Ioo (x₀ - δ) (x₀ + δ) ∩ B, measurableSet_Ioo.nullMeasurableSet.inter hBm,
      isDensityPoint_inter_Ioo hδ hBd, hBf⟩
  choose E hEm hEd hEf using hstep
  let C : ℕ → Set ℝ := Nat.rec (E 0) (fun n Cn => Cn ∩ E (n + 1))
  have hCm : ∀ n, NullMeasurableSet (C n) volume := by
    intro n; induction n with
    | zero => exact hEm 0
    | succ n ih => exact ih.inter (hEm (n + 1))
  have hCd : ∀ n, IsDensityPoint (C n) x₀ := by
    intro n; induction n with
    | zero => exact hEd 0
    | succ n ih => exact isDensityPoint_inter (hCm n) (hEm (n + 1)) ih (hEd (n + 1))
  have hC_anti : Antitone C := antitone_nat_of_succ_le (fun n => inter_subset_left)
  have hC_sub_E : ∀ n, C n ⊆ E n := fun n => by
    cases n with
    | zero => exact Subset.rfl
    | succ n => exact inter_subset_right
  have hρ_ex : ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t : ℝ, 0 < t → t ≤ ρ → defect (C n) x₀ t ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have htend := (isDensityPoint_iff_tendsto_defect (hCm n)).mp (hCd n)
    obtain ⟨d, hd, hd_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ((1 / 2 : ℝ) ^ n) (by positivity)
    refine ⟨d / 2, by linarith, fun t ht htd => ?_⟩
    have hlt := hd_spec ht (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith)
    rw [Real.dist_eq, sub_zero] at hlt
    exact le_trans (le_abs_self _) hlt.le
  choose ρ hρ_pos hρ_spec using hρ_ex
  let r : ℕ → ℝ := Nat.rec (min 1 (ρ 0)) (fun n rn => min (rn / 2 ^ (n + 1)) (ρ (n + 1)))
  have hr_pos : ∀ n, 0 < r n := by
    intro n; induction n with
    | zero => exact lt_min zero_lt_one (hρ_pos 0)
    | succ n ih => exact lt_min (by positivity) (hρ_pos (n + 1))
  have hr_le_ρ : ∀ n, r n ≤ ρ n := fun n => by
    cases n with
    | zero => exact min_le_right _ _
    | succ n => exact min_le_right _ _
  have hr_step : ∀ n, r (n + 1) ≤ r n / 2 ^ (n + 1) := fun n => min_le_left _ _
  have hr_half : ∀ n, r (n + 1) ≤ r n / 2 := fun n =>
    le_trans (hr_step n) <| div_le_div_of_nonneg_left (hr_pos n).le (by norm_num) <| by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le n))
  have hr_santi : StrictAnti r :=
    strictAnti_nat_of_succ_lt fun n => by linarith [hr_half n, hr_pos n]
  have hr_le_pow : ∀ n, r n ≤ (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => rw [pow_zero]; exact min_le_left _ _
    | succ n ih =>
      calc r (n + 1) ≤ r n / 2 := hr_half n
        _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr_pos n).le) hr_le_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  let A : Set ℝ := ⋃ k : ℕ, C k ∩ (I x₀ (r k) \ I x₀ (r (k + 1)))
  have hAm : NullMeasurableSet A volume :=
    NullMeasurableSet.iUnion fun k =>
      (hCm k).inter (measurableSet_Icc.diff measurableSet_Icc).nullMeasurableSet
  have hA_bound : ∀ n : ℕ, ∀ t : ℝ, r (n + 1) < t → t ≤ r n →
      defect A x₀ t ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n t hlt hle
    have ht : 0 < t := lt_trans (hr_pos (n + 1)) hlt
    have hsub : I x₀ t \ A ⊆
        ((I x₀ t \ C n) ∪ (I x₀ (r (n + 1)) \ C (n + 1))) ∪ I x₀ (r (n + 2)) := by
      intro x ⟨hxI, hxA⟩
      by_cases h1 : x ∈ I x₀ (r (n + 1))
      · by_cases h2 : x ∈ I x₀ (r (n + 2))
        · exact Or.inr h2
        · exact Or.inl (Or.inr ⟨h1, fun hxC => hxA (mem_iUnion.mpr ⟨n + 1, hxC, h1, h2⟩)⟩)
      · refine Or.inl (Or.inl ⟨hxI, fun hxC => hxA ?_⟩)
        exact mem_iUnion.mpr ⟨n, hxC, ⟨by linarith [hxI.1], by linarith [hxI.2]⟩, h1⟩
    have hfin1 : volume (I x₀ t \ C n) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_I_ne_top x₀ t) (measure_mono sdiff_subset)
    have hfin2 : volume (I x₀ (r (n + 1)) \ C (n + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_I_ne_top x₀ (r (n + 1))) (measure_mono sdiff_subset)
    have hfin3 : volume (I x₀ (r (n + 2))) ≠ ⊤ := volume_I_ne_top x₀ (r (n + 2))
    have hvol : (volume (I x₀ t \ A)).toReal ≤
        (volume (I x₀ t \ C n)).toReal +
        (volume (I x₀ (r (n + 1)) \ C (n + 1))).toReal +
        (volume (I x₀ (r (n + 2)))).toReal := by
      have h12 := toReal_measure_le_add hsub (measure_union_lt_top hfin1.lt_top hfin2.lt_top).ne hfin3
      have h12' := toReal_measure_le_add Subset.rfl hfin1 hfin2
      linarith
    have hterm1 : defect (C n) x₀ t ≤ (1 / 2 : ℝ) ^ n :=
      hρ_spec n t ht (le_trans hle (hr_le_ρ n))
    have hterm2 : (volume (I x₀ (r (n + 1)) \ C (n + 1))).toReal / (2 * t) ≤
        (1 / 2 : ℝ) ^ (n + 1) := by
      calc (volume (I x₀ (r (n + 1)) \ C (n + 1))).toReal / (2 * t)
          ≤ defect (C (n + 1)) x₀ (r (n + 1)) :=
            div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by linarith [hr_pos (n + 1)]) (by linarith)
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := hρ_spec (n + 1) (r (n + 1)) (hr_pos (n + 1)) (hr_le_ρ (n + 1))
    have hterm3 : (volume (I x₀ (r (n + 2)))).toReal / (2 * t) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      have hr1 := hr_pos (n + 1)
      have hr2 := hr_pos (n + 2)
      rw [toReal_volume_I x₀ hr2.le]
      calc (2 * r (n + 2)) / (2 * t)
          ≤ (2 * r (n + 2)) / (2 * r (n + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = r (n + 2) / r (n + 1) := mul_div_mul_left _ _ (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
            rw [div_le_iff₀ hr1]
            calc r (n + 2) ≤ r (n + 1) / 2 ^ (n + 2) := hr_step (n + 1)
              _ = (1 / 2 : ℝ) ^ (n + 2) * r (n + 1) := by rw [one_div, inv_pow, div_eq_inv_mul]
    have hdiv_all : defect A x₀ t ≤ defect (C n) x₀ t +
        (volume (I x₀ (r (n + 1)) \ C (n + 1))).toReal / (2 * t) +
        (volume (I x₀ (r (n + 2)))).toReal / (2 * t) := by
      unfold defect; rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hvol (by positivity)
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h1 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (1 / 2) := pow_succ _ _
    have h2 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n * (1 / 4) := by rw [pow_succ, pow_succ]; ring
    linarith
  have hAd : IsDensityPoint A x₀ := by
    rw [isDensityPoint_iff_tendsto_defect hAm, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨r N, hr_pos N, fun {t} ht hdist => ?_⟩
    have ht_pos : 0 < t := ht
    have ht_lt : t < r N := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
    have hex : ∃ m : ℕ, r m < t := (hr_tendsto.eventually (Iio_mem_nhds ht_pos)).exists
    let hd : DecidablePred (fun m => r m < t) := Classical.decPred _
    let k := @Nat.find (fun m => r m < t) hd hex
    have hk : r k < t := @Nat.find_spec (fun m => r m < t) hd hex
    have hN_lt_k : N < k := by
      by_contra hle; push Not at hle
      linarith [hr_santi.antitone hle]
    let n := k - 1
    have hn_succ : n + 1 = k := Nat.sub_add_cancel (by omega)
    have htn : t ≤ r n := not_lt.mp (@Nat.find_min (fun m => r m < t) hd hex n (by omega))
    have hdef_le : defect A x₀ t ≤ 2 * (1 / 2 : ℝ) ^ n := hA_bound n t (by rwa [hn_succ]) htn
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hdef_nonneg : 0 ≤ defect A x₀ t := by unfold defect; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdef_nonneg]
    linarith
  have hAt : Tendsto f (𝓝[A] x₀) (𝓝 (f x₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨r N, hr_pos N, fun {x} hxA hdist => ?_⟩
    obtain ⟨k, hxCk, _, hxnot⟩ := mem_iUnion.mp hxA
    have hxabs : |x - x₀| < r N := by simpa [Real.dist_eq] using hdist
    have hN_le_k : N ≤ k := by
      by_contra hlt; push Not at hlt
      have hrle : r N ≤ r (k + 1) := hr_santi.antitone (Nat.succ_le_of_lt hlt)
      rw [abs_lt] at hxabs
      exact hxnot ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    exact lt_trans (hEf N x (hC_sub_E N (hC_anti hN_le_k hxCk))) hN
  exact ⟨A, hAm, hAd, hAt⟩

end Mo350468Proof

theorem OMA.solution : type_of% @OMA.S_mo_350468.main :=
  fun f x₀ => ⟨Mo350468Proof.forward f x₀, Mo350468Proof.backward f x₀⟩
