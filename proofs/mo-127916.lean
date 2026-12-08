import OMAStatements.S_mo_127916

open OMA.S_mo_127916
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

private def box {N : ℕ} (m : ℕ) (z : Fin N → ℤ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun i => Ioc ((z i : ℝ)/(m+1:ℕ)) (corner m z i)

private theorem box_mem {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ} :
    x ∈ box m z ↔ ∀ i, (z i : ℝ)/(m+1:ℕ) < x i ∧ x i ≤ corner m z i := by
  simp [box, Set.mem_pi]

private theorem box_disj {N : ℕ} (m : ℕ) :
    Pairwise (Disjoint on (box (N := N) m)) := by
  intro z v h
  change Disjoint (box m z) (box m v)
  rw [Set.disjoint_left]
  intro x hx hy
  apply h
  funext i
  have a := box_mem.mp hx i
  have b := box_mem.mp hy i
  have hp : (0:ℝ) < (m+1:ℕ) := by positivity
  rw [div_lt_iff₀ hp, corner, le_div_iff₀ hp] at a
  rw [div_lt_iff₀ hp, corner, le_div_iff₀ hp] at b
  have h₁ : (z i : ℝ) < (v i : ℝ)+1 := by linarith
  have h₂ : (v i : ℝ) < (z i : ℝ)+1 := by linarith
  have h₃ : z i < v i + 1 := by exact_mod_cast h₁
  have h₄ : v i < z i + 1 := by exact_mod_cast h₂
  omega

private theorem box_close {N m : ℕ} {z : Fin N → ℤ} {x : Fin N → ℝ}
    (hx : x ∈ box m z) (i : Fin N) : |x i-corner m z i| ≤ mesh m := by
  have h := box_mem.mp hx i
  rw [abs_sub_le_iff]
  unfold mesh corner at *
  constructor
  · have hp : 0 ≤ (1:ℝ) / (m+1:ℕ) := by positivity
    linarith [h.2]
  · rw [add_div]
    linarith [h.1]

private theorem score_bound {N K m : ℕ} (w : Fin N → ℝ) (s : Bool)
    {z : Fin N → ℤ} {x : Fin N → ℝ} (hx : x ∈ box m z) :
    |score w s x - score w s (corner m z)| ≤ error w s m z := by
  unfold score error
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := box_close hx i
  cases s
  · simpa using h
  · simp only [Bool.true_eq, if_true]
    rw [show x i ^ 2 - corner m z i ^ 2 =
      (x i - corner m z i)*(x i + corner m z i) by ring, abs_mul]
    apply mul_le_mul h _ (abs_nonneg _) (by unfold mesh; positivity)
    have ht := abs_add_le (x i - corner m z i) (2*corner m z i)
    rw [show x i - corner m z i + 2*corner m z i = x i + corner m z i by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
    linarith

private def enclosure {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (s b : Bool)
    (e : ℝ) (m : ℕ) : Set (Fin N → ℝ) := by
  classical
  exact ⋃ z, if passes K w s b e m z then box m z else ∅

private theorem enc_meas {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (s b : Bool) (e : ℝ) (m : ℕ) :
    MeasurableSet (enclosure K w s b e m) := by
  classical
  apply MeasurableSet.iUnion
  intro z
  split_ifs
  · exact (measurableSet_pi Set.countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Ioc))
  · exact MeasurableSet.empty

private theorem enc_mass {N : ℕ} (K : ℕ) [IsProbabilityMeasure (chi K)]
    (w : Fin N → ℝ) (s b : Bool) (e : ℝ) (m : ℕ) :
    mass K w s b e m = (Measure.pi fun _ : Fin N => chi K).real (enclosure K w s b e m) := by
  classical
  unfold enclosure mass Measure.real
  rw [measure_iUnion]
  · congr 1
    apply tsum_congr
    intro z
    split_ifs with h
    · simp [box, Measure.pi_pi]
    · simp
  · intro z v h
    change Disjoint (if passes K w s b e m z then box m z else ∅)
      (if passes K w s b e m v then box m v else ∅)
    split_ifs <;> simp_all [box_disj m h]
  · intro z
    split_ifs
    · exact (measurableSet_pi Set.countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Ioc))
    · exact MeasurableSet.empty

private theorem enc_sub {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (s b : Bool) (e : ℝ) (m : ℕ) :
    enclosure K w s b e m ⊆ {x | if b then |score w s x-K| < e*K else e*K ≤ |score w s x-K|} := by
  classical
  intro x hx
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hx
  split_ifs at hz with hp
  · have hb := score_bound (K := K) w s hz
    have h₁ := abs_add_le (score w s x-score w s (corner m z)) (score w s (corner m z)-K)
    have h₂ := abs_add_le (score w s (corner m z)-score w s x) (score w s x-K)
    rw [show score w s x-score w s (corner m z)+(score w s (corner m z)-K) = score w s x-K by ring] at h₁
    rw [show score w s (corner m z)-score w s x+(score w s x-K) = score w s (corner m z)-K by ring, abs_sub_comm (score w s (corner m z)) (score w s x)] at h₂
    cases b <;> simp_all [passes] <;> linarith
  · exact False.elim hz

private theorem box_exists {N : ℕ} (m : ℕ) (x : Fin N → ℝ) :
    ∃ z, x ∈ box m z := by
  refine ⟨fun i => ⌈x i*(m+1:ℕ)⌉ - 1, box_mem.mpr fun i => ?_⟩
  have hp : (0:ℝ) < (m+1:ℕ) := by positivity
  rw [div_lt_iff₀ hp, corner, le_div_iff₀ hp]
  push_cast
  constructor
  · linarith [Int.ceil_lt_add_one (x i*((m:ℝ)+1))]
  · linarith [Int.le_ceil (x i*((m:ℝ)+1))]

private theorem enc_eventually {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (s : Bool) (e : ℝ)
    (x : Fin N → ℝ) :
    ∀ᶠ m in atTop, x ∈ enclosure K w s true e m ↔ |score w s x-K| < e*K := by
  classical
  choose z hz using fun m => box_exists m x
  have hm : Tendsto mesh atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => mesh m) atTop (𝓝 0)
    simpa [mesh, Nat.cast_add] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc (i : Fin N) : Tendsto (fun m => corner m (z m) i) atTop (𝓝 (x i)) := by
    have h := fun m => abs_le.mp (box_close (hz m) i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := x i)).sub hm)
      (by simpa using (tendsto_const_nhds (x := x i)).add hm)
      (fun m => by linarith [(h m).2]) (fun m => by linarith [(h m).1])
  have he : Tendsto (fun m => error w s m (z m)) atTop (𝓝 0) := by
    unfold error
    have h (i : Fin N) : Tendsto (fun m => |w i| * (if s then mesh m*(2*|corner m (z m) i|+mesh m) else mesh m)) atTop (𝓝 0) := by
      cases s <;> simp only [Bool.false_eq_true, if_false, if_true]
      · simpa using (tendsto_const_nhds (x := |w i|)).mul hm
      · simpa using (tendsto_const_nhds (x := |w i|)).mul (hm.mul (((tendsto_const_nhds (x := (2:ℝ))).mul (hc i).abs).add hm))
    simpa using tendsto_finset_sum Finset.univ (fun i _ => h i)
  have hf : ∀ᶠ m in atTop, fits m (z m) := by
    unfold fits
    rw [Filter.eventually_all]
    intro i
    have hh := (hc i).abs.eventually (gt_mem_nhds (show |x i| < |x i|+1 by linarith))
    obtain ⟨n, hn⟩ := exists_nat_ge (|x i|+1)
    filter_upwards [hh, eventually_ge_atTop n] with m hmn hnm
    have : (n:ℝ) ≤ m := by exact_mod_cast hnm
    push_cast
    linarith
  by_cases h : |score w s x-K| < e*K
  · have hb := he.eventually (gt_mem_nhds (show (0:ℝ) < (e*K-|score w s x-K|)/2 by linarith))
    filter_upwards [hf,hb] with m hfit herr
    refine iff_of_true ?_ h
    apply Set.mem_iUnion.mpr
    refine ⟨z m, ?_⟩
    have h₂ := abs_add_le (score w s (corner m (z m))-score w s x) (score w s x-K)
    rw [show score w s (corner m (z m))-score w s x+(score w s x-K) = score w s (corner m (z m))-K by ring,
      abs_sub_comm (score w s (corner m (z m))) (score w s x)] at h₂
    have h₃ := score_bound (K := K) w s (hz m)
    rw [if_pos (by simp [passes, hfit]; linarith : passes K w s true e m (z m))]
    exact hz m
  · exact Filter.Eventually.of_forall fun m => iff_of_false (fun hx => h (enc_sub K w s true e m hx)) h

theorem OMA.solution : type_of% @OMA.S_mo_127916.main := by
  constructor
  · intro N K hK w s e
    letI : IsProbabilityMeasure (chi K) := isProbabilityMeasure_gammaMeasure (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)) (by norm_num)
    let μ := Measure.pi fun _ : Fin N => chi K
    let A : Set (Fin N → ℝ) := {x | |score w s x-K| < e*K}
    have hc : Continuous (fun x : Fin N → ℝ => |score w s x-K|) := by
      cases s <;> unfold score <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have ha : MeasurableSet A := measurableSet_lt hc.measurable measurable_const
    have ht : tail K w s e = 1-μ.real A := by
      have h : {x : Fin N → ℝ | e*K ≤ |score w s x-K|} = Aᶜ := by ext x; simp [A]
      unfold tail
      rw [h, measureReal_compl ha, probReal_univ]
    constructor
    · intro m
      rw [enc_mass, enc_mass, ht]
      constructor
      · rw [← probReal_univ (μ := μ), ← measureReal_compl ha]
        apply measureReal_mono (h₂ := measure_ne_top _ _)
        intro x hx
        have hh := enc_sub K w s false e m hx
        simpa [A, Set.mem_compl_iff, not_lt] using hh
      · have hh : μ.real (enclosure K w s true e m) ≤ μ.real A :=
          measureReal_mono (by simpa [A] using enc_sub K w s true e m)
        change 1 - μ.real A ≤ 1 - μ.real (enclosure K w s true e m)
        linarith
    · simp_rw [enc_mass, ht]
      have h := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ
        (fun m => enc_meas K w s true e m) (enc_eventually K w s e)
      exact tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (measure_ne_top μ A)).comp h)
  · dsimp
    let μ := chi 2
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
    have h₀ : μ (Iic 0) = 0 := by
      change gammaMeasure _ _ _ = _
      rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
      rw [show Iic (0:ℝ) = Iio 0 ∪ {0} by ext x; simp <;> grind,
        lintegral_union (measurableSet_singleton _) (by simp : Disjoint (Iio (0:ℝ)) {0})]
      simp [lintegral_gammaPDF_of_nonpos (le_refl (0:ℝ))]
    have hp : 0 < μ.real (Ico 2 4) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, measure_lt_top μ _⟩
      change 0 < gammaMeasure _ _ _
      rw [gammaMeasure, withDensity_apply _ measurableSet_Ico]
      unfold gammaPDF
      rw [setLIntegral_pos_iff (measurable_gammaPDFReal _ _ |>.ennreal_ofReal)]
      refine lt_of_lt_of_le (by rw [Real.volume_Ico]; norm_num : 0 < volume (Ico (2:ℝ) 4)) (measure_mono ?_)
      intro x hx
      exact ⟨ENNReal.ofReal_ne_zero_iff.mpr (gammaPDFReal_pos (by norm_num) (by norm_num) (by linarith [hx.1])),hx⟩
    have hlin : {x : ℝ | 2 ≤ |x-2|} = Iic 0 ∪ Ici 4 := by
      ext x; simp [le_abs]; constructor <;> intro h <;> rcases h with h|h <;> first | (left; linarith) | (right; linarith)
    have hsq : Ici (2:ℝ) ⊆ {x : ℝ | 2 ≤ |x^2-2|} := by
      intro x hx
      have hx' : 2 ≤ x := hx
      exact le_trans (show 2 ≤ x^2-2 by nlinarith [sq_nonneg (x-2)]) (le_abs_self _)
    have hu : μ.real (Iic 0 ∪ Ici 4) = μ.real (Ici 4) := by
      rw [measureReal_union (by rw [Set.disjoint_left]; intro x hx hy; have hx' : x ≤ 0 := hx; have hy' : 4 ≤ x := hy; linarith) measurableSet_Ici]
      simp [Measure.real, h₀]
    have hsplit : Ici (2:ℝ) = Ico 2 4 ∪ Ici 4 := by ext x; simp; grind
    rw [hlin, hu]
    apply lt_of_lt_of_le _ (measureReal_mono hsq)
    rw [hsplit, measureReal_union (by rw [Set.disjoint_left]; intro x hx hy; exact (not_lt_of_ge hy) hx.2) measurableSet_Ici]
    linarith
