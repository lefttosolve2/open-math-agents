import OMAStatements.S_mo_337325

open Set Filter Topology MeasureTheory
namespace OMA.S_mo_337325

theorem choose_mesh (N : ℕ) (hN : 2 ≤ N) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ≤ 1) : ∃ m i j : ℕ, i ≤ j ∧ j ≤ 2 ^ m ∧ j - i ≤ 2 * N ∧
      s ≤ (i : ℝ) / 2 ^ m ∧ (j : ℝ) / 2 ^ m ≤ t ∧
      (i : ℝ) / 2 ^ m - s ≤ (t - s) / (N : ℝ) ∧
      t - (j : ℝ) / 2 ^ m ≤ (t - s) / (N : ℝ) := by
  classical
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hgap : 0 < t - s := sub_pos.mpr hst
  have hmesh : ∃ m : ℕ, (N : ℝ) ≤ (2 : ℝ) ^ m * (t - s) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / (t - s))
    have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
    exact ⟨m, ((div_lt_iff₀ hgap).mp (hm.trans hpow)).le⟩
  let m := Nat.find hmesh
  let D : ℝ := 2 ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hlo : (N : ℝ) ≤ D * (t - s) := Nat.find_spec hmesh
  have hhi : D * (t - s) ≤ 2 * (N : ℝ) := by
    change (2 : ℝ) ^ m * (t - s) ≤ 2 * (N : ℝ)
    cases hm : m with
    | zero => simp; linarith
    | succ l =>
      have hl : l < Nat.find hmesh := by change l < m; omega
      have hlt : (2 : ℝ) ^ l * (t - s) < N := lt_of_not_ge (Nat.find_min hmesh hl)
      rw [pow_succ]
      nlinarith only [hlt]
  let i := ⌈D * s⌉₊
  let j := ⌊D * t⌋₊
  have hi : D * s ≤ (i : ℝ) := Nat.le_ceil _
  have hi' : (i : ℝ) < D * s + 1 := Nat.ceil_lt_add_one (mul_nonneg hD.le hs)
  have hj : (j : ℝ) ≤ D * t := Nat.floor_le (mul_nonneg hD.le (hs.trans hst.le))
  have hj' : D * t - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
  have hijR : (i : ℝ) ≤ j := by nlinarith only [hi', hj', hlo, hN₂]
  have hij : i ≤ j := by exact_mod_cast hijR
  have hjD : (j : ℝ) ≤ (2 : ℝ) ^ m := by
    change (j : ℝ) ≤ D
    calc
      (j : ℝ) ≤ D * t := hj
      _ ≤ D := mul_le_of_le_one_right hD.le ht
  have hcount : (j : ℝ) - (i : ℝ) ≤ 2 * (N : ℝ) := by
    nlinarith only [hj, hi, hhi]
  rw [← Nat.cast_sub hij] at hcount
  have hstep : 1 / D ≤ (t - s) / (N : ℝ) := by
    rw [div_le_div_iff₀ hD hNpos, one_mul]
    simpa only [mul_comm] using hlo
  refine ⟨m, i, j, hij, by exact_mod_cast hjD, by exact_mod_cast hcount, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hD).mpr
    simpa only [mul_comm] using hi
  · apply (div_le_iff₀ hD).mpr
    simpa only [mul_comm] using hj
  · apply le_trans _ hstep
    rw [le_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith only [hi', show s * D = D * s from mul_comm _ _]
  · apply le_trans _ hstep
    rw [le_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith only [hj', show t * D = D * t from mul_comm _ _]

section

variable {Ω M : Type*} [MetricSpace M] {X : Ω → ℝ → M} {α C B D : ℝ}
  {N : ℕ} {ω : Ω}

lemma loss_small (ha : 0 < α) : Tendsto (loss α) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  simpa only [loss, Real.zero_rpow ha.ne', mul_zero] using!
    (h.rpow_const (Or.inr ha.le)).const_mul (2 : ℝ)

lemma good_mono (h : B ≤ C) : good X α B ⊆ good X α C := by
  intro w hw s t hs hst ht
  exact (hw s t hs hst ht).trans (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (sub_nonneg.mpr hst) _))

lemma good_test (N L : ℕ) : good X α C ⊆ tests X α N C L := by
  intro w hw m _ i j hij hj _
  apply hw
  · unfold tick
    positivity
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  · unfold tick
    rw [div_le_one (by positivity)]
    exact_mod_cast hj

lemma improve (ha : 0 < α) (hn : 2 ≤ N) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hb : ω ∈ good X α B) (h : ∀ L, ω ∈ tests X α N D L) :
    ω ∈ good X α (D + loss α N * B) := by
  intro s t hs hst ht
  rcases hst.eq_or_lt with heq|hlt
  · subst t
    simp [Real.zero_rpow ha.ne']
  obtain ⟨m, i, j, hij, hj, hgap, hsi, hjt, hleft, hright⟩ := choose_mesh N hn hs hlt ht
  let u := tick m i
  let v := tick m j
  have hsu : s ≤ u := hsi
  have hvt : v ≤ t := hjt
  have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have h₁ : dist (X ω s) (X ω u) ≤ B * ((t - s) / N) ^ α :=
    (hb s u hs hsu ((huv.trans hvt).trans ht)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hsu) hleft ha.le) hB)
  have h₂ : dist (X ω u) (X ω v) ≤ D * (t - s) ^ α :=
    (h m m le_rfl i j hij hj hgap).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr huv)
        (sub_le_sub hvt hsu) ha.le) hD)
  have h₃ : dist (X ω v) (X ω t) ≤ B * ((t - s) / N) ^ α :=
    (hb v t ((hs.trans hsu).trans huv) hvt ht).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hvt) hright ha.le) hB)
  refine (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
  rw [loss, Real.div_rpow (sub_nonneg.mpr hst) (by positivity),
    Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  ring

/-- Repeated refinement removes the unknown path-dependent constant B. -/
lemma tests_good (ha : 0 < α) (hn : 2 ≤ N) (hq : loss α N < 1) (hc : 0 ≤ C)
    (hpath : ∀ w, ∃ B, 0 ≤ B ∧ w ∈ good X α B) :
    (⋂ L, tests X α N ((1 - loss α N) * C) L) ⊆ good X α C := by
  intro w hw
  obtain ⟨B, hB, hb⟩ := hpath w
  have hp : 0 ≤ loss α N := by unfold loss; positivity
  have iter (k : ℕ) : w ∈ good X α (C + loss α N ^ k * B) := by
    induction k with
    | zero => exact good_mono (by simpa using hc) hb
    | succ k ih =>
      rw [show C + loss α N ^ (k + 1) * B =
        (1 - loss α N) * C + loss α N * (C + loss α N ^ k * B) by ring]
      exact improve ha hn (mul_nonneg (sub_nonneg.mpr hq.le) hc)
        (by positivity) ih (mem_iInter.mp hw)
  intro s t hs hst ht
  have lim : Tendsto (fun k : ℕ => (C + loss α N ^ k * B) * (t - s) ^ α)
      atTop (𝓝 (C * (t - s) ^ α)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := C) |>.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).mul_const B)).mul_const ((t - s) ^ α)
  exact ge_of_tendsto lim (Eventually.of_forall fun k => iter k s t hs hst ht)

lemma depth (X : Ω → ℝ → M) (α : ℝ) (N : ℕ) (C : ℝ) :
    Antitone (tests X α N C) :=
  fun _ _ h _ hw m hm => hw m (hm.trans h)

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

lemma meas_tests (hX : ∀ t, Continuous (fun w => X w t)) (α : ℝ) (N : ℕ) (C : ℝ)
    (L : ℕ) : MeasurableSet (tests X α N C L) := by
  simp only [tests, ofPred_forall]
  apply IsClosed.measurableSet
  repeat' (apply isClosed_iInter; intro)
  exact isClosed_le ((hX _).dist (hX _)) continuous_const

lemma meas_good (hX : ∀ t, Continuous (fun w => X w t)) (α C : ℝ) :
    MeasurableSet (good X α C) := by
  simp only [good, ofPred_forall]
  apply IsClosed.measurableSet
  repeat' (apply isClosed_iInter; intro)
  exact isClosed_le ((hX _).dist (hX _)) continuous_const

lemma tail_zero (μ : Measure Ω) [IsFiniteMeasure μ] (hX : ∀ t, Continuous (fun w => X w t))
    (hpath : ∀ w, ∃ B, 0 ≤ B ∧ w ∈ good X α B) :
    Tendsto (fun C : ℝ => μ (good X α C)ᶜ) atTop (𝓝 0) := by
  let s := fun C : ℝ => (good X α C)ᶜ
  have hmono : Antitone s := fun _ _ h => compl_subset_compl.mpr (good_mono h)
  have hempty : (⋂ C, s C) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    obtain ⟨B, -, hb⟩ := hpath w
    exact mem_iInter.mp h B hb
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun C => (meas_good hX α C).compl.nullMeasurableSet) hmono ⟨0, measure_ne_top μ _⟩
  rw [hempty, measure_empty] at ht
  exact ht
end

end OMA.S_mo_337325

open OMA.S_mo_337325

theorem OMA.solution : type_of% @OMA.S_mo_337325.main := by
  intro α ha _
  refine ⟨loss_small ha, ?_⟩
  intro Ω M _ _ _ _ μ _ X hX hpath N hn hq
  have upper (D : ℝ) : (⨆ L, μ (tests X α N D L)ᶜ) ≤ μ (good X α D)ᶜ :=
    iSup_le fun L => measure_mono (compl_subset_compl.mpr (good_test N L))
  constructor
  · intro C hc
    let D := (1 - loss α N) * C
    have hsub : (⋂ L, tests X α N D L) ⊆ good X α C := tests_good ha hn hq hc hpath
    refine ⟨?_, le_iInf (fun L => measure_mono (good_test N L)), upper C, ?_⟩
    · have h := (depth X α N D).measure_iInter (μ := μ)
        (fun L => (meas_tests hX α N D L).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
      exact h.ge.trans (measure_mono hsub)
    · have hinc : Monotone (fun L => (tests X α N D L)ᶜ) :=
        fun _ _ h => compl_subset_compl.mpr (depth X α N D h)
      have h := measure_mono (μ := μ) (compl_subset_compl.mpr hsub)
      rw [compl_iInter] at h
      exact h.trans_eq (hinc.measure_iUnion (μ := μ))
  · have ht := (tail_zero μ hX hpath).comp
      ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop (sub_pos.mpr hq))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun _ => upper _)
