import OMAStatements.S_mo_225017

namespace OMA.X_mo_225017
open MeasureTheory Set Filter Topology OMA.S_mo_225017

/-- The n-th rational clamped into the interval from 0 to d. -/
noncomputable def c (φ : ℕ → ℚ) (d : ℝ) (n : ℕ) : ℝ := max 0 (min d (φ n : ℝ))

theorem c_mem (φ : ℕ → ℚ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : c φ d n ∈ Icc (0 : ℝ) d := by
  unfold c
  exact ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩

noncomputable def FN (φ : ℕ → ℚ) (d : ℝ) (N : ℕ) : Finset ℝ :=
  insert d ((Finset.range (N + 1)).image (c φ d))

theorem FN_mem (φ : ℕ → ℚ) {d : ℝ} (hd : 0 ≤ d) (N : ℕ) (u : ℝ) (hu : u ∈ FN φ d N) :
    u ∈ Icc (0 : ℝ) d := by
  simp only [FN, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
  rcases hu with rfl | ⟨n, -, rfl⟩
  · exact ⟨hd, le_refl _⟩
  · exact c_mem φ hd n

/-- The shifted stay set. -/
def G {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) : Set Ω :=
  {w | ∀ u ∈ Icc 0 d, X (a + u) w = i}

theorem iInter_cyl {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (φ : ℕ → ℚ)
    (hφ : Function.Surjective φ)
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    ⋂ N, cyl X a (FN φ d N) (fun _ => i) = G X i a d := by
  ext w
  simp only [mem_iInter, cyl, mem_setOf_eq, G]
  constructor
  · intro h u hu
    rcases eq_or_lt_of_le hu.2 with hud | hud
    · rw [hud]
      exact h 0 d (Finset.mem_insert_self _ _)
    · obtain ⟨b, hb, hconst⟩ := hrc w (a + u) (by linarith [hu.1])
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show u < min (b - a) d from lt_min (by linarith) hud)
      obtain ⟨n, hn⟩ := hφ q
      have hqd : (q : ℝ) < d := lt_of_lt_of_le hq2 (min_le_right _ _)
      have hqb : (q : ℝ) < b - a := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hc : c φ d n = q := by
        unfold c
        rw [hn, min_eq_right hqd.le, max_eq_right (by linarith [hu.1])]
      have h1 := h n (c φ d n) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n))))
      rw [hc] at h1
      have h2 := hconst (a + q) ⟨by linarith, by linarith⟩
      rw [← h2]
      exact h1
  · intro h N u hu
    exact h u (FN_mem φ hd N u hu)

theorem cyl_anti {Ω E : Type*} (X : ℝ → Ω → E) (φ : ℕ → ℚ) (a d : ℝ) (f : ℝ → E) :
    Antitone (fun N => cyl X a (FN φ d N) f) := by
  intro N N' hNN' w hw u hu
  apply hw
  exact Finset.insert_subset_insert _
    (Finset.image_subset_image (Finset.range_mono (by omega))) hu

theorem meas_cyl {Ω E : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → E)
    (hm : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j}) (a : ℝ) (ha : 0 ≤ a) (F : Finset ℝ)
    (hF : ∀ u ∈ F, 0 ≤ u) (f : ℝ → E) : MeasurableSet (cyl X a F f) := by
  have : cyl X a F f = ⋂ u ∈ F, {w | X (a + u) w = f u} := by
    ext w
    simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter F
    (fun u hu => hm (a + u) (by have := hF u hu; linarith) (f u))

end OMA.X_mo_225017

open MeasureTheory Set Filter Topology OMA.S_mo_225017 OMA.X_mo_225017 in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hm hrc q hq s hs t ht
  obtain ⟨φ, hφ⟩ := exists_surjective_nat ℚ
  have hstay : ∀ d, stay X i d = G X i 0 d := by
    intro d
    ext w
    simp [stay, G]
  have hsplit : stay X i (s + t) = G X i 0 s ∩ G X i s t := by
    ext w
    simp only [stay, G, mem_setOf_eq, mem_inter_iff, zero_add]
    constructor
    · intro h
      exact ⟨fun u hu => h u ⟨hu.1, by linarith [hu.2]⟩,
        fun u hu => h (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    · rintro ⟨h1, h2⟩ u hu
      rcases le_total u s with hus | hus
      · exact h1 u ⟨hu.1, hus⟩
      · have := h2 (u - s) ⟨by linarith, by linarith [hu.2]⟩
        rwa [add_sub_cancel] at this
  have hmeas : ∀ a d, 0 ≤ a → 0 ≤ d → ∀ N,
      MeasurableSet (cyl X a (FN φ d N) (fun _ => i)) := by
    intro a d ha hd N
    exact meas_cyl X hm a ha _ (fun u hu => (FN_mem φ hd N u hu).1) _
  -- the transition weight for constant futures is the cylinder probability
  have hqB : ∀ B : Finset ℝ, (∀ v ∈ B, 0 ≤ v) →
      q i B (fun _ => i) = P (cyl X 0 B (fun _ => i)) := by
    intro B hB
    have h1 := hq 0 le_rfl {0} B (fun _ => i) (fun _ => i) (by simp) (by simp) hB
    have hS : cyl X 0 ({0} : Finset ℝ) (fun _ => i) = {w | X 0 w = i} := by
      ext w
      simp [cyl]
    have hfull : P (cyl X 0 ({0} : Finset ℝ) (fun _ => i))ᶜ = 0 := by
      rw [hS]
      exact h0
    have hone : P (cyl X 0 ({0} : Finset ℝ) (fun _ => i)) = 1 := by
      rw [← prob_compl_eq_zero_iff]
      · exact hfull
      · rw [hS]
        exact hm 0 le_rfl i
    rw [hone, one_mul, inter_comm,
      measure_inter_conull' (measure_mono_null (sdiff_subset_compl _ _) hfull)] at h1
    exact h1.symm
  have hprod : ∀ N, P (cyl X 0 (FN φ s N) (fun _ => i) ∩ cyl X s (FN φ t N) (fun _ => i)) =
      P (cyl X 0 (FN φ s N) (fun _ => i)) * P (cyl X 0 (FN φ t N) (fun _ => i)) := by
    intro N
    have h1 := hq s hs (FN φ s N) (FN φ t N) (fun _ => i) (fun _ => i)
      (Finset.mem_insert_self _ _) (FN_mem φ hs N) (fun v hv => (FN_mem φ ht N v hv).1)
    rw [h1, hqB _ (fun v hv => (FN_mem φ ht N v hv).1)]
  -- limits
  have lim1 : Tendsto (fun N => P (cyl X 0 (FN φ s N) (fun _ => i))) atTop
      (𝓝 (P (G X i 0 s))) := by
    rw [← iInter_cyl X i φ hφ hrc 0 s le_rfl hs]
    exact tendsto_measure_iInter_atTop (fun N => (hmeas 0 s le_rfl hs N).nullMeasurableSet)
      (cyl_anti X φ 0 s _) ⟨0, measure_ne_top _ _⟩
  have lim2 : Tendsto (fun N => P (cyl X 0 (FN φ t N) (fun _ => i))) atTop
      (𝓝 (P (G X i 0 t))) := by
    rw [← iInter_cyl X i φ hφ hrc 0 t le_rfl ht]
    exact tendsto_measure_iInter_atTop (fun N => (hmeas 0 t le_rfl ht N).nullMeasurableSet)
      (cyl_anti X φ 0 t _) ⟨0, measure_ne_top _ _⟩
  have lim3 : Tendsto (fun N => P (cyl X 0 (FN φ s N) (fun _ => i) ∩
      cyl X s (FN φ t N) (fun _ => i))) atTop (𝓝 (P (G X i 0 s ∩ G X i s t))) := by
    rw [← iInter_cyl X i φ hφ hrc 0 s le_rfl hs, ← iInter_cyl X i φ hφ hrc s t hs ht,
      ← iInter_inter_distrib]
    exact tendsto_measure_iInter_atTop
      (fun N => ((hmeas 0 s le_rfl hs N).inter (hmeas s t hs ht N)).nullMeasurableSet)
      (fun N N' h => inter_subset_inter (cyl_anti X φ 0 s _ h) (cyl_anti X φ s t _ h))
      ⟨0, measure_ne_top _ _⟩
  have lim4 := ENNReal.Tendsto.mul lim1 (Or.inr (measure_ne_top _ _)) lim2
    (Or.inr (measure_ne_top _ _))
  rw [hsplit, hstay s, hstay t]
  refine tendsto_nhds_unique lim3 ?_
  refine lim4.congr ?_
  intro N
  exact (hprod N).symm
