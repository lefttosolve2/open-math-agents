import OMAStatements.S_mo_225017
import Mathlib

open MeasureTheory Set Filter Topology

namespace MO225017

open OMA.S_mo_225017

/-- Nested finite sets of times in `[0,d]`, containing `d`, whose union is dense in `[0,d]`. -/
noncomputable def G (d : ℝ) (n : ℕ) : Finset ℝ :=
  insert d ((Finset.range n).image (fun k => max 0 (min d (TopologicalSpace.denseSeq ℝ k))))

lemma G_mono (d : ℝ) : Monotone (G d) := by
  intro m n hmn
  unfold G
  exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))

lemma G_mem_Icc {d : ℝ} (hd : 0 ≤ d) {n : ℕ} {u : ℝ} (hu : u ∈ G d n) : u ∈ Icc 0 d := by
  unfold G at hu
  rw [Finset.mem_insert] at hu
  rcases hu with hu | hu
  · rw [hu]
    exact ⟨hd, le_refl _⟩
  · rw [Finset.mem_image] at hu
    obtain ⟨k, -, hk⟩ := hu
    rw [← hk]
    exact ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩

lemma self_mem_G (d : ℝ) (n : ℕ) : d ∈ G d n := by
  unfold G
  exact Finset.mem_insert_self _ _

/-- The path stays at `i` on the time interval `[a, a+d]`. -/
def stay' {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) : Set Ω :=
  {w | ∀ u ∈ Icc 0 d, X (a+u) w = i}

lemma stay'_eq {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w) :
    stay' X i a d = ⋂ n, cyl X a (G d n) (fun _ => i) := by
  ext w
  simp only [stay', cyl, mem_setOf_eq, mem_iInter]
  constructor
  · intro h n u hu
    exact h u (G_mem_Icc hd hu)
  · intro h u hu
    rcases eq_or_lt_of_le hu.2 with heq | hlt
    · rw [heq]
      exact h 0 d (self_mem_G d 0)
    · obtain ⟨b, hb, hb'⟩ := hrc w (a + u) (add_nonneg ha hu.1)
      have hne : (Ioo u (min (b - a) d)).Nonempty := by
        rw [nonempty_Ioo]
        exact lt_min (by linarith) hlt
      obtain ⟨k, hk⟩ :=
        (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo hne
      have hk1 : u < TopologicalSpace.denseSeq ℝ k := hk.1
      have hk2 : TopologicalSpace.denseSeq ℝ k < b - a := lt_of_lt_of_le hk.2 (min_le_left _ _)
      have hk3 : TopologicalSpace.denseSeq ℝ k < d := lt_of_lt_of_le hk.2 (min_le_right _ _)
      have hmem : TopologicalSpace.denseSeq ℝ k ∈ G d (k+1) := by
        unfold G
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), ?_⟩
        rw [min_eq_right hk3.le, max_eq_right (by linarith [hu.1])]
      have h1 := h (k+1) _ hmem
      have h2 := hb' (a + TopologicalSpace.denseSeq ℝ k) ⟨by linarith, by linarith⟩
      rw [← h2, h1]

lemma cyl_meas {Ω E : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → E)
    (hmeas : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j}) (a : ℝ) (ha : 0 ≤ a) (F : Finset ℝ)
    (hF : ∀ u ∈ F, 0 ≤ u) (f : ℝ → E) : MeasurableSet (cyl X a F f) := by
  have h : cyl X a F f = ⋂ u ∈ F, {w | X (a+u) w = f u} := by
    ext w
    simp [cyl]
  rw [h]
  exact Finset.measurableSet_biInter F
    (fun u hu => hmeas (a+u) (add_nonneg ha (hF u hu)) (f u))

lemma cyl_anti {Ω E : Type*} (X : ℝ → Ω → E) (a : ℝ) (f : ℝ → E) {F F' : Finset ℝ}
    (h : F ⊆ F') : cyl X a F' f ⊆ cyl X a F f :=
  fun _ hw u hu => hw u (h hu)

end MO225017

open MO225017 OMA.S_mo_225017 in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hmeas hrc q hq s hs t ht
  -- Step 1: the kernel at state `i` is the cylinder probability from time 0.
  have hqi : ∀ (B : Finset ℝ) (g : ℝ → E), (∀ v ∈ B, 0 ≤ v) → q i B g = P (cyl X 0 B g) := by
    intro B g hB
    have h1 := hq 0 le_rfl {0} B (fun _ => i) g (Finset.mem_singleton_self 0)
      (fun u hu => by
        rw [Finset.mem_singleton] at hu
        rw [hu]
        exact ⟨le_rfl, le_rfl⟩) hB
    have hc : cyl X 0 {0} (fun _ => i) =ᵐ[P] (univ : Set Ω) := by
      rw [ae_eq_univ]
      have h : (cyl X 0 {0} (fun _ => i))ᶜ = {w | ¬ X 0 w = i} := by
        ext w
        simp [cyl]
      rw [h]
      exact ae_iff.1 h0
    have h2 : P (cyl X 0 {0} (fun _ => i)) = 1 := by
      rw [measure_congr hc, measure_univ]
    have h3 : P (cyl X 0 {0} (fun _ => i) ∩ cyl X 0 B g) = P (cyl X 0 B g) := by
      apply measure_congr
      have h := hc.inter (ae_eq_refl (cyl X 0 B g))
      rwa [univ_inter] at h
    rw [h3, h2, one_mul] at h1
    exact h1.symm
  -- Step 2: `stay` as a countable decreasing intersection of cylinders.
  have hstay : ∀ d, 0 ≤ d → stay X i d = ⋂ n, cyl X 0 (G d n) (fun _ => i) := by
    intro d hd
    rw [← stay'_eq X i 0 d le_rfl hd hrc]
    ext w
    simp [stay, stay']
  have hsplit : stay X i (s+t) = stay X i s ∩ stay' X i s t := by
    ext w
    simp only [stay, stay', mem_setOf_eq, mem_inter_iff, mem_Icc]
    constructor
    · intro h
      exact ⟨fun u hu => h u ⟨hu.1, by linarith [hu.2]⟩,
        fun v hv => h (s+v) ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    · rintro ⟨h1, h2⟩ u hu
      by_cases hus : u ≤ s
      · exact h1 u ⟨hu.1, hus⟩
      · have h := h2 (u - s) ⟨by linarith, by linarith [hu.2]⟩
        simpa using h
  have hm0 : ∀ d, 0 ≤ d → ∀ n, MeasurableSet (cyl X 0 (G d n) (fun _ => i)) :=
    fun d hd n => cyl_meas X hmeas 0 le_rfl _ (fun u hu => (G_mem_Icc hd hu).1) _
  have hms : ∀ n, MeasurableSet (cyl X s (G t n) (fun _ => i)) :=
    fun n => cyl_meas X hmeas s hs _ (fun u hu => (G_mem_Icc ht hu).1) _
  -- Step 3: continuity from above.
  have hlim : ∀ d, 0 ≤ d →
      Tendsto (fun n => P (cyl X 0 (G d n) (fun _ => i))) atTop (𝓝 (P (stay X i d))) := by
    intro d hd
    rw [hstay d hd]
    exact tendsto_measure_iInter_atTop (fun n => (hm0 d hd n).nullMeasurableSet)
      (fun m n hmn => cyl_anti X 0 _ (G_mono d hmn)) ⟨0, measure_ne_top P _⟩
  have hlim2 : Tendsto
      (fun n => P (cyl X 0 (G s n) (fun _ => i) ∩ cyl X s (G t n) (fun _ => i))) atTop
      (𝓝 (P (stay X i (s+t)))) := by
    rw [hsplit, hstay s hs, stay'_eq X i s t hs ht hrc, ← iInter_inter_distrib]
    exact tendsto_measure_iInter_atTop
      (fun n => ((hm0 s hs n).inter (hms n)).nullMeasurableSet)
      (fun m n hmn => inter_subset_inter (cyl_anti X 0 _ (G_mono s hmn))
        (cyl_anti X s _ (G_mono t hmn))) ⟨0, measure_ne_top P _⟩
  -- Step 4: the Markov identity on the approximating cylinders.
  have heq : ∀ n, P (cyl X 0 (G s n) (fun _ => i) ∩ cyl X s (G t n) (fun _ => i))
      = P (cyl X 0 (G s n) (fun _ => i)) * P (cyl X 0 (G t n) (fun _ => i)) := by
    intro n
    have h1 := hq s hs (G s n) (G t n) (fun _ => i) (fun _ => i) (self_mem_G s n)
      (fun u hu => G_mem_Icc hs hu) (fun v hv => (G_mem_Icc ht hv).1)
    have h2 := hqi (G t n) (fun _ => i) (fun v hv => (G_mem_Icc ht hv).1)
    rw [h1]
    show _ * q i _ _ = _
    rw [h2]
  have hlim3 : Tendsto
      (fun n => P (cyl X 0 (G s n) (fun _ => i)) * P (cyl X 0 (G t n) (fun _ => i))) atTop
      (𝓝 (P (stay X i s) * P (stay X i t))) :=
    ENNReal.Tendsto.mul (hlim s hs) (Or.inr (measure_ne_top P _)) (hlim t ht)
      (Or.inr (measure_ne_top P _))
  simp only [heq] at hlim2
  exact tendsto_nhds_unique hlim2 hlim3
