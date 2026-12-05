import OMAStatements.S_mo_225017
import Mathlib

/-!
The Markov identity at time 0 shows that `q i B g` is the probability of the cylinder `B`.
Each holding event is a countable decreasing intersection of finite cylinders (rational
times, using right continuity), and so is the holding event over `[0, s+t]`, split at `s`.
The Markov identity factorises the finite cylinders, and continuity from above passes to
the limit.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hmeas hrc q hq s hs t ht
  have cyl_def : ∀ (a : ℝ) (F : Finset ℝ) (f : ℝ → E) (w : Ω),
      w ∈ OMA.S_mo_225017.cyl X a F f ↔ ∀ u ∈ F, X (a + u) w = f u := fun _ _ _ _ => Iff.rfl
  have stay_def : ∀ (d : ℝ) (w : Ω),
      w ∈ OMA.S_mo_225017.stay X i d ↔ ∀ u ∈ Set.Icc (0 : ℝ) d, X u w = i := fun _ _ => Iff.rfl
  have step1 : ∀ (B : Finset ℝ) (g : ℝ → E), (∀ v ∈ B, 0 ≤ v) →
      q i B g = P (OMA.S_mo_225017.cyl X 0 B g) := by
    intro B g hB
    have h := hq 0 le_rfl {0} B (fun _ => i) g (Finset.mem_singleton_self 0)
      (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact ⟨le_rfl, le_rfl⟩) hB
    have h1 : OMA.S_mo_225017.cyl X 0 {0} (fun _ => i) =ᵐ[P] (Set.univ : Set Ω) := by
      rw [Filter.eventuallyEq_univ]
      filter_upwards [h0] with w hw
      refine (cyl_def _ _ _ _).2 fun u hu => ?_
      rw [Finset.mem_singleton.1 hu, add_zero]
      exact hw
    rw [measure_congr (h1.inter (Filter.EventuallyEq.refl (ae P) (OMA.S_mo_225017.cyl X 0 B g))), measure_congr h1, Set.univ_inter,
      measure_univ, one_mul] at h
    exact h.symm
  obtain ⟨r, hr⟩ := exists_surjective_nat ℚ
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℕ → Finset ℝ, ∀ d n,
      A d n = insert d ((Finset.range n).image (fun k => max 0 (min d (r k : ℝ)))) :=
    ⟨_, fun _ _ => rfl⟩
  have hA_mem : ∀ d, 0 ≤ d → ∀ n, ∀ u ∈ A d n, u ∈ Set.Icc 0 d := by
    intro d hd n u hu
    rw [hA] at hu
    rcases Finset.mem_insert.1 hu with h | h
    · rw [h]
      exact ⟨hd, le_rfl⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨le_max_left _ _, max_le hd (min_le_left _ _)⟩
  have hA_self : ∀ d n, d ∈ A d n := by
    intro d n
    rw [hA]
    exact Finset.mem_insert_self _ _
  have hA_mono : ∀ d, Monotone (A d) := by
    intro d m n hmn
    rw [hA, hA]
    exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))
  have key : ∀ a d, 0 ≤ a → 0 ≤ d → ∀ w,
      (∀ n, w ∈ OMA.S_mo_225017.cyl X a (A d n) (fun _ => i)) ↔
        ∀ u ∈ Set.Icc 0 d, X (a + u) w = i := by
    intro a d ha hd w
    constructor
    · intro hw u hu
      rcases eq_or_lt_of_le hu.2 with hud | hud
      · rw [hud]
        exact (cyl_def _ _ _ _).1 (hw 0) d (hA_self d 0)
      · obtain ⟨b, hb, hbv⟩ := hrc w (a + u) (add_nonneg ha hu.1)
        obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (lt_min hud (show u < b - a by linarith))
        obtain ⟨m, hm⟩ := hr ρ
        have hρd : (ρ : ℝ) ≤ d := le_of_lt (lt_of_lt_of_le hρ2 (min_le_left _ _))
        have hρb : (ρ : ℝ) < b - a := lt_of_lt_of_le hρ2 (min_le_right _ _)
        have hc : max 0 (min d (r m : ℝ)) = ρ := by
          rw [hm, min_eq_right hρd, max_eq_right (by linarith [hu.1])]
        have hmem : (ρ : ℝ) ∈ A d (m + 1) := by
          rw [hA]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_self m), hc⟩)
        have h1 : X (a + ρ) w = i := (cyl_def _ _ _ _).1 (hw (m + 1)) ρ hmem
        have h2 := hbv (a + ρ) ⟨by linarith, by linarith⟩
        rw [← h2]
        exact h1
    · intro hw n
      exact (cyl_def _ _ _ _).2 fun u hu => hw u (hA_mem d hd n u hu)
  have hmc : ∀ a (F : Finset ℝ) (f : ℝ → E), 0 ≤ a → (∀ u ∈ F, 0 ≤ u) →
      MeasurableSet (OMA.S_mo_225017.cyl X a F f) := by
    intro a F f ha hF
    have : OMA.S_mo_225017.cyl X a F f = ⋂ u ∈ F, {w | X (a + u) w = f u} := by
      ext w
      rw [cyl_def, Set.mem_iInter₂]
      rfl
    rw [this]
    exact Finset.measurableSet_biInter F fun u hu => hmeas (a + u) (add_nonneg ha (hF u hu)) (f u)
  have hmA : ∀ a d n, 0 ≤ a → 0 ≤ d →
      MeasurableSet (OMA.S_mo_225017.cyl X a (A d n) (fun _ => i)) :=
    fun a d n ha hd => hmc a _ _ ha fun u hu => (hA_mem d hd n u hu).1
  have hAnti : ∀ a d, Antitone (fun n => OMA.S_mo_225017.cyl X a (A d n) (fun _ => i)) := by
    intro a d m n hmn w hw
    exact (cyl_def _ _ _ _).2 fun u hu => (cyl_def _ _ _ _).1 hw u (hA_mono d hmn hu)
  have hstay : ∀ d, 0 ≤ d →
      OMA.S_mo_225017.stay X i d = ⋂ n, OMA.S_mo_225017.cyl X 0 (A d n) (fun _ => i) := by
    intro d hd
    ext w
    rw [Set.mem_iInter, key 0 d le_rfl hd w, stay_def]
    simp only [zero_add]
  have hG : OMA.S_mo_225017.stay X i (s + t) = ⋂ n, (OMA.S_mo_225017.cyl X 0 (A s n) (fun _ => i)
      ∩ OMA.S_mo_225017.cyl X s (A t n) (fun _ => i)) := by
    ext w
    rw [Set.mem_iInter, stay_def]
    simp only [Set.mem_inter_iff, forall_and]
    rw [key 0 s le_rfl hs w, key s t hs ht w]
    constructor
    · intro hw
      refine ⟨fun u hu => ?_, fun u hu => hw _ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
      rw [zero_add]
      exact hw u ⟨hu.1, by linarith [hu.2]⟩
    · rintro ⟨h1, h2⟩ u hu
      rcases le_or_gt u s with hus | hus
      · have h3 := h1 u ⟨hu.1, hus⟩
        rwa [zero_add] at h3
      · have h3 := h2 (u - s) ⟨by linarith, by linarith [hu.2]⟩
        have e : s + (u - s) = u := by ring
        rwa [e] at h3
  have lim : ∀ d, 0 ≤ d → Tendsto (fun n => P (OMA.S_mo_225017.cyl X 0 (A d n) (fun _ => i)))
      atTop (𝓝 (P (OMA.S_mo_225017.stay X i d))) := by
    intro d hd
    rw [hstay d hd]
    exact tendsto_measure_iInter_atTop (fun n => (hmA 0 d n le_rfl hd).nullMeasurableSet)
      (hAnti 0 d) ⟨0, measure_ne_top P _⟩
  have hlimG : Tendsto (fun n => P (OMA.S_mo_225017.cyl X 0 (A s n) (fun _ => i)
      ∩ OMA.S_mo_225017.cyl X s (A t n) (fun _ => i))) atTop
      (𝓝 (P (OMA.S_mo_225017.stay X i (s + t)))) := by
    rw [hG]
    exact tendsto_measure_iInter_atTop
      (fun n => ((hmA 0 s n le_rfl hs).inter (hmA s t n hs ht)).nullMeasurableSet)
      (fun m n hmn => Set.inter_subset_inter (hAnti 0 s hmn) (hAnti s t hmn))
      ⟨0, measure_ne_top P _⟩
  have heq : ∀ n, P (OMA.S_mo_225017.cyl X 0 (A s n) (fun _ => i)
      ∩ OMA.S_mo_225017.cyl X s (A t n) (fun _ => i)) =
      P (OMA.S_mo_225017.cyl X 0 (A s n) (fun _ => i)) *
        P (OMA.S_mo_225017.cyl X 0 (A t n) (fun _ => i)) := by
    intro n
    rw [hq s hs (A s n) (A t n) (fun _ => i) (fun _ => i) (hA_self s n) (hA_mem s hs n)
      (fun u hu => (hA_mem t ht n u hu).1)]
    congr 1
    exact step1 _ _ (fun u hu => (hA_mem t ht n u hu).1)
  have hprod := ENNReal.Tendsto.mul (lim s hs) (Or.inr (measure_ne_top P _)) (lim t ht)
    (Or.inr (measure_ne_top P _))
  exact tendsto_nhds_unique hlimG (hprod.congr fun n => (heq n).symm)
