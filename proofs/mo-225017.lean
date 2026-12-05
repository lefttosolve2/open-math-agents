import OMAStatements.S_mo_225017
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_225017

theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  classical
  intro Ω E _ _ P _ X i hi hm hr q hM s hs t ht
  have hqi (B : Finset ℝ) (g : ℝ → E) (hB : ∀ u ∈ B, 0 ≤ u) : q i B g = P (cyl X 0 B g) := by
    let A := cyl X 0 {0} (fun _ => i)
    have hA : ∀ᵐ w ∂P, w ∈ A := by simpa [A, cyl] using hi
    have e : P A = 1 := by
      rw [← MeasureTheory.measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [hA] with w hw
      apply propext
      constructor
      · intro _; trivial
      · intro _; exact hw
    have e' : P (A ∩ cyl X 0 B g) = P (cyl X 0 B g) := by
      apply measure_congr
      filter_upwards [hA] with w hw
      apply propext
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hw,h⟩
    have H := hM 0 le_rfl {0} B (fun _ => i) g (by simp) (by simp) hB
    change P (A ∩ cyl X 0 B g) = P A * q i B g at H
    simpa [e,e'] using H.symm
  let G (d : ℝ) (F : Finset ℚ) := insert d (F.image fun (q : ℚ) => max 0 (min d (q : ℝ)))
  let C (a d : ℝ) (F : Finset ℚ) := cyl X a (G d F) (fun _ => i)
  have bounds {d : ℝ} (hd : 0 ≤ d) (F) : ∀ u ∈ G d F, u ∈ Icc 0 d := by
    intro u hu
    simp only [G, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨q, _, rfl⟩
    · exact ⟨hd, le_rfl⟩
    · exact ⟨le_max_left .., max_le hd (min_le_left ..)⟩
  have meas {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (F) : MeasurableSet (C a d F) := by
    change MeasurableSet {w | ∀ u ∈ G d F, X (a+u) w = i}
    simp only [setOf_forall]
    exact (G d F).finite_toSet.measurableSet_biInter (fun u hu => hm _ (add_nonneg ha (bounds hd F u hu).1) i)
  have anti (a d) : Antitone (C a d) := by
    intro F H h w hw u hu
    apply hw u
    simp only [G, Finset.mem_insert, Finset.mem_image] at hu ⊢
    exact hu.imp_right fun ⟨q,hq,e⟩ => ⟨q,h hq,e⟩
  have eqv {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (w) : (∀ F, w ∈ C a d F) ↔ ∀ u ∈ Icc 0 d, X (a+u) w = i := by
    constructor
    · intro h u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact h ∅ u (Finset.mem_insert_self ..)
      · obtain ⟨b,hb,he⟩ := hr w (a+u) (add_nonneg ha hu.1)
        obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hlt (show u < b-a by linarith))
        obtain ⟨hqd,hqb⟩ := lt_min_iff.mp hq'
        have hmem : (q : ℝ) ∈ G d {q} := by simp [G, min_eq_right hqd.le, max_eq_right (hu.1.trans hq.le)]
        rw [← he (a+q) ⟨by linarith, by linarith⟩]
        exact h {q} q hmem
    · intro h F u hu
      exact h u (bounds hd F u hu)
  have lim {d : ℝ} (hd : 0 ≤ d) : Tendsto (fun F => P (C 0 d F)) atTop (𝓝 (P (stay X i d))) := by
    have e : (⋂ F, C 0 d F) = stay X i d := by ext w; simpa [stay] using (mem_iInter.trans (eqv le_rfl hd w))
    rw [← e]
    exact tendsto_measure_iInter_atTop (fun F => (meas le_rfl hd F).nullMeasurableSet) (anti 0 d) ⟨∅,measure_ne_top P _⟩
  let D := fun F => C 0 s F ∩ C s t F
  have eD : (⋂ F, D F) = stay X i (s+t) := by
    ext w
    simp only [D, mem_iInter, mem_inter_iff, forall_and, eqv le_rfl hs, eqv hs ht, zero_add, stay, mem_setOf_eq]
    constructor
    · intro ⟨h,k⟩ u hu
      by_cases hle : u ≤ s
      · exact h u ⟨hu.1,hle⟩
      · simpa using k (u-s) ⟨by linarith, by linarith [hu.2]⟩
    · intro h
      exact ⟨fun u hu => h u ⟨hu.1,by linarith [hu.2]⟩, fun u hu => h _ ⟨add_nonneg hs hu.1,by linarith [hu.2]⟩⟩
  have L := tendsto_measure_iInter_atTop (μ := P) (s := D) (fun F => ((meas le_rfl hs F).inter (meas hs ht F)).nullMeasurableSet) (fun F H h => inter_subset_inter (anti 0 s h) (anti s t h)) ⟨∅,measure_ne_top P _⟩
  rw [eD] at L
  apply tendsto_nhds_unique L
  have M := ENNReal.Tendsto.mul (lim hs) (Or.inr (measure_ne_top P _)) (lim ht) (Or.inr (measure_ne_top P _))
  apply M.congr
  intro F
  have hB := fun u hu => (bounds ht F u hu).1
  have H := hM s hs (G s F) (G t F) (fun _ => i) (fun _ => i) (Finset.mem_insert_self ..) (bounds hs F) hB
  rw [hqi _ _ hB] at H
  exact H.symm
