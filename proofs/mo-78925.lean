import OMAStatements.S_mo_78925
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set ProbabilityTheory OMA.S_mo_78925
open scoped ENNReal Topology Function

theorem OMA.solution : type_of% @OMA.S_mo_78925.main := by
  intro ν _
  constructor
  · intro Ω _ P _ T hm start good law ind t ht
    let B : Set (ℝ × ℝ) := {p | (0 ≤ p.1 ∧ p.1 ≤ t) ∧ t-p.1 < p.2}
    have mb : MeasurableSet B :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)).inter
        (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
    have section_eq (s : ℝ) : ν (Prod.mk s ⁻¹' B) = kernel ν t s := by
      by_cases h : 0 ≤ s ∧ s ≤ t
      · have eq : Prod.mk s ⁻¹' B = Ioi (t-s) := by ext y; simp [B,h]
        rw [eq,kernel,if_pos h]
      · have eq : Prod.mk s ⁻¹' B = ∅ := by ext y; simp only [mem_preimage,B,mem_ofPred_eq,h,
            false_and,notMem_empty]
        rw [eq,kernel,if_neg h,measure_empty]
    let E := fun n : ℕ => {ω | T n ω ≤ t ∧ t < T (n+1) ω}
    have me (n : ℕ) : MeasurableSet (E n) :=
      (measurableSet_le (hm n) measurable_const).inter
        (measurableSet_lt measurable_const (hm _))
    let A := {ω | StrictMono (fun n => T n ω) ∧ Tendsto (fun n => T n ω) atTop atTop}
    have term (n : ℕ) : (∫⁻ s, kernel ν t s ∂P.map (T n)) = P (E n ∩ A) := by
      let L := fun ω => T (n+1) ω - T n ω
      have ml : Measurable L := (hm _).sub (hm _)
      have map : P.map (fun ω => (T n ω,L ω)) = (P.map (T n)).prod ν := by
        rw [(ind n).map_prod_eq_prod_map_map (hm n).aemeasurable ml.aemeasurable,law n]
      rw [← show (P.map (T n)).prod ν B = ∫⁻ s, kernel ν t s ∂P.map (T n) by
        rw [Measure.prod_apply mb]; simp_rw [section_eq],← map,
        Measure.map_apply ((hm n).prodMk ml) mb]
      apply measure_congr
      filter_upwards [good] with ω hw
      have nn : 0 ≤ T n ω := (start ω) ▸ hw.1.monotone (Nat.zero_le n)
      have hw' : ω ∈ A := hw
      apply propext
      change ((0 ≤ T n ω ∧ T n ω ≤ t) ∧ t-T n ω < T (n+1) ω - T n ω) ↔
        ((T n ω ≤ t ∧ t < T (n+1) ω) ∧ ω ∈ A)
      simp only [nn,true_and,sub_lt_sub_iff_right,hw',and_true]
    have disj : Pairwise (Disjoint on (fun n => E n ∩ A)) := by
      have left (i j : ℕ) (h : i < j) : Disjoint (E i ∩ A) (E j ∩ A) := by
        rw [disjoint_left]
        intro ω hi hj
        exact hi.1.2.not_ge ((hi.2.1.monotone h).trans hj.1.1)
      intro i j h
      rcases h.lt_or_gt with lt|lt
      · exact left i j lt
      · exact (left j i lt).symm
    rw [lintegral_sum_measure]
    simp_rw [term]
    have same (n : ℕ) : P (E n ∩ A) = P (E n) := by
      apply measure_congr
      filter_upwards [good] with ω hw
      exact propext (and_iff_left (show ω ∈ A from hw))
    have full : (⋃ n, E n) =ᵐ[P] univ := by
      filter_upwards [good] with ω hw
      have ex : ∃ n, t < T n ω := (hw.2.eventually (eventually_gt_atTop t)).exists
      have hn : Nat.find ex ≠ 0 := by
        intro h
        have hlt := Nat.find_spec ex
        rw [h,start] at hlt
        exact ht.not_gt hlt
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have lo := Nat.find_min ex (show k < Nat.find ex by omega)
      have hi := Nat.find_spec ex
      rw [hk] at hi
      exact propext ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨k,le_of_not_gt lo,hi⟩⟩
    have ad : Pairwise (AEDisjoint P on E) := by
      intro i j hij
      have eq (k : ℕ) : E k =ᵐ[P] (E k ∩ A : Set Ω) := by
        filter_upwards [good] with ω hw
        exact propext (and_iff_left (show ω ∈ A from hw)).symm
      exact (disj hij).aedisjoint.congr (eq i) (eq j)
    simp_rw [same]
    rw [← measure_iUnion₀ ad (fun n => (me n).nullMeasurableSet),measure_congr full,
      measure_univ]
  · intro U fin sol
    have upper (t : ℝ) (ht : 0 < t) : 1 ≤ U (Icc 0 t) := by
      rw [← sol t ht, ← lintegral_indicator_one measurableSet_Icc]
      apply lintegral_mono
      intro x
      by_cases h : x ∈ Icc (0 : ℝ) t
      · rw [indicator_of_mem h,kernel,if_pos (show 0 ≤ x ∧ x ≤ t from h)]
        exact prob_le_one
      · rw [indicator_of_notMem h,kernel,if_neg (show ¬(0 ≤ x ∧ x ≤ t) from h)]
    let t := fun n : ℕ => 1 / ((n : ℝ)+1)
    have anti : Antitone (fun n => Icc 0 (t n)) := by
      intro i j hij
      apply Icc_subset_Icc le_rfl
      exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hij) _)
    have zero : (⋂ n, Icc 0 (t n)) = {0} := by
      ext x
      rw [mem_iInter,mem_singleton_iff]
      constructor
      · intro hx
        exact le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
          (fun n => (hx n).2)) (hx 0).1
      · rintro rfl n
        exact ⟨le_rfl,by unfold t; positivity⟩
    have lim := tendsto_measure_iInter_atTop (μ := U)
      (fun _ => measurableSet_Icc.nullMeasurableSet) anti ⟨0,by simpa [t] using fin⟩
    rw [zero] at lim
    exact ge_of_tendsto' lim (fun n => upper _ (by unfold t; positivity))
