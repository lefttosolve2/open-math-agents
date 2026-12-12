import OMAStatements.S_mo_409414
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open MeasureTheory Set OMA.S_mo_409414

theorem OMA.solution : type_of% @OMA.S_mo_409414.main := by
  intro Ω _ P _ G T b d hd hm hc
  let X := fun (ω : Ω) (s : Icc (0 : ℝ) T) => 1 + b * (s : ℝ) + G s ω
  let E := fun k n : ℕ => {ω | ∀ i : Fin n, 1 / ((k : ℝ) + 1) ≤ X ω (d i)}
  have me (k n : ℕ) : MeasurableSet (orthant T b d k n) := by
    unfold orthant
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le measurable_const (measurable_const.add (measurable_pi_apply i))
  have mg (n : ℕ) : Measurable (grid T d G n) :=
    measurable_pi_lambda _ fun i => hm (d i)
  have ant (k : ℕ) : Antitone (E k) := by
    intro n m h ω hω i
    exact hω (Fin.castLE h i)
  have inc : Monotone (fun k => ⋂ n, E k n) := by
    intro k l h ω hω
    refine mem_iInter.mpr fun n i => le_trans ?_ (mem_iInter.mp hω n i)
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) _)
  have eq : {ω | ∀ t ∈ Icc 0 T, 0 < 1 + b*t + G t ω} =ᵐ[P] ⋃ k, ⋂ n, E k n := by
    filter_upwards [hc] with ω hω
    have c : Continuous (X ω) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).add
        (continuousOn_iff_continuous_domRestrict.mp hω)
    apply propext
    constructor
    · intro h
      obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn
        (show (univ : Set (Icc (0 : ℝ) T)).Nonempty from ⟨d 0, mem_univ _⟩) c.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < X ω s from h s s.property)
      exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun n i =>
        hk.le.trans (hs (show d i ∈ univ from mem_univ _))⟩
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      intro t ht
      have bound : 1 / ((k : ℝ) + 1) ≤ X ω ⟨t, ht⟩ := by
        apply hd.induction_on (p := fun s => 1 / ((k : ℝ) + 1) ≤ X ω s)
        · exact isClosed_le continuous_const c
        · intro i
          exact mem_iInter.mp hk (i+1) ⟨i, Nat.lt_succ_self _⟩
      exact lt_of_lt_of_le (by positivity) bound
  rw [measure_congr eq, inc.measure_iUnion]
  apply iSup_congr
  intro k
  have mev (n : ℕ) : MeasurableSet (E k n) := mg n (me k n)
  rw [(ant k).measure_iInter (fun n => (mev n).nullMeasurableSet)
    ⟨0, measure_ne_top P _⟩]
  exact iInf_congr fun n => (Measure.map_apply (mg n) (me k n)).symm
