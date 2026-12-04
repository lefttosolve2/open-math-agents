import OMAStatements.S_mo_327223
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_327223
open scoped NNReal Topology

private theorem obs_cont : Continuous (fun p : Path × Time => observe p.1 p.2) := by
  unfold observe clock
  fun_prop

private theorem sample_cont (w : Path) : Continuous (observe w) :=
  obs_cont.comp (continuous_const.prodMk continuous_id)

private theorem first_mem (w : Path) : stop w ∈ times w := by
  apply IsClosed.sInf_mem ⟨1, mem_insert _ _⟩
  exact isClosed_singleton.union (isClosed_eq (sample_cont w).abs continuous_const)

private theorem first_meas : Measurable stop := by
  apply measurable_of_Iic
  intro r
  by_cases h : r = 1
  · subst r
    have he : stop ⁻¹' Iic (1 : Time) = univ := by ext; simp [show (1 : Time) = ⊤ from rfl]
    rw [he]; exact MeasurableSet.univ
  let E : Set (Path × Time) := {p | p.2 ≤ r ∧ |observe p.1 p.2| = 1/2}
  have hc : IsClosed E :=
    (isClosed_le continuous_snd continuous_const).inter (isClosed_eq obs_cont.abs continuous_const)
  have he : stop ⁻¹' Iic r = Prod.fst '' E := by
    ext w
    constructor
    · intro hw
      have hm := first_mem w
      rcases hm with ht | ht
      · have hle : (1 : Time) ≤ r := ht ▸ (show stop w ≤ r from hw)
        exact (h (le_antisymm (show r ≤ ⊤ from le_top) hle)).elim
      · exact ⟨(w, stop w), ⟨hw, ht⟩, rfl⟩
    · rintro ⟨⟨v,t⟩, ⟨hle, ht⟩, rfl⟩
      exact (sInf_le (show t ∈ times v from Or.inr ht)).trans hle
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).measurableSet

private theorem exits_meas (x : ℝ) : MeasurableSet (exits x) := by
  let E : Set ((Path × Time) × Time) :=
    {p | p.2 ≤ p.1.2 ∧ 1 ≤ |x + observe p.1.1 p.2|}
  have hc : IsClosed E := by
    have hobs : Continuous (fun p : (Path × Time) × Time => |x + observe p.1.1 p.2|) :=
      (continuous_const.add (obs_cont.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).abs
    exact (isClosed_le continuous_snd (continuous_snd.comp continuous_fst)).inter
      (isClosed_le continuous_const hobs)
  have he : exits x = (fun w : Path => (w, stop w)) ⁻¹' (Prod.fst '' E) := by
    ext w
    constructor
    · rintro ⟨t, ht, hx⟩; exact ⟨((w, stop w), t), ⟨ht, hx⟩, rfl⟩
    · rintro ⟨⟨p,t⟩, ht, he⟩; change p = (w, stop w) at he
      subst p; exact ⟨t, ht⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).measurableSet.preimage
    (measurable_id.prodMk first_meas)

private lemma inside {w : Path} (h0 : observe w 0 = 0) {t : Time} (ht : t ≤ stop w) :
    |observe w t| ≤ 1/2 := by
  by_contra! h
  obtain ⟨s, hs, hit⟩ := intermediate_value_Ioo (show (0 : Time) ≤ t from bot_le)
    (sample_cont w).abs.continuousOn (show (1/2 : ℝ) ∈ Ioo |observe w 0| |observe w t| by
      rw [h0, abs_zero]; exact ⟨by norm_num, h⟩)
  exact (not_lt_of_ge ((sInf_le (show s ∈ times w from Or.inr hit)).trans' ht)) hs.2

private lemma exits_one_side {w : Path} (h0 : observe w 0 = 0) (h1 : 1/2 < observe w 1) :
    w ∈ exits (-(1/2 : ℝ)) ∪ exits (1/2) := by
  obtain ⟨s, hs, hit⟩ := intermediate_value_Ioo (show (0 : Time) ≤ 1 from bot_le)
    (sample_cont w).continuousOn (show (1/2 : ℝ) ∈ Ioo (observe w 0) (observe w 1) by
      rw [h0]; exact ⟨by norm_num, h1⟩)
  have hf : stop w < 1 :=
    (sInf_le (show s ∈ times w from Or.inr (show |observe w s| = 1/2 by
      rw [hit]; norm_num))).trans_lt hs.2
  have hhit : |observe w (stop w)| = 1/2 := (first_mem w).resolve_left hf.ne
  rcases abs_cases (observe w (stop w)) with ⟨he, _⟩ | ⟨he, _⟩
  · right; refine ⟨stop w, le_rfl, ?_⟩
    rw [he] at hhit; rw [hhit]; norm_num
  · left; refine ⟨stop w, le_rfl, ?_⟩
    rw [he] at hhit
    have hv : observe w (stop w) = -(1/2 : ℝ) := by linarith
    rw [hv]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_327223.main := by
  intro P _ hB
  have h0 : ∀ᵐ w ∂P, observe w 0 = 0 := by
    simpa [observe, clock] using hB.eval_zero_ae_eq_zero
  have flat : ∀ x ∈ Ioo (-(1/2 : ℝ)) (1/2), payoff P x = 0 := by
    intro x hx
    have he : P (exits x) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [h0] with w hw
      rintro ⟨t, ht, hd⟩
      have h := (abs_add_le x (observe w t)).trans_lt
        (show |x| + |observe w t| < 1 by
          have ha := abs_lt.mpr hx
          linarith [inside hw ht])
      exact (not_lt_of_ge hd) h
    simp [payoff, he]
  have hpos : P {w : Path | 1/2 < w 1} ≠ 0 := by
    rw [(hB.hasLaw_eval 1).measure_eq (p := fun y : ℝ => 1/2 < y) measurableSet_Ioi]
    intro ha
    have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) ha
    exact (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (1/2 : ℝ)).Nonempty)).ne' hv
  have heither : P (exits (-(1/2 : ℝ))) ≠ 0 ∨ P (exits (1/2)) ≠ 0 := by
    by_contra! empty
    apply hpos
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h0, measure_eq_zero_iff_ae_notMem.mp empty.1,
      measure_eq_zero_iff_ae_notMem.mp empty.2] with w hw hn hp
    intro h
    have hw1 : 1/2 < observe w 1 := by simpa [observe, clock] using h
    exact (exits_one_side hw hw1).elim hn hp
  refine ⟨exits_meas, flat, ?_⟩
  have finish (x : ℝ) (hx : x ∈ ({-(1/2 : ℝ), 1/2} : Set ℝ))
      (hp : P (exits x) ≠ 0) :
      payoff P x < 0 ∧ ¬ UpperSemicontinuousAt (payoff P) x := by
    have hneg : payoff P x < 0 := neg_neg_of_pos (ENNReal.toReal_pos hp (measure_ne_top _ _))
    refine ⟨hneg, fun usc => ?_⟩
    have hc : x ∈ closure (Ioo (-(1/2 : ℝ)) (1/2)) := by
      rw [closure_Ioo (by norm_num : -(1/2 : ℝ) ≠ 1/2)]
      rcases hx with rfl | hx
      · constructor <;> norm_num
      · rcases hx with rfl; constructor <;> norm_num
    have near := (mem_closure_iff_frequently.mp hc).and_eventually (usc 0 hneg)
    obtain ⟨y, hy, hyneg⟩ := near.exists
    simp [flat y hy] at hyneg
  rcases heither with h | h
  · exact ⟨_, Or.inl rfl, finish _ (Or.inl rfl) h⟩
  · exact ⟨_, Or.inr rfl, finish _ (Or.inr rfl) h⟩
