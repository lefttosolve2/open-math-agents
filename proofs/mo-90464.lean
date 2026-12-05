import OMAStatements.S_mo_90464

namespace OMA.S_mo_90464.Aux

open Set MeasureTheory
open scoped ENNReal

noncomputable def bb (x : ℝ) : Bool := if 1 / 2 ≤ x then true else false

lemma bb_meas : Measurable bb :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma closer_meas : Measurable closer := by
  unfold closer
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (measurable_fst.max measurable_snd) (measurable_fst.min measurable_snd)

lemma closer_valid : ValidSelector closer := by
  refine ⟨closer_meas, ?_, ?_⟩
  · intro p
    unfold closer
    split_ifs
    · exact max_choice _ _
    · exact min_choice _ _
  · intro p
    simp only [closer, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, max_comm p.2 p.1,
      min_comm p.2 p.1]

instance : IsProbabilityMeasure draw := by
  constructor
  simp [draw]

lemma draw_refl : MeasurePreserving (fun t : ℝ => 1 - t) draw draw := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  have he : (fun t : ℝ => 1 - t) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [he] at h
  exact h

lemma refl2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (draw.prod draw) (draw.prod draw) :=
  (MeasurePreserving.id draw).prod draw_refl

lemma line_null : (draw.prod draw) {p : ℝ × ℝ | p.1 + p.2 = 1} = 0 := by
  rw [Measure.measure_prod_null (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  refine Filter.Eventually.of_forall (fun x => ?_)
  have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = {1 - x} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
  simp only [Pi.zero_apply, this]
  show draw {1 - x} = 0
  rw [draw, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

def G : Set (ℝ × ℝ) := {p | |p.1 - 1/2| < |p.2 - 1/2|}

lemma G_meas : MeasurableSet G := measurableSet_lt (by fun_prop) (by fun_prop)

lemma G_half : (draw.prod draw) G + (draw.prod draw) G ≤ 1 := by
  have hs : (draw.prod draw) (Prod.swap ⁻¹' G) = (draw.prod draw) G :=
    (Measure.measurePreserving_swap).measure_preimage G_meas.nullMeasurableSet
  have hd : Disjoint G (Prod.swap ⁻¹' G) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    simp only [G, mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap] at h1 h2
    linarith
  calc (draw.prod draw) G + (draw.prod draw) G
      = (draw.prod draw) (G ∪ Prod.swap ⁻¹' G) := by
        rw [measure_union hd (G_meas.preimage measurable_swap), hs]
    _ ≤ 1 := prob_le_one

def C (b' : ℝ → Bool) : Set (ℝ × ℝ) := {p | CorrectGuess b' p.1 p.2}

lemma C_meas (b' : ℝ → Bool) (hb : Measurable b') : MeasurableSet (C b') := by
  have h1 : MeasurableSet {p : ℝ × ℝ | b' p.1 = true} :=
    (hb.comp measurable_fst) (measurableSet_singleton true)
  have h2 : MeasurableSet {p : ℝ × ℝ | b' p.1 = false} :=
    (hb.comp measurable_fst) (measurableSet_singleton false)
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h4 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (h1.inter h3).union (h2.inter h4)

lemma T_half (b' : ℝ → Bool) (hb : Measurable b') :
    (draw.prod draw) (G ∩ C b') + (draw.prod draw) (G ∩ C b') ≤ (draw.prod draw) G := by
  have hm : MeasurableSet (G ∩ C b') := G_meas.inter (C_meas b' hb)
  have hs := refl2.measure_preimage hm.nullMeasurableSet
  have hd : Disjoint (G ∩ C b') ((fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' (G ∩ C b')) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    simp only [G, C, CorrectGuess, mem_inter_iff, mem_ofPred_eq, mem_preimage] at h1 h2
    obtain ⟨g1, c1⟩ := h1
    obtain ⟨g2, c2⟩ := h2
    rcases c1 with ⟨e1, l1⟩ | ⟨e1, l1⟩ <;> rcases c2 with ⟨e2, l2⟩ | ⟨e2, l2⟩
    · rcases abs_cases (p.1 - 1/2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (p.2 - 1/2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at g1 <;> linarith
    · rw [e1] at e2; exact absurd e2 (by simp)
    · rw [e1] at e2; exact absurd e2 (by simp)
    · rcases abs_cases (p.1 - 1/2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (p.2 - 1/2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at g1 <;> linarith
  calc (draw.prod draw) (G ∩ C b') + (draw.prod draw) (G ∩ C b')
      = (draw.prod draw) ((G ∩ C b') ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' (G ∩ C b')) := by
        rw [measure_union hd (hm.preimage refl2.measurable), hs]
    _ ≤ (draw.prod draw) G := by
        apply measure_mono
        refine union_subset inter_subset_left ?_
        intro p hp
        simp only [G, mem_inter_iff, mem_preimage, mem_ofPred_eq] at hp ⊢
        have : |1 - p.2 - 1/2| = |p.2 - 1/2| := by
          rw [show 1 - p.2 - 1/2 = -(p.2 - 1/2) by ring, abs_neg]
        rw [this] at hp
        exact hp.1

lemma S1_sub (b' : ℝ → Bool) :
    {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b' p.1 p.2} ⊆
      (G ∩ C b') ∪ {p : ℝ × ℝ | p.1 + p.2 = 1} := by
  intro p ⟨hc, hg⟩
  by_cases hG : p ∈ G
  · exact Or.inl ⟨hG, hg⟩
  right
  simp only [G, mem_ofPred_eq, not_lt] at hG ⊢
  have hne : p.1 ≠ p.2 := by
    rintro h; rcases hg with ⟨_, l⟩ | ⟨_, l⟩ <;> linarith
  unfold closer at hc
  split_ifs at hc with hs
  · have : p.2 ≤ p.1 := by rw [← hc]; exact le_max_right _ _
    rcases abs_cases (p.1 - 1/2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (p.2 - 1/2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at hG <;>
      first | linarith | (exfalso; exact hne (by linarith))
  · have : p.1 ≤ p.2 := by rw [← hc]; exact min_le_right _ _
    rcases abs_cases (p.1 - 1/2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (p.2 - 1/2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at hG <;>
      first | linarith | (exfalso; exact hne (by linarith))

lemma alice_bound (b' : ℝ → Bool) (hb : Measurable b') :
    winningProbability closer b' ≤ (draw.prod draw) G := by
  set μ := draw.prod draw
  have h1 : μ {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b' p.1 p.2} ≤ μ (G ∩ C b') := by
    calc _ ≤ μ ((G ∩ C b') ∪ {p : ℝ × ℝ | p.1 + p.2 = 1}) := measure_mono (S1_sub b')
      _ ≤ μ (G ∩ C b') + μ {p : ℝ × ℝ | p.1 + p.2 = 1} := measure_union_le _ _
      _ = μ (G ∩ C b') := by rw [line_null, add_zero]
  have h2 : μ {p : ℝ × ℝ | closer p = p.2 ∧ CorrectGuess b' p.2 p.1} ≤ μ (G ∩ C b') := by
    have he : {p : ℝ × ℝ | closer p = p.2 ∧ CorrectGuess b' p.2 p.1} =
        Prod.swap ⁻¹' {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b' p.1 p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap, closer_valid.2.2 p]
    rw [he, (Measure.measurePreserving_swap).measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding]
    exact h1
  unfold winningProbability
  calc _ ≤ μ {p : ℝ × ℝ | closer p = p.1 ∧ CorrectGuess b' p.1 p.2} +
        μ {p : ℝ × ℝ | closer p = p.2 ∧ CorrectGuess b' p.2 p.1} := by
          exact measure_union_le _ _
    _ ≤ μ (G ∩ C b') + μ (G ∩ C b') := add_le_add h1 h2
    _ ≤ μ G := T_half b' hb

lemma draw_Iio : draw (Iio (1/2)) = 2⁻¹ := by
  rw [draw, Measure.restrict_apply measurableSet_Iio]
  have : Iio (1/2 : ℝ) ∩ Icc 0 1 = Ico 0 (1/2) := by
    ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]
  rw [show (1/2 : ℝ) - 0 = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma draw_Ioi : draw (Ioi (1/2)) = 2⁻¹ := by
  rw [draw, Measure.restrict_apply measurableSet_Ioi]
  have : Ioi (1/2 : ℝ) ∩ Icc 0 1 = Ioc (1/2) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_Ioc]
  rw [show (1 : ℝ) - 1/2 = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

def O : Set (ℝ × ℝ) := (Iio (1/2) ×ˢ Ioi (1/2)) ∪ (Ioi (1/2) ×ˢ Iio (1/2))

lemma O_meas : (draw.prod draw) O = 2⁻¹ := by
  have hd : Disjoint (Iio (1/2 : ℝ) ×ˢ Ioi (1/2 : ℝ)) (Ioi (1/2) ×ˢ Iio (1/2)) := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, _⟩ ⟨h2, _⟩
    simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
  rw [O, measure_union hd (measurableSet_Ioi.prod measurableSet_Iio),
    Measure.prod_prod, Measure.prod_prod, draw_Iio, draw_Ioi, ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]

lemma G_le_O : (draw.prod draw) G ≤ (draw.prod draw) O := by
  rw [O_meas, ENNReal.le_inv_iff_mul_le, mul_two]
  exact G_half

lemma bob_bound (a' : ℝ × ℝ → ℝ) (ha : ValidSelector a') :
    (draw.prod draw) O ≤ winningProbability a' bb := by
  unfold winningProbability
  apply measure_mono
  rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [mem_Iio, mem_Ioi] at h1 h2 <;>
    rcases ha.2.1 p with h | h <;> simp only [mem_ofPred_eq, CorrectGuess, bb]
  · left; refine ⟨h, Or.inr ⟨?_, by linarith⟩⟩; rw [if_neg (by linarith)]
  · right; refine ⟨h, Or.inl ⟨?_, by linarith⟩⟩; rw [if_pos (by linarith)]
  · left; refine ⟨h, Or.inl ⟨?_, by linarith⟩⟩; rw [if_pos (by linarith)]
  · right; refine ⟨h, Or.inr ⟨?_, by linarith⟩⟩; rw [if_neg (by linarith)]

end OMA.S_mo_90464.Aux

open OMA.S_mo_90464 OMA.S_mo_90464.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  refine ⟨closer, bb, ⟨closer_valid, bb_meas, ?_, ?_⟩, Or.inr ⟨1/2, ?_, ?_⟩⟩
  · intro a' ha
    exact (alice_bound bb bb_meas).trans (G_le_O.trans (bob_bound a' ha))
  · intro b' hb
    exact (alice_bound b' hb).trans (G_le_O.trans (bob_bound closer closer_valid))
  · constructor <;> norm_num
  · simp [bb, threshold]
