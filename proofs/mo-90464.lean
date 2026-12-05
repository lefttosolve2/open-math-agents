import OMAStatements.S_mo_90464
import Mathlib

open MeasureTheory Set OMA.S_mo_90464

namespace MO90464

instance drawProb : IsProbabilityMeasure draw := by
  constructor
  simp [draw]

lemma mp_refl : MeasurePreserving (fun y : ℝ => 1 - y) draw draw := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have e : (fun y : ℝ => 1 - y) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext y
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e] at h
  exact h

lemma mp_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (draw.prod draw) (draw.prod draw) :=
  Measure.measurePreserving_swap

lemma mp_psi : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (draw.prod draw) (draw.prod draw) :=
  (MeasurePreserving.id draw).prod mp_refl

lemma mp_tau : MeasurePreserving (fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) (draw.prod draw)
    (draw.prod draw) :=
  mp_refl.prod mp_refl

lemma mp_rot : MeasurePreserving (fun p : ℝ × ℝ => (p.2, 1 - p.1)) (draw.prod draw)
    (draw.prod draw) :=
  mp_psi.comp mp_swap

lemma half_le {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : MeasurePreserving ρ (draw.prod draw) (draw.prod draw))
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hd : Disjoint A (ρ ⁻¹' A)) :
    (draw.prod draw) A + (draw.prod draw) A ≤ 1 := by
  calc (draw.prod draw) A + (draw.prod draw) A
      = (draw.prod draw) A + (draw.prod draw) (ρ ⁻¹' A) := by
        rw [hρ.measure_preimage hA.nullMeasurableSet]
    _ = (draw.prod draw) (A ∪ ρ ⁻¹' A) := (measure_union hd (hρ.measurable hA)).symm
    _ ≤ 1 := prob_le_one

def Tri : Set (ℝ × ℝ) := {p | p.2 < p.1 ∧ p.1 + p.2 ≤ 1}

lemma meas_Tri : MeasurableSet Tri :=
  (measurableSet_lt measurable_snd measurable_fst).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)

lemma quarter : (draw.prod draw) Tri + (draw.prod draw) Tri +
    ((draw.prod draw) Tri + (draw.prod draw) Tri) ≤ 1 := by
  have hd1 : Disjoint Tri ((fun p : ℝ × ℝ => (p.2, 1 - p.1)) ⁻¹' Tri) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only at h1 h2 h3 h4
    linarith
  have hB : (draw.prod draw) (Tri ∪ (fun p : ℝ × ℝ => (p.2, 1 - p.1)) ⁻¹' Tri)
      = (draw.prod draw) Tri + (draw.prod draw) Tri := by
    rw [measure_union hd1 (mp_rot.measurable meas_Tri),
      mp_rot.measure_preimage meas_Tri.nullMeasurableSet]
  have hd2 : Disjoint (Tri ∪ (fun p : ℝ × ℝ => (p.2, 1 - p.1)) ⁻¹' Tri)
      ((fun p : ℝ × ℝ => (1 - p.1, 1 - p.2)) ⁻¹'
        (Tri ∪ (fun p : ℝ × ℝ => (p.2, 1 - p.1)) ⁻¹' Tri)) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩) <;>
      simp only at h1 h2 h3 h4 <;> linarith
  have := half_le mp_tau (meas_Tri.union (mp_rot.measurable meas_Tri)) hd2
  rwa [hB] at this

lemma valid_closer : ValidSelector closer := by
  refine ⟨?_, ?_, ?_⟩
  · unfold closer
    exact Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
      (measurable_fst.max measurable_snd) (measurable_fst.min measurable_snd)
  · intro p
    unfold closer
    split_ifs
    · exact max_choice _ _
    · exact min_choice _ _
  · intro p
    unfold closer
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, max_comm p.2 p.1,
      min_comm p.2 p.1]

lemma closer_le (b : ℝ → Bool) (hb : Measurable b) :
    winningProbability closer b + winningProbability closer b ≤ 1 := by
  have hbt : MeasurableSet {p : ℝ × ℝ | b p.1 = true} :=
    (hb.comp measurable_fst) (measurableSet_singleton true)
  have hbf : MeasurableSet {p : ℝ × ℝ | b p.1 = false} :=
    (hb.comp measurable_fst) (measurableSet_singleton false)
  have mX : MeasurableSet {p : ℝ × ℝ | b p.1 = true ∧ p.2 < p.1 ∧ p.1 + p.2 ≤ 1} :=
    hbt.inter ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  have mX' : MeasurableSet {p : ℝ × ℝ | b p.1 = false ∧ p.2 < p.1 ∧ p.1 + p.2 < 1} :=
    hbf.inter ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  generalize hX : {p : ℝ × ℝ | b p.1 = true ∧ p.2 < p.1 ∧ p.1 + p.2 ≤ 1} = X at mX
  generalize hX' : {p : ℝ × ℝ | b p.1 = false ∧ p.2 < p.1 ∧ p.1 + p.2 < 1} = X' at mX'
  have hsub : {p : ℝ × ℝ | (closer p = p.1 ∧ CorrectGuess b p.1 p.2) ∨
      (closer p = p.2 ∧ CorrectGuess b p.2 p.1)} ⊆
      (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X') ∪
        Prod.swap ⁻¹' (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X') := by
    subst hX hX'
    rintro ⟨x, y⟩ (⟨hc, hg⟩ | ⟨hc, hg⟩)
    · left
      simp only [closer] at hc
      simp only [CorrectGuess] at hg
      rcases hg with ⟨hbx, hlt⟩ | ⟨hbx, hlt⟩
      · left
        by_cases hs : x + y ≤ 1
        · exact ⟨hbx, hlt, hs⟩
        · rw [if_neg hs, min_eq_right hlt.le] at hc
          exact absurd hc hlt.ne
      · right
        by_cases hs : x + y ≤ 1
        · rw [if_pos hs, max_eq_right hlt.le] at hc
          exact absurd hc hlt.ne'
        · show b x = false ∧ 1 - y < x ∧ x + (1 - y) < 1
          exact ⟨hbx, by linarith, by linarith⟩
    · right
      simp only [closer] at hc
      simp only [CorrectGuess] at hg
      rcases hg with ⟨hbx, hlt⟩ | ⟨hbx, hlt⟩
      · left
        by_cases hs : x + y ≤ 1
        · show b y = true ∧ x < y ∧ y + x ≤ 1
          exact ⟨hbx, hlt, by linarith⟩
        · rw [if_neg hs, min_eq_left hlt.le] at hc
          exact absurd hc hlt.ne
      · right
        by_cases hs : x + y ≤ 1
        · rw [if_pos hs, max_eq_left hlt.le] at hc
          exact absurd hc hlt.ne'
        · show b y = false ∧ 1 - x < y ∧ y + (1 - x) < 1
          exact ⟨hbx, by linarith, by linarith⟩
  have hXX : (draw.prod draw) (X ∪ X') ≤ (draw.prod draw) Tri := by
    subst hX hX'
    refine measure_mono ?_
    rintro p (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2.le⟩
  have hdis : Disjoint X X' := by
    subst hX hX'
    rw [Set.disjoint_left]
    rintro p ⟨h1, _⟩ ⟨h2, _⟩
    rw [h1] at h2
    exact Bool.noConfusion h2
  have h1 : (draw.prod draw) (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X')
      ≤ (draw.prod draw) Tri := by
    calc (draw.prod draw) (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X')
        ≤ (draw.prod draw) X + (draw.prod draw) ((fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X') :=
          measure_union_le _ _
      _ = (draw.prod draw) X + (draw.prod draw) X' := by
          rw [mp_psi.measure_preimage mX'.nullMeasurableSet]
      _ = (draw.prod draw) (X ∪ X') := (measure_union hdis mX').symm
      _ ≤ (draw.prod draw) Tri := hXX
  have h2 : (draw.prod draw) (Prod.swap ⁻¹' (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X'))
      ≤ (draw.prod draw) Tri := by
    rw [mp_swap.measure_preimage (mX.union (mp_psi.measurable mX')).nullMeasurableSet]
    exact h1
  have h3 : winningProbability closer b ≤ (draw.prod draw) Tri + (draw.prod draw) Tri := by
    unfold winningProbability
    calc _ ≤ (draw.prod draw) ((X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X') ∪
          Prod.swap ⁻¹' (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X')) := measure_mono hsub
      _ ≤ (draw.prod draw) (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X') +
          (draw.prod draw) (Prod.swap ⁻¹' (X ∪ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) ⁻¹' X')) :=
          measure_union_le _ _
      _ ≤ (draw.prod draw) Tri + (draw.prod draw) Tri := add_le_add h1 h2
  exact (add_le_add h3 h3).trans quarter

noncomputable def b0 (x : ℝ) : Bool := if 1 / 2 ≤ x then true else false

lemma meas_b0 : Measurable b0 := by
  unfold b0
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

lemma b0_ge (a : ℝ × ℝ → ℝ) (ha : ValidSelector a) :
    1 ≤ winningProbability a b0 + winningProbability a b0 := by
  have hsub : (Iio (1 / 2 : ℝ) ×ˢ Ici (1 / 2 : ℝ)) ∪ (Ici (1 / 2 : ℝ) ×ˢ Iio (1 / 2 : ℝ)) ⊆
      {p : ℝ × ℝ | (a p = p.1 ∧ CorrectGuess b0 p.1 p.2) ∨
        (a p = p.2 ∧ CorrectGuess b0 p.2 p.1)} := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · simp only [mem_Iio, mem_Ici] at hx hy
      have hbx : b0 x = false := by unfold b0; rw [if_neg (not_le.mpr hx)]
      have hby : b0 y = true := by unfold b0; rw [if_pos hy]
      rcases ha.2.1 (x, y) with h | h
      · left; exact ⟨h, Or.inr ⟨hbx, by linarith⟩⟩
      · right; exact ⟨h, Or.inl ⟨hby, by linarith⟩⟩
    · simp only [mem_Iio, mem_Ici] at hx hy
      have hbx : b0 x = true := by unfold b0; rw [if_pos hx]
      have hby : b0 y = false := by unfold b0; rw [if_neg (not_le.mpr hy)]
      rcases ha.2.1 (x, y) with h | h
      · left; exact ⟨h, Or.inl ⟨hbx, by linarith⟩⟩
      · right; exact ⟨h, Or.inr ⟨hby, by linarith⟩⟩
  have hL : draw (Iio (1 / 2 : ℝ)) = 2⁻¹ := by
    unfold draw
    rw [Measure.restrict_apply measurableSet_Iio]
    have : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Ico]
    simp
  have hU : draw (Ici (1 / 2 : ℝ)) = 2⁻¹ := by
    unfold draw
    rw [Measure.restrict_apply measurableSet_Ici]
    have : Ici (1 / 2 : ℝ) ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    have e : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    rw [this, Real.volume_Icc, e, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hmeas : (draw.prod draw) ((Iio (1 / 2 : ℝ) ×ˢ Ici (1 / 2 : ℝ)) ∪
      (Ici (1 / 2 : ℝ) ×ˢ Iio (1 / 2 : ℝ))) = 2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ := by
    rw [measure_union _ (measurableSet_Ici.prod measurableSet_Iio), Measure.prod_prod,
      Measure.prod_prod, hL, hU]
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨h1, _⟩ ⟨h2, _⟩
    simp only [mem_Iio, mem_Ici] at h1 h2
    linarith
  have hle : (2⁻¹ : ENNReal) * 2⁻¹ + 2⁻¹ * 2⁻¹ ≤ winningProbability a b0 := by
    rw [← hmeas]
    exact measure_mono hsub
  calc (1 : ENNReal) = (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) + (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹) := by
        rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one, ENNReal.inv_two_add_inv_two]
    _ ≤ _ := add_le_add hle hle

end MO90464

theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  refine ⟨closer, MO90464.b0, ⟨MO90464.valid_closer, MO90464.meas_b0, ?_, ?_⟩,
    Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · intro a' ha'
    have h1 := MO90464.closer_le MO90464.b0 MO90464.meas_b0
    have h2 := MO90464.b0_ge a' ha'
    by_contra hlt
    exact absurd (h1.trans h2) (not_le.mpr (ENNReal.add_lt_add (not_le.mp hlt) (not_le.mp hlt)))
  · intro b' hb'
    have h1 := MO90464.closer_le b' hb'
    have h2 := MO90464.b0_ge closer MO90464.valid_closer
    by_contra hlt
    exact absurd (h1.trans h2) (not_le.mpr (ENNReal.add_lt_add (not_le.mp hlt) (not_le.mp hlt)))
  · simp [MO90464.b0, threshold]
