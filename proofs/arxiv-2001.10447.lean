import OMAStatements.S_arxiv_2001_10447
import Mathlib

/-!
Substitute the Bernoulli relation for the head, compare the two densities pointwise, and
integrate: the terms 2 h hp, 2 H Hp and hp - Hp integrate (fundamental theorem of calculus)
to h(1)^2, H(1)^2 and h(1) - H(1), which combine into -(h(1) - H(1))^2.
-/

open Set intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_10447.main := by
  intro h H hp Hp hq Ω R hh hH hhp hHp hhq hΩ dh dH hpos hhead h0 H0
  have hu : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hpos' : ∀ p ∈ uIcc (0:ℝ) 1, 0 < hp p ∧ 0 < Hp p := by rw [hu]; exact hpos
  have hhead' : ∀ p ∈ uIcc (0:ℝ) 1, -Ω p + Ω 1 + R = 1 / (2 * Hp p ^ 2) + H 1 := by
    rw [hu]; exact hhead
  have ch : ContinuousOn h (uIcc 0 1) := by rw [hu]; exact hh
  have cH : ContinuousOn H (uIcc 0 1) := by rw [hu]; exact hH
  have chp : ContinuousOn hp (uIcc 0 1) := by rw [hu]; exact hhp
  have cHp : ContinuousOn Hp (uIcc 0 1) := by rw [hu]; exact hHp
  have chq : ContinuousOn hq (uIcc 0 1) := by rw [hu]; exact hhq
  have cΩ : ContinuousOn Ω (uIcc 0 1) := by rw [hu]; exact hΩ
  have i1 : IntervalIntegrable (fun p => OMA.S_arxiv_2001_10447.density (h p) (hp p) (hq p)
      (-Ω p + Ω 1 + R)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    unfold OMA.S_arxiv_2001_10447.density
    fun_prop (disch := (intro q hq0; obtain ⟨_, _⟩ := hpos' q hq0; positivity))
  have i2 : IntervalIntegrable (fun p => OMA.S_arxiv_2001_10447.density (H p) (Hp p)
      ((0 : ℝ → ℝ) p) (-Ω p + Ω 1 + R)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simp only [OMA.S_arxiv_2001_10447.density, Pi.zero_apply]
    fun_prop (disch := (intro q hq0; obtain ⟨_, _⟩ := hpos' q hq0; positivity))
  have iG : IntervalIntegrable (fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := (intro q hq0; obtain ⟨_, _⟩ := hpos' q hq0; positivity))
  have iB : IntervalIntegrable (fun p => 2 * h p * hp p) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have iC : IntervalIntegrable (fun p => 2 * H p * Hp p) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have iD : IntervalIntegrable (fun p => hp p - Hp p) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have iGB : IntervalIntegrable (fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
      - 2 * h p * hp p) MeasureTheory.volume 0 1 := iG.sub iB
  have iGBC : IntervalIntegrable (fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
      - 2 * h p * hp p + 2 * H p * Hp p) MeasureTheory.volume 0 1 := iGB.add iC
  have iD' : IntervalIntegrable (fun p => 2 * H 1 * (hp p - Hp p)) MeasureTheory.volume 0 1 :=
    iD.const_mul _
  have key : EqOn (fun p => 2 * (OMA.S_arxiv_2001_10447.density (h p) (hp p) (hq p)
      (-Ω p + Ω 1 + R) - OMA.S_arxiv_2001_10447.density (H p) (Hp p) ((0 : ℝ → ℝ) p)
      (-Ω p + Ω 1 + R)))
      (fun p => (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
        - 2 * h p * hp p + 2 * H p * Hp p + 2 * H 1 * (hp p - Hp p)) (uIcc 0 1) := by
    intro p hp0
    obtain ⟨a, b⟩ := hpos' p hp0
    simp only [OMA.S_arxiv_2001_10447.density, Pi.zero_apply, hhead' p hp0]
    field_simp
    ring
  have E1 : ∫ p in (0:ℝ)..1, 2 * (OMA.S_arxiv_2001_10447.density (h p) (hp p) (hq p)
      (-Ω p + Ω 1 + R) - OMA.S_arxiv_2001_10447.density (H p) (Hp p) ((0 : ℝ → ℝ) p)
      (-Ω p + Ω 1 + R)) =
      2 * ((∫ p in (0:ℝ)..1, OMA.S_arxiv_2001_10447.density (h p) (hp p) (hq p)
      (-Ω p + Ω 1 + R)) - ∫ p in (0:ℝ)..1, OMA.S_arxiv_2001_10447.density (H p) (Hp p)
      ((0 : ℝ → ℝ) p) (-Ω p + Ω 1 + R)) := by
    rw [integral_const_mul, integral_sub i1 i2]
  have E2 := integral_congr (μ := MeasureTheory.volume) key
  have E3 : ∫ p in (0:ℝ)..1, ((hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p
        - 2 * h p * hp p + 2 * H p * Hp p + 2 * H 1 * (hp p - Hp p)) =
      (∫ p in (0:ℝ)..1, (hp p - Hp p) ^ 2 / (hp p * Hp p ^ 2) - hq p ^ 2 / hp p)
        - (∫ p in (0:ℝ)..1, 2 * h p * hp p) + (∫ p in (0:ℝ)..1, 2 * H p * Hp p)
        + 2 * H 1 * ∫ p in (0:ℝ)..1, hp p - Hp p := by
    rw [integral_add iGBC iD', integral_add iGB iC, integral_sub iG iB,
      integral_const_mul (2 * H 1) (fun p => hp p - Hp p)]
  have T1 : ∫ p in (0:ℝ)..1, 2 * h p * hp p = h 1 * h 1 - h 0 * h 0 :=
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hh.mul hh)
      (fun p hp0 => by
        have := (dh p hp0).mul (dh p hp0)
        rw [show hp p * h p + h p * hp p = 2 * h p * hp p by ring] at this
        exact this) iB
  have T2 : ∫ p in (0:ℝ)..1, 2 * H p * Hp p = H 1 * H 1 - H 0 * H 0 :=
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hH.mul hH)
      (fun p hp0 => by
        have := (dH p hp0).mul (dH p hp0)
        rw [show Hp p * H p + H p * Hp p = 2 * H p * Hp p by ring] at this
        exact this) iC
  have T3 : ∫ p in (0:ℝ)..1, hp p - Hp p = h 1 - H 1 - (h 0 - H 0) :=
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hh.sub hH)
      (fun p hp0 => (dh p hp0).sub (dH p hp0)) iD
  rw [h0] at T1 T3
  rw [H0] at T2 T3
  unfold OMA.S_arxiv_2001_10447.flowForce
  linear_combination -E1 + E2 + E3 - T1 + T2 + 2 * H 1 * T3
