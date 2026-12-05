import OMAStatements.S_mo_289930
import Mathlib

open MeasureTheory

namespace OMA.D289930

noncomputable def P : Measure (Fin 3) :=
  ENNReal.ofReal (1/2) • Measure.dirac (0 : Fin 3) + ENNReal.ofReal (3/10) • Measure.dirac (1 : Fin 3)
    + ENNReal.ofReal (1/5) • Measure.dirac (2 : Fin 3)

open Classical in
noncomputable def p (S : Set (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S then (1/2 : ℝ) else 0) + (if (1 : Fin 3) ∈ S then (3/10 : ℝ) else 0)
    + (if (2 : Fin 3) ∈ S then (1/5 : ℝ) else 0)

lemma p_nonneg (S : Set (Fin 3)) : 0 ≤ p S := by
  unfold p
  split_ifs <;> norm_num

lemma P_apply (S : Set (Fin 3)) : P S = ENNReal.ofReal (p S) := by
  classical
  have ha : (0:ℝ) ≤ (if (0 : Fin 3) ∈ S then (1/2 : ℝ) else 0) := by split_ifs <;> norm_num
  have hb : (0:ℝ) ≤ (if (1 : Fin 3) ∈ S then (3/10 : ℝ) else 0) := by split_ifs <;> norm_num
  have hc : (0:ℝ) ≤ (if (2 : Fin 3) ∈ S then (1/5 : ℝ) else 0) := by split_ifs <;> norm_num
  unfold P p
  rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator]
  congr 1
  · congr 1
    · by_cases h : (0 : Fin 3) ∈ S <;> simp [h]
    · by_cases h : (1 : Fin 3) ∈ S <;> simp [h]
  · by_cases h : (2 : Fin 3) ∈ S <;> simp [h]

instance P_prob : IsProbabilityMeasure P := by
  constructor
  rw [P_apply]
  unfold p
  simp
  norm_num

noncomputable def X : Fin 3 → ℝ := ![1, 2, 3]
noncomputable def Y : Fin 3 → ℝ := ![3, 3/2, 5/2]

lemma X_pos : ∀ ω, 0 < X ω := by
  intro ω
  fin_cases ω <;> simp [X]

lemma Y_pos : ∀ ω, 0 < Y ω := by
  intro ω
  fin_cases ω <;> simp [Y]

lemma tail : ∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
  intro x
  rw [P_apply, P_apply]
  apply ENNReal.ofReal_le_ofReal
  classical
  have hX0 : X 0 = 1 := by simp [X]
  have hX1 : X 1 = 2 := by simp [X]
  have hX2 : X 2 = 3 := by simp [X]
  have hY0 : Y 0 = 3 := by simp [Y]
  have hY1 : Y 1 = 3/2 := by simp [Y]
  have hY2 : Y 2 = 5/2 := by simp [Y]
  show ((if x < X 0 then (1/2 : ℝ) else 0) + (if x < X 1 then (3/10 : ℝ) else 0)
      + (if x < X 2 then (1/5 : ℝ) else 0))
    ≤ ((if x < Y 0 then (1/2 : ℝ) else 0) + (if x < Y 1 then (3/10 : ℝ) else 0)
      + (if x < Y 2 then (1/5 : ℝ) else 0))
  rw [hX0, hX1, hX2, hY0, hY1, hY2]
  split_ifs <;> first | (exfalso; linarith) | norm_num

lemma key (f g : Fin 3 → ℝ) (c : ℝ) (hf : P.map f = P.map g) (hg : g ⁻¹' {c} = {1}) :
    f 1 = c := by
  have h : P.map f {c} = P.map g {c} := by rw [hf]
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton c),
    Measure.map_apply (measurable_of_finite g) (measurableSet_singleton c), hg, P_apply, P_apply,
    ENNReal.ofReal_eq_ofReal_iff (p_nonneg _) (p_nonneg _)] at h
  by_contra hne
  have h1 : (1 : Fin 3) ∉ f ⁻¹' {c} := by simpa using hne
  have h2 : p {1} = 3/10 := by unfold p; simp
  rw [h2] at h
  unfold p at h
  rw [if_neg h1] at h
  split_ifs at h <;> norm_num at h

end OMA.D289930

open OMA.D289930 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  obtain ⟨N, hN, X', Y', Z, -, -, -, hX, hY, hZ⟩ :=
    h (Fin 3) P X Y (measurable_of_finite _) (measurable_of_finite _) X_pos Y_pos tail
  have h1N : (1 : Fin 3) ∉ N := by
    intro hmem
    rw [P_apply] at hN
    have h0 : p N ≤ 0 := ENNReal.ofReal_eq_zero.mp hN
    unfold p at h0
    rw [if_pos hmem] at h0
    split_ifs at h0 <;> norm_num at h0
  have hX1 : X' 1 = 2 := key X' X 2 hX (by ext i; fin_cases i <;> simp [X])
  have hY1 : Y' 1 = 3/2 := key Y' Y (3/2) hY (by ext i; fin_cases i <;> simp [Y]; norm_num)
  obtain ⟨hz, he⟩ := hZ 1 h1N
  rw [hX1, hY1] at he
  linarith
