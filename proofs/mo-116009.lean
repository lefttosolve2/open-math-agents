import OMAStatements.S_mo_116009
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Order.Group.Lattice

open MeasureTheory ProbabilityTheory Set OMA.S_mo_116009
open scoped ENNReal

private lemma split_ite {Ω E : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Set Ω} (ha : MeasurableSet A) [DecidablePred (· ∈ A)]
    (f g : Ω → E) (B : Set E) :
    P ((fun x => if x ∈ A then f x else g x) ⁻¹' B) =
      P ((f ⁻¹' B) ∩ A) + P ((g ⁻¹' B) \ A) := by
  rw [← measure_inter_add_sdiff _ ha]
  congr 2
  · ext x
    by_cases h : x ∈ A <;> simp [h]
  · ext x
    by_cases h : x ∈ A <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_116009.main := by
  intro Ω _ P _ X Y mx my hxy hx hy hneg
  classical
  let A := positiveAtOne
  have ma : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply 1)
  let V := fun w : ℝ → ℝ => if w ∈ A then w else -w
  let R := fun w : ℝ → ℝ => if w ∈ A then -w else w
  have mv : Measurable V := Measurable.ite ma measurable_id measurable_id.neg
  have mr : Measurable R := Measurable.ite ma measurable_id.neg measurable_id
  let Z := fun ω => if ω ∈ X ⁻¹' A then V (Y ω) else R (Y ω)
  have mz : Measurable Z := Measurable.ite (mx ma) (mv.comp my) (mr.comp my)
  have hxc : P (X ⁻¹' Aᶜ) = 1 / 2 := by
    rw [preimage_compl, measure_compl (mx ma) (measure_ne_top P _), measure_univ, hx]
    exact ENNReal.sub_half ENNReal.one_ne_top
  have law : P.map Z = P.map Y := by
    ext B mb
    rw [Measure.map_apply mz mb, Measure.map_apply my mb]
    have hn : P ((fun ω => -Y ω) ⁻¹' B) = P (Y ⁻¹' B) := by
      have hmy : Measurable (fun ω => -Y ω) := my.neg
      rw [← Measure.map_apply hmy mb, hneg, Measure.map_apply my mb]
    have hs : P (Y ⁻¹' (V ⁻¹' B)) + P (Y ⁻¹' (R ⁻¹' B)) =
        P (Y ⁻¹' B) + P (Y ⁻¹' B) := by
      change P ((fun ω => if ω ∈ Y ⁻¹' A then Y ω else -Y ω) ⁻¹' B) +
        P ((fun ω => if ω ∈ Y ⁻¹' A then -Y ω else Y ω) ⁻¹' B) = _
      rw [split_ite P (my ma), split_ite P (my ma)]
      rw [add_assoc, ← add_assoc (P (_ \ _)), add_comm (P (_ \ _)),
        measure_inter_add_sdiff _ (my ma), hn, add_comm (P (Y ⁻¹' B)),
        ← add_assoc, measure_inter_add_sdiff _ (my ma)]
    unfold Z
    rw [split_ite P (mx ma)]
    change P (Y ⁻¹' (V ⁻¹' B) ∩ X ⁻¹' A) + P (Y ⁻¹' (R ⁻¹' B) ∩ X ⁻¹' Aᶜ) = _
    rw [hxy.symm.measure_inter_preimage_eq_mul _ _ (mv mb) ma,
      hxy.symm.measure_inter_preimage_eq_mul _ _ (mr mb) ma.compl, hx, hxc,
      ← add_mul, hs, add_mul, mul_one_div, ENNReal.add_halves]
  have absEq (ω : Ω) : reflected (Z ω) = reflected (Y ω) := by
    funext t
    by_cases h : ω ∈ X ⁻¹' A <;> by_cases k : Y ω ∈ A <;>
      simp only [reflected, Z, V, R, h, k, ↓reduceIte, Pi.neg_apply, abs_neg]
  refine ⟨Z, mz, law, absEq, ?_, ?_⟩
  · have mf : Measurable reflected := measurable_pi_lambda _ fun t => (continuous_abs.measurable.comp (measurable_pi_apply t))
    rw [show reflected ∘ Z = reflected ∘ Y from funext absEq]
    exact hxy.comp mf mf
  · intro hind
    have empty : X ⁻¹' Aᶜ ∩ Z ⁻¹' A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ω h
      have hn : ω ∉ X ⁻¹' A := h.1
      have hz : 0 < Z ω 1 := h.2
      by_cases k : Y ω ∈ A
      · have hk : 0 < Y ω 1 := k
        simp only [Z, hn, R, k, ↓reduceIte, Pi.neg_apply] at hz
        exact (not_lt.mpr (neg_nonpos.mpr hk.le)) hz
      · have hk : ¬ 0 < Y ω 1 := k
        simp only [Z, hn, R, k, ↓reduceIte] at hz
        exact hk hz
    have hz : P (Z ⁻¹' A) = P (Y ⁻¹' A) := by
      rw [← Measure.map_apply mz ma, law, Measure.map_apply my ma]
    have e := hind.measure_inter_preimage_eq_mul Aᶜ A ma.compl ma
    rw [empty, measure_empty, hxc, hz] at e
    exact (mul_ne_zero (show (1 : ℝ≥0∞) / 2 ≠ 0 by norm_num) hy) e.symm
