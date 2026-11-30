import OMAStatements.S_mo_290624
import Mathlib

open OMA.S_mo_290624 MeasureTheory Set
open scoped ENNReal Classical

noncomputable section

namespace OMA.P290624

instance : IsFiniteMeasure uniform01 := by unfold uniform01; infer_instance

lemma uniform01_univ : uniform01 univ = 1 := by
  simp [uniform01]

lemma uniform01_upper (m : ℝ) : uniform01 (Iic m) = ENNReal.ofReal (min 1 m) := by
  unfold uniform01
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Iic m ∩ Ioc 0 1 = Ioc 0 (min 1 m) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  rw [this, Real.volume_Ioc, sub_zero]

lemma uniform01_lower (m : ℝ) : uniform01 (Ioi m) = ENNReal.ofReal (1 - max 0 m) := by
  unfold uniform01
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Ioi m ∩ Ioc 0 1 = Ioc (max 0 m) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]; tauto
  rw [this, Real.volume_Ioc]

lemma pointwise (p q : ℕ) (upper : Bool) (t : ℝ) (H : Finset (Edge p q)) (y : Edge p q → ℝ) :
    Measure.pi (fun _ : Fin p => uniform01) {x | ∀ v, passes upper t (rowSum H y x v)} =
    if ∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j))) then
          ∏ j : Fin p, factor upper (decide (paired j ∈ H)) t
            (otherSum H y (.inl j)) (otherSum H y (.inr (.inl j)))
        else 0 := by
  by_cases hP : ∀ j : Fin q, passes upper t (otherSum H y (.inr (.inr j)))
  · rw [if_pos hP]
    let T : Fin p → Set ℝ := fun j =>
      if paired j ∈ H then
        (if passes upper t (otherSum H y (.inl j) + 1) ∧ passes upper t (otherSum H y (.inr (.inl j)) + 1)
          then univ else ∅)
      else {s | passes upper t (otherSum H y (.inl j) + s) ∧ passes upper t (otherSum H y (.inr (.inl j)) + s)}
    have hset : {x | ∀ v, passes upper t (rowSum H y x v)} = Set.pi univ T := by
      ext x
      simp only [mem_setOf_eq, Sum.forall, mem_pi, mem_univ, true_implies]
      have e3 : ∀ b : Fin q, rowSum H y x (Sum.inr (Sum.inr b)) = otherSum H y (Sum.inr (Sum.inr b)) := by
        intro b; simp [rowSum]
      have e1 : ∀ a : Fin p, rowSum H y x (Sum.inl a) =
          otherSum H y (Sum.inl a) + (if paired a ∈ H then 1 else x a) := fun a => rfl
      have e2 : ∀ a : Fin p, rowSum H y x (Sum.inr (Sum.inl a)) =
          otherSum H y (Sum.inr (Sum.inl a)) + (if paired a ∈ H then 1 else x a) := fun a => rfl
      have hT : ∀ i, (passes upper t (otherSum H y (Sum.inl i) + (if paired i ∈ H then 1 else x i)) ∧
          passes upper t (otherSum H y (Sum.inr (Sum.inl i)) + (if paired i ∈ H then 1 else x i))) ↔
          x i ∈ T i := by
        intro i
        by_cases hi : paired i ∈ H <;> simp [T, hi]
      simp only [e1, e2, e3]
      constructor
      · rintro ⟨h1, h2, -⟩ i
        exact (hT i).1 ⟨h1 i, h2 i⟩
      · intro h
        exact ⟨fun i => ((hT i).2 (h i)).1, fun i => ((hT i).2 (h i)).2, hP⟩
    rw [hset, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hi : paired j ∈ H
    · by_cases hc : passes upper t (otherSum H y (.inl j) + 1) ∧ passes upper t (otherSum H y (.inr (.inl j)) + 1)
      · simp [T, hi, hc, factor, uniform01_univ]
      · simp [T, hi, hc, factor]
    · set a := otherSum H y (.inl j)
      set b := otherSum H y (.inr (.inl j))
      have hT : T j = {s | passes upper t (a + s) ∧ passes upper t (b + s)} := by simp only [T, if_neg hi]; rfl
      rw [hT]
      simp only [factor, hi, decide_false, Bool.false_eq_true, if_false]
      cases upper
      · have : {s | passes false t (a + s) ∧ passes false t (b + s)} = Ioi (max (t - a) (t - b)) := by
          ext s; simp only [passes, Bool.false_eq_true, if_false, mem_setOf_eq, mem_Ioi, max_lt_iff]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [this, uniform01_lower]; simp
      · have : {s | passes true t (a + s) ∧ passes true t (b + s)} = Iic (min (t - a) (t - b)) := by
          ext s; simp only [passes, if_true, mem_setOf_eq, mem_Iic, le_min_iff]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [this, uniform01_upper]; simp
  · rw [if_neg hP]
    have : {x | ∀ v, passes upper t (rowSum H y x v)} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hP
      intro j
      have := h (Sum.inr (Sum.inr j))
      simpa [rowSum] using this
    rw [this]
    exact measure_empty

end OMA.P290624

theorem OMA.solution : type_of% @OMA.S_mo_290624.main := by
  intro p q k _ _ upper t
  unfold OMA.S_mo_290624.average
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun H _ => lintegral_congr fun y => ?_
  exact OMA.P290624.pointwise p q upper t H y
