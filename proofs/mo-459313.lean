import OMAStatements.S_mo_459313
import Mathlib

namespace OMA.X_mo_459313

open OMA.S_mo_459313 MeasureTheory
open scoped ENNReal

def T {n : ℕ} (a : Phase) (x : Fin (n + 1) → Phase) : Fin (n + 1) → Phase :=
  fun i => if i = 0 then x i + a else x i

lemma T_mp (n : ℕ) (a : Phase) :
    MeasurePreserving (T (n := n) a) (phases (n + 1)) (phases (n + 1)) := by
  have h : ∀ i : Fin (n + 1), MeasurePreserving (fun y : Phase => if i = 0 then y + a else y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    intro i
    by_cases hi : i = 0
    · simp only [hi, if_true]
      exact measurePreserving_add_right _ a
    · simp only [hi, if_false]
      exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h

lemma dir_add (y a : Phase) : direction (y + a) = direction y * direction a := by
  simp [direction, AddCircle.toCircle_add]

lemma norm_dir (y : Phase) : ‖direction y‖ = 1 := Circle.norm_coe _

lemma ep_diff {n : ℕ} (σ : ℝ) (x : Fin (n + 1) → Phase) (a b : Phase) :
    endpoint σ (T a x) - endpoint σ (T b x) = direction (x 0 + a) - direction (x 0 + b) := by
  simp only [endpoint, T, Fin.sum_univ_succ, if_true, Fin.succ_ne_zero, if_false]
  simp

lemma cont_ep {n : ℕ} (σ : ℝ) : Continuous (endpoint (n := n) σ) := by
  have hd : Continuous direction :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  unfold endpoint
  fun_prop

lemma meas_near {n : ℕ} (σ ε : ℝ) : MeasurableSet (nearBoth (n := n) σ ε) :=
  ((isOpen_lt (continuous_norm.comp (cont_ep σ)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (cont_ep (1 - σ))) continuous_const)).measurableSet

lemma part1 (n : ℕ) (σ ε : ℝ) (S : Finset Phase)
    (hS : (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖)) :
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  let A : Phase → Set (Fin (n + 1) → Phase) := fun a => T a ⁻¹' nearBoth σ ε
  have hA : ∀ a, phases (n + 1) (A a) = phases (n + 1) (nearBoth σ ε) := fun a =>
    (T_mp n a).measure_preimage (meas_near σ ε).nullMeasurableSet
  have hdisj : (↑S : Set Phase).PairwiseDisjoint A := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    have h1 : ‖endpoint σ (T a x)‖ < ε := hxa.1
    have h2 : ‖endpoint σ (T b x)‖ < ε := hxb.1
    have h3 := hS ha hb hab
    have h4 : ‖endpoint σ (T a x) - endpoint σ (T b x)‖ = ‖direction a - direction b‖ := by
      rw [ep_diff, dir_add, dir_add, ← mul_sub, norm_mul, norm_dir, one_mul]
    have h5 := norm_sub_le (endpoint σ (T a x)) (endpoint σ (T b x))
    linarith
  have hprob : IsProbabilityMeasure (phases (n + 1)) := by
    unfold phases
    infer_instance
  have hm : ∀ a ∈ S, MeasurableSet (A a) := fun a _ =>
    (T_mp n a).measurable (meas_near σ ε)
  calc (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε)
      = ∑ a ∈ S, phases (n + 1) (A a) := by
        rw [Finset.sum_congr rfl fun a _ => hA a, Finset.sum_const, nsmul_eq_mul]
    _ = phases (n + 1) (⋃ a ∈ S, A a) := (measure_biUnion_finset hdisj hm).symm
    _ ≤ 1 := prob_le_one

lemma dir_half : direction ((1 / 2 : ℝ) : Phase) = -1 := by
  simp only [direction, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have : (2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) = Real.pi := by ring
  rw [this, Complex.exp_pi_mul_I]

lemma dir_zero : direction (0 : Phase) = 1 := by
  simp [direction]

end OMA.X_mo_459313

open OMA.S_mo_459313 OMA.X_mo_459313 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨fun n σ ε S hS => part1 n σ ε S hS, fun n σ ε hε => ?_⟩
  have hne : (0 : Phase) ≠ ((1 / 2 : ℝ) : Phase) := by
    intro h
    have := congrArg direction h
    rw [dir_zero, dir_half] at this
    norm_num at this
  have hS : (↑({0, ((1 / 2 : ℝ) : Phase)} : Finset Phase) : Set Phase).Pairwise
      (fun a b => 2 * ε ≤ ‖direction a - direction b‖) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [dir_zero, dir_half]; norm_num; linarith
    · rw [dir_zero, dir_half]; norm_num; linarith
    · exact absurd rfl hab
  have h := part1 n σ ε _ hS
  rw [Finset.card_pair hne] at h
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  exact_mod_cast h
