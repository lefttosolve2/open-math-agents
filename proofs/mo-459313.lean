import OMAStatements.S_mo_459313
import Mathlib

namespace OMA.S_mo_459313.Pf

open MeasureTheory OMA.S_mo_459313
open scoped ENNReal

theorem dir_add (a b : Phase) : direction (a + b) = direction a * direction b := by
  simp [direction, AddCircle.toCircle_add]

theorem norm_dir (a : Phase) : ‖direction a‖ = 1 := Circle.norm_coe _

theorem dir_diff (a s t : Phase) :
    ‖direction (-s + a) - direction (-t + a)‖ = ‖direction s - direction t‖ := by
  have h1 : direction (-s + a) = direction (-t + a) * direction (t - s) := by
    rw [← dir_add]; congr 1; abel
  have h2 : direction s = direction t * direction (s - t) := by
    rw [← dir_add]; congr 1; abel
  have h3 : direction (t - s) * direction (s - t) = 1 := by
    rw [← dir_add]; simp [direction]
  rw [h1, h2]
  have e1 : direction (-t + a) * direction (t - s) - direction (-t + a) =
      direction (-t + a) * (direction (t - s) - 1) := by ring
  have e2 : direction t * direction (s - t) - direction t =
      direction t * (direction (s - t) - 1) := by ring
  rw [e1, e2, norm_mul, norm_mul, norm_dir, norm_dir, one_mul, one_mul]
  have e3 : direction (t - s) - 1 = -(direction (t - s)) * (direction (s - t) - 1) := by
    linear_combination h3
  rw [e3, norm_mul, norm_neg, norm_dir, one_mul]

theorem endpoint_cont {n : ℕ} (σ : ℝ) : Continuous (endpoint (n := n) σ) := by
  unfold endpoint direction
  fun_prop

theorem endpoint_shift {n : ℕ} (σ : ℝ) (s : Phase) (y : Fin (n + 1) → Phase) :
    endpoint σ (-(Pi.single 0 s) + y) =
      endpoint σ y - direction (y 0) + direction (-s + y 0) := by
  unfold endpoint
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp
  ring

theorem part1 (n : ℕ) (σ ε : ℝ) (S : Finset Phase)
    (hS : (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖)) :
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  have hinv : (phases (n + 1)).IsAddLeftInvariant := by unfold phases; infer_instance
  set μ := phases (n + 1) with hμ
  set N : Set (Fin (n + 1) → Phase) := nearBoth σ ε with hN
  have hNopen : IsOpen N := by
    have h1 := (endpoint_cont (n := n + 1) σ).norm
    have h2 := (endpoint_cont (n := n + 1) (1 - σ)).norm
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hNm : MeasurableSet N := hNopen.measurableSet
  let A : Phase → Set (Fin (n + 1) → Phase) := fun s => (fun y => -(Pi.single 0 s) + y) ⁻¹' N
  have hAm : ∀ s, MeasurableSet (A s) := fun s =>
    (hNopen.preimage (continuous_const.add continuous_id)).measurableSet
  have hAμ : ∀ s, μ (A s) = μ N := fun s => measure_preimage_add μ _ N
  have hdisj : (↑S : Set Phase).PairwiseDisjoint A := by
    intro s hs t ht hst
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have h1 := hy1.1
    have h2 := hy2.1
    simp only at h1 h2
    rw [endpoint_shift] at h1 h2
    have hsep := hS hs ht hst
    have hlt : ‖direction (-s + y 0) - direction (-t + y 0)‖ < 2 * ε := by
      have := norm_sub_le (endpoint σ y - direction (y 0) + direction (-s + y 0))
        (endpoint σ y - direction (y 0) + direction (-t + y 0))
      have e : endpoint σ y - direction (y 0) + direction (-s + y 0) -
          (endpoint σ y - direction (y 0) + direction (-t + y 0)) =
          direction (-s + y 0) - direction (-t + y 0) := by ring
      rw [e] at this
      linarith
    rw [dir_diff] at hlt
    linarith
  have hU := measure_biUnion_finset hdisj (fun s _ => hAm s) (μ := μ)
  have hle : μ (⋃ s ∈ S, A s) ≤ 1 := by
    calc μ (⋃ s ∈ S, A s) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by
        simp only [μ, phases]
        exact measure_univ
  rw [hU] at hle
  simp only [hAμ, Finset.sum_const, nsmul_eq_mul] at hle
  exact hle

end OMA.S_mo_459313.Pf

open MeasureTheory OMA.S_mo_459313 OMA.S_mo_459313.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨part1, ?_⟩
  intro n σ ε hε
  have hd0 : direction (0 : Phase) = 1 := by simp [direction]
  have hdh : direction ((1 / 2 : ℝ) : Phase) = -1 := by
    simp only [direction, AddCircle.toCircle_apply_mk]
    rw [Circle.coe_exp]
    have : (2 * Real.pi / 1 * (1 / 2) : ℝ) = Real.pi := by ring
    rw [this]
    exact Complex.exp_pi_mul_I
  have hne : (0 : Phase) ≠ ((1 / 2 : ℝ) : Phase) := by
    intro h
    have := congrArg direction h
    rw [hd0, hdh] at this
    norm_num at this
  have hcard : ({0, ((1 / 2 : ℝ) : Phase)} : Finset Phase).card = 2 :=
    Finset.card_pair hne
  have h := part1 n σ ε {0, ((1 / 2 : ℝ) : Phase)} (by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rw [hd0, hdh]; norm_num; linarith
    · rw [hd0, hdh]; norm_num; linarith
    · exact absurd rfl hab)
  rw [hcard] at h
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  simpa using h
