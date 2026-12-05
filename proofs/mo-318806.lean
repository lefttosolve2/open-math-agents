import OMAStatements.S_mo_318806
import Mathlib

/-!
# Proof of discontinuous transition probabilities (`mo-318806`)

We define the two-state transition kernel `P s t` on `Bool`: it is the identity
matrix `if i = j then 1 else 0` unless `s < 1` and `1 ≤ t`, in which case every
entry equals `1 / 2`. Row sums equal `1`, `P t t` is the identity, the
Chapman–Kolmogorov identity holds because crossing `1` splits uniquely across
`u < 1` versus `1 ≤ u`, and `t ↦ P 0 t false true` jumps from `0` for `t < 1`
to `1 / 2` at `t = 1`.
-/

namespace OMA.P_mo_318806

private noncomputable def kernel (s t : ℝ) (i j : Bool) : ℝ :=
  if s < 1 ∧ 1 ≤ t then (1 / 2 : ℝ) else if i = j then 1 else 0

private lemma solve_main :
    ∃ P : ℝ → ℝ → Bool → Bool → ℝ,
      (∀ s t, s ≤ t → ∀ i j, 0 ≤ P s t i j) ∧
      (∀ s t, s ≤ t → ∀ i, ∑ j : Bool, P s t i j = 1) ∧
      (∀ t i j, P t t i j = if i = j then 1 else 0) ∧
      (∀ s u t, s ≤ u → u ≤ t → ∀ i j,
        P s t i j = ∑ k : Bool, P s u i k * P u t k j) ∧
      ¬ ContinuousAt (fun t => P 0 t false true) 1 := by
  refine ⟨kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    dsimp [kernel]
    split_ifs <;> norm_num
  · intro s t _ i
    rw [Fintype.sum_bool]
    by_cases h : s < 1 ∧ 1 ≤ t <;> cases i <;> simp [kernel, h] <;> norm_num
  · intro t i j
    have hnot : ¬ (t < 1 ∧ 1 ≤ t) := fun h => by linarith
    simp [kernel, hnot]
  · intro s u t hsu hut i j
    rw [Fintype.sum_bool]
    dsimp [kernel]
    by_cases hu : u < 1
    · have hu1 : ¬ (1 ≤ u) := by linarith
      have hs1 : s < 1 := by linarith
      simp only [hu1, and_false, ↓reduceIte]
      by_cases ht : 1 ≤ t
      · simp only [hs1, hu, ht, and_self, ↓reduceIte]
        cases i <;> cases j <;> norm_num
      · simp only [ht, and_false, ↓reduceIte]
        cases i <;> cases j <;> norm_num
    · have hu1 : 1 ≤ u := le_of_not_gt hu
      have ht1 : 1 ≤ t := le_trans hu1 hut
      simp only [hu, false_and, ↓reduceIte]
      by_cases hs : s < 1
      · simp only [hs, hu1, ht1, and_self, ↓reduceIte]
        cases i <;> cases j <;> norm_num
      · simp only [hs, false_and, ↓reduceIte]
        cases i <;> cases j <;> norm_num
  · intro hcont
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδpos, hδ⟩ := hcont (1 / 4) (by norm_num)
    let t : ℝ := 1 - min (δ / 2) (1 / 2)
    have hmpos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hdist_t : dist t 1 < δ := by
      rw [Real.dist_eq]
      dsimp [t]
      have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      rw [show (1 - min (δ / 2) (1 / 2)) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
        abs_of_pos hmpos]
      linarith
    have hval := hδ hdist_t
    have ht1 : ¬ (1 ≤ t) := by
      dsimp [t]
      linarith
    have hft : kernel 0 t false true = 0 := by
      simp [kernel, ht1]
    have hf1 : kernel 0 1 false true = 1 / 2 := by
      have h01 : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := ⟨by norm_num, le_rfl⟩
      simp [kernel, h01]
    rw [hft, hf1, Real.dist_eq] at hval
    norm_num at hval

end OMA.P_mo_318806

theorem OMA.solution : type_of% @OMA.S_mo_318806.main :=
  OMA.P_mo_318806.solve_main
