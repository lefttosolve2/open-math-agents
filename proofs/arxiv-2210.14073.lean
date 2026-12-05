import OMAStatements.S_arxiv_2210_14073
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨1 + 1 / (b - 1), by positivity, ?_⟩
  intro k
  show (1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b) ≤ (∑' j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)) ∧
      (∑' j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b)) ≤ (1 + 1 / (b - 1)) * ((k : ℝ) + 1) ^ (1 - b)
  have hx0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hterm : ∀ j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) = ((k:ℝ) + 1 + j) ^ (-b) := by
    intro j
    rw [Real.rpow_neg (by positivity), one_div]
    congr 2
    push_cast
    ring
  have hsummable : Summable (fun j : ℕ => ((k:ℝ) + 1 + j) ^ (-b)) := by
    have h := (summable_nat_add_iff (k + 1)).2 (Real.summable_one_div_nat_rpow.2 hb)
    refine h.congr (fun j => ?_)
    rw [Real.rpow_neg (by positivity), one_div]
    congr 2
    push_cast
    ring
  simp only [hterm]
  have hnn : ∀ j : ℕ, 0 ≤ ((k:ℝ) + 1 + j) ^ (-b) := fun j => by positivity
  have hanti : ∀ a : ℕ, AntitoneOn (fun x : ℝ => x ^ (-b))
      (Set.Icc ((k:ℝ) + 1) ((k:ℝ) + 1 + a)) := by
    intro a x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hx0 hx.1) hxy (by linarith)
  have hint : ∀ a : ℕ, ∫ x in ((k:ℝ) + 1)..((k:ℝ) + 1 + a), x ^ (-b)
      = (((k:ℝ) + 1) ^ (1 - b) - ((k:ℝ) + 1 + a) ^ (1 - b)) / (b - 1) := by
    intro a
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    rw [integral_rpow]
    · rw [show -b + 1 = 1 - b by ring, div_eq_div_iff (by linarith) (by linarith)]
      ring
    · right
      refine ⟨by linarith, ?_⟩
      rw [Set.uIcc_of_le (by linarith)]
      intro h0
      linarith [h0.1]
  constructor
  · have hpart : ∀ a : ℕ, (((k:ℝ) + 1) ^ (1 - b) - ((k:ℝ) + 1 + a) ^ (1 - b)) / (b - 1)
        ≤ ∑' j : ℕ, ((k:ℝ) + 1 + j) ^ (-b) := by
      intro a
      rw [← hint a]
      exact ((hanti a).integral_le_sum).trans
        (hsummable.sum_le_tsum (Finset.range a) (fun i _ => hnn i))
    have h1 : Tendsto (fun a : ℕ => ((k:ℝ) + 1 + a)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop hb1).comp h1
    rw [show -(b - 1) = 1 - b by ring] at h2
    have hlim : Tendsto (fun a : ℕ =>
        (((k:ℝ) + 1) ^ (1 - b) - ((k:ℝ) + 1 + a) ^ (1 - b)) / (b - 1)) atTop
        (𝓝 ((((k:ℝ) + 1) ^ (1 - b) - 0) / (b - 1))) :=
      (tendsto_const_nhds.sub h2).div_const _
    have h3 := le_of_tendsto' hlim hpart
    rw [sub_zero] at h3
    rw [one_div, inv_mul_eq_div]
    exact h3
  · rw [hsummable.tsum_eq_zero_add]
    have h0 : ((k:ℝ) + 1 + ((0:ℕ):ℝ)) ^ (-b) ≤ ((k:ℝ) + 1) ^ (1 - b) := by
      rw [Nat.cast_zero, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have h1 : ∑' j : ℕ, ((k:ℝ) + 1 + ((j + 1 : ℕ) : ℝ)) ^ (-b)
        ≤ (1 / (b - 1)) * ((k:ℝ) + 1) ^ (1 - b) := by
      apply Real.tsum_le_of_sum_range_le (fun j => by positivity)
      intro a
      refine ((hanti a).sum_le_integral).trans ?_
      rw [hint a, one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ hb1.le
      linarith [Real.rpow_nonneg (show (0:ℝ) ≤ (k:ℝ) + 1 + a by positivity) (1 - b)]
    refine (add_le_add h0 h1).trans (le_of_eq ?_)
    ring
