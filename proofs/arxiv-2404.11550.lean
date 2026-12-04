import OMAStatements.S_arxiv_2404_11550
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α h ε hε
  let β := α + ε
  let q (m : ℕ) := ‖A m‖ / ((m : ℝ) + 1) ^ β
  have hb : Summable q := h β (lt_add_of_pos_right _ hε)
  have hp (m : ℕ) (γ : ℝ) : 0 < ((m : ℝ) + 1) ^ γ := by positivity
  have hq (m : ℕ) : 0 ≤ q m := div_nonneg (norm_nonneg _) (hp _ _).le
  refine ⟨isLittleO_of_tendsto (fun m hm => (hp m β).ne' hm |>.elim) hb.tendsto_atTop_zero, ?_⟩
  let C := ∑' m, q m
  refine IsBigO.of_bound C (Eventually.of_forall fun N => ?_)
  have hn : 0 ≤ ∑ m ∈ Finset.range N, ‖A m‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (hp N _).le]
  have hpow (m : ℕ) (hm : m ∈ Finset.range N) :
      ((m : ℝ) + 1) ^ β ≤ ((N : ℝ) + 1) ^ max 0 β := by
    have h₁ : 1 ≤ (m : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg m)
    have h₂ : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact add_le_add_left (by exact_mod_cast (Finset.mem_range.mp hm).le) 1
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (le_max_right 0 _)).trans
      (Real.rpow_le_rpow (by positivity) h₂ (le_max_left 0 _))
  calc
    (∑ m ∈ Finset.range N, ‖A m‖) ≤
        ∑ m ∈ Finset.range N, q m * ((N : ℝ) + 1) ^ max 0 β := by
      apply Finset.sum_le_sum
      intro m hm
      have h₁ := mul_le_mul_of_nonneg_left (hpow m hm) (hq m)
      simpa only [q, div_mul_cancel₀ _ (hp m β).ne'] using h₁
    _ = (∑ m ∈ Finset.range N, q m) * ((N : ℝ) + 1) ^ max 0 β := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.sum_le_tsum _ (fun m _ => hq m)) (hp N _).le
