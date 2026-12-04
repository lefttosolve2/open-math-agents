import OMAStatements.S_arxiv_2210_14073
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  have hb0 : 0 < b - 1 := by linarith
  refine ⟨1 + 1 / (b - 1), by positivity, ?_⟩
  intro k
  dsimp only
  set x0 : ℝ := (k : ℝ) + 1 with hx0
  have hx0pos : 0 < x0 := by rw [hx0]; positivity
  have hx01 : 1 ≤ x0 := by rw [hx0]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  set f : ℝ → ℝ := fun x => x ^ (-b) with hf
  have hterm : ∀ j : ℕ, 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) = f (x0 + j) := by
    intro j
    simp only [hf, hx0]
    rw [Real.rpow_neg (by positivity), one_div]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  have hanti : ∀ N : ℕ, AntitoneOn f (Set.Icc x0 (x0 + N)) := by
    intro N x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hx0pos hx.1) hxy (by linarith)
  have hint : ∀ N : ℕ, ∫ x in x0..x0 + N, f x =
      (x0 ^ (1 - b) - (x0 + N) ^ (1 - b)) / (b - 1) := by
    intro N
    simp only [hf]
    rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
    · have h1 : -b + 1 = 1 - b := by ring
      rw [h1]
      have h2 : (1 - b) = -(b - 1) := by ring
      rw [h2, div_neg]
      ring
    · intro h0
      rw [Set.mem_uIcc] at h0
      rcases h0 with h0 | h0 <;> linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hnn : ∀ j : ℕ, 0 ≤ f (x0 + j) := by
    intro j
    simp only [hf]
    positivity
  have hpowpos : ∀ N : ℕ, 0 ≤ (x0 + N) ^ (1 - b) := fun N => by positivity
  have hsum : Summable (fun j : ℕ => f (x0 + j)) := by
    have hs := (Real.summable_nat_rpow_inv.mpr hb)
    have := (summable_nat_add_iff (k + 1)).mpr hs
    refine this.congr (fun j => ?_)
    simp only [hf, hx0]
    rw [Real.rpow_neg (by positivity)]
    push_cast
    ring_nf
  constructor
  · have hlim : Tendsto (fun N : ℕ => (x0 ^ (1 - b) - (x0 + N) ^ (1 - b)) / (b - 1)) atTop
        (𝓝 ((x0 ^ (1 - b) - 0) / (b - 1))) := by
      apply Tendsto.div_const
      apply Tendsto.const_sub
      have h1 : Tendsto (fun N : ℕ => x0 + (N : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have h2 := (tendsto_rpow_neg_atTop (show 0 < b - 1 by linarith)).comp h1
      refine h2.congr (fun N => ?_)
      simp only [Function.comp]
      congr 1
      ring
    rw [sub_zero] at hlim
    have hle : ∀ N : ℕ, (x0 ^ (1 - b) - (x0 + N) ^ (1 - b)) / (b - 1) ≤
        ∑' j : ℕ, f (x0 + j) := by
      intro N
      rw [← hint N]
      refine le_trans ((hanti N).integral_le_sum) ?_
      exact hsum.sum_le_tsum _ (fun j _ => hnn j)
    have := le_of_tendsto hlim (Eventually.of_forall hle)
    calc 1 / (b - 1) * x0 ^ (1 - b) = x0 ^ (1 - b) / (b - 1) := by ring
      _ ≤ _ := this
  · have hfx0 : f x0 ≤ x0 ^ (1 - b) := by
      simp only [hf]
      exact Real.rpow_le_rpow_of_exponent_le hx01 (by linarith)
    have hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n, f (x0 + i) ≤
        (1 + 1 / (b - 1)) * x0 ^ (1 - b) := by
      intro n
      have hb1 : 0 < b - 1 := by linarith
      cases n with
      | zero => simp; positivity
      | succ N =>
        rw [Finset.sum_range_succ']
        have hs := (hanti N).sum_le_integral
        rw [hint N] at hs
        have hs' : ∑ i ∈ Finset.range N, f (x0 + ((i : ℕ) + 1 : ℕ)) ≤
            (x0 ^ (1 - b) - (x0 + N) ^ (1 - b)) / (b - 1) := by
          refine le_trans (le_of_eq ?_) hs
          refine Finset.sum_congr rfl (fun i _ => ?_)
          push_cast
          ring_nf
        have h3 : (x0 ^ (1 - b) - (x0 + N) ^ (1 - b)) / (b - 1) ≤ x0 ^ (1 - b) / (b - 1) := by
          apply div_le_div_of_nonneg_right _ hb1.le
          linarith [hpowpos N]
        simp only [Nat.cast_zero, add_zero]
        have : (1 + 1 / (b - 1)) * x0 ^ (1 - b) = x0 ^ (1 - b) + x0 ^ (1 - b) / (b - 1) := by
          ring
        rw [this]
        linarith
    exact Real.tsum_le_of_sum_range_le hnn hbound
