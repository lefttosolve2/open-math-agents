import OMAStatements.S_arxiv_2006_04927
import Mathlib

/-!
Upper bound: the count is at most the size of the grid, (g + 1) ^ 2 ≤ 4 g ^ 2.
Lower bound: with d = 1 - a, the map (j, q) ↦ (g - j, q) injects the grid of j < d g / 2 and
q < d g / 4 into the counted set, which gives at least (d g / 2) (d g / 4) = d ^ 2 g ^ 2 / 8 points.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  intro a ha0 ha1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - a := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  refine ⟨δ ^ 2 / 8, 4, by positivity, by norm_num, fun g hg => ?_⟩
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hdg : δ * g ≤ g := by nlinarith
  have hag : δ * g = g - a * g := by rw [hδ]; ring
  unfold OMA.S_arxiv_2006_04927.latticeCount
  constructor
  · have hb1 : ∀ j : ℕ, j < ⌈δ * g / 2⌉₊ → (j : ℝ) < δ * g / 2 ∧ j ≤ g := by
      intro j hj
      have h := Nat.lt_ceil.1 hj
      exact ⟨h, by exact_mod_cast (show (j : ℝ) ≤ g by linarith)⟩
    have hb2 : ∀ q : ℕ, q < ⌈δ * g / 4⌉₊ → (q : ℝ) < δ * g / 4 ∧ q ≤ g := by
      intro q hq
      have h := Nat.lt_ceil.1 hq
      exact ⟨h, by exact_mod_cast (show (q : ℝ) ≤ g by linarith)⟩
    refine le_trans ?_ (Nat.cast_le.2 (Finset.card_le_card_of_injOn
      (fun p : ℕ × ℕ => (g - p.1, p.2))
      (s := Finset.range ⌈δ * g / 2⌉₊ ×ˢ Finset.range ⌈δ * g / 4⌉₊) ?_ ?_))
    · rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
      calc δ ^ 2 / 8 * (g : ℝ) ^ 2 = (δ * g / 2) * (δ * g / 4) := by ring
        _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨h1, h2⟩ := hb1 p.1 hp.1
      obtain ⟨h3, h4⟩ := hb2 p.2 hp.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub h2]
      linarith
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hq
      have h1 := (hb1 p.1 hp.1).2
      have h2 := (hb1 q.1 hq.1).2
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨e1, e2⟩ := hpq
      exact Prod.ext (by omega) e2
  · refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
    rw [Finset.card_product, Finset.card_range]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hgR) (by positivity : (0 : ℝ) ≤ 3 * g + 1)]
