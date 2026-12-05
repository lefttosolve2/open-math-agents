import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1

/-!
Proof of `ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R1.H1`.

1. **Image-fiber aggregation**: applying `Finset.card_eq_sum_card_fiberwise` along
   `g : (Fin n → Bool) → List Bool := fun x => f (List.ofFn x)` partitions the inverted inputs
   `{x | f (invert (n, g x, r)) = g x}` by their image `y = g x`, and each fiber coincides with
   `{x | g x = y}` because membership in the outer filter already guarantees `f (invert (n, y, r)) = y`.
2. **Exponent monotonicity**: for `1 ≤ n` and `k₁ ≤ k₂`, `0 < (n : ℚ) ^ k₁ ≤ (n : ℚ) ^ k₂`,
   so `one_div_le_one_div_of_le` gives `1 / n ^ k₂ ≤ 1 / n ^ k₁`.
-/

namespace OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1

open Finset

private lemma fiber_aggregation
    (f : List Bool → List Bool) (invert : ℕ × List Bool × List Bool → List Bool)
    (n m : ℕ) (r : Fin m → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool =>
      let y := f (List.ofFn x)
      f (invert (n, y, List.ofFn r)) = y).card =
    ∑ y ∈ ((Finset.univ : Finset (Fin n → Bool)).image (fun x => f (List.ofFn x))).filter
        (fun y => f (invert (n, y, List.ofFn r)) = y),
      (Finset.univ.filter fun x : Fin n → Bool => f (List.ofFn x) = y).card := by
  let g : (Fin n → Bool) → List Bool := fun x => f (List.ofFn x)
  let S := Finset.univ.filter (fun x : Fin n → Bool => f (invert (n, g x, List.ofFn r)) = g x)
  let T := ((Finset.univ : Finset (Fin n → Bool)).image g).filter
    (fun y => f (invert (n, y, List.ofFn r)) = y)
  have hmaps : ∀ x ∈ S, g x ∈ T := by
    intro x hx
    simp only [S, T, mem_filter, mem_univ, true_and, mem_image] at hx ⊢
    exact ⟨⟨x, rfl⟩, hx⟩
  change S.card = ∑ y ∈ T, (Finset.univ.filter fun x : Fin n → Bool => g x = y).card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun y hy => ?_
  congr 1
  ext x
  simp only [S, T, mem_filter, mem_univ, true_and] at hy ⊢
  constructor
  · exact fun h => h.2
  · intro hgx
    exact ⟨by rw [hgx]; exact hy.2, hgx⟩

private lemma one_div_pow_anti (k₁ k₂ n : ℕ) (hk : k₁ ≤ k₂) (hn : 1 ≤ n) :
    (1 : ℚ) / (n : ℚ) ^ k₂ ≤ (1 : ℚ) / (n : ℚ) ^ k₁ := by
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hpos : (0 : ℚ) < (n : ℚ) ^ k₁ := pow_pos (by linarith) k₁
  have hpow : (n : ℚ) ^ k₁ ≤ (n : ℚ) ^ k₂ := pow_le_pow_right₀ hn1 hk
  exact one_div_le_one_div_of_le hpos hpow

end OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1.H1 :=
  ⟨OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1.fiber_aggregation,
   OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R1_H1.one_div_pow_anti⟩
