import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1
import Mathlib

/-!
Proof of `H2` of the reduction `Erdos1052.erdos_1052.R3.H2.R3.H3.R3.H4.R1`
(reduction by bennybuoy, PR 73135): products `∏ (1 + 1/q i)` with at most `B`
factors that stay below 2 stay below 2 by a uniform gap.

We prove a stronger statement by induction on `B`, with a rational weight `x > 0` in front
of the product. If `x ≥ 2` there is nothing to prove. Otherwise pick `M` with
`4 (B + 1) / (2 - x) < M`.
* If some `q i ≤ M`, take that factor out and fold it into the weight:
  `x * (1 + 1/q i)` is one of finitely many weights, one for each value `m ≤ M`.
  The induction hypothesis gives a gap for each of them, and we keep the smallest.
* If every `q i > M`, the lemma `tail_loss` of the reduction file gives
  `x * P - x ≤ 2 (B + 1) / M < (2 - x) / 2`, so `x * P ≤ 2 - (2 - x) / 2`.
The step itself is the case `x = 1`, with `1 / (D + 1)` below the gap.
-/

namespace Desk2Gap

lemma one_le_prod_inv (s : Finset ℕ) (q : ℕ → ℕ) :
    1 ≤ ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) :=
  Finset.one_le_prod fun i _ => by
    have : (0 : ℚ) ≤ ((q i : ℚ))⁻¹ := by positivity
    linarith

lemma gap (B : ℕ) : ∀ x : ℚ, 0 < x → ∃ δ : ℚ, 0 < δ ∧
    ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B → (∀ i ∈ s, 0 < q i) →
      x * ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) < 2 →
      x * ∏ i ∈ s, (1 + ((q i : ℚ))⁻¹) + δ ≤ 2 := by
  induction B with
  | zero =>
    intro x hx
    by_cases hx2 : 2 ≤ x
    · refine ⟨1, one_pos, ?_⟩
      intro s q _ _ hlt
      nlinarith [one_le_prod_inv s q]
    · refine ⟨2 - x, by linarith, ?_⟩
      intro s q hs _ _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)]
      simp
  | succ B ih =>
    intro x hx
    choose! δf hδpos hδ using ih
    by_cases hx2 : 2 ≤ x
    · refine ⟨1, one_pos, ?_⟩
      intro s q _ _ hlt
      nlinarith [one_le_prod_inv s q]
    push Not at hx2
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * ((B : ℚ) + 1) / (2 - x))
    have hMpos : (0 : ℚ) < M := lt_of_le_of_lt (by
      apply div_nonneg <;> [positivity; linarith]) hM
    let xm : ℕ → ℚ := fun m => x * (1 + ((m : ℚ))⁻¹)
    have hxm : ∀ m, 0 < xm m := fun m => by
      have : (0 : ℚ) ≤ ((m : ℚ))⁻¹ := by positivity
      exact mul_pos hx (by linarith)
    obtain ⟨m0, -, hmin⟩ := (Finset.range (M + 1)).exists_min_image (fun m => δf (xm m))
      ⟨0, by simp⟩
    refine ⟨min ((2 - x) / 2) (δf (xm m0)), lt_min (by linarith) (hδpos _ (hxm m0)), ?_⟩
    intro s q hs hq hlt
    by_cases hsm : ∃ i ∈ s, q i ≤ M
    · obtain ⟨i, hi, hiM⟩ := hsm
      have hsplit : x * ∏ j ∈ s, (1 + ((q j : ℚ))⁻¹) =
          xm (q i) * ∏ j ∈ s.erase i, (1 + ((q j : ℚ))⁻¹) := by
        rw [← Finset.mul_prod_erase s _ hi]
        simp only [xm]
        ring
      have hcard : (s.erase i).card ≤ B := by
        rw [Finset.card_erase_of_mem hi]; omega
      have key := hδ (xm (q i)) (hxm _) (s.erase i) q hcard
        (fun j hj => hq j (Finset.mem_of_mem_erase hj)) (hsplit ▸ hlt)
      have hle : δf (xm m0) ≤ δf (xm (q i)) :=
        hmin (q i) (Finset.mem_range.mpr (by omega))
      rw [hsplit]
      linarith [min_le_right ((2 - x) / 2) (δf (xm m0))]
    · push Not at hsm
      have hloss := OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.tail_loss s
        (fun j => ((q j : ℚ))⁻¹) x (1 / M) hx.le (by
        intro j hj
        refine ⟨by positivity, ?_⟩
        have hqj : (M : ℚ) < q j := by exact_mod_cast hsm j hj
        rw [one_div]
        exact inv_anti₀ hMpos hqj.le) hlt.le
      have hcardq : (s.card : ℚ) ≤ B + 1 := by exact_mod_cast hs
      have h1 : (s.card : ℚ) * 2 * (1 / M) ≤ ((B : ℚ) + 1) * 2 * (1 / M) := by
        gcongr
      have h2 : ((B : ℚ) + 1) * 2 * (1 / M) < (2 - x) / 2 := by
        have hx2' : (0 : ℚ) < 2 - x := by linarith
        rw [div_lt_iff₀ hx2'] at hM
        rw [mul_one_div, div_lt_iff₀ hMpos]
        nlinarith
      linarith [min_le_left ((2 - x) / 2) (δf (xm m0))]

end Desk2Gap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1.H2 := by
  intro B
  obtain ⟨δ, hδ, h⟩ := Desk2Gap.gap B 1 one_pos
  obtain ⟨D, hD⟩ := exists_nat_one_div_lt hδ
  refine ⟨D, fun s q hs hq hlt => ?_⟩
  have := h s q hs hq (by simpa using hlt)
  simp only [one_mul] at this
  linarith
