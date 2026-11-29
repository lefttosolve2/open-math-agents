import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step: expanding `∏ a_j - 1` over nonempty subsets and taking the largest term

If the average over `z` of `χ z · (∏_{j < k} a_j(z) - 1)` has norm above `ε > 0`, then for some nonempty
`U ⊆ {0, …, k - 1}` the average of `χ z · ∏_{j ∈ U} (a_j(z) - 1)` has norm above `ε / 2^k`.

Proof. `∏ (1 + (a_j - 1)) = ∑_U ∏_{j ∈ U} (a_j - 1)` over all subsets `U` (`Finset.prod_one_add`), and the term
of `U = ∅` is `1` (`prod_sub_one`). The average is linear, so it is the sum over the at most `2^k` nonempty `U`
of the averages of `χ · ∏_{j ∈ U} (a_j - 1)`. If each of those had norm at most `ε / 2^k`, the triangle
inequality would give norm at most `ε` (`expand_core`). The statement is this with
`a_j(z) = μ ((z.1 + j z.2).val)`; nothing about `χ` or `μ` is used.
-/

namespace E142Exp

/-- `∏ a_j - 1 = ∑_{U ≠ ∅} ∏_{j ∈ U} (a_j - 1)`. -/
lemma prod_sub_one {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    (∏ j ∈ s, a j) - 1 = ∑ U ∈ s.powerset.erase ∅, ∏ j ∈ U, (a j - 1) := by
  have h1 := Finset.prod_one_add (f := fun j => a j - 1) s
  have h2 : ∏ j ∈ s, (1 + (a j - 1)) = ∏ j ∈ s, a j :=
    Finset.prod_congr rfl (fun j _ => by ring)
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset s), Finset.prod_empty, ← h1, h2]

/-- If the average of `χ · (∏ a_j - 1)` has norm above `ε`, one of the at most `2^k` nonempty `U` has the
average of `χ · ∏_{j ∈ U} (a_j - 1)` of norm above `ε / 2^k`. -/
lemma expand_core {α : Type} [Fintype α] {k : ℕ} (χ : α → ℂ) (a : α → Fin k → ℂ) (ε : ℝ)
    (hε : 0 < ε)
    (h : ε < ‖Finset.univ.expect (fun z => χ z * ((∏ j : Fin k, a z j) - 1))‖) :
    ∃ U : Finset (Fin k), U.Nonempty ∧
      ε / (2 : ℝ) ^ k < ‖Finset.univ.expect (fun z => χ z * ∏ j ∈ U, (a z j - 1))‖ := by
  by_contra hno
  push_neg at hno
  have e : Finset.univ.expect (fun z => χ z * ((∏ j : Fin k, a z j) - 1)) =
      ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        Finset.univ.expect (fun z => χ z * ∏ j ∈ U, (a z j - 1)) := by
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl (fun z _ => ?_)
    rw [prod_sub_one, Finset.mul_sum]
  rw [e] at h
  have hb : ‖∑ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        Finset.univ.expect (fun z => χ z * ∏ j ∈ U, (a z j - 1))‖ ≤ ε := by
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ U ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        ‖Finset.univ.expect (fun z => χ z * ∏ j ∈ U, (a z j - 1))‖ ≤ ε / (2 : ℝ) ^ k :=
      fun U hU => hno U (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hU))
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    have hc : ((((Finset.univ : Finset (Fin k)).powerset.erase ∅).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have h3 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k)).powerset) (a := ∅)
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h3
      exact_mod_cast h3
    rw [nsmul_eq_mul] at h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h4 : ((((Finset.univ : Finset (Fin k)).powerset.erase ∅).card : ℕ) : ℝ) * (ε / (2 : ℝ) ^ k) ≤
        (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hε.le hpos.le)
    have h5 : (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) = ε := mul_div_cancel₀ ε hpos.ne'
    linarith
  linarith

theorem expand : ∀ (k N : ℕ) [NeZero N] (μ : ℕ → ℝ) (χ : AddChar (ZMod N × ZMod N) ℂ) (ε : ℝ),
    0 < ε →
    ε < ‖Finset.univ.expect (fun z : ZMod N × ZMod N =>
      χ z * ((∏ j : Fin k, ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)) - 1))‖ →
    ∃ U : Finset (Fin k), U.Nonempty ∧
      ε / (2 : ℝ) ^ k < ‖Finset.univ.expect (fun z : ZMod N × ZMod N =>
        χ z * (∏ j ∈ U, (((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ) - 1)))‖ := by
  intro k N _ μ χ ε hε h
  exact expand_core (fun z => χ z)
    (fun z j => ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)) ε hε h

end E142Exp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  E142Exp.expand
