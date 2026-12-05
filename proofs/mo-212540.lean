import OMAStatements.S_mo_212540
import Mathlib

/-!
# Proof of MathOverflow 212540

Deterministic pathwise argument for `OMA.S_mo_212540.main`:
if `w : ℝ → ℝ` is continuous, vanishes at arbitrarily small positive times, and has
strictly positive running maximum on `[0, t]` for every `t > 0`, then every `ε > 0`
admits a positive time `t < ε` with `w t = 0` and `0 < sSup (w '' Set.Icc 0 t)`,
forcing `sInf {t | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc 0 t)} = 0`.
-/

namespace OMA.P_mo_212540

private lemma main_proof : ∀ (w : ℝ → ℝ) (c : ℝ), Continuous w →
    (∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ w t = 0) →
    (∀ t > 0, ∃ s ∈ Set.Icc (0 : ℝ) t, 0 < w s) →
    sInf {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} = 0 := by
  intro w c hw hzeros hpos
  let A : Set ℝ := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}
  change sInf A = 0
  have hA_nonneg : ∀ t ∈ A, (0 : ℝ) ≤ t := fun _ ht => ht.1.le
  have hA_bddBelow : BddBelow A := ⟨0, hA_nonneg⟩
  have h_eps : ∀ ε > 0, ∃ t ∈ A, t < ε := by
    intro ε hε
    rcases hzeros ε hε with ⟨t, ht_pos, ht_lt, hwt⟩
    rcases hpos t ht_pos with ⟨s, hs_mem, hws⟩
    have hbdd : BddAbove (w '' Set.Icc (0 : ℝ) t) := (isCompact_Icc.image hw).bddAbove
    have hle_sup : w s ≤ sSup (w '' Set.Icc (0 : ℝ) t) := le_csSup hbdd ⟨s, hs_mem, rfl⟩
    have htA : t ∈ A := by
      refine ⟨ht_pos, ?_⟩
      rw [hwt, abs_zero, mul_zero]
      exact lt_of_lt_of_le hws hle_sup
    exact ⟨t, htA, ht_lt⟩
  rcases h_eps 1 one_pos with ⟨t₀, ht₀, _⟩
  have hA_ne : A.Nonempty := ⟨t₀, ht₀⟩
  have h0_le : 0 ≤ sInf A := le_csInf hA_ne hA_nonneg
  have h_le_0 : sInf A ≤ 0 := by
    by_contra hlt
    push Not at hlt
    rcases h_eps (sInf A) hlt with ⟨t, htA, ht_lt⟩
    have hle : sInf A ≤ t := csInf_le hA_bddBelow htA
    linarith
  exact le_antisymm h_le_0 h0_le

end OMA.P_mo_212540

/-- Affirmative proof of `OMA.S_mo_212540.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212540.main := OMA.P_mo_212540.main_proof
