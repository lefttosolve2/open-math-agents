import OMAStatements.S_mo_156921
import Mathlib

/-!
# Proof of MathOverflow 156921

Verification of `OMA.S_mo_156921.main`:
for a dependent joint distribution `p` on `Fin 2 × Fin 2`, any function `f : Fin 2 → β` such that
`f(Y)` is independent of `X` must be constant (otherwise `f 0 ≠ f 1` forces `p a 0 = pX a * pY 0`
and hence `p a b = pX a * pY b` everywhere), and a constant function `f(Y)` is independent of `Y`.
-/

namespace OMA.P_mo_156921

open Finset OMA.S_mo_156921

private lemma main_proof :
    ∀ (β : Type) [DecidableEq β] (p : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → β),
      (∀ a b, 0 ≤ p a b) → ∑ a, ∑ b, p a b = 1 →
      (∃ a b, p a b ≠ pX p a * pY p b) →
      (∀ a z, ∑ b ∈ univ.filter (fun b => f b = z), p a b =
          pX p a * ∑ b ∈ univ.filter (fun b => f b = z), pY p b) →
      ∀ b z, (if f b = z then pY p b else 0) =
          pY p b * ∑ b' ∈ univ.filter (fun b' => f b' = z), pY p b' := by
  intro β _ p f _hp_nonneg hp_sum hdep hind
  have hpY_sum : pY p 0 + pY p 1 = 1 := by
    unfold pY
    simp only [Fin.sum_univ_two] at hp_sum ⊢
    linarith
  by_cases hfeq : f 0 = f 1
  · intro b z
    rw [Finset.sum_filter, Fin.sum_univ_two]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · by_cases hfz : f 0 = z
      · have hf1 : f 1 = z := hfeq.symm.trans hfz
        simp [hfz, hf1, hpY_sum]
      · have hf1 : f 1 ≠ z := fun h => hfz (hfeq.trans h)
        simp [hfz, hf1]
    · by_cases hfz : f 1 = z
      · have hf0 : f 0 = z := hfeq.trans hfz
        simp [hf0, hfz, hpY_sum]
      · have hf0 : f 0 ≠ z := fun h => hfz (hfeq.symm.trans h)
        simp [hf0, hfz]
  · exfalso
    have hp0 : ∀ a : Fin 2, p a 0 = pX p a * pY p 0 := by
      intro a
      have h := hind a (f 0)
      rw [Finset.sum_filter, Fin.sum_univ_two, Finset.sum_filter, Fin.sum_univ_two] at h
      simp only [Fin.isValue, ↓reduceIte, Ne.symm hfeq, add_zero] at h
      exact h
    have hp_all : ∀ a b : Fin 2, p a b = pX p a * pY p b := by
      intro a b
      fin_cases b
      · exact hp0 a
      · have hX : p a 0 + p a 1 = pX p a := by
          unfold pX
          rw [Fin.sum_univ_two]
        have h0 := hp0 a
        calc
          p a 1 = pX p a - p a 0 := by linarith
          _ = pX p a * (1 - pY p 0) := by rw [h0]; ring
          _ = pX p a * pY p 1 := by rw [show (1 : ℝ) - pY p 0 = pY p 1 by linarith]
    rcases hdep with ⟨a, b, hab⟩
    exact hab (hp_all a b)

end OMA.P_mo_156921

/-- Affirmative proof of `OMA.S_mo_156921.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_156921.main := OMA.P_mo_156921.main_proof
