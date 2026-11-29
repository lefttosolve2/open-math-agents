import OMAStatements.S_mo_150906
import Mathlib

namespace OMA.Proof_mo_150906

open OMA.S_mo_150906

private lemma localMaximaCard_le (N : ℕ) (G : SimpleGraph (Fin N)) (σ : Equiv.Perm (Fin N)) :
    localMaximaCard G σ ≤ N := by
  unfold localMaximaCard localMaximaValues
  calc
    (Finset.univ.image (fun i : Fin N => localMaximum G σ i)).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := by simp

private lemma main_proof :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.Connected → expectedLocalMaxima G ≤ c * (N : ℝ) := by
  refine ⟨1, zero_lt_one, fun N G _ => ?_⟩
  rw [one_mul]
  unfold expectedLocalMaxima
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ)
        ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) := by
          apply Finset.sum_le_sum
          intro σ _
          exact_mod_cast localMaximaCard_le N G σ
    _ = (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
          simp [mul_comm]

end OMA.Proof_mo_150906

theorem OMA.solution : type_of% @OMA.S_mo_150906.main :=
  OMA.Proof_mo_150906.main_proof
