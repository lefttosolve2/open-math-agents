import OMAStatements.S_arxiv_1809_01279
import Mathlib

open Polynomial OMA.S_arxiv_1809_01279 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01279.main := by
  intro n d z _ s i j hij w hw T T' π
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  refine ⟨fun hs => ?_, fun hs => ⟨?_, ?_, fun a hai haj => ?_⟩⟩
  · funext a
    have : reflectedWeights s i j w a = w a := by
      funext k; simp [reflectedWeights, hs]
    simp only [T, T', this]
  · have : reflectedWeights s i j w i = fun k => w j k + shift (w i k) (w j k) := by
      funext k; simp [reflectedWeights, hs]
    simp only [T, T', π, this, weightPolynomial]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [pow_add]
  · have : reflectedWeights s i j w j = fun k => w i k - shift (w i k) (w j k) := by
      funext k; simp [reflectedWeights, hs, Ne.symm hne]
    simp only [T, T', π, this, weightPolynomial]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [← pow_add]
    congr 1
    unfold shift
    split_ifs with h0
    · omega
    · by_cases hwi : w i k = 0
      · have := hw hs k hwi
        omega
      · omega
  · have : reflectedWeights s i j w a = w a := by
      funext k; simp [reflectedWeights, hs, hai, haj]
    simp only [T, T', this]
