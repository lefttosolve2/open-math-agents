import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H2
  intro S q hq c
  classical
  by_contra h
  push Not at h
  have huniv : (Finset.univ : Finset (Fin q)).Nonempty := by
    exact ⟨⟨0, hq⟩, by simp⟩
  have hsum_lt : (∑ j : Fin q, q * (S.filter (fun x => c x = j)).card) < ∑ _j : Fin q, S.card := by
    apply Finset.sum_lt_sum_of_nonempty (s := Finset.univ) huniv
    intro j hj
    exact h j
  have hsum : (∑ j : Fin q, (S.filter (fun x => c x = j)).card) = S.card := by
    have h' := Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset (Fin q)) c
    simpa using h'
  have hsum_lt' : q * S.card < q * S.card := by
    calc
      q * S.card = ∑ j : Fin q, q * (S.filter (fun x => c x = j)).card := by
        rw [← Finset.mul_sum, hsum]
      _ < ∑ _j : Fin q, S.card := hsum_lt
      _ = q * S.card := by simp
  omega
