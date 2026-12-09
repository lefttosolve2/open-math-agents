import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1_H2_R1
import Mathlib

namespace CyclePacking
open SimpleGraph
open scoped BigOperators

/-- Deleting a uniformly chosen vertex loses exactly a `2/n` fraction of the edges on average. -/
theorem deletion {W : Type*} (F : SimpleGraph W) (n : ℕ) :
    (n-2) * extremalNumber n F ≤ n * extremalNumber (n-1) F := by
  classical
  by_cases hp : 0 < extremalNumber n F
  · have hx : extremalNumber n F - 1 < extremalNumber (Fintype.card (Fin n)) F := by
      simpa using Nat.sub_one_lt_of_lt hp
    obtain ⟨G,_,hf,hg⟩ := (lt_extremalNumber_iff F _).mp hx
    have hub := card_edgeFinset_le_extremalNumber hf
    rw [Fintype.card_fin] at hub
    have he : G.edgeFinset.card = extremalNumber n F := by omega
    have hv (v : Fin n) : G.edgeFinset.card ≤ extremalNumber (n-1) F + G.degree v := by
      have h := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf v
      rw [Fintype.card_fin, card_edgeFinset_deleteIncidenceSet] at h
      omega
    have hall := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hv v)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, G.sum_degrees_eq_twice_card_edges, he] at hall
    by_cases hn : 2 ≤ n
    · have hsub := Nat.sub_add_cancel hn
      nlinarith only [hall, congrArg (fun x => x * extremalNumber n F) hsub]
    · have hz : n-2 = 0 := by omega
      simp [hz]
  · have hz : extremalNumber n F = 0 := by omega
    simp [hz]

theorem predecessor {W : Type*} (F : SimpleGraph W) {n : ℕ} (hn : 3 ≤ n) :
    extremalNumber (n+1) F ≤ 2 * extremalNumber n F := by
  have h := deletion F (n+1)
  simp only [Nat.add_sub_cancel] at h
  have hpos : 0 < n+1-2 := by omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    (n+1-2) * extremalNumber (n+1) F ≤ (n+1) * extremalNumber n F := h
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

end CyclePacking

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1.H3 := by
  intro k n hn
  exact CyclePacking.predecessor (SimpleGraph.cycleGraph (2*k)) hn
