import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1 := by
  intro n S hn T' hinj
  have hle : T'.card ≤ S.card * S.card := by
    have hcard : T'.card ≤ (Finset.univ : Finset (S × S)).card := by
      refine Finset.card_le_card_of_injOn (fun t : S × S × S => (t.1, t.2.1)) ?_
        (fun _ _ => Finset.mem_univ _)
      intro t ht t' ht' heq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      have hline : line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] =
          line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)] := by
        rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
      exact hinj ht ht' hline
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_coe] using hcard
  refine ⟨hle, ?_⟩
  calc
    T'.card ≤ S.card * S.card := hle
    _ ≤ n * n := Nat.mul_le_mul hn hn
    _ = n ^ 2 := by rw [Nat.pow_two]
