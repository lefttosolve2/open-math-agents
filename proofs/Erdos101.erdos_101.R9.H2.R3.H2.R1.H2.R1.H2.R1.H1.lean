import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMAProof99568H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro S L D t onL ht hD hL hq
  classical
  set SD := S.filter (fun q => q.1 ∈ D) with hSDdef
  have hSD : SD.card = 3 * D.card := by
    rw [show SD.card = ∑ x ∈ D, (SD.filter (fun q => q.1 = x)).card from
      Finset.card_eq_sum_card_fiberwise (fun q hq => (Finset.mem_filter.mp hq).2)]
    rw [Finset.sum_congr rfl (g := fun _ => 3), Finset.sum_const, smul_eq_mul, mul_comm]
    intro x hx
    rw [← hD x hx]
    congr 1
    ext q
    simp only [SD, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hx⟩, h3⟩
  have hLsum : L.card = ∑ l ∈ L, (SD.filter (fun q => onL l q)).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [← hL l hl]
    congr 1
    ext q
    simp only [SD, Finset.mem_filter, and_assoc]
  have hswap : ∑ l ∈ L, (SD.filter (fun q => onL l q)).card =
      ∑ q ∈ SD, (L.filter (fun l => onL l q)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc 3 * (D.card : ℝ) * t = (SD.card : ℝ) * t := by rw [hSD]; push_cast; ring
    _ = ∑ _q ∈ SD, t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ SD, ((L.filter (fun l => onL l q)).card : ℝ) :=
        Finset.sum_le_sum (fun q hq' => le_of_lt (hq q (Finset.mem_filter.mp hq').1
          (Finset.mem_filter.mp hq').2))
    _ = (L.card : ℝ) := by rw [hLsum, hswap]; push_cast; rfl

end OMAProof99568H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R1.H1 := OMAProof99568H1.main
