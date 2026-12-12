import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H3 := by
  classical
  intro I X _ _ v W B hBW a ha hz
  let B' : Finset W := B.attach.image (fun b => (⟨b.1, hBW b.2⟩ : W))
  have hB' : B'.card = B.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro x y h
    exact Subtype.ext (congrArg (fun w : W => (w : X)) h)
  have hcard : (Fintype.piFinset (fun _ : I => B')).card = B.card ^ Fintype.card I := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hB']
  rw [← Nat.cast_pow, ← hcard, Nat.cast_le]
  apply Finset.card_le_card
  intro t ht
  rw [Fintype.mem_piFinset] at ht
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨a, ha, ?_⟩
  funext i
  have hmem : (t i : X) ∈ B := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (ht i)
    rw [← hb]
    exact b.2
  simpa [Matrix.mulVec, dotProduct] using hz _ hmem
