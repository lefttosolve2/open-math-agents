import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro S T hinj
  classical
  let g : ↥S × ↥S × ↥S → ↥S × ↥S := fun t => (t.1, t.2.1)
  have hg : Set.InjOn g (T : Set (↥S × ↥S × ↥S)) := by
    intro x hx y hy hxy
    apply hinj hx hy
    simpa using congrArg (fun q : ↥S × ↥S => line[ℝ, (q.1 : ℝ²), (q.2 : ℝ²)]) hxy
  calc
    T.card = (T.image g).card := (Finset.card_image_of_injOn hg).symm
    _ ≤ Fintype.card (↥S × ↥S) := Finset.card_le_univ _
    _ = Fintype.card ↥S * Fintype.card ↥S := Fintype.card_prod
    _ = S.card * S.card := by simp [Fintype.card_coe]
    _ = S.card ^ 2 := by rw [Nat.pow_two]
