-- Adapted from lefttosolve2/open-math-agents#88939 (Apache-2.0); modified.
import OMAStatements.S_arxiv_1909_08577

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_08577.main := by
  intro R _ d D hd h
  let a := D * d * D
  have had : a * d = D * d := by
    rcases h with h | h
    · calc
        a * d = D * (d * D * d) := by dsimp [a]; noncomm_ring
        _ = _ := by rw [h]
    · rw [show a = D from h]
  have hda : d * a = d * D := by
    rcases h with h | h
    · calc
        d * a = (d * D * d) * D := by dsimp [a]; noncomm_ring
        _ = _ := by rw [h]
    · rw [show a = D from h]
  have hada : a * d * a = a := by
    rw [had, mul_assoc, hda]
    exact (mul_assoc D d D).symm
  let V := a * (1 - D * d)
  have hV : V = a - a * a * d := by dsimp [V]; rw [← had]; noncomm_ring
  change V * V = 0 ∧ V * d * V = V ∧
    (d * D * d = d → d * V * d = d) ∧ (D * D = 0 → D * d * D = D → V = D)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      V * V = a * a - a * a * a * d - a * (a * d * a) +
          a * (a * d * a) * a * d := by rw [hV]; noncomm_ring
      _ = 0 := by rw [hada]; noncomm_ring
  · have hvd : V * d = a * d := by
      rw [hV, sub_mul, mul_assoc (a * a), hd, mul_zero, sub_zero]
    rw [hvd]
    calc
      a * d * V = a * d * a - (a * d * a) * a * d := by rw [hV]; noncomm_ring
      _ = V := by rw [hada, hV]
  · intro hdd
    calc
      d * V * d = d * a * d - d * a * a * (d * d) := by rw [hV]; noncomm_ring
      _ = d := by rw [hd, mul_zero, sub_zero, hda, hdd]
  · intro hD hDa
    rw [hV, show a = D from hDa, hD, zero_mul, sub_zero]
