import OMAStatements.S_arxiv_2505_09535
import Mathlib

open OMA.S_arxiv_2505_09535

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  obtain ⟨x, y⟩ := z
  have hxy := hB x y
  apply Complex.ext
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, Complex.div_ofNat_re]
    ring
  · simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, Complex.div_ofNat_im]
    rw [hxy]
    ring
