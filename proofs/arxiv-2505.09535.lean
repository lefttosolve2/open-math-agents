import OMAStatements.S_arxiv_2505_09535
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V instG instM B h z
  rcases z with ⟨x, y⟩
  dsimp [OMA.S_arxiv_2505_09535.hyperbolicPairing,
    OMA.S_arxiv_2505_09535.tubeLift,
    OMA.S_arxiv_2505_09535.conjugate,
    OMA.S_arxiv_2505_09535.complexPairing]
  apply Complex.ext <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.normSq]
  · grind
  · rw [h x y, h y x]
    ring
