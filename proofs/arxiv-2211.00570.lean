import OMAStatements.S_arxiv_2211_00570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr n
  have hn : n ≠ 0 := by
    have h : n = ((2 * r + 1 : ℕ) : ℂ) := rfl
    rw [h]
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · intro τ
    funext p q
    simp only [OMA.S_arxiv_2211_00570.meridian, OMA.S_arxiv_2211_00570.thetaSection]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  · intro f p q
    simp only [OMA.S_arxiv_2211_00570.meridian, OMA.S_arxiv_2211_00570.longitude]
    have hE : Complex.exp (-OMA.S_arxiv_2211_00570.phase * q)
          * Complex.exp (OMA.S_arxiv_2211_00570.phase * (p + 1 / n))
        = Complex.exp (2 * OMA.S_arxiv_2211_00570.phase / n)
          * (Complex.exp (OMA.S_arxiv_2211_00570.phase * p)
            * Complex.exp (-OMA.S_arxiv_2211_00570.phase * (q + 1 / n))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      field_simp
      ring
    linear_combination (f (p + 1 / n) (q + 1 / n)) * hE
