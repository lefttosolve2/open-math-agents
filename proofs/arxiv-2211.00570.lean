import OMAStatements.S_arxiv_2211_00570
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr
  dsimp
  let n : ℂ := (2 * r + 1 : ℕ)
  have hn : n ≠ 0 := by
    dsimp [n]
    intro h
    have h' : (2 * r + 1 : ℕ) = 0 := by exact_mod_cast h
    omega
  constructor
  · intro τ
    funext p q
    simp only [OMA.S_arxiv_2211_00570.meridian,
      OMA.S_arxiv_2211_00570.thetaSection]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    grind
  · intro f p q
    simp only [OMA.S_arxiv_2211_00570.meridian,
      OMA.S_arxiv_2211_00570.longitude]
    let a := OMA.S_arxiv_2211_00570.phase
    let x := f (p + 1 / n) (q + 1 / n)
    have he : Complex.exp (-a*q) * Complex.exp (a*(p+1/n)) =
        Complex.exp (2*a/n) * Complex.exp (a*p) * Complex.exp (-a*(q+1/n)) := by
      rw [← Complex.exp_add]
      rw [← Complex.exp_add]
      rw [← Complex.exp_add]
      congr 1
      field_simp [hn]
      ring
    dsimp [a, x] at he ⊢
    calc
      Complex.exp (-OMA.S_arxiv_2211_00570.phase * q) *
          (Complex.exp (OMA.S_arxiv_2211_00570.phase * (p + 1 / n)) *
            f (p + 1 / n) (q + 1 / n)) =
          (Complex.exp (-OMA.S_arxiv_2211_00570.phase * q) *
            Complex.exp (OMA.S_arxiv_2211_00570.phase * (p + 1 / n))) *
            f (p + 1 / n) (q + 1 / n) := by ring
      _ = (Complex.exp (2 * OMA.S_arxiv_2211_00570.phase / n) *
            Complex.exp (OMA.S_arxiv_2211_00570.phase * p) *
            Complex.exp (-OMA.S_arxiv_2211_00570.phase * (q + 1 / n))) *
            f (p + 1 / n) (q + 1 / n) := by rw [he]
      _ = Complex.exp (2 * OMA.S_arxiv_2211_00570.phase / n) *
          (Complex.exp (OMA.S_arxiv_2211_00570.phase * p) *
            (Complex.exp (-OMA.S_arxiv_2211_00570.phase * (q + 1 / n)) *
              f (p + 1 / n) (q + 1 / n))) := by ring
