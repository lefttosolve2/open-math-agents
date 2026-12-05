import OMAStatements.S_arxiv_2303_13398
import Mathlib

open OMA.S_arxiv_2303_13398

/-- Composition law of two magnetic translations. -/
lemma OMA.key2303 (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  unfold magneticTranslate phase
  have e1 : p + (c : ℝ) / (2 * (r : ℝ) + 1) + (a : ℝ) / (2 * (r : ℝ) + 1)
      = p + ((a + c : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  have e2 : q + (d : ℝ) / (2 * (r : ℝ) + 1) + (b : ℝ) / (2 * (r : ℝ) + 1)
      = q + ((b + d : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by push_cast; ring
  rw [e1, e2, ← Complex.exp_int_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Linearity of a magnetic translation in the function argument. -/
lemma OMA.lin2303 (r : ℕ) (c d : ℤ) (F G : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (fun p' q' => -(F p' q' + G p' q')) p q =
      -(magneticTranslate r c d F p q + magneticTranslate r c d G p q) := by
  unfold magneticTranslate
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have hψ : curve r a b φ = fun p' q' =>
      -(magneticTranslate r a b φ p' q' + magneticTranslate r (-a) (-b) φ p' q') := rfl
  have h1 := OMA.key2303 r a b c d φ p q
  have h2 : magneticTranslate r c d (magneticTranslate r (-a) (-b) φ) p q =
      phase r ^ (b * c - a * d) * magneticTranslate r (-(a - c)) (-(b - d)) φ p q := by
    have h := OMA.key2303 r (-a) (-b) c d φ p q
    rw [show (-a) * d - (-b) * c = b * c - a * d by ring,
      show -a + c = -(a - c) by ring, show -b + d = -(b - d) by ring] at h
    exact h
  have h3 : magneticTranslate r (-c) (-d) (magneticTranslate r a b φ) p q =
      phase r ^ (b * c - a * d) * magneticTranslate r (a - c) (b - d) φ p q := by
    have h := OMA.key2303 r a b (-c) (-d) φ p q
    rw [show a * (-d) - b * (-c) = b * c - a * d by ring,
      show a + -c = a - c by ring, show b + -d = b - d by ring] at h
    exact h
  have h4 : magneticTranslate r (-c) (-d) (magneticTranslate r (-a) (-b) φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (-(a + c)) (-(b + d)) φ p q := by
    have h := OMA.key2303 r (-a) (-b) (-c) (-d) φ p q
    rw [show (-a) * (-d) - (-b) * (-c) = a * d - b * c by ring,
      show -a + -c = -(a + c) by ring, show -b + -d = -(b + d) by ring] at h
    exact h
  rw [hψ]
  unfold curve
  rw [OMA.lin2303, OMA.lin2303, h1, h2, h3, h4]
  ring
