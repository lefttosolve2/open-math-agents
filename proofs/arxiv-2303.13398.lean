import OMAStatements.S_arxiv_2303_13398

namespace OMA.P_arxiv_2303_13398

open OMA.S_arxiv_2303_13398

private lemma phase_zpow (r : ℕ) (k : ℤ) :
    phase r ^ k = Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I / (2 * (r : ℂ) + 1))) := by
  dsimp only [phase]
  rw [← Complex.exp_int_mul]

private lemma magneticTranslate_comp (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  dsimp only [magneticTranslate]
  rw [phase_zpow, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  have hp : p + (c : ℝ) / (2 * (r : ℝ) + 1) + (a : ℝ) / (2 * (r : ℝ) + 1) =
      p + ((a + c : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by
    push_cast; ring
  have hq : q + (d : ℝ) / (2 * (r : ℝ) + 1) + (b : ℝ) / (2 * (r : ℝ) + 1) =
      q + ((b + d : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by
    push_cast; ring
  rw [hp, hq]
  congr 2
  have hden : (2 * (r : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (2 * (r : ℝ) + 1) ≠ 0 by positivity)
  push_cast
  field_simp [hden]
  ring

theorem solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have hadd : ∀ (c' d' : ℤ) (ψ₁ ψ₂ : ℝ → ℝ → ℂ),
      magneticTranslate r c' d' (fun x y => -(ψ₁ x y + ψ₂ x y)) p q =
        -(magneticTranslate r c' d' ψ₁ p q + magneticTranslate r c' d' ψ₂ p q) := by
    intro c' d' ψ₁ ψ₂
    dsimp only [magneticTranslate]
    ring
  have hcurve : curve r a b φ =
      fun x y => -(magneticTranslate r a b φ x y + magneticTranslate r (-a) (-b) φ x y) := rfl
  dsimp only [curve]
  rw [hcurve, hadd c d, hadd (-c) (-d)]
  rw [magneticTranslate_comp r a b c d, magneticTranslate_comp r (-a) (-b) c d,
    magneticTranslate_comp r a b (-c) (-d), magneticTranslate_comp r (-a) (-b) (-c) (-d)]
  have h1 : (-a) * d - (-b) * c = b * c - a * d := by ring
  have h2 : a * (-d) - b * (-c) = b * c - a * d := by ring
  have h3 : (-a) * (-d) - (-b) * (-c) = a * d - b * c := by ring
  have h4 : -a + -c = -(a + c) := by ring
  have h5 : -b + -d = -(b + d) := by ring
  have h6 : a + -c = a - c := by ring
  have h7 : b + -d = b - d := by ring
  have h8 : -a + c = -(a - c) := by ring
  have h9 : -b + d = -(b - d) := by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

end OMA.P_arxiv_2303_13398

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main :=
  OMA.P_arxiv_2303_13398.solution
