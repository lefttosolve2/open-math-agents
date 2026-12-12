import Mathlib

/-!
# Counterexamples to two proposed hypergeometric identities

Source https://mathoverflow.net/questions/478904 by Tito Piezas III
Credit @cole-dexter and GPT-6 via Codex

Each conjecture includes an identity for the first moonshine function.
We refute these identities on the two allowed points for d = 1. The
argument works for any single-valued F, nonzero at 1/2 in the second
formula. We also specialize to the defining series for the Gauss
hypergeometric function with parameters 1/6, 5/6, 1. Its only argument
here is 1/2, inside the disk of convergence.

This answers the yes/no questions about the two conjectures as stated.
It does not classify their remaining individual formulas.
-/

namespace OMA.S_mo_478904

open ModularForm UpperHalfPlane

noncomputable def tau : ℍ := ⟨(1 + Complex.I) / 2, by norm_num [Complex.div_im]⟩

noncomputable def j (z : ℍ) : ℂ := (E₄ z / ModularForm.eta z ^ 8) ^ 3

noncomputable def alpha (z : ℍ) : ℂ :=
  (1 - Complex.sqrt (1 - 1728 / j z)) / 2

def First (F : ℂ → ℂ) (z : ℍ) : Prop :=
  j z = (F (alpha z) / ModularForm.eta z ^ 2) ^ 12

def Second (F : ℂ → ℂ) (z : ℍ) : Prop :=
  (F (1 - alpha z) / F (alpha z)) ^ 2 = -((z : ℂ) ^ 2)

noncomputable def coeff (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 / 6) * (ascPochhammer ℝ n).eval (5 / 6) /
    (n.factorial : ℝ) ^ 2

noncomputable def gauss (x : ℂ) : ℂ := ∑' n : ℕ, (coeff n : ℂ) * x ^ n

theorem main :
    j UpperHalfPlane.I = 1728 ∧ j tau = 1728 ∧
    alpha UpperHalfPlane.I = 1 / 2 ∧ alpha tau = 1 / 2 ∧
    (∀ F : ℂ → ℂ, ¬ (First F UpperHalfPlane.I ∧ First F tau)) ∧
    (∀ F : ℂ → ℂ, F (1 / 2) ≠ 0 → ¬ Second F tau) ∧
    Summable (fun n : ℕ => coeff n * (1 / 2 : ℝ) ^ n) ∧
    0 < (gauss (1 / 2)).re ∧ gauss (1 / 2) ≠ 0 ∧
    ¬ (First gauss UpperHalfPlane.I ∧ First gauss tau) ∧ ¬ Second gauss tau := by
  sorry

end OMA.S_mo_478904
