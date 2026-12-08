import OMAStatements.S_mo_96170
import Mathlib
open OMA.S_mo_96170 MvPolynomial
private noncomputable def Q : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
private lemma derivQ (i : Fin 2) (s : Fin 2 → ℂ) : eval s (pderiv i Q) = 2 * s i := by
  fin_cases i <;> simp [Q, pderiv_pow, pderiv_X, Pi.single_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96170.main) := fun h => by
  have hc := (h 2 2 (by decide) (by decide) Q (fun hz => by simpa [Q] using congrArg (eval fun _ => (1 : ℂ)) hz)
    (((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).add ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2))
    (fun s _ hs => funext fun i => by simpa [derivQ] using hs i) 1).1 0 1
  obtain ⟨b,hb⟩ := hc.bddAbove_image (f := fun x => x.2.re) (Complex.continuous_re.comp continuous_snd).continuousOn
  have hh' : |b| + 1 ≤ b := hb (Set.mem_image_of_mem (fun x : (Fin 2 → ℂ) × ℂ => x.2.re) (show (0, ((|b| + 1 : ℝ) : ℂ)) ∈ {x | U 2 Q 1 0 0 x ≤ 1} by
    simp [U, derivQ, Q, Fin.sum_univ_two] <;> nlinarith [sq_nonneg |b|]))
  linarith [le_abs_self b]
