import OMAStatements.S_arxiv_2211_00570
import Mathlib

open OMA.S_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r hr
  dsimp only
  let n : ℂ := ((2 * r + 1 : ℕ) : ℂ)
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (show 2 * r + 1 ≠ 0 by omega)
  change (∀ τ, meridian n (thetaSection n τ) = thetaSection n τ) ∧ _
  constructor
  · intro τ
    funext p q
    unfold meridian thetaSection
    rw [← Complex.exp_add]
    congr 1
    field_simp
    <;> ring
  · intro f p q
    unfold meridian longitude
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
