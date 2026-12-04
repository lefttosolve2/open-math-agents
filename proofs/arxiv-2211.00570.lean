import OMAStatements.S_arxiv_2211_00570
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2211_00570

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r _
  let n : ℂ := (2*r+1 : ℕ)
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Nat.succ_ne_zero (2*r))
  change (∀ τ, meridian n (thetaSection n τ) = thetaSection n τ) ∧ _
  refine ⟨?_, ?_⟩
  · intro τ
    funext p q
    dsimp [meridian, thetaSection]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  · intro f p q
    change Complex.exp (-phase*q) * (Complex.exp (phase*(p+1/n))*f (p+1/n) (q+1/n)) =
      Complex.exp (2*phase/n) * (Complex.exp (phase*p) *
        (Complex.exp (-phase*(q+1/n))*f (p+1/n) (q+1/n)))
    simp only [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
