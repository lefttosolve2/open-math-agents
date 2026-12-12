import OMAStatements.S_mo_389219

/-!
# mo-389219: every iterate of `F(x, y) = (x² - y/5 - 1, x)` has a unique zero

`F` is a bijection of `ℂ²` with inverse `G(u, v) = (v, 5(v² - 1 - u))`. Hence `Fⁿ` is a bijection, and
`(0, 0)` has exactly one preimage, `Gⁿ(0, 0)`.
-/

-- Problem: MathOverflow 389219
-- Credit: @SulkBash

open OMA.S_mo_389219

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  let G : ℂ × ℂ → ℂ × ℂ := fun q => (q.2, 5 * (q.2 ^ 2 - 1 - q.1))
  have hFG : Function.LeftInverse F G := by
    intro q
    simp only [F, G]
    ext <;> simp <;> ring
  have hGF : Function.LeftInverse G F := by
    intro p
    simp only [F, G]
    ext <;> simp <;> ring
  refine ⟨G^[n] (0, 0), (hFG.iterate n) (0, 0), fun p hp => ?_⟩
  apply (hGF.injective.iterate n)
  rw [hp, (hFG.iterate n) (0, 0)]
