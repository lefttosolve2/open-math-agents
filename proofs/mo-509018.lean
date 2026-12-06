import OMAStatements.S_mo_509018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509018.main := by
  intro g hg h0
  refine ⟨{ toFun := fun p => (p.1.1 - p.1.2.1, p.1.2.2)
            invFun := fun q => ⟨((√(q.1 ^ 2 + 4 * g q.2) + q.1) / 2, (√(q.1 ^ 2 + 4 * g q.2) - q.1) / 2, q.2), by
              have hs := Real.sq_sqrt (by nlinarith [h0 q.2] : 0 ≤ q.1 ^ 2 + 4 * g q.2)
              have ha := abs_le.1 (Real.abs_le_sqrt (by nlinarith [h0 q.2] : q.1 ^ 2 ≤ q.1 ^ 2 + 4 * g q.2))
              exact ⟨by nlinarith, by linarith, by linarith⟩⟩
            left_inv := fun ⟨⟨x, y, t⟩, h1, h2, h3⟩ => ?_
            right_inv := fun q => Prod.ext (by dsimp; ring) rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun _ => rfl⟩
  have : √((x - y) ^ 2 + 4 * g t) = x + y := by rw [← h1, show (x - y) ^ 2 + 4 * (x * y) = (x + y) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ext <;> simp [this] <;> ring
