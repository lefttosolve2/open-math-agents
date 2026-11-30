import Mathlib

/-!
# A two-dimensional projection eigenvalue bound

The question notes that adding an orthogonal projection changes the smallest
eigenvalue by an amount in [0,1]. We verify this for a diagonal 2 × 2 real
matrix and the projection diag(1,0), where the two smallest eigenvalues are
min(a,b) and min(a+1,b).

Source: https://mathoverflow.net/questions/233089
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_233089

theorem main : ∀ a b : ℝ,
    0 ≤ min (a+1) b - min a b ∧ min (a+1) b - min a b ≤ 1 := by sorry

end OMA.S_mo_233089