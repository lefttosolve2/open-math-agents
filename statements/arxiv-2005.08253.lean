import Mathlib

/-!
# Column reduction on the line y = αx

Simone Marchesi and Rosa Maria Miró-Roig, *Uniform Steiner bundles*,
Example 9, the column reduction to equation (3.1).
https://arxiv.org/abs/2005.08253

On a line with equation y = αx, a constant invertible change of columns
transforms the displayed 3-by-8 matrix into the normal form in (3.1).
The same column change works for all x and t on the line.
-/

namespace OMA.S_arxiv_2005_08253

open Matrix

def restricted {K : Type} [Field K] (α x t : K) : Matrix (Fin 3) (Fin 8) K :=
  !![x, α * x, t, 0, 0, 0, 0, 0;
     0, 0, 0, x, α * x, t, 0, 0;
     t, 0, 0, 0, t, 0, x, α * x]

def reduced {K : Type} [Field K] (x t : K) : Matrix (Fin 3) (Fin 8) K :=
  !![x, 0, t, 0, 0, 0, 0, 0;
     0, 0, 0, x, 0, t, 0, 0;
     0, 0, 0, 0, t, 0, x, 0]

theorem main : ∀ {K : Type} [Field K] (α : K),
    ∃ P : (Fin 8 → K) ≃ₗ[K] (Fin 8 → K),
      ∀ (x t : K) (v : Fin 8 → K), restricted α x t *ᵥ P v = reduced x t *ᵥ v := by
  sorry

end OMA.S_arxiv_2005_08253
