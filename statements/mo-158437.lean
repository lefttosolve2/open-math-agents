import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# How to write this result (successive Schur complements compose nicely)

Source: https://mathoverflow.net/questions/158437 (Federico Poloni, 23 February 2014).
Credit: @yhay81

The question opens with the concrete form of the result: for a block matrix
`M₀ = [[A, B, C], [D, E, F], [G, H, I]]` with `n × n` blocks, take the Schur complement of `A`
to get `M₁ = [[Ê, F̂], [Ĥ, Î]]`, where `Ê = E - D A⁻¹ B`, `F̂ = F - D A⁻¹ C`,
`Ĥ = H - G A⁻¹ B` and `Î = I - G A⁻¹ C`; then take the Schur complement of `Î` in `M₁`,
`Ẽ = Ê - F̂ Î⁻¹ Ĥ`. The claim is that `Ẽ` equals the Schur complement of `[[A, C], [G, I]]`
in `M₀`, that is `E - [D F] [[A, C], [G, I]]⁻¹ [B; H]`. This is stated here over any field,
under the hypotheses that make the two successive complements defined (`A` and `Î`
invertible); together they make `[[A, C], [G, I]]` invertible as well. Matrix inverses are
Mathlib's `⁻¹` on square matrices.

Not stated here: the general version for arbitrary disjoint index sets `S` and `T`, which the
question asks how to write down rather than whether it holds.
-/

namespace OMA.S_mo_158437

theorem main :
    ∀ {K : Type} [Field K] {n : ℕ} (A B C D E F G H I : Matrix (Fin n) (Fin n) K),
      IsUnit A.det → IsUnit (I - G * A⁻¹ * C).det →
      (E - D * A⁻¹ * B) - (F - D * A⁻¹ * C) * (I - G * A⁻¹ * C)⁻¹ * (H - G * A⁻¹ * B) =
        E - Matrix.fromCols D F * (Matrix.fromBlocks A C G I)⁻¹ * Matrix.fromRows B H := by
  sorry

end OMA.S_mo_158437
