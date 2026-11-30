import OMAReductions.R_oeis_a343391_R1
import Mathlib

/-!
# Proof of `oeis-a343391.R1.H1`

`H1` is the range `n <= 40` of Sun's A343391 conjecture: `a n > 0` for `n > 0`, where `a n`
counts the positive triples `(x, y, z)` with `x ^ 2 + y ^ 2 / 4 + z ^ 4 / 6 = n` inside a box built
from three square roots. One triple per `n` puts a point in the counted `Finset`, and the table
gives one for every `n` from 1 to 40.

The box bounds enter as plain size bounds (`x * x <= n`, `y * y <= 4 * n + 3`, `z ^ 4 <= 6 * n + 5`)
and become membership facts through `Nat.le_sqrt`, twice for `z`. Raw `decide` cannot reduce
`Nat.sqrt` inside a `Decidable` instance, so this shape keeps every numeral computation free of
square roots, which is what makes the file cheap.
-/

namespace OMA.Proof_oeis_a343391

open OMA.S_oeis_a343391

/-- A triple solving the equation, inside the box, is a member of the counted `Finset`. -/
theorem pos_of_triple {n x y z : ℕ} (hxx : x * x ≤ n) (hyy : y * y ≤ 4 * n + 3)
    (hzz : z * z * (z * z) ≤ 6 * n + 5) (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
    (heq : x ^ 2 + y ^ 2 / 4 + z ^ 4 / 6 = n) : 0 < a n := by
  have hx : x ≤ n.sqrt := Nat.le_sqrt.mpr hxx
  have hy : y ≤ (4 * n + 3).sqrt := Nat.le_sqrt.mpr hyy
  have hz : z ≤ (6 * n + 5).sqrt.sqrt := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hzz)
  have hmem : (⟨x, y, z⟩ : ℕ × ℕ × ℕ) ∈
      Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 (4 * n + 3).sqrt ×ˢ
        Finset.Icc 1 (6 * n + 5).sqrt.sqrt := by
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_of_lt hx0, hx⟩, ⟨Nat.one_le_of_lt hy0, hy⟩, ⟨Nat.one_le_of_lt hz0, hz⟩⟩
  unfold a
  refine Finset.card_pos.mpr ⟨⟨x, y, z⟩, Finset.mem_filter.mpr ⟨hmem, heq⟩⟩

end OMA.Proof_oeis_a343391

theorem OMA.solution : OMA.R_oeis_a343391_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 1) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 1) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 1) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 2) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 2) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 2) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 1) (y := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 2) (y := 4) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 2) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 4) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 1) (y := 1) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 2) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 4) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 7) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 2) (y := 9) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 4) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 7) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 8) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 5) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 5) (y := 6) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 4) (y := 5) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 6) (y := 1) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 6) (y := 2) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 6) (y := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 3) (y := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine OMA.Proof_oeis_a343391.pos_of_triple (x := 6) (y := 4) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
