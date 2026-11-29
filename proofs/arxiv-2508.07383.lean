import OMAStatements.S_arxiv_2508_07383
import Mathlib

-- Problem: arXiv 2508.07383, three polynomial families of Erdős–Straus solutions for a ≡ 1 (mod 4).
-- Upstream: formal-conjectures statements/arxiv-2508.07383.lean:0 (declaration OMA.S_arxiv_2508_07383.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Explicit solutions.
* `4 p1 + 1 = m n` with `m = 4x - 1`, `n = 4yz - 1`, and `4/(mn) = 1/(xn) + 1/K + 1/(K(K+1))`
  after splitting `1/K = 1/(K+1) + 1/(K(K+1))`, `K = xmn`.
* `a = 4 p2 + 1`, `s = 4xy - x - y`, `q = 4yz - z - 1`: then `a + z = (4x - 1) q` and
  `4/a = 1/(zs) + 1/(zsq) + 1/(asq)`.
* `4 p3 + 1 = m n` with `m = 4x - 3`, `n = 8y - 3`, and `4/(mn) = 1/(2ym) + 1/(ymn) + 1/(2ymn)`. -/

namespace OMA.ES2508

open OMA.S_arxiv_2508_07383

theorem key (a b c d : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : 4 * (b * c * d) = a * (c * d + b * d + b * c)) : 4 / a = 1 / b + 1 / c + 1 / d := by
  rw [div_add_div _ _ hb hc, div_add_div _ _ (mul_ne_zero hb hc) hd,
    div_eq_div_iff ha (mul_ne_zero (mul_ne_zero hb hc) hd)]
  linear_combination h

theorem fam1 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ErdosStrausSolvable (4 * p1 x y z + 1) := by
  have hyz : 1 ≤ y * z := by nlinarith
  have ha : 4 * p1 x y z + 1 = (4 * x - 1) * (4 * (y * z) - 1) := by unfold p1; ring
  rw [ha]
  have hn : 3 ≤ 4 * (y * z) - 1 := by omega
  have hm : 3 ≤ 4 * x - 1 := by omega
  have hxn : 3 ≤ x * (4 * (y * z) - 1) := by nlinarith
  have hK : 3 * (x * (4 * (y * z) - 1)) ≤ x * (4 * x - 1) * (4 * (y * z) - 1) := by nlinarith
  have hK9 : 9 ≤ x * (4 * x - 1) * (4 * (y * z) - 1) := by linarith
  have hKK : x * (4 * x - 1) * (4 * (y * z) - 1) + 1 <
      (x * (4 * x - 1) * (4 * (y * z) - 1)) * (x * (4 * x - 1) * (4 * (y * z) - 1) + 1) := by
    nlinarith
  refine ⟨x * (4 * (y * z) - 1), x * (4 * x - 1) * (4 * (y * z) - 1) + 1,
    (x * (4 * x - 1) * (4 * (y * z) - 1)) * (x * (4 * x - 1) * (4 * (y * z) - 1) + 1),
    by linarith, by linarith, by nlinarith, ne_of_lt (by linarith), ne_of_lt (by linarith),
    ne_of_lt hKK, ?_⟩
  apply key
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · push_cast; ring

theorem fam2 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    ErdosStrausSolvable (4 * p2 x y z + 1) := by
  have hyz : z ≤ y * z := by nlinarith
  have hxy1 : x ≤ x * y := by nlinarith
  have hxy2 : y ≤ x * y := by nlinarith
  have hs : 2 ≤ 4 * x * y - x - y := by nlinarith
  have hq : 2 ≤ 4 * y * z - z - 1 := by nlinarith
  have ha : 4 * p2 x y z + 1 = (4 * x - 1) * (4 * y * z - z - 1) - z := by unfold p2; ring
  rw [ha]
  have hq3 : 3 * (4 * y * z - z - 1) ≤ (4 * x - 1) * (4 * y * z - z - 1) := by nlinarith
  have ha5 : 8 * z - 3 ≤ (4 * x - 1) * (4 * y * z - z - 1) - z := by nlinarith
  have hzs : 2 ≤ z * (4 * x * y - x - y) := by nlinarith
  have hc : 2 * (z * (4 * x * y - x - y)) ≤ z * (4 * x * y - x - y) * (4 * y * z - z - 1) := by
    nlinarith
  have hsq : 4 ≤ (4 * x * y - x - y) * (4 * y * z - z - 1) := by nlinarith
  have hd : z * ((4 * x * y - x - y) * (4 * y * z - z - 1)) <
      ((4 * x - 1) * (4 * y * z - z - 1) - z) * ((4 * x * y - x - y) * (4 * y * z - z - 1)) := by
    nlinarith
  have hb : z * (4 * x * y - x - y) < z * ((4 * x * y - x - y) * (4 * y * z - z - 1)) := by
    nlinarith
  refine ⟨z * (4 * x * y - x - y), z * (4 * x * y - x - y) * (4 * y * z - z - 1),
    ((4 * x - 1) * (4 * y * z - z - 1) - z) * (4 * x * y - x - y) * (4 * y * z - z - 1),
    by linarith, by linarith, by nlinarith, ne_of_lt (by linarith), ne_of_lt (by nlinarith),
    ne_of_lt (by nlinarith), ?_⟩
  apply key
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · push_cast; ring

theorem fam3 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (_hz : 1 ≤ z) :
    ErdosStrausSolvable (4 * p3 x y z + 1) := by
  have ha : 4 * p3 x y z + 1 = (4 * x - 3) * (8 * y - 3) := by unfold p3; ring
  rw [ha]
  have hm : 1 ≤ 4 * x - 3 := by omega
  have hn : 5 ≤ 8 * y - 3 := by omega
  have h1 : 1 ≤ y * (4 * x - 3) := by nlinarith
  have h2 : 5 * (y * (4 * x - 3)) ≤ y * (4 * x - 3) * (8 * y - 3) := by nlinarith
  refine ⟨2 * y * (4 * x - 3), y * (4 * x - 3) * (8 * y - 3), 2 * (y * (4 * x - 3) * (8 * y - 3)),
    by nlinarith, by nlinarith, by nlinarith, ne_of_lt (by nlinarith), ne_of_lt (by nlinarith),
    ne_of_lt (by nlinarith), ?_⟩
  apply key
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · exact Int.cast_ne_zero.mpr (ne_of_gt (by nlinarith))
  · push_cast; ring

theorem solve : ∀ x y z : ℤ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
    ErdosStrausSolvable (4 * p1 x y z + 1) ∧ ErdosStrausSolvable (4 * p2 x y z + 1) ∧
      ErdosStrausSolvable (4 * p3 x y z + 1) :=
  fun x y z hx hy hz => ⟨fam1 x y z hx hy hz, fam2 x y z hx hy hz, fam3 x y z hx hy hz⟩

end OMA.ES2508

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07383.main := OMA.ES2508.solve
