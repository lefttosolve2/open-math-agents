import Mathlib

/-!
# A conjecture about the connection between a Penrose tiling and the Fibonacci word fractal

Source: https://math.stackexchange.com/questions/2993076/a-conjecture-about-the-connection-between-a-penrose-tiling-and-the-fibonacci-wor
Credit: @bufoproover

Draw the line through the center of the P3 patch and the outer vertex of the
rightmost starting tile. Read only the rhombi that the line cuts exactly in half,
from left to right, writing 0 for a fat rhombus and 1 for a thin rhombus. The
sixth-generation word is 0010001000100100. The post reports a match at generations
6 and 8 and conjectures that the word at every even generation occurs as a
contiguous block of the generalized Fibonacci word OEIS A221150.

Generation 0 is the regular decagon seed of ten thin Robinson triangles, with
their apexes at the origin and alternating orders of their base vertices. The
marked outer vertex is at 1, and the positive real direction is rightward. The
ordered vertices encode the decorations used in the P3 substitution. One
generation is one subdivision of all triangles, with the overall dilation
omitted since it does not change the word.

Only complete rhombi are counted, so unpaired boundary triangles contribute
nothing. Exact bisection means reflection across the real axis. For the edge
directions of this patch, a bisected rhombus has its Robinson base on that axis;
its upper triangle is counted once when the reflected lower triangle is present.
The order is by the real coordinate of the rhombus center.

A221150 is indexed from 0. It is obtained by applying 0 → 0 and 1 → 01 to the
infinite Fibonacci word generated from 0 by 0 → 01 and 1 → 0. A match may start
at any nonnegative index and must use consecutive entries without reversal.
-/

namespace OMA.S_mse_2993076

abbrev RobinsonTriangle := Bool × ℂ × ℂ × ℂ

noncomputable def seedVertex (j : ℕ) : ℂ :=
  let θ := (j : ℝ) * Real.pi / 5
  ⟨Real.cos θ, Real.sin θ⟩

noncomputable def seed : List RobinsonTriangle :=
  (List.range 10).map fun j =>
    let b := seedVertex j
    let c := seedVertex (j + 1)
    if j % 2 = 0 then (true, 0, b, c) else (true, 0, c, b)

noncomputable def subdivide : RobinsonTriangle → List RobinsonTriangle
  | (thin, a, b, c) =>
    let ratio := Complex.ofReal Real.goldenRatio
    if thin then
      let p := a + (b - a) / ratio
      [(true, c, p, b), (false, p, c, a)]
    else
      let q := b + (a - b) / ratio
      let r := b + (c - b) / ratio
      [(false, r, c, a), (false, q, r, b), (true, r, q, a)]

noncomputable def patch : ℕ → List RobinsonTriangle
  | 0 => seed
  | n + 1 => (patch n).flatMap subdivide

noncomputable def bisectedWord (n : ℕ) : List ℕ := by
  classical
  let triangles := patch n
  let entries : List (ℝ × ℕ) := triangles.filterMap fun (thin, a, b, c) =>
    if 0 < a.im ∧ b.im = 0 ∧ c.im = 0 ∧
        (thin, star a, b, c) ∈ triangles then
      some ((b.re + c.re) / 2, if thin then 1 else 0)
    else
      none
  exact (entries.mergeSort fun p q => decide (p.1 ≤ q.1)).map Prod.snd

def fibonacciIterate : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (fibonacciIterate n).flatMap fun x =>
      if x = 0 then [0, 1] else [0]

def a221150 (n : ℕ) : ℕ :=
  let digits := (fibonacciIterate (n + 1)).flatMap fun x =>
    if x = 0 then [0] else [0, 1]
  (digits[n]?).getD 0

theorem main : ∀ n : ℕ, Even n →
    ∃ k : ℕ, bisectedWord n =
      List.ofFn (fun i : Fin (bisectedWord n).length => a221150 (k + i.val)) := by
  sorry

end OMA.S_mse_2993076
