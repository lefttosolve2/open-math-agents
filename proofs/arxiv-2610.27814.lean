import OMAStatements.S_arxiv_2610_27814

namespace OMA.P_arxiv_2610_27814

open OMA.S_arxiv_2610_27814

theorem solution : ∀ (a b rLeft r rRight z l k : ℝ), a ≠ 0 → b ≠ 0 →
    rLeft / a + 2 * (1 / a + 1 / b) * r + rRight / b = 2 * (k - l) →
    (r + rRight) / b ^ 2 - (rLeft + r) / a ^ 2 = (k - l) * (1 / b - 1 / a) →
    ∀ t : ℝ,
      companion z k r (-(4 * r + 2 * rRight) / b) (6 * ((r + rRight) / b ^ 2)) t -
      companion z l r ((2 * rLeft + 4 * r) / a) (6 * ((rLeft + r) / a ^ 2)) t -
      (k - l) * ((3 * z * (1 / b - 1 / a) + k + l) * t ^ 2 - 4 * z * t) =
        (3 / 2) * (k - l) * (rLeft / a - rRight / b) * t ^ 2 := by
  intro a b rLeft r rRight z l k ha hb h1 h2 t
  unfold companion cubic
  linear_combination
    ((r - 2 * z) * t +
      (rLeft / a - rRight / b + (1 / 2) * (k + l) - 2 * r * (1 / b - 1 / a)) * t ^ 2) * h1 +
    (3 * z + 3 * r) * t ^ 2 * h2

end OMA.P_arxiv_2610_27814

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := OMA.P_arxiv_2610_27814.solution
