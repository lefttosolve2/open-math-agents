import OMAStatements.S_arxiv_1907_03271

namespace OMA.P_arxiv_1907_03271

open OMA.S_arxiv_1907_03271

theorem solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha _ _ _ _ _ _ hh
  let u : ℤ := b + c + d - e - f - g
  have h12 : 12 * titsThree a b c d e f g h =
      24 * (a * h) + 3 * (2 * a - 2 * h - u) ^ 2 + u ^ 2 +
      ((b - e) - (b - f)) ^ 2 + ((b - e) - (c - e)) ^ 2 + ((b - e) - (c - g)) ^ 2 +
      ((b - e) - (d - f)) ^ 2 + ((b - e) - (d - g)) ^ 2 + ((b - f) - (c - e)) ^ 2 +
      ((b - f) - (c - g)) ^ 2 + ((b - f) - (d - f)) ^ 2 + ((b - f) - (d - g)) ^ 2 +
      ((c - e) - (c - g)) ^ 2 + ((c - e) - (d - f)) ^ 2 + ((c - e) - (d - g)) ^ 2 +
      ((c - g) - (d - f)) ^ 2 + ((c - g) - (d - g)) ^ 2 + ((d - f) - (d - g)) ^ 2 := by
    unfold titsThree
    dsimp only [u]
    ring
  have hpos : 0 ≤ 12 * titsThree a b c d e f g h := by
    rw [h12]
    have hah : 0 ≤ a * h := mul_nonneg ha hh
    positivity
  linarith

end OMA.P_arxiv_1907_03271

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main :=
  OMA.P_arxiv_1907_03271.solution
