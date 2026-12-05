import OMAStatements.S_arxiv_2303_13398
namespace OMA.X_arxiv_2303_13398
open OMA.S_arxiv_2303_13398
theorem compose (r : ℕ) (a b c d : ℤ) (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  unfold magneticTranslate phase
  have hN : (2 * (r:ℂ) + 1) ≠ 0 := by norm_cast
  have hNr : (2 * (r:ℝ) + 1) ≠ 0 := by norm_cast
  have h1 : p + (c:ℝ) / (2 * (r:ℝ) + 1) + (a:ℝ) / (2 * (r:ℝ) + 1) =
      p + ((a + c : ℤ) : ℝ) / (2 * (r:ℝ) + 1) := by rw [Int.cast_add]; ring
  have h2 : q + (d:ℝ) / (2 * (r:ℝ) + 1) + (b:ℝ) / (2 * (r:ℝ) + 1) =
      q + ((b + d : ℤ) : ℝ) / (2 * (r:ℝ) + 1) := by rw [Int.cast_add]; ring
  rw [h1, h2, ← Complex.exp_int_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring
theorem lin (r : ℕ) (c d : ℤ) (f g : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (fun x y => -(f x y + g x y)) p q =
      -(magneticTranslate r c d f p q + magneticTranslate r c d g p q) := by
  unfold magneticTranslate
  ring
end OMA.X_arxiv_2303_13398
open OMA.S_arxiv_2303_13398 OMA.X_arxiv_2303_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  unfold curve
  rw [lin, lin, compose, compose, compose, compose]
  have k1 : -a * d - -b * c = b * c - a * d := by ring
  have k2 : -a * -d - -b * -c = a * d - b * c := by ring
  have k3 : a * -d - b * -c = b * c - a * d := by ring
  rw [k1, k2, k3, show -a + c = -(a - c) by ring, show -b + d = -(b - d) by ring,
    show -a + -c = -(a + c) by ring, show -b + -d = -(b + d) by ring,
    show a + -c = a - c by ring, show b + -d = b - d by ring]
  ring
