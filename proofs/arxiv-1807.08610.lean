import OMAStatements.S_arxiv_1807_08610
import Mathlib

-- Proof of pending statement arxiv-1807.08610 (pull request 140803), verified faithful against
-- Raschel and Trotignon, On walks avoiding a quadrant, Lemma 1 equation (13).

open OMA.S_arxiv_1807_08610

namespace Arxiv180708610Proof

lemma walks_symm (S : Steps) : ∀ (n : ℕ) (x y : ℤ), walks S n x y = walks S n y x
  | 0, x, y => by
    unfold walks
    by_cases h : x = 0 ∧ y = 0
    · simp [h, h.1, h.2]
    · have h' : ¬(y = 0 ∧ x = 0) := fun hyx => h ⟨hyx.2, hyx.1⟩
      simp [h, h']
  | n + 1, x, y => by
    unfold walks
    by_cases h : x < 0 ∧ y < 0
    · have h' : y < 0 ∧ x < 0 := ⟨h.2, h.1⟩
      simp [h, h']
    · have h' : ¬(y < 0 ∧ x < 0) := fun hyx => h ⟨hyx.2, hyx.1⟩
      simp only [h, h', ite_false]
      rw [walks_symm S n (x - 1) (y - 1), walks_symm S n (x + 1) (y + 1),
          walks_symm S n (x - 1) y, walks_symm S n x (y - 1),
          walks_symm S n (x + 1) y, walks_symm S n x (y + 1)]
      ring

lemma walks_neg_neg (S : Steps) : ∀ (n : ℕ) {x y : ℤ}, x < 0 → y < 0 → walks S n x y = 0
  | 0, x, y, hx, _ => by
    unfold walks; rw [if_neg (by omega)]
  | n + 1, x, y, hx, hy => by
    unfold walks; rw [if_pos ⟨hx, hy⟩]

end Arxiv180708610Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · unfold lower diag
    simp only [walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    set f := walks S n
    have hne : ∀ (a b : ℤ), a < 0 → b < 0 → f a b = 0 := fun a b ha hb =>
      Arxiv180708610Proof.walks_neg_neg S n ha hb
    have hsym : ∀ (a b : ℤ), f a b = f b a := Arxiv180708610Proof.walks_symm S n
    -- Split into the three disjoint regions for (x, y): strictly lower, diagonal, and outside.
    by_cases hlow : 0 ≤ x ∧ y < x
    · have hnotneg : ¬(x < 0 ∧ y < 0) := by omega
      have hlhs : 2 * lower (walks S (n + 1)) x y + diag (walks S (n + 1)) x y =
          2 * (flag S.ne * f (x - 1) (y - 1) + flag S.sw * f (x + 1) (y + 1) +
               flag S.en * (f (x - 1) y + f x (y - 1)) +
               flag S.ws * (f (x + 1) y + f x (y + 1))) := by
        unfold lower diag
        rw [if_pos hlow, if_neg (by omega), add_zero]
        simp only [walks, if_neg hnotneg]; rfl
      rw [hlhs]
      have c1 : 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) = 2 * f (x - 1) (y - 1) := by
        unfold lower diag
        by_cases hx0 : x = 0
        · rw [if_neg (by omega), if_neg (by omega), hne (x - 1) (y - 1) (by omega) (by omega)]; ring
        · rw [if_pos (by omega), if_neg (by omega)]; ring
      have c2 : 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
          2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) = 2 * f (x + 1) (y + 1) := by
        unfold lower diag axis origin
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      have c3 : lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y = f (x - 1) y + f x (y - 1) := by
        unfold lower diag
        rw [if_pos (show 0 ≤ x ∧ y - 1 < x by omega)]
        by_cases hx0 : x = 0
        · rw [if_neg (by omega), if_neg (by omega), hne (x - 1) y (by omega) (by omega)]; ring
        · by_cases hy : y = x - 1
          · rw [if_neg (by omega), if_pos (by omega)]; ring
          · rw [if_pos (by omega), if_neg (by omega)]; ring
      have c4 : lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y =
          f (x + 1) y + f x (y + 1) := by
        unfold lower diag axis
        rw [if_pos (show 0 ≤ x + 1 ∧ y < x + 1 by omega), if_neg (show ¬(x + 1 = 0 ∧ y < 0) by omega)]
        by_cases hy : y + 1 = x
        · rw [if_neg (by omega), if_pos (by omega)]; ring
        · rw [if_pos (by omega), if_neg (by omega)]; ring
      rw [c1, c2, c3, c4]; ring
    · by_cases hdiag : 0 ≤ x ∧ x = y
      · have hnotneg : ¬(x < 0 ∧ y < 0) := by omega
        have hlhs : 2 * lower (walks S (n + 1)) x y + diag (walks S (n + 1)) x y =
            flag S.ne * f (x - 1) (y - 1) + flag S.sw * f (x + 1) (y + 1) +
            flag S.en * (f (x - 1) y + f x (y - 1)) +
            flag S.ws * (f (x + 1) y + f x (y + 1)) := by
          unfold lower diag
          rw [if_neg hlow, if_pos hdiag, mul_zero, zero_add]
          simp only [walks, if_neg hnotneg]; rfl
        rw [hlhs]
        have c1 : 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) = f (x - 1) (y - 1) := by
          unfold lower diag
          by_cases hx0 : x = 0
          · rw [if_neg (by omega), if_neg (by omega), hne (x - 1) (y - 1) (by omega) (by omega)]; ring
          · rw [if_neg (by omega), if_pos (by omega)]; ring
        have c2 : 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
            2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) = f (x + 1) (y + 1) := by
          unfold lower diag axis origin
          rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
        have c3 : 2 * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) =
            f (x - 1) y + f x (y - 1) := by
          unfold lower diag
          rw [if_neg (show ¬(0 ≤ x - 1 ∧ y < x - 1) by omega),
              if_pos (show 0 ≤ x ∧ y - 1 < x by omega),
              if_neg (show ¬(0 ≤ x - 1 ∧ x - 1 = y) by omega)]
          have hxy : y = x := hdiag.2.symm
          rw [hxy, hsym (x - 1) x]; ring
        have c4 : 2 * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y) =
            f (x + 1) y + f x (y + 1) := by
          unfold lower diag axis
          rw [if_pos (show 0 ≤ x + 1 ∧ y < x + 1 by omega),
              if_neg (show ¬(0 ≤ x ∧ y + 1 < x) by omega),
              if_neg (show ¬(0 ≤ x ∧ x = y + 1) by omega),
              if_neg (show ¬(x + 1 = 0 ∧ y < 0) by omega)]
          have hxy : y = x := hdiag.2.symm
          rw [hxy, hsym x (x + 1)]; ring
        rw [c1, c2]
        linear_combination -flag S.en * c3 - flag S.ws * c4
      · have hlhs : 2 * lower (walks S (n + 1)) x y + diag (walks S (n + 1)) x y = 0 := by
          unfold lower diag; rw [if_neg hlow, if_neg hdiag]; ring
        rw [hlhs]
        have c1 : 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) = 0 := by
          unfold lower diag; rw [if_neg (by omega), if_neg (by omega)]; ring
        have c2 : 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
            2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) = 0 := by
          unfold lower diag axis origin
          by_cases hx1 : x = -1
          · by_cases hy1 : y < -1
            · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
            · by_cases hy2 : y = -1
              · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
                    show x + 1 = 0 by omega, show y + 1 = 0 by omega]; ring
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        have c3 : lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y = 0 := by
          unfold lower diag; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        have c4 : lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y = 0 := by
          unfold lower diag axis
          by_cases hx1 : x = -1 ∧ y < 0
          · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        rw [c1, c2, c3, c4]; ring
