import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

private lemma walks_symm (S : Steps) : ∀ (n : ℕ) (x y : ℤ), walks S n x y = walks S n y x
  | 0, x, y => by
      simp only [walks]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  | n + 1, x, y => by
      simp only [walks]
      by_cases h1 : x < 0 ∧ y < 0
      · have h2 : y < 0 ∧ x < 0 := ⟨h1.2, h1.1⟩
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ (y < 0 ∧ x < 0) := fun h => h1 ⟨h.2, h.1⟩
        rw [if_neg h1, if_neg h2, walks_symm S n (x - 1) (y - 1), walks_symm S n (x + 1) (y + 1),
            walks_symm S n (x - 1) y, walks_symm S n x (y - 1),
            walks_symm S n (x + 1) y, walks_symm S n x (y + 1)]
        ring

private lemma walks_neg_neg (S : Steps) : ∀ (n : ℕ) (x y : ℤ), x < 0 → y < 0 → walks S n x y = 0
  | 0, x, y, hx, _ => by
      simp only [walks]
      exact if_neg (by omega)
  | n + 1, x, y, hx, hy => by
      simp only [walks]
      exact if_pos ⟨hx, hy⟩

private lemma eq_of_lower (S : Steps) (n : ℕ) (x y : ℤ) (hx : 0 ≤ x) (hyx : y < x) :
    let f := walks S n
    2 * walks S (n + 1) x y =
      flag S.ne * (2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1)) +
      flag S.sw * (2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
        2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1)) +
      2 * flag S.en * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) +
      2 * flag S.ws * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) -
        axis f (x + 1) y) := by
  intro f
  have hnotneg : ¬ (x < 0 ∧ y < 0) := by omega
  have h1 : 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) = 2 * f (x - 1) (y - 1) := by
    unfold lower diag
    rw [if_neg (by omega : ¬ (0 ≤ x - 1 ∧ x - 1 = y - 1))]
    by_cases hx1 : 0 ≤ x - 1
    · rw [if_pos ⟨hx1, by omega⟩]; ring
    · rw [if_neg (by omega)]
      have h0 : f (x - 1) (y - 1) = 0 := walks_neg_neg S n (x - 1) (y - 1) (by omega) (by omega)
      rw [h0]; ring
  have h2 : 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
      2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) = 2 * f (x + 1) (y + 1) := by
    unfold lower diag axis origin
    rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have h3 : lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y =
      f (x - 1) y + f x (y - 1) := by
    have hl2 : lower f x (y - 1) = f x (y - 1) := if_pos ⟨hx, by omega⟩
    rw [hl2]
    by_cases hx1 : 0 ≤ x - 1
    · by_cases heq : x - 1 = y
      · have hl1 : lower f (x - 1) y = 0 := if_neg (by omega)
        have hd : diag f (x - 1) y = f (x - 1) y := if_pos ⟨hx1, heq⟩
        rw [hl1, hd]; ring
      · have hl1 : lower f (x - 1) y = f (x - 1) y := if_pos ⟨hx1, by omega⟩
        have hd : diag f (x - 1) y = 0 := if_neg (by omega)
        rw [hl1, hd]; ring
    · have hl1 : lower f (x - 1) y = 0 := if_neg (by omega)
      have hd : diag f (x - 1) y = 0 := if_neg (by omega)
      have h0 : f (x - 1) y = 0 := walks_neg_neg S n (x - 1) y (by omega) (by omega)
      rw [hl1, hd, h0]; ring
  have h4 : lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y =
      f (x + 1) y + f x (y + 1) := by
    have hl1 : lower f (x + 1) y = f (x + 1) y := if_pos ⟨by omega, by omega⟩
    have ha : axis f (x + 1) y = 0 := if_neg (by omega)
    rw [hl1, ha]
    by_cases heq : x = y + 1
    · have hl2 : lower f x (y + 1) = 0 := if_neg (by omega)
      have hd : diag f x (y + 1) = f x (y + 1) := if_pos ⟨hx, heq⟩
      rw [hl2, hd]; ring
    · have hl2 : lower f x (y + 1) = f x (y + 1) := if_pos ⟨hx, by omega⟩
      have hd : diag f x (y + 1) = 0 := if_neg (by omega)
      rw [hl2, hd]; ring
  rw [h1, h2, h3, h4]
  simp only [walks, if_neg hnotneg, f]
  ring

private lemma eq_of_diag (S : Steps) (n : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    let f := walks S n
    walks S (n + 1) x x =
      flag S.ne * (2 * lower f (x - 1) (x - 1) + diag f (x - 1) (x - 1)) +
      flag S.sw * (2 * lower f (x + 1) (x + 1) + diag f (x + 1) (x + 1) -
        2 * axis f (x + 1) (x + 1) - origin f (x + 1) (x + 1)) +
      2 * flag S.en * (lower f (x - 1) x + lower f x (x - 1) + diag f (x - 1) x) +
      2 * flag S.ws * (lower f (x + 1) x + lower f x (x + 1) + diag f x (x + 1) -
        axis f (x + 1) x) := by
  intro f
  have hnotneg : ¬ (x < 0 ∧ x < 0) := by omega
  have h1 : 2 * lower f (x - 1) (x - 1) + diag f (x - 1) (x - 1) = f (x - 1) (x - 1) := by
    unfold lower diag
    rw [if_neg (by omega)]
    by_cases hx1 : 0 ≤ x - 1
    · rw [if_pos ⟨hx1, rfl⟩]; ring
    · rw [if_neg (by omega)]
      have h0 : f (x - 1) (x - 1) = 0 := walks_neg_neg S n (x - 1) (x - 1) (by omega) (by omega)
      rw [h0]; ring
  have h2 : 2 * lower f (x + 1) (x + 1) + diag f (x + 1) (x + 1) -
      2 * axis f (x + 1) (x + 1) - origin f (x + 1) (x + 1) = f (x + 1) (x + 1) := by
    unfold lower diag axis origin
    rw [if_neg (by omega), if_pos ⟨by omega, rfl⟩, if_neg (by omega), if_neg (by omega)]
    ring
  have h3 : lower f (x - 1) x + lower f x (x - 1) + diag f (x - 1) x = f x (x - 1) := by
    unfold lower diag
    rw [if_neg (by omega), if_pos ⟨hx, by omega⟩, if_neg (by omega)]
    ring
  have h4 : lower f (x + 1) x + lower f x (x + 1) + diag f x (x + 1) - axis f (x + 1) x =
      f (x + 1) x := by
    unfold lower diag axis
    rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have hsym1 : f (x - 1) x = f x (x - 1) := walks_symm S n (x - 1) x
  have hsym2 : f x (x + 1) = f (x + 1) x := walks_symm S n x (x + 1)
  rw [h1, h2, h3, h4]
  simp only [walks, if_neg hnotneg, f, hsym1, hsym2]
  ring

private lemma eq_of_outside (S : Steps) (n : ℕ) (x y : ℤ)
    (h1 : ¬ (0 ≤ x ∧ y < x)) (h2 : ¬ (0 ≤ x ∧ x = y)) :
    let f := walks S n
    (0 : ℤ) =
      flag S.ne * (2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1)) +
      flag S.sw * (2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
        2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1)) +
      2 * flag S.en * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) +
      2 * flag S.ws * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) -
        axis f (x + 1) y) := by
  intro f
  have hne : 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) = 0 := by
    unfold lower diag
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  have hsw : 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
      2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) = 0 := by
    unfold lower diag axis origin
    by_cases hx1 : x + 1 = 0
    · by_cases hy1 : y + 1 < 0
      · rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos ⟨hx1, hy1⟩, if_neg (by omega)]
        ring
      · by_cases hy0 : y + 1 = 0
        · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos ⟨hx1, hy0⟩]
          rw [hx1, hy0]; ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
  have hen : lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y = 0 := by
    unfold lower diag
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have hws : lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y = 0 := by
    have hl2 : lower f x (y + 1) = 0 := if_neg (by omega)
    have hd : diag f x (y + 1) = 0 := if_neg (by omega)
    rw [hl2, hd]
    by_cases hx1 : x + 1 = 0
    · by_cases hy0 : y < 0
      · have hl1 : lower f (x + 1) y = f (x + 1) y := if_pos ⟨by omega, by omega⟩
        have ha : axis f (x + 1) y = f (x + 1) y := if_pos ⟨hx1, hy0⟩
        rw [hl1, ha]; ring
      · have hl1 : lower f (x + 1) y = 0 := if_neg (by omega)
        have ha : axis f (x + 1) y = 0 := if_neg (by omega)
        rw [hl1, ha]; ring
    · have hl1 : lower f (x + 1) y = 0 := if_neg (by omega)
      have ha : axis f (x + 1) y = 0 := if_neg (by omega)
      rw [hl1, ha]; ring
  rw [hne, hsw, hen, hws]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · unfold lower diag walks
    split_ifs <;> omega
  · intro n
    dsimp only
    by_cases h1 : 0 ≤ x ∧ y < x
    · have hl : lower (walks S (n + 1)) x y = walks S (n + 1) x y := if_pos h1
      have hd : diag (walks S (n + 1)) x y = 0 := if_neg (by omega)
      rw [hl, hd, add_zero]
      exact eq_of_lower S n x y h1.1 h1.2
    · by_cases h2 : 0 ≤ x ∧ x = y
      · have hl : lower (walks S (n + 1)) x y = 0 := if_neg h1
        have hd : diag (walks S (n + 1)) x y = walks S (n + 1) x y := if_pos h2
        rw [hl, hd, mul_zero, zero_add, ← h2.2]
        exact eq_of_diag S n x h2.1
      · have hl : lower (walks S (n + 1)) x y = 0 := if_neg h1
        have hd : diag (walks S (n + 1)) x y = 0 := if_neg h2
        rw [hl, hd, mul_zero, add_zero]
        exact eq_of_outside S n x y h1 h2
