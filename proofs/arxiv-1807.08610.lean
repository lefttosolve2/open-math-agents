import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

private lemma walks_symm (S : Steps) : ∀ n x y, walks S n x y = walks S n y x := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp only [walks]
    by_cases h : x = 0 ∧ y = 0
    · rcases h with ⟨rfl, rfl⟩; rfl
    · have h' : ¬ (y = 0 ∧ x = 0) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
      rw [if_neg h, if_neg h']
  | succ n ih =>
    intro x y
    simp only [walks]
    by_cases h : x < 0 ∧ y < 0
    · have h' : y < 0 ∧ x < 0 := ⟨h.2, h.1⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ (y < 0 ∧ x < 0) := fun ⟨hy, hx⟩ => h ⟨hx, hy⟩
      rw [if_neg h, if_neg h']
      rw [ih (x - 1) (y - 1), ih (x + 1) (y + 1), ih (x - 1) y, ih x (y - 1),
          ih (x + 1) y, ih x (y + 1)]
      ring

private lemma walks_neg (S : Steps) : ∀ n x y, x < 0 → y < 0 → walks S n x y = 0 := by
  intro n x y hx hy
  cases n with
  | zero => simp only [walks]; rw [if_neg (by omega)]
  | succ n => simp only [walks]; rw [if_pos ⟨hx, hy⟩]

private def wt (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  if 0 ≤ x ∧ y < x then 2 * f x y else if 0 ≤ x ∧ x = y then f x y else 0

private lemma wt_eq (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    2 * lower f x y + diag f x y = wt f x y := by
  simp only [lower, diag, wt]
  split_ifs <;> omega

private lemma term_ne (f : ℤ → ℤ → ℤ) (hneg : ∀ a b, a < 0 → b < 0 → f a b = 0) (x y : ℤ) :
    2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) =
      if 0 ≤ x ∧ y < x then 2 * f (x - 1) (y - 1)
      else if 0 ≤ x ∧ x = y then f (x - 1) (y - 1) else 0 := by
  simp only [lower, diag]
  split_ifs <;> try omega
  all_goals (try rw [hneg (x - 1) (y - 1) (by omega) (by omega)])
  all_goals ring

private lemma term_sw (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
      2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) =
      if 0 ≤ x ∧ y < x then 2 * f (x + 1) (y + 1)
      else if 0 ≤ x ∧ x = y then f (x + 1) (y + 1) else 0 := by
  by_cases h0 : x = -1 ∧ y = -1
  · rcases h0 with ⟨rfl, rfl⟩
    simp [lower, diag, axis, origin]
  · simp only [lower, diag, axis, origin]
    split_ifs <;> try omega
    all_goals ring

private lemma term_en (f : ℤ → ℤ → ℤ) (hsym : ∀ a b, f a b = f b a)
    (hneg : ∀ a b, a < 0 → b < 0 → f a b = 0) (x y : ℤ) :
    2 * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) =
      if 0 ≤ x ∧ y < x then 2 * (f (x - 1) y + f x (y - 1))
      else if 0 ≤ x ∧ x = y then f (x - 1) y + f x (y - 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [lower, diag]
    split_ifs <;> (try simp only [and_true] at *) <;> try omega
    all_goals (try rw [hsym (x - 1) x])
    all_goals (try rw [hneg (x - 1) x (by omega) (by omega)])
    all_goals ring
  · simp only [lower, diag]
    split_ifs <;> try omega
    all_goals (try rw [hneg (x - 1) y (by omega) (by omega)])
    all_goals ring

private lemma term_ws (f : ℤ → ℤ → ℤ) (hsym : ∀ a b, f a b = f b a) (x y : ℤ) :
    2 * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y) =
      if 0 ≤ x ∧ y < x then 2 * (f (x + 1) y + f x (y + 1))
      else if 0 ≤ x ∧ x = y then f (x + 1) y + f x (y + 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [lower, diag, axis]
    split_ifs <;> (try simp only [and_true] at *) <;> try omega
    all_goals (try rw [hsym x (x + 1)])
    all_goals ring
  · simp only [lower, diag, axis]
    split_ifs <;> (try simp only [and_true] at *) <;> try omega
    all_goals ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · simp only [lower, diag, walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    have hsym := walks_symm S n
    have hneg := walks_neg S n
    have hne := term_ne (walks S n) hneg x y
    have hsw := term_sw (walks S n) x y
    have hen := term_en (walks S n) hsym hneg x y
    have hws := term_ws (walks S n) hsym x y
    rw [wt_eq, wt]
    have h1 : 2 * flag S.en * (lower (walks S n) (x - 1) y + lower (walks S n) x (y - 1) +
        diag (walks S n) (x - 1) y) =
        flag S.en * (2 * (lower (walks S n) (x - 1) y + lower (walks S n) x (y - 1) +
        diag (walks S n) (x - 1) y)) := by ring
    have h2 : 2 * flag S.ws * (lower (walks S n) (x + 1) y + lower (walks S n) x (y + 1) +
        diag (walks S n) x (y + 1) - axis (walks S n) (x + 1) y) =
        flag S.ws * (2 * (lower (walks S n) (x + 1) y + lower (walks S n) x (y + 1) +
        diag (walks S n) x (y + 1) - axis (walks S n) (x + 1) y)) := by ring
    rw [h1, h2, hne, hsw, hen, hws]
    by_cases h1 : 0 ≤ x ∧ y < x
    · simp only [if_pos h1, walks, if_neg (show ¬ (x < 0 ∧ y < 0) by omega)]
      ring
    · by_cases h2 : 0 ≤ x ∧ x = y
      · simp only [if_neg h1, if_pos h2, walks, if_neg (show ¬ (x < 0 ∧ y < 0) by omega)]
      · simp [h1, h2]
