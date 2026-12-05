import OMAStatements.S_arxiv_1807_08610
import Mathlib

open OMA.S_arxiv_1807_08610

theorem OMA.aux_van (S : Steps) (n : ℕ) (x y : ℤ) (hx : x < 0) (hy : y < 0) :
    walks S n x y = 0 := by
  cases n with
  | zero =>
    simp only [walks]
    rw [if_neg]
    omega
  | succ n =>
    simp only [walks]
    rw [if_pos ⟨hx, hy⟩]

theorem OMA.aux_sym (S : Steps) : ∀ (n : ℕ) (x y : ℤ), walks S n x y = walks S n y x := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp only [walks, and_comm]
  | succ n ih =>
    intro x y
    simp only [walks]
    rw [ih (x - 1) (y - 1), ih (x + 1) (y + 1), ih (x - 1) y, ih x (y - 1), ih (x + 1) y,
      ih x (y + 1)]
    by_cases h : x < 0 ∧ y < 0
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      ring

def OMA.G (x y A : ℤ) : ℤ :=
  2 * (if 0 ≤ x ∧ y < x then (if x < 0 ∧ y < 0 then 0 else A) else 0) +
    (if 0 ≤ x ∧ x = y then (if x < 0 ∧ y < 0 then 0 else A) else 0)

theorem OMA.G_lin (x y c1 c2 c3 c4 a1 a2 a3 a4 : ℤ) :
    OMA.G x y (c1 * a1 + c2 * a2 + c3 * a3 + c4 * a4) =
      c1 * OMA.G x y a1 + c2 * OMA.G x y a2 + c3 * OMA.G x y a3 + c4 * OMA.G x y a4 := by
  unfold OMA.G
  split_ifs <;> ring

theorem OMA.I1 (f : ℤ → ℤ → ℤ) (x y : ℤ) (hv : ∀ a b, a < 0 → b < 0 → f a b = 0) :
    OMA.G x y (f (x - 1) (y - 1)) = 2 * lower f (x - 1) (y - 1) + diag f (x - 1) (y - 1) := by
  have h : ¬ (x - 1 < 0 ∧ y - 1 < 0) ∨ f (x - 1) (y - 1) = 0 :=
    (em (x - 1 < 0 ∧ y - 1 < 0)).symm.imp id (fun hc => hv _ _ hc.1 hc.2)
  simp only [OMA.G, lower, diag]
  generalize f (x - 1) (y - 1) = a at h ⊢
  split_ifs <;> omega

theorem OMA.I2 (f : ℤ → ℤ → ℤ) (x y : ℤ) :
    OMA.G x y (f (x + 1) (y + 1)) = 2 * lower f (x + 1) (y + 1) + diag f (x + 1) (y + 1) -
      2 * axis f (x + 1) (y + 1) - origin f (x + 1) (y + 1) := by
  have h : ¬ (x + 1 = 0 ∧ y + 1 = 0) ∨ f (x + 1) (y + 1) = f 0 0 :=
    (em (x + 1 = 0 ∧ y + 1 = 0)).symm.imp id (fun hc => by rw [hc.1, hc.2])
  simp only [OMA.G, lower, diag, axis, origin]
  generalize f (x + 1) (y + 1) = a at h ⊢
  generalize f 0 0 = b at h ⊢
  split_ifs <;> omega

theorem OMA.I3 (f : ℤ → ℤ → ℤ) (x y : ℤ) (hv : ∀ a b, a < 0 → b < 0 → f a b = 0)
    (hs : ∀ a b, f a b = f b a) :
    OMA.G x y (f (x - 1) y + f x (y - 1)) =
      2 * (lower f (x - 1) y + lower f x (y - 1) + diag f (x - 1) y) := by
  have h : ¬ (x - 1 < 0 ∧ y < 0) ∨ f (x - 1) y = 0 :=
    (em (x - 1 < 0 ∧ y < 0)).symm.imp id (fun hc => hv _ _ hc.1 hc.2)
  have h2 : x ≠ y ∨ f (x - 1) y = f x (y - 1) :=
    (ne_or_eq x y).imp id (fun hc => by subst hc; exact hs _ _)
  simp only [OMA.G, lower, diag]
  generalize f (x - 1) y = a at h h2 ⊢
  generalize f x (y - 1) = b at h2 ⊢
  split_ifs <;> omega

theorem OMA.I4 (f : ℤ → ℤ → ℤ) (x y : ℤ) (hs : ∀ a b, f a b = f b a) :
    OMA.G x y (f (x + 1) y + f x (y + 1)) =
      2 * (lower f (x + 1) y + lower f x (y + 1) + diag f x (y + 1) - axis f (x + 1) y) := by
  have h2 : x ≠ y ∨ f (x + 1) y = f x (y + 1) :=
    (ne_or_eq x y).imp id (fun hc => by subst hc; exact hs _ _)
  simp only [OMA.G, lower, diag, axis]
  generalize f (x + 1) y = a at h2 ⊢
  generalize f x (y + 1) = b at h2 ⊢
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  constructor
  · simp only [lower, diag, walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    have key : 2 * lower (walks S (n + 1)) x y + diag (walks S (n + 1)) x y =
        OMA.G x y (flag S.ne * walks S n (x - 1) (y - 1) + flag S.sw * walks S n (x + 1) (y + 1) +
          flag S.en * (walks S n (x - 1) y + walks S n x (y - 1)) +
          flag S.ws * (walks S n (x + 1) y + walks S n x (y + 1))) := by
      simp only [lower, diag, walks, OMA.G]
    rw [key, OMA.G_lin, OMA.I1 _ x y (OMA.aux_van S n), OMA.I2 _ x y,
      OMA.I3 _ x y (OMA.aux_van S n) (OMA.aux_sym S n), OMA.I4 _ x y (OMA.aux_sym S n)]
    ring
