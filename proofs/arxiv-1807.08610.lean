import OMAStatements.S_arxiv_1807_08610
import Mathlib

/-!
Walk counts vanish in the open third quadrant and are symmetric in (x, y). We split the plane into
the regions x < 0, the strict lower part, the diagonal and the strict upper part, evaluate every
`lower`/`diag`/`axis`/`origin` term there, and close each case by a linear combination.
-/

open OMA.S_arxiv_1807_08610 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S
  have hW0 : ∀ a b : ℤ, walks S 0 a b = if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by
    rw [walks]
  have hW : ∀ (m : ℕ) (a b : ℤ), walks S (m + 1) a b = if a < 0 ∧ b < 0 then 0 else
      flag S.ne * walks S m (a-1) (b-1) + flag S.sw * walks S m (a+1) (b+1) +
      flag S.en * (walks S m (a-1) b + walks S m a (b-1)) +
      flag S.ws * (walks S m (a+1) b + walks S m a (b+1)) := fun m a b => by
    rw [walks]
  have hzero : ∀ (m : ℕ) (a b : ℤ), a < 0 → b < 0 → walks S m a b = 0 := by
    intro m a b ha hb
    cases m with
    | zero => rw [hW0]; exact if_neg (by omega)
    | succ m => rw [hW]; exact if_pos ⟨ha, hb⟩
  have hsymm : ∀ (m : ℕ) (a b : ℤ), walks S m a b = walks S m b a := by
    intro m
    induction m with
    | zero =>
      intro a b
      rw [hW0, hW0]
      by_cases h : a = 0 ∧ b = 0
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    | succ m ih =>
      intro a b
      rw [hW, hW, ih (a-1) (b-1), ih (a+1) (b+1), ih (a-1) b, ih a (b-1), ih (a+1) b, ih a (b+1)]
      by_cases h : a < 0 ∧ b < 0
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        ring
  have hrec : ∀ (m : ℕ) (a b : ℤ), ¬ (a < 0 ∧ b < 0) → walks S (m + 1) a b =
      flag S.ne * walks S m (a-1) (b-1) + flag S.sw * walks S m (a+1) (b+1) +
      flag S.en * (walks S m (a-1) b + walks S m a (b-1)) +
      flag S.ws * (walks S m (a+1) b + walks S m a (b+1)) := fun m a b h => by
    rw [hW, if_neg h]
  have hLp : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), 0 ≤ a → b < a → lower f a b = f a b :=
    fun f a b h1 h2 => by rw [lower, if_pos ⟨h1, h2⟩]
  have hLn : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), ¬ (0 ≤ a ∧ b < a) → lower f a b = 0 :=
    fun f a b h => by rw [lower, if_neg h]
  have hDp : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), 0 ≤ a → a = b → diag f a b = f a b :=
    fun f a b h1 h2 => by rw [diag, if_pos ⟨h1, h2⟩]
  have hDn : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), ¬ (0 ≤ a ∧ a = b) → diag f a b = 0 :=
    fun f a b h => by rw [diag, if_neg h]
  have hAp : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), a = 0 → b < 0 → axis f a b = f a b :=
    fun f a b h1 h2 => by rw [axis, if_pos ⟨h1, h2⟩]
  have hAn : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), ¬ (a = 0 ∧ b < 0) → axis f a b = 0 :=
    fun f a b h => by rw [axis, if_neg h]
  have hOp : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), a = 0 → b = 0 → origin f a b = f 0 0 :=
    fun f a b h1 h2 => by rw [origin, if_pos ⟨h1, h2⟩]
  have hOn : ∀ (f : ℤ → ℤ → ℤ) (a b : ℤ), ¬ (a = 0 ∧ b = 0) → origin f a b = 0 :=
    fun f a b h => by rw [origin, if_neg h]
  intro x y
  refine ⟨?_, fun n => ?_⟩
  · by_cases h : x = 0 ∧ y = 0
    · have e0 : walks S 0 x y = 1 := by rw [hW0, if_pos h]
      have e1 := hLn (walks S 0) x y (by omega)
      have e2 := hDp (walks S 0) x y (by omega) (by omega)
      rw [if_pos h]
      linear_combination 2 * e1 + e2 + e0
    · have e0 : walks S 0 x y = 0 := by rw [hW0, if_neg h]
      have e1 : lower (walks S 0) x y = 0 := by rw [lower, e0, ite_self]
      have e2 : diag (walks S 0) x y = 0 := by rw [diag, e0, ite_self]
      rw [if_neg h]
      linear_combination 2 * e1 + e2
  intro f
  have hz : ∀ a b, a < 0 → b < 0 → f a b = 0 := hzero n
  have hs : ∀ a b, f a b = f b a := hsymm n
  have hr : ∀ a b, ¬ (a < 0 ∧ b < 0) → walks S (n + 1) a b =
      flag S.ne * f (a-1) (b-1) + flag S.sw * f (a+1) (b+1) +
      flag S.en * (f (a-1) b + f a (b-1)) + flag S.ws * (f (a+1) b + f a (b+1)) := hrec n
  rcases lt_or_ge x 0 with hx | hx
  · -- region x < 0
    have kSW : 2 * lower f (x+1) (y+1) + diag f (x+1) (y+1) - 2 * axis f (x+1) (y+1)
        - origin f (x+1) (y+1) = 0 := by
      rcases (by omega : x < -1 ∨ x = -1) with h1 | h1
      · linarith [hLn f (x+1) (y+1) (by omega), hDn f (x+1) (y+1) (by omega),
          hAn f (x+1) (y+1) (by omega), hOn f (x+1) (y+1) (by omega)]
      · rcases (by omega : y + 1 < 0 ∨ y + 1 = 0 ∨ 0 < y + 1) with h2 | h2 | h2
        · linarith [hLp f (x+1) (y+1) (by omega) (by omega), hDn f (x+1) (y+1) (by omega),
            hAp f (x+1) (y+1) (by omega) (by omega), hOn f (x+1) (y+1) (by omega)]
        · have e : f (x+1) (y+1) = f 0 0 := by
            rw [show x + 1 = 0 by omega, show y + 1 = 0 by omega]
          linarith [hLn f (x+1) (y+1) (by omega), hDp f (x+1) (y+1) (by omega) (by omega),
            hAn f (x+1) (y+1) (by omega), hOp f (x+1) (y+1) (by omega) (by omega)]
        · linarith [hLn f (x+1) (y+1) (by omega), hDn f (x+1) (y+1) (by omega),
            hAn f (x+1) (y+1) (by omega), hOn f (x+1) (y+1) (by omega)]
    have kWS : lower f (x+1) y - axis f (x+1) y = 0 := by
      rcases (by omega : x < -1 ∨ (x = -1 ∧ y < 0) ∨ (x = -1 ∧ 0 ≤ y)) with h1 | h1 | h1
      · linarith [hLn f (x+1) y (by omega), hAn f (x+1) y (by omega)]
      · linarith [hLp f (x+1) y (by omega) (by omega), hAp f (x+1) y (by omega) (by omega)]
      · linarith [hLn f (x+1) y (by omega), hAn f (x+1) y (by omega)]
    rw [hLn (walks S (n + 1)) x y (by omega), hDn (walks S (n + 1)) x y (by omega),
      hLn f (x-1) (y-1) (by omega), hDn f (x-1) (y-1) (by omega), hLn f (x-1) y (by omega),
      hLn f x (y-1) (by omega), hDn f (x-1) y (by omega), hLn f x (y+1) (by omega),
      hDn f x (y+1) (by omega)]
    linear_combination (-flag S.sw) * kSW + (-2 * flag S.ws) * kWS
  rcases lt_trichotomy y x with h | h | h
  · -- strict lower part
    have k3 : lower f (x-1) (y-1) = f (x-1) (y-1) := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h3 | h3
      · linarith [hLn f (x-1) (y-1) (by omega), hz (x-1) (y-1) (by omega) (by omega)]
      · exact hLp f (x-1) (y-1) (by omega) (by omega)
    have k2 : lower f (x-1) y + diag f (x-1) y = f (x-1) y := by
      rcases (by omega : x = 0 ∨ (1 ≤ x ∧ y + 1 < x) ∨ (1 ≤ x ∧ y + 1 = x)) with h3 | h3 | h3
      · linarith [hLn f (x-1) y (by omega), hDn f (x-1) y (by omega),
          hz (x-1) y (by omega) (by omega)]
      · linarith [hLp f (x-1) y (by omega) (by omega), hDn f (x-1) y (by omega)]
      · linarith [hLn f (x-1) y (by omega), hDp f (x-1) y (by omega) (by omega)]
    have k1 : lower f x (y+1) + diag f x (y+1) = f x (y+1) := by
      rcases (by omega : y + 1 < x ∨ y + 1 = x) with h3 | h3
      · linarith [hLp f x (y+1) hx h3, hDn f x (y+1) (by omega)]
      · linarith [hLn f x (y+1) (by omega), hDp f x (y+1) hx (by omega)]
    rw [hLp (walks S (n + 1)) x y hx h, hDn (walks S (n + 1)) x y (by omega), hr x y (by omega),
      hLp f (x+1) (y+1) (by omega) (by omega), hDn f (x+1) (y+1) (by omega),
      hAn f (x+1) (y+1) (by omega), hOn f (x+1) (y+1) (by omega), hDn f (x-1) (y-1) (by omega),
      hLp f x (y-1) (by omega) (by omega), hLp f (x+1) y (by omega) (by omega),
      hAn f (x+1) y (by omega)]
    linear_combination (-2 * flag S.ne) * k3 + (-2 * flag S.en) * k2 + (-2 * flag S.ws) * k1
  · -- diagonal
    rw [h]
    have kB : diag f (x-1) (x-1) = f (x-1) (x-1) := by
      rcases (by omega : x = 0 ∨ 1 ≤ x) with h3 | h3
      · linarith [hDn f (x-1) (x-1) (by omega), hz (x-1) (x-1) (by omega) (by omega)]
      · exact hDp f (x-1) (x-1) (by omega) rfl
    rw [hLn (walks S (n + 1)) x x (by omega), hDp (walks S (n + 1)) x x hx rfl, hr x x (by omega),
      hLn f (x-1) (x-1) (by omega), hLn f (x+1) (x+1) (by omega),
      hDp f (x+1) (x+1) (by omega) rfl, hAn f (x+1) (x+1) (by omega),
      hOn f (x+1) (x+1) (by omega), hLn f (x-1) x (by omega), hLp f x (x-1) hx (by omega),
      hDn f (x-1) x (by omega), hLp f (x+1) x (by omega) (by omega), hLn f x (x+1) (by omega),
      hDn f x (x+1) (by omega), hAn f (x+1) x (by omega)]
    linear_combination (-flag S.ne) * kB + flag S.en * hs (x-1) x + flag S.ws * hs x (x+1)
  · -- strict upper part
    rw [hLn (walks S (n + 1)) x y (by omega), hDn (walks S (n + 1)) x y (by omega),
      hLn f (x-1) (y-1) (by omega), hDn f (x-1) (y-1) (by omega),
      hLn f (x+1) (y+1) (by omega), hDn f (x+1) (y+1) (by omega),
      hAn f (x+1) (y+1) (by omega), hOn f (x+1) (y+1) (by omega), hLn f (x-1) y (by omega),
      hLn f x (y-1) (by omega), hDn f (x-1) y (by omega), hLn f (x+1) y (by omega),
      hLn f x (y+1) (by omega), hDn f x (y+1) (by omega), hAn f (x+1) y (by omega)]
    ring
