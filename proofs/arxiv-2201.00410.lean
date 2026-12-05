import OMAStatements.S_arxiv_2201_00410
import Mathlib

open Polynomial Polynomial.Chebyshev

/-- Product formula `2 T_k U_n = U_{n+k} + U_{n-k}`. -/
theorem OMA.arxiv_2201_00410_TU (k : ℤ) : ∀ n : ℤ,
    2 * T ℝ k * U ℝ n = U ℝ (n + k) + U ℝ (n - k) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => intro n; simp [T_zero]; ring
  | one =>
    intro n
    rw [T_one, U_add_one]
    ring
  | add_two k ih1 ih0 =>
    intro n
    have e1 := U_add_two ℝ (n + k)
    have e2 := U_sub_one ℝ (n - k - 1)
    have i1 := ih1 n
    have i0 := ih0 n
    rw [T_add_two]
    rw [show n + ((k : ℤ) + 2) = n + k + 2 by ring, show n - ((k : ℤ) + 2) = n - k - 1 - 1 by ring]
    rw [show n + ((k : ℤ) + 1) = n + k + 1 by ring, show n - ((k : ℤ) + 1) = n - k - 1 by ring] at i1
    rw [show n - (k : ℤ) - 1 + 1 = n - k by ring] at e2
    linear_combination (2 * X) * i1 - i0 - e1 - e2
  | neg k ih =>
    intro n
    rw [T_neg, ih n, show n + -k = n - k by ring, show n - -k = n + k by ring]
    ring

theorem OMA.arxiv_2201_00410_comp (κ : ℤ) (α : ℕ) :
    U ℝ (((α : ℤ) + 1) * κ - 1) = (U ℝ (α : ℤ)).comp (T ℝ κ) * U ℝ (κ - 1) := by
  induction α using Nat.twoStepInduction with
  | zero => simp [U_zero]
  | one =>
    have h := OMA.arxiv_2201_00410_TU κ (κ - 1)
    rw [show κ - 1 - κ = -1 by ring, U_neg_one, add_zero] at h
    rw [show (((1 : ℕ) : ℤ) + 1) * κ - 1 = κ - 1 + κ by push_cast; ring, ← h]
    simp only [Nat.cast_one, U_one, mul_comp, ofNat_comp, X_comp]
    norm_num
  | more α ih0 ih1 =>
    have h := OMA.arxiv_2201_00410_TU κ (((α : ℤ) + 2) * κ - 1)
    rw [show ((α : ℤ) + 2) * κ - 1 + κ = (((α + 2 : ℕ) : ℤ) + 1) * κ - 1 by push_cast; ring,
      show ((α : ℤ) + 2) * κ - 1 - κ = ((α : ℤ) + 1) * κ - 1 by ring] at h
    rw [show ((α : ℤ) + 2) * κ - 1 = (((α + 1 : ℕ) : ℤ) + 1) * κ - 1 by push_cast; ring,
      ih1, ih0] at h
    have hU := U_add_two ℝ (α : ℤ)
    rw [show ((α + 2 : ℕ) : ℤ) = (α : ℤ) + 2 by push_cast; ring, hU,
      show ((α + 1 : ℕ) : ℤ) = (α : ℤ) + 1 by push_cast; ring] at *
    rw [sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp]
    linear_combination -h

theorem OMA.arxiv_2201_00410_eval (κ : ℕ) (x : ℝ) (α : ℕ) (hα : 1 ≤ α) :
    (U ℝ ((α : ℤ) * κ - 1)).eval x =
      (U ℝ ((α : ℤ) - 1)).eval ((T ℝ κ).eval x) * (U ℝ ((κ : ℤ) - 1)).eval x := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hα
  rw [show ((a + 1 : ℕ) : ℤ) * κ - 1 = ((a : ℤ) + 1) * κ - 1 by push_cast; ring,
    OMA.arxiv_2201_00410_comp, eval_mul, eval_comp,
    show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring]

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  have E := OMA.arxiv_2201_00410_eval κ
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy, hab⟩ := hcon
    have h12 := h 1 2 le_rfl (by norm_num)
    rw [E x 1 le_rfl, E y 2 (by norm_num), E y 1 le_rfl, E x 2 (by norm_num)] at h12
    simp only [Nat.cast_one, sub_self, U_zero, eval_one, Nat.cast_ofNat,
      show (2 : ℤ) - 1 = 1 by norm_num, U_one, eval_mul, eval_X, eval_ofNat] at h12
    have : (U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by linear_combination h12 / 2
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hx h2
      · exact hy h2
    · exact hab (by linarith)
  · intro h α β hα hβ
    rw [E x α hα, E y β hβ, E y α hα, E x β hβ]
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
