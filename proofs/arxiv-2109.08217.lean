import OMAStatements.S_arxiv_2109_08217
import Mathlib


theorem K_eq {F : Type*} [Field F] (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_arxiv_2109_08217.K a b = (a ^ 2 + b ^ 2 + 1) / (a * b) := by
  unfold OMA.S_arxiv_2109_08217.K; field_simp

theorem stepK {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : c * a = b ^ 2 + 1) : OMA.S_arxiv_2109_08217.K b c = OMA.S_arxiv_2109_08217.K a b := by
  rw [K_eq b c hb hc, K_eq a b ha hb, div_eq_div_iff (mul_ne_zero hb hc) (mul_ne_zero ha hb)]
  linear_combination (-b * (a - c)) * h

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx hr
  have hs : ∀ n, OMA.S_arxiv_2109_08217.K (x (n + 1)) (x (n + 2)) = OMA.S_arxiv_2109_08217.K (x n) (x (n + 1)) := by
    intro n
    have := stepK (x n) (x (n + 1)) (x (n + 2)) (hx n) (hx (n + 1)) (hx (n + 2)) (hr n)
    simpa [add_assoc] using this
  have hK : ∀ n, OMA.S_arxiv_2109_08217.K (x n) (x (n + 1)) = OMA.S_arxiv_2109_08217.K (x 1) (x 2) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      have := hs 0
      simpa using this.symm
    | succ m ih =>
      rw [← ih, ← hs m]
      ring_nf
    | pred m ih =>
      rw [← ih]
      have := hs (-(m : ℤ) - 1)
      rw [← this]
      ring_nf
  refine ⟨hK, fun n => ?_⟩
  rw [← hK n, K_eq _ _ (hx n) (hx (n + 1))]
  have h1 : (x n ^ 2 + x (n + 1) ^ 2 + 1) / (x n * x (n + 1)) * x (n + 1)
      = (x n ^ 2 + x (n + 1) ^ 2 + 1) / x n := by
    have h2 := hx n
    have h3 := hx (n + 1)
    field_simp
  rw [h1, sub_add_eq_add_sub, sub_eq_zero, eq_div_iff (hx n)]
  linear_combination hr n
