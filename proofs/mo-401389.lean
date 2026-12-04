import OMAStatements.S_mo_401389

namespace OMA.X_mo_401389
open OMA.S_mo_401389

theorem rec (N : ℕ) (x : ℝ) :
    hermite (N + 1) x = 2 * x * hermite N x - 2 * (N : ℝ) * hermite (N - 1) x := by
  cases N with
  | zero => simp [hermite]
  | succ k => simp only [hermite, Nat.add_sub_cancel]

noncomputable def K (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), hermite k x * hermite k y / (2 ^ k * k.factorial)

theorem Ksucc (n : ℕ) (x y : ℝ) : K (n + 1) x y =
    K n x y + hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) := by
  simp only [K, Finset.sum_range_succ (n := n + 1)]

theorem cd (n : ℕ) (x y : ℝ) (h : x ≠ y) : K n x y =
    (hermite (n + 1) x * hermite n y - hermite n x * hermite (n + 1) y) /
      (2 ^ (n + 1) * n.factorial * (x - y)) := by
  have hxy : x - y ≠ 0 := sub_ne_zero.2 h
  induction n with
  | zero => simp [K, hermite]; field_simp
  | succ n ih =>
    rw [Ksucc, ih, rec (n + 1) x, rec (n + 1) y]
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
    field_simp; ring

theorem diag (n : ℕ) (x : ℝ) : K n x x =
    ((n + 1 : ℕ) * hermite n x ^ 2 - n * hermite (n - 1) x * hermite (n + 1) x) /
      (2 ^ n * n.factorial) := by
  induction n with
  | zero => simp [K, hermite]
  | succ n ih =>
    rw [Ksucc, ih]
    have r1 := rec (n + 1) x
    have r0 := rec n x
    simp only [Nat.add_sub_cancel, Nat.factorial_succ] at r1 ⊢
    rw [r1, r0]
    push_cast
    field_simp
    ring

end OMA.X_mo_401389

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  have hb : ∀ n, OMA.S_mo_401389.boundary n x y = OMA.X_mo_401389.K n x y := by
    intro n; unfold OMA.S_mo_401389.boundary; split_ifs with h
    · subst h; rw [OMA.X_mo_401389.diag]
    · rw [OMA.X_mo_401389.cd n x y h]
  simp only [hb]
  induction N with
  | zero => simp [OMA.X_mo_401389.K]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N), OMA.X_mo_401389.Ksucc]
    ring
