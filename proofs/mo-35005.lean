import OMAStatements.S_mo_35005

lemma OMA.clenshaw_tail (n : ℕ) (α β c G y : ℕ → ℝ)
    (hF : ∀ k : ℕ, 1 ≤ k → G (k + 1) = α k * G k + β k * G (k - 1))
    (h2 : y (n + 2) = 0) (h1 : y (n + 1) = 0)
    (hy : ∀ k : ℕ, 1 ≤ k → k ≤ n → y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) :
    ∀ d j : ℕ, j + d = n + 1 → 1 ≤ j →
      ∑ k ∈ Finset.Ico j (n + 1), c k * G k = y j * G j + β j * y (j + 1) * G (j - 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj _
    have hj' : j = n + 1 := by omega
    subst hj'
    simp [h1, h2]
  | succ d ih =>
    intro j hj hj1
    have hlt : j < n + 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (j + 1) (by omega) (by omega)]
    have e1 := hF j hj1
    have e2 := hy j hj1 (by omega)
    have e3 : j + 1 - 1 = j := by omega
    have e4 : j + 1 + 1 = j + 2 := by omega
    rw [e3, e4, e1, e2]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  intro n x α β c F y hF h2 h1 hy
  have key := OMA.clenshaw_tail n α β c (fun k => F k x) y hF h2 h1 hy n 1 (by omega) le_rfl
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [zero_add] at key ⊢
  rw [key]
  simp only [Nat.sub_self]
  ring
