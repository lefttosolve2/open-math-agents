import OMAStatements.S_mo_272454
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_272454

private theorem coefficient_shift {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    coefficient (shift a α) (shift b β) (shift (a + b) γ) = coefficient α β γ := by
  unfold coefficient
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  congr 3
  funext k
  dsimp [shift]
  ring

private theorem stretch_shift {n : ℕ} (N : ℕ) (a : ℤ) (α : Weight n) :
    stretch N (shift a α) = shift ((N : ℤ) * a) (stretch N α) := by
  funext k
  dsimp [stretch, shift]
  ring

private theorem coefficient_stretch_shift {n : ℕ} (N : ℕ) (α β γ : Weight n) (a b : ℤ) :
    coefficient (stretch N (shift a α)) (stretch N (shift b β))
        (stretch N (shift (a + b) γ)) =
      coefficient (stretch N α) (stretch N β) (stretch N γ) := by
  simp only [stretch_shift, mul_add, coefficient_shift]

private theorem antitone_shift {n : ℕ} {α : Weight n} (hα : Antitone α) (a : ℤ) :
    Antitone (shift a α) := by
  intro i j hij
  exact add_le_add (hα hij) (le_refl a)

private theorem exists_polynomial_shifts {n : ℕ} (hn : 0 < n) {α β γ : Weight n}
    (hα : Antitone α) (hβ : Antitone β) (hγ : Antitone γ) :
    ∃ a b : ℤ, Polynomial (shift a α) ∧ Polynomial (shift b β) ∧
      Polynomial (shift (a + b) γ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let k := Fin.last m
  let a := max 0 (-α k) + max 0 (-γ k)
  let b := max 0 (-β k)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ α i + a
    dsimp only [a]
    linarith [hα (Fin.le_last i), le_max_right 0 (-α k), le_max_left 0 (-γ k)]
  · intro i
    change 0 ≤ β i + b
    dsimp only [b]
    linarith [hβ (Fin.le_last i), le_max_right 0 (-β k)]
  · intro i
    change 0 ≤ γ i + (a + b)
    dsimp only [a, b]
    linarith [hγ (Fin.le_last i), le_max_right 0 (-γ k), le_max_left 0 (-α k),
      le_max_left 0 (-β k)]

private theorem hive_ext {n : ℕ} {α β γ : Weight n} {h h' : Hive α β γ}
    (heq : h.label = h'.label) : h = h' := by
  cases h
  cases h'
  cases heq
  rfl

private def translateHive {n : ℕ} {α β γ α' β' γ' : Weight n} (a b : ℤ)
    (ha : ∀ k, α' k = α k + a) (hb : ∀ k, β' k = β k + b)
    (hc : ∀ k, γ' k = γ k + (a + b)) (h : Hive α β γ) : Hive α' β' γ' where
  label i j hij hj := h.label i j hij hj + a * (j : ℤ) + b * (i : ℤ)
  normalized := by simpa using h.normalized
  leftBoundary k hk := by
    rw [ha]
    push_cast
    linarith [h.leftBoundary k hk]
  rightBoundary k hk := by
    rw [hb]
    push_cast
    linarith [h.rightBoundary k hk]
  diagonalBoundary k hk := by
    rw [hc]
    push_cast
    linarith [h.diagonalBoundary k hk]
  rhombusHorizontal i j hij hj := by
    push_cast
    linarith [h.rhombusHorizontal i j hij hj]
  rhombusLeft i j hij hj := by
    push_cast
    linarith [h.rhombusLeft i j hij hj]
  rhombusRight i j hij hj := by
    push_cast
    linarith [h.rhombusRight i j hij hj]

private def hiveShiftEquiv {n : ℕ} (α β γ : Weight n) (a b : ℤ) :
    Hive α β γ ≃ Hive (shift a α) (shift b β) (shift (a + b) γ) where
  toFun := translateHive a b (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  invFun := translateHive (-a) (-b)
    (by intro k; simp [shift])
    (by intro k; simp [shift])
    (by intro k; dsimp [shift]; ring)
  left_inv h := by
    apply hive_ext
    funext i j hij hj
    dsimp [translateHive]
    ring
  right_inv h := by
    apply hive_ext
    funext i j hij hj
    dsimp [translateHive]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  intro n hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h α β γ hα hβ hγ _ _ _ N hN
    obtain ⟨a, b, ha, hb, hc⟩ := exists_polynomial_shifts hn hα hβ hγ
    have hp := h (shift a α) (shift b β) (shift (a + b) γ)
      (antitone_shift hα a) (antitone_shift hβ b) (antitone_shift hγ (a + b)) ha hb hc N hN
    simpa only [coefficient_shift, coefficient_stretch_shift] using hp
  · intro h α β γ hα hβ hγ _ _ _ N hN
    exact h α β γ hα hβ hγ trivial trivial trivial N hN
  · intro h α β γ hα hβ hγ _ _ _
    obtain ⟨a, b, ha, hb, hc⟩ := exists_polynomial_shifts hn hα hβ hγ
    obtain ⟨m, hcount, hcoeff⟩ := h (shift a α) (shift b β) (shift (a + b) γ)
      (antitone_shift hα a) (antitone_shift hβ b) (antitone_shift hγ (a + b)) ha hb hc
    exact ⟨m, (ENat.card_congr (hiveShiftEquiv α β γ a b)).trans hcount,
      (coefficient_shift α β γ a b).symm.trans hcoeff⟩
  · intro h α β γ hα hβ hγ _ _ _
    exact h α β γ hα hβ hγ trivial trivial trivial
  · intro α β γ _ _ _ a b
    exact ⟨coefficient_shift α β γ a b, ⟨hiveShiftEquiv α β γ a b⟩⟩
