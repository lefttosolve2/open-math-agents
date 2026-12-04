import OMAStatements.S_mo_411878
import Mathlib

lemma OMA.walk_parity_411878 (W : ℕ → ℤ × ℤ)
    (h : ∀ n, OMA.S_mo_411878.step (W n) (W (n+1))) (n : ℕ) :
    ((W n).1 + (W n).2 - ((W 0).1 + (W 0).2) - (n : ℤ)) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases h k with e | e | e | e
    all_goals
      have h1 := congrArg Prod.fst e
      have h2 := congrArg Prod.snd e
      dsimp only at h1 h2
      push_cast
      omega

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB sA sB n hn
  have pA := OMA.walk_parity_411878 A sA n
  have pB := OMA.walk_parity_411878 B sB n
  rw [hn] at pA
  rw [hA] at pA
  rw [hB] at pB
  dsimp only at pA pB
  omega
