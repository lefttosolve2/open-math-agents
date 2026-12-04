import OMAStatements.S_arxiv_2112_10140
import Mathlib

open OMA.S_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hN⟩ := hb
  have hstep : ∀ q j, step A α (p * q + j) = step A α j := by
    intro q j
    unfold step
    have hc : ((p * q + j : ℕ) : k) = (j : k) := by
      push_cast
      rw [CharP.cast_eq_zero k p]
      ring
    rw [hc]
  have hT : ∀ n, transition A α (n + 1) = step A α n * transition A α n := fun n => rfl
  have htr1 : ∀ j, transition A α (p + j) = transition A α j * transition A α p := by
    intro j
    induction j with
    | zero => simp [transition]
    | succ j ih =>
      rw [← add_assoc, hT, ih, hT, ← mul_assoc]
      have := hstep 1 j
      rw [mul_one] at this
      rw [this]
  have htr : ∀ t j, transition A α (p * t + j) = transition A α j * (transition A α p) ^ t := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
      intro j
      rw [show p * (t + 1) + j = p + (p * t + j) by ring, htr1, ih, pow_succ, mul_assoc]
  let a : ℕ → V := fun n => Nat.rec v (fun n an => step A α n an + b n) n
  have ha0 : a 0 = v := rfl
  have haS : ∀ n, a (n + 1) = step A α n (a n) + b n := fun n => rfl
  obtain ⟨r, hr⟩ := hnil
  refine ⟨a, ⟨⟨p * N + p * r, ?_⟩, ha0, haS⟩, ?_⟩
  · intro n hn
    have hpN : N ≤ p * N := Nat.le_mul_of_pos_left N hp
    have hm : ∀ j, a (p * N + j) = transition A α j (a (p * N)) := by
      intro j
      induction j with
      | zero => simp [transition]
      | succ j ih =>
        rw [← add_assoc, haS, ih, hN _ (by omega), add_zero, hT, hstep, Module.End.mul_apply]
    obtain ⟨j, rfl⟩ : ∃ j, n = p * N + j := ⟨n - p * N, by omega⟩
    rw [hm, show j = p * r + (j - p * r) by omega, htr, hr, mul_zero, LinearMap.zero_apply]
  · rintro a' ⟨-, h0, hS⟩
    funext n
    induction n with
    | zero => rw [h0, ha0]
    | succ n ih => rw [hS, haS, ih]
