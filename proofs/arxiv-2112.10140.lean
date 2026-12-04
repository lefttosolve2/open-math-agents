import OMAStatements.S_arxiv_2112_10140

import Mathlib
open OMA.S_arxiv_2112_10140
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hn b hb v
  obtain ⟨N,hN⟩ := hb
  let a : ℕ → V := Nat.rec v (fun n w => step A α n w + b n)
  have recA (n : ℕ) : a (n+1) = step A α n (a n) + b n := rfl
  have per (j m : ℕ) : step A α (p*j+m) = step A α m := by
    simp [step, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p]
  have block (j : ℕ) (hj : N ≤ p*j) (m : ℕ) :
      a (p*j+m) = transition A α m (a (p*j)) := by
    induction m with
    | zero => simp [transition]
    | succ m ih =>
      rw [← Nat.add_assoc, recA, hN _ (by omega), add_zero, per, ih, transition]
      rfl
  have base : N ≤ p*N := by simpa using Nat.mul_le_mul_right N hp
  have iter (s : ℕ) :
      a (p*(N+s)) = ((transition A α p)^s) (a (p*N)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show N+(s+1)=(N+s)+1 by omega, Nat.mul_succ, block (N+s) (base.trans (Nat.mul_le_mul_left p (Nat.le_add_right N s))) p, ih,
        pow_succ']
      rfl
  obtain ⟨s,hs⟩ := hn
  have hz : a (p*(N+s)) = 0 := by rw [iter,hs]; rfl
  have zeroAfter (j : ℕ) : a (p*(N+s) + j) = 0 := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      have hj : N ≤ p*(N+s)+j := (base.trans (Nat.mul_le_mul_left p (Nat.le_add_right N s))).trans (by omega)
      rw [← Nat.add_assoc, recA, ih, map_zero, hN _ hj, add_zero]
  refine ⟨a, ⟨⟨p*(N+s), fun n hn => ?_⟩, rfl, recA⟩, ?_⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact zeroAfter j
  · rintro g ⟨_,hg0,hg⟩
    funext n
    induction n with
    | zero => exact hg0
    | succ n ih => rw [hg,recA,ih]
