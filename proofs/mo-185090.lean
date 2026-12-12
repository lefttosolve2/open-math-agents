import OMAStatements.S_mo_185090
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Algebra.Group.Fin.Basic

open OMA.S_mo_185090 Equiv Fin.NatCast

private abbrev Cell := Fin 6 × Fin 6
private abbrev Moves : Subgroup (Perm Cell) :=
  Subgroup.closure ({moveT, moveB, moveL, moveR} : Set (Perm Cell))

private def word : Perm Cell :=
  moveR⁻¹ * moveB⁻¹ * moveL⁻¹ * moveT * moveT * moveR *
    moveB⁻¹ * moveT⁻¹ * moveT * moveT * moveT

private def shift (r c : Fin 6) : Perm Cell :=
  (moveL * moveR) ^ r.val * (moveT * moveB) ^ c.val

private theorem conjugateSwap {g : Perm Cell} {x y : Cell}
    (hg : g ∈ Moves) (hs : swap x y ∈ Moves) : swap (g x) (g y) ∈ Moves := by
  have h := Moves.mul_mem (Moves.mul_mem hg hs) (Moves.inv_mem hg)
  rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem word_swap : word ^ 9 = swap (2, 1) (3, 2) := by
  apply Equiv.ext
  have h : ∀ r c : Fin 6, (word ^ 9) (r, c) = swap (2, 1) (3, 2) (r, c) := by decide
  rintro ⟨r, c⟩
  exact h r c

set_option maxHeartbeats 4000000 in
private theorem translatedV : ∀ r c : Fin 6,
    shift (r - 2) (c - 2) (2, 2) = (r, c) ∧
    shift (r - 2) (c - 2) (3, 2) = (r + 1, c) := by decide

set_option maxHeartbeats 4000000 in
private theorem translatedH : ∀ r c : Fin 6,
    shift (r - 3) (c - 2) (3, 2) = (r, c) ∧
    shift (r - 3) (c - 2) (3, 3) = (r, c + 1) := by decide

private theorem pathSwap (f : Fin 6 → Cell)
    (h : ∀ i, swap (f i) (f (i + 1)) ∈ Moves) (i : Fin 6) : swap (f 0) (f i) ∈ Moves := by
  have step (n : ℕ) : swap (f 0) (f (n : Fin 6)) ∈ Moves := by
    induction n with
    | zero => simpa only [Nat.cast_zero, Equiv.swap_self, Perm.one_def] using Moves.one_mem
    | succ n ih =>
      rw [Nat.cast_succ]
      exact SubmonoidClass.swap_mem_trans Moves ih (h (n : Fin 6))
  simpa only [Fin.cast_val_eq_self] using step i.val

theorem OMA.solution : type_of% @OMA.S_mo_185090.main := by
  change Moves = ⊤
  have ht : moveT ∈ Moves := Subgroup.subset_closure (by simp)
  have hb : moveB ∈ Moves := Subgroup.subset_closure (by simp)
  have hl : moveL ∈ Moves := Subgroup.subset_closure (by simp)
  have hr : moveR ∈ Moves := Subgroup.subset_closure (by simp)
  have hw : word ∈ Moves := by
    unfold word
    repeat' first | apply Moves.mul_mem | apply Moves.inv_mem | assumption
  have hd : swap (2, 1) (3, 2) ∈ Moves :=
    word_swap ▸ Moves.pow_mem hw 9
  have hv : swap (2, 2) (3, 2) ∈ Moves := conjugateSwap ht hd
  have hh : swap (3, 2) (3, 3) ∈ Moves :=
    conjugateSwap (Moves.mul_mem hl (Moves.mul_mem ht hb)) hd
  have hshift (r c : Fin 6) : shift r c ∈ Moves :=
    Moves.mul_mem (Moves.pow_mem (Moves.mul_mem hl hr) _) (Moves.pow_mem (Moves.mul_mem ht hb) _)
  have v (r c : Fin 6) : swap (r, c) (r + 1, c) ∈ Moves := by
    simpa only [(translatedV r c).1, (translatedV r c).2] using
      conjugateSwap (hshift (r - 2) (c - 2)) hv
  have h (r c : Fin 6) : swap (r, c) (r, c + 1) ∈ Moves := by
    simpa only [(translatedH r c).1, (translatedH r c).2] using
      conjugateSwap (hshift (r - 3) (c - 2)) hh
  have rooted (p : Cell) : swap (0, 0) p ∈ Moves :=
    SubmonoidClass.swap_mem_trans Moves (pathSwap (fun r => (r, 0)) (v · 0) p.1)
      (pathSwap (fun c => (p.1, c)) (h p.1) p.2)
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, _, rfl⟩
  exact SubmonoidClass.swap_mem_trans Moves (by rw [swap_comm]; exact rooted a) (rooted b)
