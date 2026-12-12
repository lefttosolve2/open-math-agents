import OMAReductions.R_oeis_a396013_R1
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.SplitIfs

/-!
The greedy filling of the square spiral is well defined. A factorial
larger than the whole prefix is an unused common multiple. The preceding
cell is always a neighbor, so every label chosen after the seed exceeds one.
-/

open OMA.S_oeis_a396013

namespace SpiralFilling

private theorem next_adjacent (x y : ℤ) :
    Adjacent (x, y) (nextPosition x y) := by
  unfold nextPosition
  split_ifs <;> simp only [Adjacent] <;> omega

private theorem predecessor (n : ℕ) : Adjacent (position n) (position (n + 1)) := by
  rw [position]
  exact next_adjacent (position n).1 (position n).2

private theorem candidates_eq {a b : ℕ → ℕ} {n : ℕ} (same : ∀ j < n, a j = b j) :
    {v : ℕ | Eligible a n v} = {v : ℕ | Eligible b n v} := by
  apply Set.ext
  intro v
  change Eligible a n v ↔ Eligible b n v
  constructor
  · rintro ⟨pos, fresh, links⟩
    refine ⟨pos, ?_, ?_⟩
    · intro j hj
      rw [← same j hj]
      exact fresh j hj
    · intro j hj adj
      rw [← same j hj]
      exact links j hj adj
  · rintro ⟨pos, fresh, links⟩
    refine ⟨pos, ?_, ?_⟩
    · intro j hj
      rw [same j hj]
      exact fresh j hj
    · intro j hj adj
      rw [same j hj]
      exact links j hj adj

private theorem available (a : ℕ → ℕ) (n : ℕ) (large : ∀ j < n, 1 < a j) :
    {v : ℕ | Eligible a n v}.Nonempty := by
  let bound := (Finset.range n).sup a + 1
  have above (j : ℕ) (hj : j < n) : a j < bound :=
    Nat.lt_succ_of_le (Finset.le_sup (f := a) (Finset.mem_range.mpr hj))
  refine ⟨bound.factorial, Nat.factorial_pos _, ?_, ?_⟩
  · intro j hj
    exact (lt_of_lt_of_le (above j hj) (Nat.self_le_factorial bound)).ne
  · intro j hj _
    have divides := Nat.dvd_factorial (Nat.zero_lt_of_lt (large j hj)) (above j hj).le
    rw [Nat.gcd_eq_right divides]
    exact large j hj

private noncomputable def fill : ℕ → ℕ :=
  Nat.strongRec fun n earlier =>
    if n = 0 then 2 else
      sInf {v : ℕ | Eligible (fun j => if h : j < n then earlier j h else 0) n v}

private theorem seed : fill 0 = 2 := by
  rw [fill, Nat.strongRec_eq, if_pos rfl]

private theorem recurrence (n : ℕ) (hn : 0 < n) :
    fill n = sInf {v : ℕ | Eligible fill n v} := by
  rw [fill, Nat.strongRec_eq, if_neg hn.ne']
  apply congrArg sInf
  apply candidates_eq
  intro j hj
  rw [dif_pos hj] <;> rfl

private theorem labels_large (n : ℕ) : 1 < fill n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [seed]; decide
    | succ k =>
      have good : Eligible fill (k + 1) (fill (k + 1)) := by
        have h := Nat.sInf_mem (available fill (k + 1) ih)
        change sInf {v : ℕ | Eligible fill (k + 1) v} ∈ {v : ℕ | Eligible fill (k + 1) v} at h
        rw [← recurrence (k + 1) (Nat.succ_pos k)] at h
        exact h
      exact lt_of_lt_of_le (good.2.2 k (Nat.lt_succ_self k) (predecessor k))
        (Nat.gcd_le_left _ good.1)

private theorem greedy (n : ℕ) (hn : 0 < n) :
    IsLeast {v : ℕ | Eligible fill n v} (fill n) := by
  have nonempty := available fill n (fun j _ => labels_large j)
  rw [recurrence n hn]
  exact ⟨Nat.sInf_mem nonempty, fun _ h => Nat.sInf_le h⟩

end SpiralFilling

open SpiralFilling

theorem OMA.solution : OMA.R_oeis_a396013_R1.H1 := by
  refine ⟨fill, ⟨seed, greedy⟩, ?_⟩
  rintro a ⟨a0, least⟩
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact a0.trans seed.symm
    · have h := least n (Nat.pos_of_ne_zero hn)
      rw [candidates_eq ih] at h
      exact h.unique (greedy n (Nat.pos_of_ne_zero hn))
