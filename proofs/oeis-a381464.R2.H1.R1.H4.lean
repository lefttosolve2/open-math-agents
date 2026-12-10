import OMAReductions.R_oeis_a381464_R2_H1_R1

-- Problem: oeis-a381464.R2.H1.R1.H4
-- Credit: @vincentkoc

/-!
# Two forced entries of A381464

The values at 3 and 12 were identified in @MBimrose's reduction.
This file verifies them on the sequence definition by Sudharsan Rajendiran.
The recurrence records a forced value at its target after each step.
At the first eleven steps a free index always finds a vacant position
within the next two places, as checked from its list of assignments.
-/
namespace A381464Prefix
open OMA.S_oeis_a381464

private def readAt (xs : List (ℕ × ℕ)) (i : ℕ) : ℕ := (xs.lookup i).getD 0

private def candidate (xs : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if readAt xs k = 0 then
    if readAt xs (k + 1) = 0 then k + 1 else k + 2
  else readAt xs k

private def entries : ℕ → List (ℕ × ℕ)
  | 0 => [(1,1)]
  | j + 1 =>
    let xs := entries j
    let k := j + 2
    let y := candidate xs k
    (y, k*y) :: (k,y) :: xs

private theorem read_cons (k v : ℕ) (xs : List (ℕ × ℕ)) :
    readAt ((k,v)::xs) = Function.update (readAt xs) k v := by
  funext i
  by_cases h : i = k
  · subst i
    simp [readAt]
  · simp [readAt, List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]

private theorem vacant (j : Fin 11) :
    readAt (entries j.val) (j.val+2) = 0 →
    readAt (entries j.val) (j.val+3) ≠ 0 →
    readAt (entries j.val) (j.val+4) = 0 := by
  revert j
  decide +kernel

private theorem fill_eq (xs : List (ℕ × ℕ)) (k : ℕ)
    (ok : readAt xs k = 0 → readAt xs (k+1) ≠ 0 → readAt xs (k+2) = 0) :
    fill (readAt xs) k = Function.update (readAt xs) k (candidate xs k) := by
  by_cases h : readAt xs k = 0
  · let S := {t : ℕ | 1 ≤ t ∧ readAt xs (k + t) = 0}
    have spec (t : ℕ) (ht : t ∈ S) (lower : ∀ j ∈ S, t ≤ j) : sInf S = t :=
      le_antisymm (Nat.sInf_le ht) (lower _ (Nat.sInf_mem ⟨t,ht⟩))
    by_cases h1 : readAt xs (k+1) = 0
    · have hi := spec 1 ⟨by decide,h1⟩ (fun j hj => hj.1)
      dsimp [S] at hi
      simp [fill, candidate, h, h1, hi]
    · have hi := spec 2 ⟨by decide,ok h h1⟩ (by
        intro j hj
        obtain ⟨hp,hz⟩ := hj
        by_contra! hl
        have : j = 1 := by omega
        exact h1 (this ▸ hz))
      dsimp [S] at hi
      simp [fill, candidate, h, h1, hi]
  · simp [fill, candidate, h]

private theorem read_entries {j : ℕ} (hj : j ≤ 11) : st j = readAt (entries j) := by
  induction j with
  | zero =>
    funext i
    by_cases h : i = 1
    · subst i
      decide
    · simp [st, entries, readAt, List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]
  | succ j ih =>
    let xs := entries j
    let k := j+2
    let y := candidate xs k
    have hv := vacant ⟨j,by omega⟩
    have hf := fill_eq xs k hv
    funext i
    change step (st j) k i = readAt ((y,k*y)::(k,y)::xs) i
    rw [ih (by omega), step, hf]
    simp only [Function.update_self, read_cons, y]

theorem values : a 3 = 6 ∧ a 12 = 132 := by
  unfold a
  rw [read_entries (j := 3-1) (by decide), read_entries (j := 12-1) (by decide)]
  decide +kernel

end A381464Prefix

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1.H4 := by
  change OMA.S_oeis_a381464.a 3 ≠ 4 ∧ OMA.S_oeis_a381464.a 12 ≠ 14
  rw [A381464Prefix.values.1, A381464Prefix.values.2]
  decide
