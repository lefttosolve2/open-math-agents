import OMAStatements.S_oeis_a160191

-- Inspired by @ivillar's residue counting argument in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a160191.lean
-- Six Lucas steps permute the residue classes by the involution r ↦ 5r mod 8.
open OMA.S_oeis_a160191

theorem OMA.solution : type_of% @OMA.S_oeis_a160191.main := by
  intro n
  have shift (i : ℕ) : residue (i + 6) = 5 * residue i % 8 := by
    simp only [residue, lucasPair]
    omega
  have count (i m : ℕ) : earlierCount (residue (i + 6)) (m + 6) =
      earlierCount (residue i) m + earlierCount (residue (i + 6)) 6 := by
    induction m with
    | zero => simp [earlierCount]
    | succ m ih =>
      have eq : residue (m + 6) = residue (i + 6) ↔ residue m = residue i := by
        rw [shift, shift]
        unfold residue
        omega
      change earlierCount (residue (i + 6)) (m + 6) +
          (if residue (m + 6) = residue (i + 6) then 1 else 0) =
        earlierCount (residue i) m + (if residue m = residue i then 1 else 0) +
          earlierCount (residue (i + 6)) 6
      simp only [ih, eq]
      exact Nat.add_right_comm _ _ _
  have table : ∀ r : Fin 8, 2 * r.val + 8 * earlierCount r.val 6 =
      2 * (5 * r.val % 8) + 8 * earlierCount (5 * r.val % 8) 6 := by decide
  have h := table ⟨residue n, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [← shift] at h
  have per : residue (n + 6 + 6) = residue n := by
    rw [shift, shift]
    unfold residue
    omega
  unfold term
  rw [count (n + 6) (n + 6), count n n, per]
  omega
