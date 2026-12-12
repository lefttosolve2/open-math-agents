import OMAReductions.R_mse_4977548_R1

-- Based on @dogaozden’s original proof (PR #266260).
-- These 17 semiprimes suffice: small checks the entire signed range in the kernel.

private def pairs : List (ℕ × ℕ) := [(2, 151), (7, 43), (3, 101), (2, 149), (5, 61), (2, 103), (2, 113), (3, 53), (2, 157), (7, 47), (2, 137), (5, 83), (11, 31), (2, 97), (2, 17), (2, 3), (11, 11)]

private def good (n : ℤ) (rs : ℕ × ℕ) : Prop :=
  rs.1.Prime ∧ rs.2.Prime ∧ n < ((rs.1 * rs.2 : ℕ) : ℤ) ∧
    (((rs.1 * rs.2 : ℕ) : ℤ) - n).toNat.Prime

private instance (n : ℤ) (rs : ℕ × ℕ) : Decidable (good n rs) := by
  letI : DecidablePred Nat.Prime := Nat.decidablePrime'
  unfold good
  infer_instance

set_option maxRecDepth 100000 in
private theorem small : (List.range 601).all (fun i => (i == 300) ||
    pairs.any (fun rs => decide (good ((i : ℤ) - 300) rs))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_4977548_R1.H1 := by
  intro n hn hb
  let i := (n + 300).toNat
  have hi : (i : ℤ) - 300 = n := by dsimp [i]; omega
  have hne : i ≠ 300 := by omega
  have hs := List.all_eq_true.mp small i (List.mem_range.mpr (by dsimp [i]; omega))
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hs
  rw [hi, List.any_eq_true] at hs
  obtain ⟨⟨r, s⟩, _, hg⟩ := hs
  have ⟨hr, hz, ht, hp⟩ := of_decide_eq_true hg
  change n < ((r * s : ℕ) : ℤ) at ht
  refine ⟨r, s, (((r * s : ℕ) : ℤ) - n).toNat, hr, hz, hp, ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  omega
