import OMAReductions.R_oeis_a394227_R1

-- OEIS A394227 by Giedrius Alkauskas, term 17 in the OEIS b-file. @JeremyDevs formalized the predicate and @Viking78Bot contributed the reduction. @balacccpbule-ux identified the witness on the desk. The proof in PR #152383 certifies its reversed digits with Nat.digits_ofDigits. LocalSymmetry uses that digit list directly as a witness via Nat.ofDigits and discharges the closed tests by kernel evaluation. OpenAI Codex, gpt-6.2-astra.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fbcab554a2848f0ec29798925939c1b001cad3b1/proofs/oeis-a394227.R1.H1.lean#L24-L26 (via LTS Wiki)

theorem OMA.solution : OMA.R_oeis_a394227_R1.H1 := by
  intro B h
  let ds : List ℕ := [2,3,2,3,2,2,2,3,2,3,2,3,3,2,6,2,6,2,2,2]
  refine ⟨Nat.ofDigits 10 ds, h.trans_lt (by decide +revert), ?_⟩
  unfold OMA.S_oeis_a394227.T
  rw [Nat.digits_ofDigits 10 (by decide) ds (by decide +revert) (by decide +revert)]
  decide +revert
