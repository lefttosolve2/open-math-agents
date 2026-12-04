import OMAReductions.R_oeis_a141832_R1

-- Step oeis-a141832.R1.H1: hypothesis H1 of reduction oeis-a141832.R1
-- Credit: @walterreade

open OMA.S_oeis_a141832

namespace OeisA141832H1

private def witnesses : List ℕ :=
  [1, 1, 1, 1, 5, 2, 3, 2, 3, 2, 5, 3, 3, 4, 3, 3, 5, 4, 9, 4, 5, 4, 5, 7, 5, 5, 5, 5, 7, 7, 7, 7, 9, 6, 11, 7, 7, 7, 7, 9, 11, 8, 13, 8, 11, 9, 11, 9, 9, 11, 9, 10, 17, 12, 13, 10, 11, 11, 11, 11, 11, 11, 11, 12, 25, 12, 13, 13, 13, 15, 17, 13, 13, 13, 13, 16, 17, 14, 17, 14, 17, 16, 19, 16, 15, 16, 17, 16, 17, 16, 17, 16, 33, 17, 17, 17, 17, 17, 19, 18, 19, 18, 27, 22, 19, 19, 23, 19, 19, 19, 31, 21, 25, 22, 25, 20, 21, 22, 23, 21, 21, 22, 23, 23, 55, 22, 23, 23, 27, 23, 23, 23, 23, 26, 25, 24, 31, 24, 27, 25, 31, 25, 31, 26, 25, 41, 31, 26, 29]

private def checkAll : Bool :=
  (List.range 149).all (fun i =>
    let n := i + 2
    let k := witnesses.getD i 0
    1 ≤ k && k < n && Nat.gcd k n == 1 && (quots n k).foldr max 0 ≤ 5)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA141832H1

theorem OMA.solution : OMA.R_oeis_a141832_R1.H1 := by
  intro n h2 h150
  have h := List.all_eq_true.mp OeisA141832H1.checkAll_ok (n - 2) (List.mem_range.mpr (by omega))
  have hneq : n - 2 + 2 = n := by omega
  dsimp only at h
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hk1, hkn⟩, hgcd⟩, hq⟩
  exact ⟨OeisA141832H1.witnesses.getD (n - 2) 0, hk1, hkn, hgcd, hq⟩
