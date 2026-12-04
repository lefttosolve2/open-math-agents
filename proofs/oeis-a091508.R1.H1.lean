import OMAReductions.R_oeis_a091508_R1

-- Step oeis-a091508.R1.H1: hypothesis H1 of reduction oeis-a091508.R1
-- Credit: @walterreade

open OMA.S_oeis_a091508

namespace OeisA091508H1

private def step (j cur : ℕ) : ℕ :=
  let g := Nat.gcd (j + 2) cur
  if g = 1 then cur + (j + 2) else cur / g

private lemma b_succ_eq (n j : ℕ) : b n (j + 1) = step j (b n j) := by
  rfl

private def reachesOne : ℕ → ℕ → ℕ → Bool
  | 0, _, cur => cur == 1
  | fuel + 1, j, cur =>
    if cur == 1 then true
    else reachesOne fuel (j + 1) (step j cur)

private lemma reachesOne_sound (n fuel j : ℕ)
    (h : reachesOne fuel j (b n j) = true) :
    ∃ k : ℕ, b n k = 1 := by
  induction fuel generalizing j with
  | zero =>
    simp only [reachesOne, beq_iff_eq] at h
    exact ⟨j, h⟩
  | succ fuel ih =>
    simp only [reachesOne] at h
    by_cases h1 : b n j = 1
    · exact ⟨j, h1⟩
    · have hbf : (b n j == 1) = false := beq_false_of_ne h1
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      rw [← b_succ_eq] at h
      exact ih (j + 1) h

private def checkAll : Bool :=
  (List.range 300).all (fun i => reachesOne 140 0 (i + 1))

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA091508H1

theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n hle hpos
  have hall := OeisA091508H1.checkAll_ok
  unfold OeisA091508H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (n - 1) (List.mem_range.mpr (by omega))
  have hne : n - 1 + 1 = n := by omega
  rw [hne] at h
  exact OeisA091508H1.reachesOne_sound n 140 0 h
