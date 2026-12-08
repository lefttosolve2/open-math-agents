import OMAReductions.R_oeis_a045999_R1

-- Step oeis-a045999.R1.H2: hypothesis H2 of reduction oeis-a045999.R1
-- Credit: @Whiteoak789
-- H2 := Monotone (fun t : ℕ => (word (t + 1)).length)

namespace OMA.A045999H2

open OMA.S_oeis_a045999

/-- Number of adjacent unequal pairs of a list. -/
def chg : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = b then 0 else 1) + chg (b :: l)

lemma scan_head (d o : Bool) (cs : List Bool) : ∃ t, scanRuns d o cs = d :: t := by
  induction cs generalizing d o with
  | nil => exact ⟨[o], rfl⟩
  | cons c cs ih =>
    unfold scanRuns
    split_ifs with h
    · exact ih d (!o)
    · exact ⟨_, rfl⟩

lemma scan_len (d o : Bool) (cs : List Bool) :
    (scanRuns d o cs).length = 2 * (chg (d :: cs) + 1) := by
  induction cs generalizing d o with
  | nil => rfl
  | cons c cs ih =>
    unfold scanRuns
    split_ifs with h
    · subst h
      rw [ih]
      simp [chg]
    · simp only [List.length_cons, ih, chg, if_neg (Ne.symm h)]
      omega

lemma scan_chg (d o : Bool) (cs : List Bool) :
    chg (d :: cs) ≤ chg (scanRuns d o cs) := by
  induction cs generalizing d o with
  | nil => simp [chg]
  | cons c cs ih =>
    unfold scanRuns
    split_ifs with h
    · subst h
      have := ih c (!o)
      simpa [chg] using this
    · obtain ⟨t, ht⟩ := scan_head c true cs
      have h2 := ih c true
      rw [ht] at h2 ⊢
      have hdc : (if d = c then 0 else 1) = 1 := if_neg (Ne.symm h)
      simp only [chg, hdc]
      have key : (if d = o then 0 else 1) + (if o = c then 0 else 1) ≥ 1 := by
        cases d <;> cases o <;> cases c <;> simp_all
      omega

lemma describe_le (w : List Bool) :
    (describe w).length ≤ (describe (describe w)).length := by
  unfold describe
  rcases hw : w.reverse with _ | ⟨d, cs⟩
  · simp
  · simp only [List.reverse_reverse, List.length_reverse]
    obtain ⟨t, ht⟩ := scan_head d true cs
    rw [ht]
    simp only [List.length_reverse]
    rw [← ht, scan_len, scan_len, ← ht]
    have := scan_chg d true cs
    rw [ht] at this ⊢
    omega

end OMA.A045999H2

theorem OMA.solution : OMA.R_oeis_a045999_R1.H2 := by
  unfold OMA.R_oeis_a045999_R1.H2
  refine monotone_nat_of_le_succ fun t => ?_
  show (OMA.S_oeis_a045999.word (t + 1)).length ≤
    (OMA.S_oeis_a045999.describe (OMA.S_oeis_a045999.word (t + 1))).length
  exact OMA.A045999H2.describe_le _
