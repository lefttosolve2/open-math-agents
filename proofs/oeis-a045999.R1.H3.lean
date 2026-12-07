import OMAReductions.R_oeis_a045999_R1

namespace A045999PairLength

open OMA.S_oeis_a045999

private theorem scan_length (d odd : Bool) (w : List Bool) :
    ∃ m : ℕ, 0 < m ∧ (scanRuns d odd w).length = 2*m := by
  induction w generalizing d odd with
  | nil => exact ⟨1,by decide,rfl⟩
  | cons c cs ih =>
    by_cases h : c=d
    · simpa only [scanRuns,h,if_true] using ih d (!odd)
    · obtain ⟨m,hm,hl⟩ := ih c true
      refine ⟨m+1,by omega,?_⟩
      simp only [scanRuns,h,if_false,List.length_cons,hl]
      omega

private theorem describe_length {w : List Bool} (hw : w ≠ []) :
    ∃ m : ℕ, 0 < m ∧ (describe w).length = 2*m := by
  unfold describe
  cases he : w.reverse with
  | nil => exact (hw (List.reverse_eq_nil_iff.mp he)).elim
  | cons d cs => simpa only [List.length_reverse] using scan_length d true cs

private theorem word_nonempty (n : ℕ) : word n ≠ [] := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    obtain ⟨m,hm,hl⟩ := describe_length ih
    intro he
    have hlen : (describe (word n)).length = 0 := by
      change (word (n+1)).length = 0
      simp [he]
    omega

theorem pairs (t : ℕ) : ∃ m : ℕ, 0 < m ∧ (word (t+1)).length = 2*m :=
  describe_length (word_nonempty t)

end A045999PairLength

theorem OMA.solution : OMA.R_oeis_a045999_R1.H3 := A045999PairLength.pairs
